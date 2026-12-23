import Cognition.Peripheral

/- 00B. 落辰焉 distinguishes stable positions from changing contents.
   AI supplied this record of paths and the deductions below. We use the
   original transitions unchanged, including their state-dependent guards. -/
namespace Cognition.Positions
open Cognition.Continuity

-- xs contains exactly the post-state of each observed step, in order.
-- The initial state is separate. A self-transition is retained.
inductive Path (r : Policy) : View → List View → View → Prop where
  | nil (s) : Path r s [] s
  | cons {s v t xs} : Change r s v → Path r v xs t → Path r s (v :: xs) t

theorem extends_history {r : Policy} {u s t : View} {xs : List View}
    (path : Path r s xs t) (prior : History r u s) : History r u t := by
  induction path with
  | nil => exact prior
  | cons h _ ih => exact ih (.more prior h)

theorem append_step {r : Policy} {s v t : View} {xs : List View}
    (path : Path r s xs v) (h : Change r v t) : Path r s (xs ++ [t]) t := by
  induction path with
  | nil => exact .cons h (.nil _)
  | cons step _ ih => exact .cons step (ih h)

theorem same_histories {r : Policy} {s t : View} :
    History r s t ↔ ∃ xs, Path r s xs t := by
  constructor
  · intro h
    induction h with
    | same => exact ⟨[], .nil _⟩
    | more _ step ih =>
      obtain ⟨xs, run⟩ := ih
      exact ⟨_, append_step run step⟩
  · intro h
    obtain ⟨_, path⟩ := h
    exact extends_history path (.same _)

-- A cut is in this particular path, not just in some path with the
-- same endpoints. Intervening states are explicitly retained.
theorem cross {r : Policy} {s t : View} {xs : List View}
    (path : Path r s xs t) (P : View → Prop) (start : ¬ P s) (finish : P t) :
    ∃ a v u z, xs = a ++ u :: z ∧ Path r s a v ∧ Change r v u ∧
      ¬ P v ∧ P u ∧ Path r u z t ∧ ∀ w ∈ a, ¬ P w := by
  induction path with
  | nil => exact False.elim (start finish)
  | @cons s v t xs h rest ih =>
    by_cases seen : P v
    · exact ⟨[], s, v, xs, rfl, .nil _, h, start, seen, rest, by simp⟩
    · obtain ⟨a, w, u, z, eq, front, step, no, yes, back, earlier⟩ := ih seen finish
      refine ⟨v :: a, w, u, z, by rw [eq]; rfl, .cons h front, step, no, yes, back, ?_⟩
      intro i mem
      rcases List.mem_cons.mp mem with rfl | e
      · exact seen
      · exact earlier i e

theorem entry_waiting {r : Policy} {s t : View} {b : Attempt}
    (h : Change r s t) (absent : b ∉ s.waiting) (present : b ∈ t.waiting) :
    eligible r s b ∧ r.trial s b true ∧ t = queue s b := by
  cases h with
  | fit x ok pass =>
    change b ∈ x :: s.waiting at present
    have eq := (List.mem_cons.mp present).resolve_right absent
    subst x
    exact ⟨ok, pass, rfl⟩
  | notice x rest perm _ _ _ =>
    have mem : b ∈ rest := present
    exact False.elim (absent (perm.mem_iff.mpr (List.mem_cons_of_mem x mem)))
  | _ => exact False.elim (absent present)

theorem entry_insight {r : Policy} {s t : View} {b : Attempt}
    (h : Change r s t) (absent : b ∉ s.insights) (present : b ∈ t.insights) :
    ∃ rest, s.waiting.Perm (b :: rest) ∧ b.site ∈ s.net ∧
      r.call s b ∧ s.working.length < r.width ∧ t = receive s b rest := by
  cases h with
  | notice x rest perm loc call room =>
    change b ∈ x :: s.insights at present
    have eq := (List.mem_cons.mp present).resolve_right absent
    subst x
    exact ⟨rest, perm, loc, call, room, rfl⟩
  | _ => exact False.elim (absent present)

-- Every path admitting a previously absent attempt contains an ordered
-- pair of cuts for that same value, even if the middle path is nonempty.
theorem mandatory_order {r : Policy} {s t : View} {xs : List View} {b : Attempt}
    (path : Path r s xs t) (notQueued : b ∉ s.waiting)
    (unseen : b ∉ s.insights) (seen : b ∈ t.insights) :
    ∃ a v middle u rest z,
      xs = a ++ queue v b :: (middle ++ receive u b rest :: z) ∧
      Path r s a v ∧ eligible r v b ∧ r.trial v b true ∧
      Path r (queue v b) middle u ∧ u.waiting.Perm (b :: rest) ∧
      b.site ∈ u.net ∧ r.call u b ∧ u.working.length < r.width ∧
      Path r (receive u b rest) z t := by
  obtain ⟨first, u, endU, z, eq, front, step, no, yes, back, _⟩ :=
    cross path (fun w => b ∈ w.insights) unseen seen
  obtain ⟨rest, perm, loc, call, room, rfl⟩ := entry_insight step no yes
  have waiting : b ∈ u.waiting := perm.mem_iff.mpr (List.mem_cons_self _ _)
  obtain ⟨a, v, endV, middle, eq', pre, step', no', yes', mid, _⟩ :=
    cross front (fun w => b ∈ w.waiting) notQueued waiting
  obtain ⟨ok, pass, rfl⟩ := entry_waiting step' no' yes'
  refine ⟨a, v, middle, u, rest, z, ?_, pre, ok, pass, mid, perm, loc, call, room, back⟩
  rw [eq, eq', List.append_assoc]
  rfl

-- A census of four kinds of record. Units are entries, not bits,
-- quantities of knowledge, elapsed time, or biological energy.
def committed (s : View) := s.working.length + s.net.length
def count (s : View) := s.pool.length + s.waiting.length + committed s
def incoming (s t : View) :=
  (t.pool.length - s.pool.length) + (t.waiting.length - s.waiting.length)
def outgoing (s t : View) := committed s - committed t

def accumulated (f : View → View → Nat) (s : View) : List View → Nat
  | [] => 0
  | v :: xs => f s v + accumulated f v xs

theorem local_balance {r : Policy} {s t : View} (h : Change r s t) :
    count t + outgoing s t = count s + incoming s t := by
  unfold count incoming outgoing committed
  cases h with
  | take _ _ src _ _ _ =>
    have eq := src.length_eq
    simp only [List.length_append] at eq ⊢
    omega
  | discard _ _ src _ | attach _ _ _ _ _ src _ _ _ =>
    have eq := src.length_eq
    simp only [List.length_cons] at eq ⊢
    omega
  | insert _ _ _ _ l e t src loc _ _ _ =>
    have eq := src.length_eq
    simp only [loc, Continuity.splitAt, List.length_append, List.length_cons] at eq ⊢
    omega
  | assess _ _ _ _ loc _ | retract _ _ _ loc _ | identify _ _ _ _ _ loc _ _ =>
    simp only [loc, List.length_append, List.length_cons]
    omega
  | notice _ _ perm _ _ _ =>
    have eq := perm.length_eq
    simp only [receive, List.length_cons] at eq ⊢
    omega
  | _ => simp [file, recallInto, queue] <;> omega

theorem path_balance {r : Policy} {s t : View} {xs : List View}
    (path : Path r s xs t) :
    count t + accumulated outgoing s xs = count s + accumulated incoming s xs := by
  induction path with
  | nil => simp [accumulated]
  | cons h _ ih =>
    have one := local_balance h
    simp only [accumulated]
    omega

-- The first visible gap anywhere in the current net has a specific
-- predecessor in this model. This is about the gap bit, not every report.
def hidden (s : View) := ∀ e ∈ s.net, e.gap.noticed = false

theorem first_visible_step {r : Policy} {s t : View}
    (h : Change r s t) (old : hidden s) (now : ¬ hidden t) :
    ∃ b l e z, b ∈ s.insights ∧ s.net = l ++ e :: z ∧
        e.gap.noticed = false ∧ r.expose s b e ∧
        t.net = l ++ questioned e :: z := by
  unfold hidden at old now
  cases h with
  | identify b l e z seen loc unseen reveal =>
    exact ⟨b, l, e, z, seen, loc, unseen, reveal, rfl⟩
  | attach _ _ _ _ _ _ _ _ _ =>
    apply False.elim
    apply now
    simp [fresh]
    exact old
  | insert _ _ _ _ _ _ _ _ loc _ _ _ =>
    rw [loc] at old
    apply False.elim
    apply now
    simp [Continuity.splitAt, List.mem_append] at old ⊢
    intro j hj
    rcases hj with left | rfl | rfl | right
    · exact old _ (Or.inl left)
    · rfl
    · rfl
    · exact old _ (Or.inr (Or.inr right))
  | assess _ e _ _ loc _ =>
    rw [loc] at old
    apply False.elim
    apply now
    simp [List.mem_append] at old ⊢
    intro j hj
    rcases hj with left | rfl | right
    · exact old _ (Or.inl left)
    · exact old e (Or.inr (Or.inl rfl))
    · exact old _ (Or.inr (Or.inr right))
  | retract _ _ _ loc _ =>
    rw [loc] at old
    apply False.elim
    apply now
    simp [List.mem_append] at old ⊢
    intro j hj
    rcases hj with left | right
    · exact old _ (Or.inl left)
    · exact old _ (Or.inr (Or.inr right))
  | _ => exact False.elim (now old)

-- An accepted B02 ticket changes the working set but not the two
-- pending lists. It cannot be confused with a single original transition.
theorem no_single_step {r : Policy} (s : View) (p : Piece) :
    ¬ Change r s {s with working := p :: s.working} := by
  intro h
  have bal := local_balance h
  simp [count, committed, outgoing, incoming] at bal
  omega

open Cognition.Peripheral

theorem admission_needs_context (r : Policy) (s u : View)
    (judge : Window → Piece → Vote) (w : Window) (p : Piece)
    (old now : Clock) (cells : List Nat)
    (accepted : receiveIf s now r.width (screen judge w p old cells) = some u) :
    ¬ Change r s u := by
  obtain ⟨_, _, _, _, _, rfl⟩ :=
    (admission_exact judge w p old now cells s u r.width).mp accepted
  exact no_single_step s p

-- An explicit refinement is available *if* the psychological guards
-- hold too. An AI ticket does not itself establish any such guard.
theorem qualified_bridge (r : Policy) (s u : View)
    (judge : Window → Piece → Vote) (w : Window) (b : Attempt)
    (old now : Clock) (cells : List Nat)
    (accepted : receiveIf s now r.width
      (screen judge w b.piece old cells) = some u)
    (site : b.site = w.focus) (source : sourceOK r s b)
    (passed : r.trial s b true) (attend : r.call (queue s b) b) :
    Path r s [queue s b, {u with insights := b :: s.insights}]
      {u with insights := b :: s.insights} := by
  obtain ⟨_, stopped, loc, _, room, rfl⟩ :=
    (admission_exact judge w b.piece old now cells s u r.width).mp accepted
  have atSite : b.site ∈ s.net := site.symm ▸ loc
  have enter : Change r (queue s b) (receive (queue s b) b s.waiting) :=
    .notice _ b s.waiting (List.Perm.refl _) atSite attend room
  exact .cons (.fit _ _ ⟨stopped, atSite, source⟩ passed) (.cons enter (.nil _))

-- Allow k exceptional steps, each with a specified maximum local
-- discrepancy d. These are analytical sensitivity parameters, not
-- estimates. An exceptional step can have zero discrepancy.
inductive Relaxed (r : Policy) (d : Nat) : View → List View → View → Nat → Prop where
  | nil (s) : Relaxed r d s [] s 0
  | normal {s v t xs k} : Change r s v → Relaxed r d v xs t k →
      Relaxed r d s (v :: xs) t k
  | exceptionStep {s v t xs k} :
      count v + outgoing s v ≤ count s + incoming s v + d →
      count s + incoming s v ≤ count v + outgoing s v + d →
      Relaxed r d v xs t k → Relaxed r d s (v :: xs) t (k + 1)

theorem deviation_bound {r : Policy} {s t : View} {xs : List View} {d k : Nat}
    (h : Relaxed r d s xs t k) :
    count t + accumulated outgoing s xs ≤ count s + accumulated incoming s xs + k * d ∧
    count s + accumulated incoming s xs ≤ count t + accumulated outgoing s xs + k * d := by
  induction h with
  | nil => simp [accumulated]
  | normal step _ ih =>
    have balance := local_balance step
    simp only [accumulated]
    omega
  | exceptionStep _ _ _ ih =>
    simp only [accumulated, Nat.succ_mul]
    omega

-- On this path the first emergence of a visible question has an earlier
-- fit and admission. The exposed joint and the trial site may differ.
theorem visible_requires_route {r : Policy} {s t : View} {xs : List View}
    (path : Path r s xs t) (dark : hidden s) (emerged : ¬ hidden t)
    (empty : s.waiting = []) (noneSeen : s.insights = []) :
    ∃ b v u rest a middle later q y z l e tail,
      xs = (a ++ queue v b :: (middle ++ receive u b rest :: later)) ++ y :: z ∧
      Path r s (a ++ queue v b :: (middle ++ receive u b rest :: later)) q ∧
      (∀ w ∈ (a ++ queue v b :: (middle ++ receive u b rest :: later)), hidden w) ∧
      Change r q y ∧ Path r y z t ∧
      eligible r v b ∧ r.trial v b true ∧ r.call u b ∧ b ∈ q.insights ∧
      q.net = l ++ e :: tail ∧ e.gap.noticed = false ∧
      r.expose q b e ∧ y.net = l ++ questioned e :: tail := by
  obtain ⟨front, q, y, z, line, pre, step, notYet, visible, after, prior⟩ :=
    cross path (fun w => ¬ hidden w) (fun h => h dark) emerged
  obtain ⟨b, l, e, tail, seen, loc, unseen, reveal, result⟩ :=
    first_visible_step step (Classical.byContradiction notYet) visible
  obtain ⟨a, v, mid, u, rest, later, eq, _, ok, pass, _, _, _, call, _, _⟩ :=
    mandatory_order pre (b := b) (by simp [empty]) (by simp [noneSeen]) seen
  subst front
  exact ⟨b, v, u, rest, a, mid, later, q, y, z, l, e, tail, line, pre,
    fun w hw => Classical.byContradiction (prior w hw), step, after, ok, pass,
    call, seen, loc, unseen, reveal, result⟩

-- A second census. Only a successful peripheral trial can increase
-- waiting + insights. Admission moves one count between these positions.
def waitingGain (s t : View) := t.waiting.length - s.waiting.length

theorem fit_account {r : Policy} {s t : View} (h : Change r s t) :
    t.waiting.length + t.insights.length =
      s.waiting.length + s.insights.length + waitingGain s t := by
  unfold waitingGain
  cases h with
  | notice _ _ perm _ _ _ =>
    have eq := perm.length_eq
    simp only [receive, List.length_cons] at eq ⊢
    omega
  | _ => simp [queue, file, recallInto] <;> omega

theorem fits_from_endpoints {r : Policy} {s t : View} {xs : List View}
    (path : Path r s xs t) :
    t.waiting.length + t.insights.length =
      s.waiting.length + s.insights.length + accumulated waitingGain s xs := by
  induction path with
  | nil => simp [accumulated]
  | cons h _ ih =>
    have one := fit_account h
    simp only [accumulated]
    omega

theorem misses_not_identified {r : Policy} {s : View} {b : Attempt}
    (eligibleNow : eligible r s b) (fails : r.trial s b false) :
    Path r s [] s ∧ Path r s [s] s := by
  exact ⟨.nil _, .cons (.miss s b eligibleNow fails) (.nil _)⟩

-- Current waiting lists have no cancellation rule. A candidate whose
-- exact site is missing cannot be removed when another is admitted.
theorem remains_pending {r : Policy} {s t : View} {b : Attempt}
    (h : Change r s t) (pending : b ∈ s.waiting) (absent : b.site ∉ s.net) :
    b ∈ t.waiting := by
  cases h with
  | fit x _ _ => exact List.mem_cons_of_mem x pending
  | notice x rest perm loc _ _ =>
    rcases List.mem_cons.mp (perm.mem_iff.mp pending) with rfl | later
    · exact False.elim (absent loc)
    · exact later
  | _ => exact pending

theorem pending_without_site {r : Policy} {s t : View} {xs : List View} {b : Attempt}
    (path : Path r s xs t) (pending : b ∈ s.waiting)
    (absent : ∀ v ∈ s :: xs, b.site ∉ v.net) : b ∈ t.waiting := by
  induction path with
  | nil => exact pending
  | cons step _ ih =>
    exact ih (remains_pending step pending (absent _ (List.mem_cons_self _ _)))
      (fun v hv => absent v (List.mem_cons_of_mem _ hv))

-- Equality holds across paths, without requiring matched order or length.
theorem fixed_endpoints {r : Policy} {s t : View} {xs ys : List View}
    (p : Path r s xs t) (q : Path r s ys t) :
    accumulated waitingGain s xs = accumulated waitingGain s ys := by
  have hp := fits_from_endpoints p
  have hq := fits_from_endpoints q
  omega

-- The prior trial is already in waiting. Resume changes stuck only.
-- Notice still requires a call in the resumed state and spare capacity.
def resumedView (s : View) := {s with stuck := false}

theorem notice_after_resume (s : View) (r : Policy) (b : Attempt)
    (rest : List Attempt) (blocked : s.stuck = true) (done : r.resumed s)
    (ready : s.waiting.Perm (b :: rest)) (pos : b.site ∈ s.net)
    (called : r.call (resumedView s) b) (room : s.working.length < r.width) :
    ∃ t, Path r s [resumedView s,t] t ∧ t.stuck = false ∧
      t.insights = b :: s.insights ∧ t.net = s.net := by
  have h : Change r s (resumedView s) := .resume s blocked done
  have k := Change.notice (r := r) (resumedView s) b rest ready pos called room
  exact ⟨_, .cons h (.cons k (.nil _)), rfl, rfl, rfl⟩

end Cognition.Positions
