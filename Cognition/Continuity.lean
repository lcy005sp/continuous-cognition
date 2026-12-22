import Cognition.Foundation

/- 落辰焉 supplied the first-person account. AI formalized it.
   A record is a cut through one ongoing activity. The list of connections
   enumerates a finite fragment, not a temporal order or an anatomical map.
   Auxiliary identifiers, resource bounds, and readout rules are conventions. -/
namespace Cognition.Continuity
open Cognition

structure Joint where
  left : Idea
  right : Idea
  gap : Gap := {}
  deriving DecidableEq, Repr

def fresh (a b : Idea) : Joint := ⟨a, b, {}⟩

def judged (e : Joint) (d : Need) : Joint :=
  { e with gap := { e.gap with need := d } }

def questioned (e : Joint) : Joint :=
  { e with gap := ⟨.pursue, true⟩ }

-- Both links are made anew. No pass is copied across a change of endpoints.
def splitAt (l : List Joint) (e : Joint) (m : Idea) (t : List Joint) :=
  l ++ fresh e.left m :: fresh m e.right :: t

structure Record where
  origin : Joint
  reusable : Piece
  deriving DecidableEq, Repr

structure Attempt where
  route : Route
  piece : Piece
  site : Joint
  deriving Repr

structure View where
  problem : Idea
  active : List Memory := []
  background : List Memory := []
  pool : List Piece := []
  working : List Piece := []
  net : List Joint := []
  stored : List Record := []
  waiting : List Attempt := []
  insights : List Attempt := []
  stuck : Bool := false
  reports : List (List Joint) := []

-- Free empirical predicates can depend on the evolving context. No assumed
-- accuracy, fixed duration, biological locus or probability distribution.
structure Policy where
  width : Nat
  cue : View → Memory → Prop
  spread : View → Memory → Memory → Prop
  signal : View → Signal → Memory → Prop
  compress : View → Memory → Prop
  hasShort : View → Memory → Prop
  offer : View → Piece → Prop
  select : View → List Piece → Prop
  check : View → Piece → Check → Prop
  attach : View → Piece → Idea → Prop
  insert : View → Piece → Joint → Prop
  judge : View → Joint → Need → Prop
  organize : View → Record → Prop
  recall : View → Record → Prop
  blocked : View → Prop
  unlocated : View → Prop
  resumed : View → Prop
  withdraw : View → Joint → Prop
  reveals : View → Memory → Idea → Prop
  related : View → Memory → Memory → Prop
  trial : View → Attempt → Bool → Prop
  call : View → Attempt → Prop
  expose : View → Attempt → Joint → Prop
  sufficient : View → List Joint → Prop

def formOK (r : Policy) (s : View) (p : Piece) : Prop :=
  match p.form with
  | .detail => ¬ r.compress s p.source
  | .existingSummary => r.compress s p.source ∧ r.hasShort s p.source
  | .newSummary => r.compress s p.source ∧ ¬ r.hasShort s p.source

def sourceOK (r : Policy) (s : View) (b : Attempt) : Prop :=
  match b.route with
  | .within m => m ∈ s.background ∧ b.piece.source = m ∧ r.reveals s m b.piece.content
  | .across m n => m ∈ s.background ∧ m ≠ n ∧ b.piece.source = n ∧
      ¬ r.reveals s m b.piece.content ∧ r.related s m n ∧ r.reveals s n b.piece.content

def eligible (r : Policy) (s : View) (b : Attempt) : Prop :=
  s.stuck = true ∧ b.site ∈ s.net ∧ sourceOK r s b

def usable (xs : List Joint) : Prop := ∀ e ∈ xs, e.gap.need = .pass

def file (s : View) (x : Record) := { s with stored := x :: s.stored }
def recallInto (s : View) (x : Record) :=
  { s with active := x.reusable.source :: s.active, pool := x.reusable :: s.pool }
def queue (s : View) (b : Attempt) := { s with waiting := b :: s.waiting }
def receive (s : View) (b : Attempt) (rest : List Attempt) :=
  { s with waiting := rest, working := b.piece :: s.working, insights := b :: s.insights }

-- A correction can replace the selected content. Discarding has no splice.
inductive Retained (p : Piece) : Check → Piece → Prop where
  | kept : Retained p .keep p
  | fixed (x) : Retained p (.correct x) x

inductive Change (r : Policy) : View → View → Prop where
  | cue (s m) (ok : r.cue s m) :
      Change r s {s with active := m :: s.active}
  | spread (s : View) (m n) (src : m ∈ s.active) (ok : r.spread s m n) :
      Change r s {s with active := n :: s.active}
  | signal (s a m) (ok : r.signal s a m) :
      Change r s {s with active := m :: s.active, background := m :: s.background}
  | prepare (s : View) (p : Piece) (a : p.source ∈ s.active)
      (form : formOK r s p) (ok : r.offer s p) :
      Change r s {s with pool := p :: s.pool}
  | take (s : View) (batch rest) (src : s.pool.Perm (batch ++ rest))
      (some : batch ≠ []) (ok : r.select s batch)
      (bound : (batch ++ s.working).length ≤ r.width) :
      Change r s {s with pool := rest, working := batch ++ s.working}
  | discard (s : View) (p rest) (src : s.working.Perm (p :: rest))
      (ok : r.check s p .drop) :
      Change r s {s with working := rest}
  | attach (s : View) (p rest out x a) (src : s.working.Perm (p :: rest))
      (ok : r.check s p out) (retained : Retained p out x) (whereAt : r.attach s x a) :
      Change r s {s with working := rest, net := fresh a x.content :: s.net}
  | insert (s : View) (p rest out x l e t) (src : s.working.Perm (p :: rest))
      (loc : s.net = l ++ e :: t) (ok : r.check s p out)
      (retained : Retained p out x) (whereAt : r.insert s x e) :
      Change r s {s with working := rest, net := splitAt l e x.content t}
  | assess (s : View) (l e t d) (loc : s.net = l ++ e :: t)
      (ok : r.judge s e d) :
      Change r s {s with net := l ++ judged e d :: t}
  | retract (s : View) (l e t) (loc : s.net = l ++ e :: t) (ok : r.withdraw s e) :
      Change r s {s with net := l ++ t}
  | store (s : View) (x : Record) (loc : x.origin ∈ s.net) (ok : r.organize s x) :
      Change r s (file s x)
  | reuse (s : View) (x : Record) (src : x ∈ s.stored) (ok : r.recall s x) :
      Change r s (recallInto s x)
  | impasse (s) (blocked : r.blocked s) (why : r.unlocated s) :
      Change r s {s with stuck := true}
  | resume (s : View) (was : s.stuck = true) (ok : r.resumed s) :
      Change r s {s with stuck := false}
  | miss (s b) (src : eligible r s b) (no : r.trial s b false) :
      Change r s s
  | fit (s b) (src : eligible r s b) (yes : r.trial s b true) :
      Change r s (queue s b)
  | notice (s : View) (b : Attempt) (rest) (pending : s.waiting.Perm (b :: rest))
      (loc : b.site ∈ s.net) (attention : r.call s b)
      (bound : s.working.length < r.width) :
      Change r s (receive s b rest)
  | identify (s : View) (b l e t) (seen : b ∈ s.insights)
      (loc : s.net = l ++ e :: t) (unseen : e.gap.noticed = false)
      (ok : r.expose s b e) :
      Change r s {s with net := l ++ questioned e :: t}
  | answer (s : View) (path : List Joint) (present : ∀ j ∈ path, j ∈ s.net)
      (nonempty : path ≠ []) (passed : usable path) (ok : r.sufficient s path) :
      Change r s {s with stuck := false, reports := path :: s.reports}

inductive History (r : Policy) : View → View → Prop where
  | same (s) : History r s s
  | more {s t u} : History r s t → Change r t u → History r s u

-- Every new connection carries an undecided, unnoticed gap. Permission
-- to proceed does not itself set the notice bit.
theorem prior_to_judgment (a b : Idea) :
    (fresh a b).gap.need = .undecided ∧ (fresh a b).gap.noticed = false ∧
    (judged (fresh a b) .pass).gap.noticed = false := by
  exact ⟨rfl, rfl, rfl⟩

theorem split_resets_both (l t : List Joint) (e : Joint) (m : Idea) :
    (splitAt l e m t).length = (l ++ e :: t).length + 1 ∧
    (fresh e.left m).gap = {} ∧ (fresh m e.right).gap = {} ∧
    ¬ usable (splitAt l e m t) := by
  refine ⟨by simp [splitAt, Nat.add_assoc], rfl, rfl, ?_⟩
  intro h
  have bad := h (fresh e.left m) (by simp [splitAt])
  cases bad

-- This counts only expansions of one joint into two, not time, entropy,
-- factual ignorance, deletions, or the number of consciously felt questions.
inductive Expansion : Nat → List Joint → List Joint → Prop where
  | zero (s) : Expansion 0 s s
  | more {n s l e t} (m : Idea) : Expansion n s (l ++ e :: t) →
      Expansion (n + 1) s (splitAt l e m t)

theorem expansion_count {n s t} (h : Expansion n s t) :
    t.length = s.length + n := by
  induction h with
  | zero => simp
  | more m _ ih => rw [(split_resets_both _ _ _ _).1, ih, Nat.add_assoc]

-- The bound is on concurrent commitments, not on activated memories.
theorem width_change {r : Policy} {s t : View} (h : Change r s t)
    (ok : s.working.length ≤ r.width) : t.working.length ≤ r.width := by
  cases h with
  | take _ _ _ _ _ bound => exact bound
  | discard _ _ src _ =>
    rw [src.length_eq, List.length_cons] at ok
    exact Nat.le_trans (Nat.le_succ _) ok
  | attach _ _ _ _ _ src _ _ _ =>
    rw [src.length_eq, List.length_cons] at ok
    exact Nat.le_trans (Nat.le_succ _) ok
  | insert _ _ _ _ _ _ _ src _ _ _ _ =>
    rw [src.length_eq, List.length_cons] at ok
    exact Nat.le_trans (Nat.le_succ _) ok
  | notice _ _ _ _ _ bound => exact bound
  | _ => exact ok

theorem width_history {r : Policy} {s t : View} (h : History r s t)
    (ok : s.working.length ≤ r.width) : t.working.length ≤ r.width := by
  induction h with
  | same => exact ok
  | more _ step ih => exact width_change step ih

-- Local consolidation and an implicit fit may have either order. The two
-- post-change guards matter: a changed context need not preserve eligibility.
theorem overlapping (r : Policy) (s : View) (x : Record) (b : Attempt)
    (loc : x.origin ∈ s.net) (org : r.organize s x)
    (src : eligible r s b) (yes : r.trial s b true)
    (org' : r.organize (queue s b) x)
    (src' : eligible r (file s x) b) (yes' : r.trial (file s x) b true) :
    (Change r s (file s x) ∧ Change r (file s x) (queue (file s x) b)) ∧
    (Change r s (queue s b) ∧ Change r (queue s b) (queue (file s x) b)) := by
  exact ⟨⟨.store s x loc org, .fit _ b src' yes'⟩,
    ⟨.fit s b src yes, Change.store (queue s b) x loc org'⟩⟩

-- Reuse can intervene before the participant notices a pending idea.
theorem reuse_before_notice (r : Policy) (s : View) (x : Record) (b : Attempt)
    (src : eligible r s b) (yes : r.trial s b true)
    (loc : x.origin ∈ s.net) (org : r.organize (queue s b) x)
    (use : r.recall (file (queue s b) x) x) :
    ∃ t, History r s t ∧ x.reusable ∈ t.pool ∧ b ∈ t.waiting ∧
      t.insights = s.insights ∧ t.reports = s.reports ∧ t.stuck = true := by
  have h : History r s (file (queue s b) x) :=
    .more (.more (.same s) (.fit s b src yes)) (.store _ x loc org)
  refine ⟨recallInto (file (queue s b) x) x,
    .more h (.reuse _ x ((List.mem_cons_self _ _)) use), ?_, ?_, rfl, rfl, src.1⟩
  · exact (List.mem_cons_self _ _)
  · exact (List.mem_cons_self _ _)

-- The tried site need not be the later diagnosed site. A fit, admission,
-- and localization can all occur before there is an answer or any resumption.
theorem diagnosis_without_resolution (r : Policy) (s : View) (b : Attempt)
    (l t : List Joint) (e : Joint) (site : s.net = l ++ e :: t)
    (prior : e.gap.need = .pass) (hidden : e.gap.noticed = false)
    (src : eligible r s b) (yes : r.trial s b true)
    (call : r.call (queue s b) b) (room : s.working.length < r.width)
    (ex : r.expose (receive (queue s b) b s.waiting) b e) :
    ∃ u, History r s u ∧ e.gap.need = .pass ∧
      questioned e ∈ u.net ∧ (questioned e).gap.noticed = true ∧
      (questioned e).gap.need = .pursue ∧ b ∈ u.insights ∧
      u.stuck = true ∧ u.reports = s.reports := by
  let v := receive (queue s b) b s.waiting
  have adm : Change r (queue s b) v :=
    .notice _ b s.waiting (List.Perm.refl _) src.2.1 call room
  have diag := Change.identify (r := r) v b l e t ((List.mem_cons_self _ _)) site hidden ex
  exact ⟨_, .more (.more (.more (.same s) (.fit _ b src yes)) adm) diag,
    prior, by simp, rfl, rfl, (List.mem_cons_self _ _), src.1, rfl⟩

-- A final report need not identify the earlier disposition. Both histories
-- start with the same unassessed connection and end in the same full View.
def marked (s : View) (l t : List Joint) (e : Joint) (d : Need) : View :=
  {s with net := l ++ judged e d :: t}

theorem different_decisions_same_result (r : Policy) (s : View)
    (l t : List Joint) (a b : Idea) (site : s.net = l ++ fresh a b :: t)
    (yes : r.judge s (fresh a b) .pass) (no : r.judge s (fresh a b) .pursue)
    (later : r.judge (marked s l t (fresh a b) .pursue) (judged (fresh a b) .pursue) .pass) :
    Change r s (marked s l t (fresh a b) .pass) ∧
    Change r s (marked s l t (fresh a b) .pursue) ∧
    Change r (marked s l t (fresh a b) .pursue) (marked s l t (fresh a b) .pass) ∧
    (judged (fresh a b) .pass).gap.need ≠ (judged (fresh a b) .pursue).gap.need := by
  exact ⟨.assess s l (fresh a b) t .pass site yes, .assess s l (fresh a b) t .pursue site no,
    Change.assess (marked s l t (fresh a b) .pursue) l (judged (fresh a b) .pursue) t .pass rfl later,
    by simp [judged]⟩

-- One connected history: while the initial impasse remains, a candidate
-- passes a local trial, a fragment becomes available again, attention brings
-- the candidate in, and a previously passed relation is questioned. Nothing
-- here forces the archived fragment, trial site and questioned site to coincide.
def interim (s : View) (b : Attempt) (x : Record) :=
  recallInto (file (queue s b) x) x

theorem continuous_history (r : Policy) (s : View) (b : Attempt) (x : Record)
    (l t : List Joint) (e : Joint) (site : s.net = l ++ e :: t)
    (prior : e.gap.need = .pass) (hidden : e.gap.noticed = false)
    (src : eligible r s b) (yes : r.trial s b true)
    (loc : x.origin ∈ s.net) (org : r.organize (queue s b) x)
    (use : r.recall (file (queue s b) x) x)
    (call : r.call (interim s b x) b) (room : s.working.length < r.width)
    (ex : r.expose (receive (interim s b x) b s.waiting) b e) :
    ∃ v w u, History r s v ∧ Change r v w ∧ Change r w u ∧
      x.reusable ∈ v.pool ∧ b ∈ v.waiting ∧ v.insights = s.insights ∧
      b ∈ w.insights ∧ e ∈ w.net ∧ e.gap.need = .pass ∧
      questioned e ∈ u.net ∧ x ∈ u.stored ∧ u.stuck = true ∧
      u.reports = s.reports := by
  let v := interim s b x
  let w := receive v b s.waiting
  have hv : History r s v :=
    .more (.more (.more (.same s) (.fit s b src yes)) (.store _ x loc org))
      (.reuse _ x (List.mem_cons_self _ _) use)
  have hw : Change r v w :=
    .notice v b s.waiting (List.Perm.refl _) src.2.1 call room
  have hu := Change.identify (r := r) w b l e t (List.mem_cons_self _ _) site hidden ex
  have hmem : e ∈ w.net := by
    change e ∈ s.net
    rw [site]
    simp
  exact ⟨v, w, _, hv, hw, hu, List.mem_cons_self _ _, List.mem_cons_self _ _, rfl,
    List.mem_cons_self _ _, hmem, prior, by simp, List.mem_cons_self _ _, src.1, rfl⟩

-- A report can leave both unused candidates and an unnoticed gap.
theorem early_report (r : Policy) (s : View) (e : Joint) (rest : List Joint)
    (visible : ∀ j ∈ e :: rest, j ∈ s.net) (pass : usable (e :: rest))
    (hidden : e.gap.noticed = false) (more : s.pool ≠ [])
    (ok : r.sufficient s (e :: rest)) :
    ∃ t, Change r s t ∧ t.pool ≠ [] ∧
      (e :: rest) ∈ t.reports ∧ e ∈ t.net ∧ e.gap.noticed = false := by
  exact ⟨_, Change.answer s (e :: rest) visible (by simp) pass ok, more,
    List.mem_cons_self _ _, visible e (List.mem_cons_self _ _), hidden⟩

-- Only expansions are counted. The readout of an unresolved question
-- is a separate variable from the number of joints.
theorem no_empty_expansion {k s t} (h : Expansion k s t)
    (start : 0 < s.length) : 0 < t.length := by
  rw [expansion_count h]
  omega

end Cognition.Continuity
