import Cognition.Positions

/- 00C. 落辰焉 described continuing activation and peripheral fit before notice.
   AI: analysis of the existing transition rules. A pending entry is not a
   measurement of continued activation. Exact equality is the old rule. -/
namespace Cognition.LostSite
open Cognition.Continuity Cognition.Positions

def linked (s : View) (b : Attempt) : Prop :=
  b ∈ s.waiting ∧ b.site ∈ s.net

def removeJoint (s : View) (l t : List Joint) : View :=
  {s with net := l ++ t}

-- Remove one occurrence. If another equal joint is left, the membership
-- test still succeeds. Unique loss is an explicit hypothesis.
theorem loss_of_link (r : Policy) (s : View) (b : Attempt) (l t : List Joint)
    (loc : s.net = l ++ b.site :: t) (last : b.site ∉ l ++ t)
    (pending : b ∈ s.waiting) (drop : r.withdraw s b.site) :
    let v := removeJoint s l t
    Change r s v ∧ linked s b ∧ ¬ linked v b ∧
      v.waiting = s.waiting ∧ v.active = s.active ∧
      v.background = s.background ∧ v.pool = s.pool ∧
      v.working = s.working ∧ v.insights = s.insights := by
  exact ⟨.retract s l b.site t loc drop, ⟨pending, by simp [loc]⟩,
    fun h => last h.2, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- A change of judgment can invalidate exact equality while preserving
-- endpoints. Equality of endpoints is not an identity test either.
theorem revised_mark (j : Joint) (d : Need) (changed : j.gap.need ≠ d) :
    (judged j d).left = j.left ∧ (judged j d).right = j.right ∧
      j ∉ [judged j d] := by
  refine ⟨rfl, rfl, ?_⟩
  intro h
  exact changed (congrArg (fun x : Joint => x.gap.need) (List.mem_singleton.mp h))

-- Neither the original candidate's admission nor its permanent deletion
-- follows from merely keeping it on the waiting list.
theorem stranded {r : Policy} {s t : View} {xs : List View} {b : Attempt}
    (path : Path r s xs t) (pending : b ∈ s.waiting) (unseen : b ∉ s.insights)
    (absent : ∀ v ∈ s :: xs, b.site ∉ v.net) :
    b ∈ t.waiting ∧ b ∉ t.insights := by
  refine ⟨pending_without_site path pending absent, ?_⟩
  clear pending
  induction path with
  | nil => exact unseen
  | @cons s v t tail h _ ih =>
    have notYet : b ∉ v.insights := by
      intro seen
      obtain ⟨_, _, loc, _⟩ := entry_insight h unseen seen
      exact absent s (List.mem_cons_self _ _) loc
    exact ih notYet (fun u hu => absent u (List.mem_cons_of_mem _ hu))

-- An idea may be drawn from another source or with another summary.
def inside (i : Idea) (s : View) : Prop :=
  ∃ p ∈ s.working, p.content = i

def otherEntry (b : Attempt) (s t : View) : Prop :=
  (∃ p ∈ s.pool, p.content = b.piece.content ∧ p ∈ t.working) ∨
  (∃ c ∈ s.waiting, c.site ≠ b.site ∧ c.site ∈ s.net ∧
    c.piece.content = b.piece.content ∧ c.piece ∈ t.working ∧ c ∈ t.insights)

-- Exhaust the actual rules for new membership in working. A correction
-- going straight into a joint need not enter working under its new name.
theorem entry_alternatives {r : Policy} {s t : View} (b : Attempt)
    (h : Change r s t) (gone : b.site ∉ s.net)
    (old : ¬ inside b.piece.content s) (appears : inside b.piece.content t) :
    otherEntry b s t := by
  cases h with
  | take batch rest perm _ _ _ =>
    obtain ⟨p, mem, eq⟩ := appears
    rcases List.mem_append.mp mem with chosen | prior
    · exact Or.inl ⟨p, perm.mem_iff.mpr (List.mem_append_left _ chosen), eq, mem⟩
    · exact False.elim (old ⟨p, prior, eq⟩)
  | notice c rest perm loc _ _ =>
    obtain ⟨p, mem, eq⟩ := appears
    rcases List.mem_cons.mp mem with same | prior
    · subst p
      have diff : c.site ≠ b.site := fun e => gone (e ▸ loc)
      exact Or.inr ⟨c, perm.mem_iff.mpr (List.mem_cons_self _ _), diff, loc,
        eq, mem, List.mem_cons_self _ _⟩
    · exact False.elim (old ⟨p, prior, eq⟩)
  | discard x _ perm _ | attach x _ _ _ _ perm _ _ _ |
    insert x _ _ _ _ _ _ perm _ _ _ _ =>
    obtain ⟨p, mem, eq⟩ := appears
    exact False.elim (old ⟨p, perm.mem_iff.mpr (List.mem_cons_of_mem x mem), eq⟩)
  | _ => exact False.elim (old appears)

theorem endpoint_in_path {r : Policy} {s t : View} {xs : List View}
    (path : Path r s xs t) : t ∈ s :: xs := by
  induction path with
  | nil => exact List.mem_cons_self _ _
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

theorem first_arrival {r : Policy} {s t : View} {xs : List View} (b : Attempt)
    (path : Path r s xs t) (absent : ∀ v ∈ s :: xs, b.site ∉ v.net)
    (old : ¬ inside b.piece.content s) (seen : inside b.piece.content t) :
    ∃ a v u z, xs = a ++ u :: z ∧ Path r s a v ∧ Change r v u ∧
      (∀ w ∈ s :: a, ¬ inside b.piece.content w) ∧
      otherEntry b v u ∧ Path r u z t := by
  obtain ⟨a, v, u, z, eq, pre, step, no, yes, tail, earlier⟩ :=
    cross path (inside b.piece.content) old seen
  have loc : v ∈ s :: xs := by
    rw [eq]
    rcases List.mem_cons.mp (endpoint_in_path pre) with e | mem
    · exact List.mem_cons.mpr (Or.inl e)
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ mem)
  refine ⟨a, v, u, z, eq, pre, step, ?_,
    entry_alternatives b step (absent v loc) no yes, tail⟩
  intro w mem
  rcases List.mem_cons.mp mem with rfl | prev
  · exact old
  · exact earlier w prev

-- A constructive ordinary route. No transition moving an item back
-- from waiting into the ordinary pool is required.
theorem ordinary_access (r : Policy) (s : View) (b : Attempt) (rest : List Piece)
    (pending : b ∈ s.waiting) (gone : b.site ∉ s.net)
    (unseen : b ∉ s.insights) (source : s.pool.Perm (b.piece :: rest))
    (ok : r.select s [b.piece]) (room : s.working.length < r.width) :
    ∃ t, Change r s t ∧ inside b.piece.content t ∧
      b ∈ t.waiting ∧ ¬ linked t b ∧ b ∉ t.insights := by
  refine ⟨{s with pool := rest, working := b.piece :: s.working},
    .take s [b.piece] rest source (by simp) ok room,
    ⟨b.piece, List.mem_cons_self _ _, rfl⟩, pending, ?_, unseen⟩
  exact fun h => gone h.2

-- A second existing fit can bring in the very same content. It need not
-- have been created after the former site vanished.
theorem parallel_access (r : Policy) (s : View) (b c : Attempt) (rest : List Attempt)
    (pending : b ∈ s.waiting) (gone : b.site ∉ s.net) (unseen : b ∉ s.insights)
    (same : c.piece.content = b.piece.content)
    (other : s.waiting.Perm (c :: rest)) (loc : c.site ∈ s.net)
    (call : r.call s c) (room : s.working.length < r.width) :
    ∃ t, Change r s t ∧ inside b.piece.content t ∧ c ∈ t.insights ∧
      c.site ≠ b.site ∧ b ∈ t.waiting ∧ b ∉ t.insights := by
  have step : Change r s (receive s c rest) := .notice _ _ _ other loc call room
  have diff : c.site ≠ b.site := fun h => gone (h ▸ loc)
  refine ⟨_, step, ⟨c.piece, List.mem_cons_self _ _, same⟩, List.mem_cons_self _ _,
    diff, remains_pending step pending gone, ?_⟩
  intro seen
  rcases List.mem_cons.mp seen with eq | prev
  · exact diff (congrArg Attempt.site eq.symm)
  · exact unseen prev

-- Distinguish a historical pending count from the number with present
-- sites. Presence alone is insufficient for attention or admission.
def supported (net : List Joint) (pending : List Attempt) : Nat :=
  (pending.filter fun b => decide (b.site ∈ net)).length

def multiplicity (j : Joint) (pending : List Attempt) : Nat :=
  (pending.filter fun b => decide (b.site = j)).length

theorem lost_at_once (l t : List Joint) (j : Joint)
    (last : j ∉ l ++ t) (xs : List Attempt) :
    supported (l ++ j :: t) xs = supported (l ++ t) xs + multiplicity j xs := by
  unfold supported multiplicity
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.filter_cons, decide_eq_true_eq]
    by_cases same : a.site = j
    · have yes : a.site ∈ l ++ j :: t := by simp [same]
      have no : a.site ∉ l ++ t := same.symm ▸ last
      rw [if_pos yes, if_neg no, if_pos same]
      simp only [List.length_cons]
      omega
    · have eq : (a.site ∈ l ++ j :: t) = (a.site ∈ l ++ t) := by
        simp [List.mem_append, same]
      rw [if_neg same]
      by_cases mem : a.site ∈ l ++ t
      · rw [if_pos (Eq.mpr eq mem), if_pos mem]
        simp only [List.length_cons]
        omega
      · rw [if_neg (fun h => mem (Eq.mp eq h)), if_neg mem]
        exact ih

def live (s : View) := supported s.net s.waiting
def unmatched (s : View) := s.waiting.length - live s

theorem partition (s : View) : live s + unmatched s = s.waiting.length := by
  have h : live s ≤ s.waiting.length := List.length_filter_le _ _
  unfold unmatched
  omega

-- 00B's successful trial count is preserved. Substituting live for
-- all waiting items requires the change in the unmatched count too.
theorem corrected_count {r : Policy} {s t : View} {xs : List View}
    (path : Path r s xs t) :
    live t + t.insights.length + unmatched t =
      live s + s.insights.length + unmatched s + accumulated waitingGain s xs := by
  have total := fits_from_endpoints path
  have a := partition s
  have b := partition t
  omega

-- Loss of one fit does not cancel an independently enabled spread.
-- Nothing here says that the spread must be enabled or must occur.
theorem spread_without_notice (r : Policy) (s : View) (b : Attempt) (m : Memory)
    (pending : b ∈ s.waiting) (gone : b.site ∉ s.net)
    (active : b.piece.source ∈ s.active) (ok : r.spread s b.piece.source m)
    (outside : ¬ inside b.piece.content s) :
    ∃ t, Change r s t ∧ m ∈ t.active ∧ ¬ inside b.piece.content t ∧
      t.insights = s.insights ∧ b ∈ t.waiting ∧ ¬ linked t b := by
  exact ⟨_, .spread s b.piece.source m active ok, List.mem_cons_self _ _,
    outside, rfl, pending, fun h => gone h.2⟩

-- Sensitivity analysis only. The original Change.notice checks the site
-- at admission. The second rule describes a hypothetical delayed cue.
-- Both options concern drawing attention, not accepting a conclusion.
def atReceipt (fired room present : Prop) := fired ∧ room ∧ present
def atDispatch (fired room : Prop) := fired ∧ room

theorem timing_agrees (fired room present : Prop) (stable : present) :
    atReceipt fired room present ↔ atDispatch fired room := by
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, stable⟩⟩

theorem timing_diverges (fired room present : Prop)
    (sent : fired) (free : room) (lost : ¬ present) :
    ¬ atReceipt fired room present ∧ atDispatch fired room := by
  exact ⟨fun h => lost h.2.2, sent, free⟩

-- Characterize the only possible disagreement between the two cue rules.
theorem disagreement_iff (fired room present : Prop) :
    (atDispatch fired room ∧ ¬ atReceipt fired room present) ↔
      fired ∧ room ∧ ¬ present := by
  constructor
  · rintro ⟨⟨f, r⟩, no⟩
    exact ⟨f, r, fun p => no ⟨f, r, p⟩⟩
  · rintro ⟨f, r, np⟩
    exact ⟨⟨f,r⟩, fun h => np h.2.2⟩

-- No fit, notice or cancellation occurs during these two assessments.
def onlySite (s : View) (j : Joint) := {s with net := [j]}

theorem transient_loss (s : View) (r : Policy) (b : Attempt)
    (pending : b ∈ s.waiting) (passed : b.site.gap.need = .pass)
    (recheck : r.judge (onlySite s b.site) b.site .pursue)
    (allow : r.judge (onlySite s (judged b.site .pursue))
      (judged b.site .pursue) .pass) :
    let u := onlySite s b.site
    let v := onlySite s (judged b.site .pursue)
    Path r u [v,u] u ∧ linked u b ∧ ¬ linked v b ∧ u.waiting = v.waiting := by
  have h := Change.assess (r := r) (onlySite s b.site) [] b.site [] .pursue rfl recheck
  have k := Change.assess (r := r) (onlySite s (judged b.site .pursue)) []
    (judged b.site .pursue) [] .pass rfl allow
  have eq : judged (judged b.site .pursue) .pass = b.site := by
    simp [judged, ← passed]
  simp only [List.nil_append, eq] at k
  have gone := (revised_mark b.site .pursue (by simp [passed])).2.2
  exact ⟨.cons h (.cons k (.nil _)), ⟨pending, List.mem_cons_self _ _⟩,
    fun a => gone a.2, rfl⟩

end Cognition.LostSite
