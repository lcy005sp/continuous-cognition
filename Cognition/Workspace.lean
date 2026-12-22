import Cognition.LostSite

/- B03. 落辰焉 supplied the architecture. AI wrote this finite specification
   and proofs. The cutoff is a comparison policy for a fixed snapshot.
   No claim is made about learned scores, discovery rates or semantic truth. -/
namespace Cognition.Workspace
open Cognition.Continuity

-- A local edit addresses a particular occurrence. All operations below use
-- the current state. Delayed proposals need a separate freshness check.
structure Space where
  net : Nat → Option Joint
  material : List Piece
  blocked : Bool

abbrev Activation := Idea → Piece → Nat
abbrev Judge := Space → Nat → Joint → Piece → Bool

-- A finite comparison of the same inventory under two sets of cues.
-- Each secondary cue can be evaluated independently of the main question.
def exposed (a : Activation) (cut : Nat) (qs : List Idea) (p : Piece) : Bool :=
  qs.any fun q => decide (cut ≤ a q p)

def candidates (a : Activation) (cut : Nat) (qs : List Idea) (xs : List Piece) :=
  xs.filter (exposed a cut qs)

theorem candidate_iff (a : Activation) (cut : Nat) (qs : List Idea)
    (xs : List Piece) (p : Piece) :
    p ∈ candidates a cut qs xs ↔ p ∈ xs ∧ ∃ q ∈ qs, cut ≤ a q p := by
  simp [candidates, exposed, List.mem_filter, List.any_eq_true]

theorem added_iff (a : Activation) (cut : Nat) (main : Idea)
    (others : List Idea) (xs : List Piece) (p : Piece) :
    (p ∈ candidates a cut (main :: others) xs ∧ p ∉ candidates a cut [main] xs) ↔
    p ∈ xs ∧ a main p < cut ∧ ∃ q ∈ others, cut ≤ a q p := by
  simp only [candidate_iff]
  constructor
  · rintro ⟨⟨mem, q, inQ, hit⟩, miss⟩
    have low : a main p < cut := Nat.lt_of_not_ge fun h =>
      miss ⟨mem, main, by simp, h⟩
    rcases List.mem_cons.mp inQ with rfl | rest
    · exact False.elim (Nat.not_le.mpr low hit)
    · exact ⟨mem, low, q, rest, hit⟩
  · rintro ⟨mem, low, q, inQ, hit⟩
    refine ⟨⟨mem, q, List.mem_cons_of_mem _ inQ, hit⟩, ?_⟩
    rintro ⟨_, r, hr, score⟩
    obtain rfl := List.mem_singleton.mp hr
    exact Nat.not_le.mpr low score

-- Requiring the original threshold a second time cancels all additions,
-- even before any local assessment of their effect on a particular joint.
theorem repeat_main_cut (a : Activation) (cut : Nat) (main : Idea)
    (others : List Idea) (xs : List Piece) :
    candidates a cut [main] (candidates a cut (main :: others) xs) =
      candidates a cut [main] xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    unfold candidates at *
    by_cases high : cut ≤ a main p
    · have h : exposed a cut (main :: others) p = true := by simp [exposed, high]
      simp [List.filter_cons, h, ih]
    · have h : exposed a cut [main] p = false := by simp [exposed, high]
      cases hx : exposed a cut (main :: others) p <;> simp [List.filter_cons, hx, h, ih]

-- Test the current relation without first requiring a diagnosis of failure.
def prompts (judge : Judge) (s : Space) (i : Nat) (ps : List Piece) : Bool :=
  match s.net i with
  | none => false
  | some e => ps.any (judge s i e)

theorem prompt_iff (judge : Judge) (s : Space) (i : Nat) (e : Joint)
    (atSite : s.net i = some e) (ps : List Piece) :
    prompts judge s i ps = true ↔ ∃ p ∈ ps, judge s i e p = true := by
  simp [prompts, atSite, List.any_eq_true]

theorem order_independent (judge : Judge) (s : Space) (i : Nat)
    {ps qs : List Piece} (perm : ps.Perm qs) :
    prompts judge s i ps = prompts judge s i qs := by
  cases h : s.net i with
  | none => simp [prompts, h]
  | some e =>
    apply Bool.eq_iff_iff.mpr
    rw [prompt_iff judge s i e h, prompt_iff judge s i e h]
    exact ⟨fun ⟨p, m, y⟩ => ⟨p, perm.mem_iff.mp m, y⟩,
      fun ⟨p, m, y⟩ => ⟨p, perm.mem_iff.mpr m, y⟩⟩

-- The precise condition for a new prompt when only the cue list changes.
theorem new_review_iff (a : Activation) (cut : Nat) (main : Idea)
    (others : List Idea) (xs : List Piece) (judge : Judge)
    (s : Space) (i : Nat) (e : Joint) (atSite : s.net i = some e)
    (quiet : prompts judge s i (candidates a cut [main] xs) = false) :
    prompts judge s i (candidates a cut (main :: others) xs) = true ↔
    ∃ p ∈ xs, a main p < cut ∧ (∃ q ∈ others, cut ≤ a q p) ∧
      judge s i e p = true := by
  rw [prompt_iff judge s i e atSite]
  constructor
  · rintro ⟨p, mem, ok⟩
    have miss : p ∉ candidates a cut [main] xs := by
      intro m
      have h := (prompt_iff judge s i e atSite _).mpr ⟨p, m, ok⟩
      simp [quiet] at h
    obtain ⟨m, low, other⟩ := (added_iff a cut main others xs p).mp ⟨mem, miss⟩
    exact ⟨p, m, low, other, ok⟩
  · rintro ⟨p, m, low, other, ok⟩
    exact ⟨p, ((added_iff a cut main others xs p).mpr ⟨m, low, other⟩).1, ok⟩

-- A positive review request can change a prior decision while the proposed
-- material remains outside the accepted workspace. It never inserts a premise.
def review (judge : Judge) (s : Space) (i : Nat) (ps : List Piece) : Space :=
  if prompts judge s i ps then
    {s with net := fun j => if j = i then (s.net i).map questioned else s.net j}
  else s

theorem reopens_pass (judge : Judge) (s : Space) (i : Nat) (e : Joint)
    (atSite : s.net i = some e) (passed : e.gap.need = .pass)
    (ps : List Piece) (hit : prompts judge s i ps = true) :
    let t := review judge s i ps
    t.net i = some (questioned e) ∧ t.net i ≠ s.net i ∧
    t.material = s.material ∧ t.blocked = s.blocked ∧
    ∀ j, j ≠ i → t.net j = s.net j := by
  have changed : questioned e ≠ e := by
    intro eq
    have impossible := congrArg (fun j : Joint => j.gap.need) eq
    simp [questioned, passed] at impossible
  simp [review, hit, atSite, changed]
  intro j ne
  simp [ne]

theorem absent_site (judge : Judge) (s : Space) (i : Nat) (gone : s.net i = none)
    (ps : List Piece) : review judge s i ps = s := by
  simp [review, prompts, gone]

-- The list identity persists through the actual workspace operation.
theorem repeated_filter_same_review (judge : Judge) (s : Space) (i : Nat)
    (a : Activation) (cut : Nat) (main : Idea) (others : List Idea) (xs : List Piece) :
    review judge s i (candidates a cut [main] (candidates a cut (main :: others) xs)) =
      review judge s i (candidates a cut [main] xs) := by
  rw [repeat_main_cut]

end Cognition.Workspace
