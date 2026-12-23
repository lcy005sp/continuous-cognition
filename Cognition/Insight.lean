import Std

/- 原型与构想由落辰焉提出，形式化由 AI 完成。
   Aggregated counts derived from Danek & Wiley, PsychArchives 2017.
   https://doi.org/10.23668/psycharchives.2359  CC BY-SA 4.0
   AI grouped scores by cutoff and item inclusion. -/
namespace Cognition.Insight

theorem majority_boundary (c e d : Nat) (le : e ≤ c) :
    2*(e+d) > c+e+d ↔ d > c-e := by omega

structure Row where
  correct : Nat
  incorrect : Nat
  addedErrors : Nat

def flips (r : Row) : Prop :=
  r.incorrect ≤ r.correct ∧ r.correct < r.incorrect + r.addedErrors

theorem cutoff67 : flips ⟨407,386,42⟩ := by unfold flips; decide
theorem cutoff68 : flips ⟨401,375,42⟩ := by unfold flips; decide
theorem full_score : ¬ flips ⟨40,31,2⟩ := by unfold flips; decide
theorem errors_but_lower_rate :
    0 < 31 ∧ 31*1684 < 1030*71 ∧ 0 < 33 ∧ 33*1778 < 1124*73 := by decide

-- No criterion based on a ceiling score can exclude every incorrect response
-- when the number of incorrect ceiling reports is strictly positive.
theorem positive_error_mass (correct errors : Nat) (h : errors > 0) :
    correct < correct + errors := by omega

-- Minimal observation model for a single proposed explanation.
-- Its focal relation and all other requirements are both necessary.
-- Values of the rating scale are external inputs. There is no fitted
-- mapping from the cognitive prototype to an Aha score.
structure Explanation where
  rating : Fin 101
  focal : Bool
  remaining : Bool

def observe (x : Explanation) : Fin 101 × Bool :=
  (x.rating, x.focal && x.remaining)

theorem failure_elsewhere (h : Fin 101) :
    observe ⟨h, true, false⟩ = (h, false) := rfl

theorem same_endpoints (h : Fin 101) :
    observe ⟨h, true, false⟩ = observe ⟨h, false, true⟩ := rfl

theorem cannot_locate_from_endpoints :
    ¬ ∃ f : (Fin 101 × Bool) → Bool, ∀ x, f (observe x) = x.focal := by
  rintro ⟨f, correct⟩
  have a := correct ⟨100, true, false⟩
  have b := correct ⟨100, false, true⟩
  rw [same_endpoints] at a
  have h : true = false := a.symm.trans b
  cases h

-- Rates on a common positive integer scale D. The initial success share p
-- has denominator D. The final share has denominator D*D. The two groups
-- here share the same conditional loss d and conditional repair r.
def finalNumerator (D p r d : Int) : Int :=
  p * (D - d) + (D - p) * r

theorem gap_after_review (D high low r d : Int) :
    finalNumerator D high r d - finalNumerator D low r d =
    (high - low) * (D - r - d) := by
  simp only [finalNumerator, Int.mul_sub, Int.sub_mul]
  omega

theorem review_regimes (D high low r d : Int) (lead : high > low) :
    let qH := finalNumerator D high r d
    let qL := finalNumerator D low r d
    (r + d < D → qH > qL) ∧
    (r + d = D → qH = qL) ∧
    (r + d > D → qH < qL) := by
  have diff := gap_after_review D high low r d
  have pos : high - low > 0 := by omega
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have p := Int.mul_pos pos (show D - r - d > 0 by omega)
    omega
  · intro h
    rw [show D - r - d = 0 by omega, Int.mul_zero] at diff
    omega
  · intro h
    have p := Int.mul_neg_of_pos_of_neg pos (show D - r - d < 0 by omega)
    omega

-- In a two-by-two table let c,e be the high-score counts, u,v the
-- low-score counts, with correct responses listed before incorrect ones.
-- Positive denominators are checked in the archive scan below.
theorem rate_comparison (c e u v : Nat) :
    u * (c + e) < c * (u + v) ↔ e * (c + u) < c * (e + v) := by
  simp only [Nat.mul_add, Nat.add_lt_add_iff_left]
  rw [Nat.mul_comm u c, Nat.mul_comm e c, Nat.mul_comm e u]
  omega

theorem general_flip (c e addCorrect addError : Nat) (h : e ≤ c) :
    c + addCorrect < e + addError ↔ (c - e) + addCorrect < addError := by
  omega

-- Exact score, correct answers, errors on the 35 items with a correct
-- answer, and extra errors from the two items with no correct answer.
-- These are per-score counts, not cumulative counts. Each of the two
-- additional items has zero correct answers at every score.
structure Bin where
  score : Nat
  correct : Nat
  err35 : Nat
  extra : Nat

def histogram : List Bin :=
  [⟨100, 40, 31, 2⟩, ⟨99, 18, 10, 0⟩, ⟨98, 15, 8, 2⟩, ⟨97, 19, 14, 2⟩, ⟨96, 7, 9, 0⟩] ++
  [⟨95, 9, 10, 0⟩, ⟨94, 10, 14, 2⟩, ⟨93, 26, 14, 1⟩, ⟨92, 9, 7, 4⟩, ⟨91, 16, 11, 1⟩] ++
  [⟨90, 9, 12, 1⟩, ⟨89, 15, 16, 0⟩, ⟨88, 17, 3, 0⟩, ⟨87, 13, 16, 0⟩, ⟨86, 12, 13, 4⟩] ++
  [⟨85, 12, 9, 4⟩, ⟨84, 15, 13, 2⟩, ⟨83, 13, 10, 0⟩, ⟨82, 4, 10, 0⟩, ⟨81, 13, 12, 1⟩] ++
  [⟨80, 13, 8, 3⟩, ⟨79, 3, 9, 0⟩, ⟨78, 8, 11, 0⟩, ⟨77, 10, 7, 0⟩, ⟨76, 5, 12, 0⟩] ++
  [⟨75, 7, 12, 1⟩, ⟨74, 12, 14, 1⟩, ⟨73, 10, 8, 3⟩, ⟨72, 9, 12, 0⟩, ⟨71, 7, 14, 2⟩] ++
  [⟨70, 11, 8, 1⟩, ⟨69, 9, 12, 1⟩, ⟨68, 5, 6, 4⟩, ⟨67, 6, 11, 0⟩, ⟨66, 10, 12, 1⟩] ++
  [⟨65, 3, 9, 1⟩, ⟨64, 7, 9, 3⟩, ⟨63, 9, 9, 1⟩, ⟨62, 2, 6, 1⟩, ⟨61, 8, 11, 3⟩] ++
  [⟨60, 9, 9, 1⟩, ⟨59, 3, 16, 0⟩, ⟨58, 3, 5, 0⟩, ⟨57, 5, 15, 1⟩, ⟨56, 4, 6, 0⟩] ++
  [⟨55, 6, 8, 1⟩, ⟨54, 4, 9, 0⟩, ⟨53, 4, 7, 0⟩, ⟨52, 4, 5, 1⟩, ⟨51, 5, 13, 1⟩] ++
  [⟨50, 2, 8, 2⟩, ⟨49, 4, 4, 0⟩, ⟨48, 6, 4, 1⟩, ⟨47, 1, 9, 0⟩, ⟨46, 1, 11, 0⟩] ++
  [⟨45, 2, 8, 0⟩, ⟨44, 1, 4, 0⟩, ⟨43, 2, 13, 1⟩, ⟨42, 0, 4, 0⟩, ⟨41, 0, 13, 1⟩] ++
  [⟨40, 2, 8, 2⟩, ⟨39, 3, 5, 0⟩, ⟨38, 1, 6, 0⟩, ⟨37, 3, 8, 1⟩, ⟨36, 4, 6, 0⟩] ++
  [⟨35, 7, 7, 1⟩, ⟨34, 3, 7, 1⟩, ⟨33, 1, 5, 1⟩, ⟨32, 0, 10, 1⟩, ⟨31, 3, 9, 1⟩] ++
  [⟨30, 4, 12, 0⟩, ⟨29, 5, 4, 3⟩, ⟨28, 1, 7, 0⟩, ⟨27, 1, 6, 0⟩, ⟨26, 2, 8, 0⟩] ++
  [⟨25, 2, 10, 0⟩, ⟨24, 0, 4, 2⟩, ⟨23, 3, 10, 0⟩, ⟨22, 7, 15, 0⟩, ⟨21, 2, 12, 0⟩] ++
  [⟨20, 3, 10, 1⟩, ⟨19, 8, 11, 1⟩, ⟨18, 1, 6, 1⟩, ⟨17, 3, 10, 2⟩, ⟨16, 2, 9, 1⟩] ++
  [⟨15, 4, 7, 1⟩, ⟨14, 4, 10, 0⟩, ⟨13, 7, 6, 0⟩, ⟨12, 6, 12, 0⟩, ⟨11, 3, 10, 1⟩] ++
  [⟨10, 2, 14, 0⟩, ⟨9, 9, 14, 1⟩, ⟨8, 3, 10, 0⟩, ⟨7, 2, 15, 1⟩, ⟨6, 5, 8, 2⟩] ++
  [⟨5, 2, 17, 1⟩, ⟨4, 2, 19, 0⟩, ⟨3, 2, 10, 1⟩, ⟨2, 2, 10, 1⟩, ⟨1, 6, 13, 1⟩] ++
  [⟨0, 12, 37, 3⟩]

-- Check all nontrivial integer thresholds for the two item selections.
-- Multiplying out avoids division or any rounding of the observed counts.
def checkCut (k c e d : Nat) : Bool :=
  let f := e + d
  (0 < c + e && c + e < 1684 && 0 < c + f && c + f < 1778) &&
  (c * 1030 > e * 654 && c * 1124 > f * 654) &&
  (if k < 60 then decide (c < e) else decide (e < c)) &&
  (if k < 72 then decide (c < f)
   else if k = 72 then decide (c = f) else decide (f < c)) &&
  (match k with
   | 60 => c == 455 && e == 451 && f == 504
   | 67 => c == 407 && e == 386 && f == 428
   | 68 => c == 401 && e == 375 && f == 417
   | 71 => c == 376 && e == 349 && f == 385
   | 72 => c == 369 && e == 335 && f == 369
   | 73 => c == 360 && e == 323 && f == 357
   | 100 => c == 40 && e == 31 && f == 33
   | _ => true)

def scan : List Bin → Nat → Nat → Nat → Nat → Bool
  | [], _, _, _, _ => false
  | b :: xs, k, c, e, d =>
    let C := c + b.correct
    let E := e + b.err35
    let D := d + b.extra
    b.score == k &&
    (if k == 0 then xs.isEmpty && C == 654 && E == 1030 && D == 94
     else checkCut k C E D && scan xs (k - 1) C E D)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem all_integer_cuts : scan histogram 100 0 0 0 = true := by decide

-- These calculations use the archival counts only. They make no claims
-- about independence of observations, causation or population parameters.
theorem split67 :
    407 + 247 = 654 ∧ 428 + 696 = 1124 ∧ 407 * 943 > 247 * 835 ∧ 407 < 428 := by
  decide

theorem ceiling_counts :
    38 + 2 = 40 ∧ 1 + 32 = 33 ∧ 40 + 33 = 73 ∧ 40 * 1705 > 614 * 73 := by
  decide

-- One repair leaves the other relation unchanged. The preferred
-- target reverses with the origin of the error, at any fixed rating.
inductive Target where
  | newLink | oldBasis

def repaired (e f : Bool) : Target → Bool
  | .newLink => true && f
  | .oldBasis => e && true

theorem repair_crosses (e f : Bool) :
    (repaired e f .newLink = true ∧ repaired e f .oldBasis = false ↔
      e = false ∧ f = true) ∧
    (repaired e f .oldBasis = true ∧ repaired e f .newLink = false ↔
      e = true ∧ f = false) ∧
    (repaired e f .newLink ≠ repaired e f .oldBasis ↔ e ≠ f) := by
  cases e <;> cases f <;> decide

end Cognition.Insight
