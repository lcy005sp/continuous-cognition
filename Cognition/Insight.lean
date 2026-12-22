import Cognition.Unity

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
end Cognition.Insight
