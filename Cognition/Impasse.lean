import Cognition.Continuity
import Cognition.Unity

/- 原型与构想由落辰焉提出，形式化由 AI 完成。
   AI arithmetic on published counts. Rates are compared by cross multiplication.
   Nothing here equates a retrospective category with the latent State.stuck. -/
namespace Cognition.Impasse

theorem pooled_lower : (15+24)*64 < 33*(138+45) := by decide
theorem resolved_point_estimate : 24*64 > 33*45 := by decide

-- Reweight the two fixed subgroup rates by k/N, using positive denominators.
theorem composition_boundary (k n : Nat) (le : k ≤ n) (_n : 0 < n) :
    (64*((n-k)*15*45 + k*24*138) > 33*n*138*45) ↔
    (9376*k > 8985*n) := by
  omega

def gain (afterHint baseline : Int) := afterHint - baseline
theorem rankings_diverge :
    (34 : Int) > 31 ∧ gain 31 22 > gain 34 37 ∧
    gain 31 22 > gain 12 13 := by decide

theorem gain_order (h₀ h₁ b₀ b₁ : Int) :
    gain h₁ b₁ > gain h₀ b₀ ↔ b₀ - b₁ > h₀ - h₁ := by
  unfold gain
  omega

-- Two rates at or below the benchmark cannot cross it after pooling.
theorem no_reversal (a b n m c d : Nat)
    (left : a*d ≤ c*n) (right : b*d ≤ c*m) :
    (a+b)*d ≤ c*(n+m) := by
  rw [Nat.add_mul, Nat.mul_add]
  exact Nat.add_le_add left right

open Cognition.Continuity

-- Availability of one route, conditional on a usable cue. Duplicates
-- would invalidate the last-site hypothesis.
def opportunity (j : Joint) (xs : List Joint) (cue : Prop) := j ∈ xs ∧ cue

theorem restored_route (j : Joint) (l t : List Joint) (cue : Prop)
    (last : j ∉ l ++ t) :
    ¬ opportunity j (l ++ t) cue ∧
    (opportunity j (l ++ j :: t) cue ↔ cue) ∧
    (opportunity j (j :: (l ++ t)) cue ↔ cue) := by
  simp [opportunity, last]

end Cognition.Impasse
