import Cognition.Unity

/- 原型与构想由落辰焉提出，形式化由 AI 完成。
   AI formalization. Units are hundredths of one response in a published mean.
   Four inputs rounded to nearest .01 imply at most .02 total error. -/
namespace Cognition.Validation

inductive Choice where
  | accepts | otherError | correct | abstain

def accepts : Choice → Bool
  | .accepts => true
  | _ => false

def correct : Choice → Bool
  | .correct => true
  | _ => false

theorem collapsed_response_fails :
    ¬ ∃ decode : Bool → Bool, ∀ x, decode (accepts x) = correct x := by
  rintro ⟨f,h⟩
  have x : f false = true := h .correct
  have y : f false = false := h .abstain
  simp [x] at y

def gap (before after rightBefore rightAfter : Int) :=
  before - after - (rightAfter-rightBefore)

theorem third : gap 958 805 795 893 = 55 := by decide
theorem fourth : gap 824 749 958 933 = 100 := by decide

-- Work in thousandths. Each reported mean differs by at most five units.
theorem rounding_bound (e₁ e₂ e₃ e₄ : Int)
    (a : -5 ≤ e₁ ∧ e₁ ≤ 5) (b : -5 ≤ e₂ ∧ e₂ ≤ 5)
    (c : -5 ≤ e₃ ∧ e₃ ≤ 5) (d : -5 ≤ e₄ ∧ e₄ ≤ 5) :
    -20 ≤ gap e₁ e₂ e₃ e₄ ∧ gap e₁ e₂ e₃ e₄ ≤ 20 := by
  unfold gap
  omega

theorem robust_sign (e : Int) (he : -20 ≤ e) :
    0 < 10 * gap 958 805 795 893 + e ∧ 0 < 10 * gap 824 749 958 933 + e := by
  rw [third, fourth]
  omega

-- Exact conservation before rounding. O and U are the two residual answers.
theorem residual_identity (a₀ a₁ c₀ c₁ o₀ o₁ u₀ u₁ : Int)
    (fixed : a₀+c₀+o₀+u₀ = a₁+c₁+o₁+u₁) :
    gap a₀ a₁ c₀ c₁ = (o₁-o₀)+(u₁-u₀) := by
  unfold gap
  omega

theorem other_categories :
    (78 - 61 : Int) + (224 - 187) = 54 ∧
    (66 - 54 : Int) + (252 - 164) = 100 ∧
    gap 824 749 958 933 > 824 - 749 := by decide

-- Each reuse supplies one subjective unit, with no new independent
-- evidence. A diagnostic contradiction blocks this route to submission.
def submit (base repeats threshold : Nat) (counter : Bool) : Prop :=
  counter = false ∧ threshold ≤ base + repeats

theorem repetition_crossing (base threshold n : Nat) (initial : base < threshold) :
    ¬ submit base 0 threshold false ∧
    (submit base n threshold false ↔ threshold - base ≤ n) ∧
    ¬ submit base n threshold true := by
  simp [submit]
  omega

end Cognition.Validation
