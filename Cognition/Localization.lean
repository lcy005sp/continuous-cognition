import Cognition.Unity

/- AI proof about scoring. 落辰焉 supplied the distinction between a
   recognized problem and a located difficulty. No participant data assumed. -/
namespace Cognition.Localization

inductive Fine where
  | missed | recalled | located | solved
  deriving DecidableEq

def score : Fine → Nat
  | .missed => 0
  | .recalled => 1
  | .located => 1
  | .solved => 2

def identifiedOnlyLocation : Fine → Bool
  | .located => true
  | _ => false

theorem pointwise_erasure (l r : List Fine) :
    (l ++ .recalled :: r).map score = (l ++ .located :: r).map score := by
  simp [score]

theorem no_decoder :
    ¬ ∃ f : Nat → Bool, ∀ x, f (score x) = identifiedOnlyLocation x := by
  rintro ⟨f, h⟩
  have a : f 1 = false := h .recalled
  have b : f 1 = true := h .located
  simp [a] at b

def visible (z u v l : Nat) := (z, l + (u-l), v, l + (u-l) + v)

theorem invariance (z u v l : Nat) (ok : l ≤ u) :
    visible z u v l = (z, u, v, u + v) := by
  simp [visible, Nat.add_sub_of_le ok]

theorem no_statistic {α : Type} (f : Nat × Nat × Nat × Nat → α)
    (z u v : Nat) (positive : 0 < u) :
    (0 : Nat) ≠ u ∧ f (visible z u v 0) = f (visible z u v u) := by
  constructor
  · omega
  · rw [invariance z u v 0 (Nat.zero_le _), invariance z u v u (Nat.le_refl _)]

-- Two units can have arbitrary location counts. With equal counts of
-- recalled-but-unsolved items their differences in recall and success agree.
theorem parallel_counts (u a b i j : Nat) (hi : i ≤ u) (hj : j ≤ u) :
    (visible 0 u a i).2.2.2 + b = (visible 0 u b j).2.2.2 + a := by
  rw [invariance _ _ _ _ hi, invariance _ _ _ _ hj]
  change u + a + b = u + b + a
  omega

-- Under a one-place, first-retained summary rule both orders contain the
-- title. A later review can recover the condition in either order.
inductive Cue where
  | title | condition
  deriving DecidableEq

def exposes (oldAdequate review : Bool) (first second : Cue) :=
  oldAdequate || decide (first = .condition) ||
    (review && decide (second = .condition))

theorem cue_order (adequate review : Bool) :
    (Cue.title ∈ [Cue.title, .condition] ∧ Cue.title ∈ [Cue.condition, .title]) ∧
    (exposes adequate review .title .condition ≠
      exposes adequate review .condition .title ↔ adequate = false ∧ review = false) := by
  cases adequate <;> cases review <;> decide

end Cognition.Localization
