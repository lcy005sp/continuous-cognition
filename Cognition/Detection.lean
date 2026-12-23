import Cognition.Continuity

/- Continuous cognition model by 落辰焉. Analysis and formalization by AI.
   Staub, McMurray & Wickett (2024), OSF skw52. Only aggregate inputs.
   These computations do not verify extraction or infer a latent process. -/
namespace Cognition.Detection
open Cognition.Continuity

-- The same unreported joint may have been provisionally pursued.
theorem silent_revision (a b : Idea) :
    let j := fresh a b
    (judged j .pursue).gap.noticed = false ∧
    judged (judged j .pursue) .pass = judged j .pass ∧
    (judged j .pass).gap.noticed = false := by
  exact ⟨rfl, rfl, rfl⟩

-- Integer time totals on a common scale. H is a counterfactual baseline
-- for retained trials, C the observed control benchmark, B a bias bound.
theorem trace_bound {H C B L K S E : Nat}
    (cost : H + K * L ≤ S) (bias : C ≤ H + B) (upper : S ≤ C + E) :
    K * L ≤ B + E := by
  omega

theorem no_trace_if_separated {H C B L K S E : Nat}
    (cost : H + K * L ≤ S) (bias : C ≤ H + B) (upper : S ≤ C + E)
    (resolution : B + E < L) : K = 0 := by
  have h := trace_bound cost bias upper
  cases K with
  | zero => rfl
  | succ k =>
    rw [Nat.succ_mul] at h
    omega

-- Each pair is (number of accepted, fixated trials per reader,
-- total late milliseconds across readers with that many trials).
def gram : List (Nat × Nat) :=
  [(13,9500),(15,10441),(16,3562),(17,20506),(18,45684),(19,36496),
   (20,40296),(21,80425),(22,89871),(23,152950),(24,91582)]

def omitted : List (Nat × Nat) :=
  [(1,1297),(2,3075),(3,5273),(4,8980),(5,26204),(6,10329),
   (7,16252),(8,13783),(9,12368),(10,17493),(11,12964),(12,16989),
   (13,25010),(14,4544),(15,19881),(16,15283),(17,5195),(18,4154),(19,2170)]

def repeatWord : List (Nat × Nat) :=
  [(1,1378),(2,475),(3,5865),(4,5026),(5,6566),(6,5555),(7,14929),
   (8,20017),(9,12949),(10,11812),(11,2430),(12,2988),(13,3496),
   (14,15836),(15,34112),(16,2663),(17,19826),(18,15046),(19,16110),
   (20,6130),(22,1698)]

def scale : Nat := 5354228880
def total (xs : List (Nat × Nat)) : Nat :=
  xs.foldl (fun acc x => acc + x.2) 0
def scaled (xs : List (Nat × Nat)) : Nat :=
  xs.foldl (fun acc x => acc + x.2 * (scale / x.1)) 0

set_option maxRecDepth 4096

theorem integral_weights :
    (gram ++ omitted ++ repeatWord).all
      (fun x => decide (x.1 > 0) && scale % x.1 == 0) = true := by
  decide

theorem late_totals :
    total gram = 1406672 - 825359 ∧ total omitted = 503721 - 282477 ∧
    total repeatWord = 560622 - 355715 := by
  decide

-- Exact comparisons. The common denominator for reader means is 86 * scale.
theorem sign_reversal :
    total omitted * 1802 < total gram * 733 ∧ scaled gram < scaled omitted ∧
    total repeatWord * 1802 < total gram * 764 ∧ scaled repeatWord < scaled gram := by
  decide

theorem effect_intervals :
    20 * 1802 * 733 < total gram * 733 - total omitted * 1802 ∧
    total gram * 733 - total omitted * 1802 < 21 * 1802 * 733 ∧
    11 * 86 * scale < scaled omitted - scaled gram ∧
    scaled omitted - scaled gram < 12 * 86 * scale := by
  decide

-- Difference of two contrasts on a common integer scale.
theorem contrast_reversal (readerError readerControl shiftError shiftControl : Int)
    (pos : readerControl < readerError) :
    (readerError + shiftError < readerControl + shiftControl ↔
      shiftControl - shiftError > readerError - readerControl ∧
      0 < readerError - readerControl) := by
  omega

theorem opposing_windows :
    (-8474 : Int) + 1199 = -7275 ∧ (-2076 : Int) - 1199 = -3275 := by decide

-- Repeated deterministic operations on the same retained meaning
-- cannot recover a distinction erased by that representation.
def reread {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n+1, x => reread f n (f x)

theorem no_recovery_from_gist {α : Type} (f : α → α) (n : Nat)
    (judge : α → Bool) {x y : α} (same : x = y) :
    ¬ (judge (reread f n x) = true ∧ judge (reread f n y) = false) := by
  subst y
  intro h
  exact Bool.noConfusion (h.1.symm.trans h.2)

end Cognition.Detection
