import Cognition.Unity

/- 原型与构想由落辰焉提出，形式化由 AI 完成。
   AI formalization of paired outcome counts, independent of the model version.
   Input numbers below are published percentage points in tenths, not counts. -/
namespace Cognition.Revision

structure Table where
  kept : Nat
  wrong : Nat
  spoiled : Nat
  repaired : Nat

def initial (t : Table) := t.kept + t.spoiled
def finalCount (t : Table) := t.kept + t.repaired
def total (t : Table) := t.kept + t.wrong + t.spoiled + t.repaired

theorem balance (t : Table) :
    finalCount t + t.spoiled = initial t + t.repaired := by
  unfold finalCount initial
  omega

theorem sharp (p q n d : Nat) (hp : p ≤ n) (hq : q ≤ n) :
    (∃ t : Table, total t = n ∧ initial t = p ∧ finalCount t = q ∧ t.repaired = d)
      ↔ q - p ≤ d ∧ d ≤ min q (n-p) := by
  constructor
  · rintro ⟨t, a, b, c, e⟩
    unfold total at a
    unfold initial at b
    unfold finalCount at c
    omega
  · intro h
    have hdq : d ≤ q := Nat.le_trans h.2 (Nat.min_le_left _ _)
    have hdp : d ≤ n-p := Nat.le_trans h.2 (Nat.min_le_right _ _)
    have hl : q - p ≤ d := h.1
    refine ⟨⟨q-d,n-p-d,p-(q-d),d⟩, ?_⟩
    change (q-d) + (n-p-d) + (p-(q-d)) + d = n ∧
      (q-d) + (p-(q-d)) = p ∧ (q-d) + d = q ∧ d = d
    clear h
    omega

theorem published_rates :
    759 + 76 = 747 + 88 ∧ 955 + 15 = 890 + 80 ∧
    0 < 76 ∧ 0 < 15 ∧ 747 < 759 ∧ 890 < 955 := by decide

-- When only the position is scored, identifying an omitted warrant is invisible.
structure Diagnosis where
  position : Nat
  warrant : Option Idea

theorem site_score_erases_warrant {α : Type} (score : Nat → α) (i : Nat) (w : Idea) :
    let a : Diagnosis := ⟨i, none⟩
    let b : Diagnosis := ⟨i, some w⟩
    score a.position = score b.position ∧ a.warrant ≠ b.warrant := by
  simp

def flips (t : Table) := t.spoiled + t.repaired

theorem recover_directions (t : Table) :
    2 * t.repaired + initial t = flips t + finalCount t ∧
    2 * t.spoiled + finalCount t = flips t + initial t := by
  have h := balance t
  unfold flips
  omega

theorem flip_rates :
    76 + 88 = 164 ∧ 15 + 80 = 95 := by decide

end Cognition.Revision
