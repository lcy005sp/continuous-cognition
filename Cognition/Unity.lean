import Cognition.Correspondence

/- AI derivations conditional on the continuous cognition model by 落辰焉. -/
namespace Cognition.Unity
open Cognition

theorem one_insertion (l t : Line) (x : Piece) :
    (insertAtSite l x t).length = (l ++ t).length + 1 := by
  simp [insertAtSite, Nat.add_assoc]

inductive Inserts : Nat → Line → Line → Prop where
  | zero (h : Line) : Inserts 0 h h
  | more {n : Nat} {h l t : Line} (x : Piece) :
      Inserts n h (l ++ t) → Inserts (n+1) h (insertAtSite l x t)

theorem remaining {n : Nat} {h k : Line} (t : Inserts n h k) :
    k.length = h.length + n := by
  induction t with
  | zero => simp
  | more x _ ih => rw [one_insertion, ih, Nat.add_assoc]

theorem cannot_eliminate_all {n : Nat} {h k : Line}
    (t : Inserts n h k) (start : 0 < h.length) : 0 < k.length := by
  rw [remaining t]
  omega

def passed (x : Piece) : Link := ⟨⟨.pass, false⟩, x⟩

theorem flow_with_unseen_gap (x : Piece) :
    passable [passed x] ∧ (passed x).gap.noticed = false := by
  simp [passable, passed]

def waiting (s : State) (b : Bid) := { s with pending := b :: s.pending }
def aware (s : State) (b : Bid) := bringIn (waiting s b) b s.pending

-- A path schema. The site of the new thought and the site finally questioned
-- are deliberately distinct arguments. They need not coincide.
theorem from_fit_to_question (r : Rules) (s : State) (b : Bid)
    (l t : Line) (old : Link)
    (src : sourced r s b) (anchor : anchored s b)
    (fit : r.trial s b true)
    (call : r.callsAttention (waiting s b) b)
    (site : (aware s b).line = l ++ old :: t)
    (hidden : old.gap.noticed = false)
    (exposes : r.exposes (aware s b) b.piece l old t) :
    Run r s { (aware s b) with line := reopen l old t, answered := false } ∧
    (waiting s b).line = s.line ∧ (waiting s b).lastInsight = s.lastInsight ∧
    (aware s b).lastInsight = some b.piece ∧ (aware s b).answered = false := by
  have h₁ : Step r s (waiting s b) := Step.fit s b src anchor fit
  have h₂ : Step r (waiting s b) (aware s b) :=
    Step.notice (waiting s b) b s.pending (List.Perm.refl _) anchor call
  have h₃ := Step.discover (r := r) (aware s b) b.piece l t old rfl site hidden exposes
  exact ⟨.more (.more (.more (.same s) h₁) h₂) h₃, rfl, rfl, rfl, rfl⟩

theorem visible_question (l t : Line) (e : Link) :
    ∃ item ∈ reopen l e t, item.gap.noticed = true ∧ item.gap.need = .pursue := by
  exact ⟨{ e with gap := ⟨.pursue, true⟩ }, by simp [reopen], rfl, rfl⟩

-- The finite selection bound is invariant along every permitted history.
theorem width_step {r : Rules} {s t : State} (h : Step r s t)
    (fit : s.working.length ≤ r.width) : t.working.length ≤ r.width := by
  cases h with
  | select _ _ _ _ bounded => exact bounded
  | work l u x rest out site chosen ok =>
    have count := chosen.length_eq
    change rest.length ≤ r.width
    rw [count, List.length_cons] at fit
    omega
  | _ => exact fit

theorem width_run {r : Rules} {p : Idea} {s : State}
    (h : Run r (beginWith p) s) : s.working.length ≤ r.width := by
  induction h with
  | same => exact Nat.zero_le _
  | more _ step ih => exact width_step step ih

-- No first report of an insight without a preceding pending match.
theorem no_instant_notice {r : Rules} {s t : State} (h : Step r s t)
    (noneYet : s.lastInsight = none) (empty : s.pending = []) :
    t.lastInsight = none := by
  cases h with
  | notice b rest queued site called =>
    have count := queued.length_eq
    rw [empty] at count
    simp at count
  | work => rfl
  | _ => exact noneYet

-- Equal totals can conceal unequal work on either side of a report.
theorem equal_duration (a₁ a₂ b₁ b₂ d : Nat)
    (before : a₂ = a₁ + d) (after : b₁ = b₂ + d) :
    a₁ + b₁ = a₂ + b₂ := by
  omega

-- Uniform serial costs only. Saved operations s and q cannot exceed
-- their respective baselines. r counts distinct operations invalidated.
theorem slower_now_faster_together (a b s q r : Nat)
    (ha : s ≤ a) (hb : q ≤ b) :
    (a < a - s + r ∧ a - s + r + (b - q) < a + b) ↔
    s < r ∧ r < s + q := by omega

end Cognition.Unity
