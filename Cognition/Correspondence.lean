import Cognition.Foundation

/- 落辰焉 provided the account. AI selected these measurement views.
   They are partial observations of the same state, not implementations of
   the cited theories. -/
namespace Cognition.Views
open Cognition

def retrieval (s : State) := (s.active, s.pool)
def focus (s : State) := s.working
def validation (s : State) := s.line.map (fun e => e.gap.need)
def awareness (s : State) := s.line.map (fun e => e.gap.noticed)
def report (s : State) := (s.answered, s.lastInsight)
def implicitFits (s : State) := s.pending.length
def cue (s : State) (b : Bid) : State := { s with pending := b :: s.pending }

theorem available_does_not_imply_selected (p : Idea) (x : Piece) :
    let s : State := { problem := p, pool := [x] }
    x ∈ (retrieval s).2 ∧ x ∉ focus s := by
  simp [retrieval, focus]

theorem matched_without_report (s : State) (b : Bid) :
    report (cue s b) = report s ∧
    awareness (cue s b) = awareness s ∧
    implicitFits (cue s b) = implicitFits s + 1 := by
  exact ⟨rfl, rfl, rfl⟩

theorem identical_awareness_distinct_judgment (p : Idea) (x : Piece) :
    let a : State := { problem := p, line := [⟨⟨.pass, false⟩, x⟩] }
    let b : State := { problem := p, line := [⟨⟨.pursue, false⟩, x⟩] }
    awareness a = awareness b ∧ validation a ≠ validation b := by
  simp [awareness, validation]

-- Effort is not a measured value of either the retrieval or report view.
theorem effort_is_qualified (e : Effort) :
    (∃ n, 0 < n ∧ e.ordinary n ∧ ¬ e.drawsFocalEffort n) ∧
    (∃ n, 1 < n ∧ e.dense n ∧ e.interferes n) :=
  ⟨e.ordinaryPossible, e.crowdingPossible⟩

-- Even the joint observation of all five readouts omits waiting fits.
def observed (s : State) :=
  (retrieval s, focus s, awareness s, validation s, report s)

theorem hidden_fit (s : State) (b : Bid) :
    observed (cue s b) = observed s ∧ implicitFits (cue s b) ≠ implicitFits s := by
  exact ⟨rfl, Nat.succ_ne_self _⟩

end Cognition.Views
