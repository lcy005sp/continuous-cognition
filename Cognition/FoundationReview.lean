import Cognition.Continuity

/- 落辰焉提出原型，AI 对照两版定义。只比较记录，不推断耗时。 -/
namespace Cognition.FoundationReview
open Cognition
open Cognition.Continuity

def oldRight (y : Piece) : Link := ⟨⟨.pass, false⟩, y⟩

theorem same_count_distinct_disposition (a : Idea) (x y : Piece) :
    let e := judged (fresh a y.content) .pass
    let old := insertAtSite [] x [oldRight y]
    let revised := Continuity.splitAt [] e x.content []
    old.length = revised.length ∧
    (old.map fun i => i.gap.need) = [.undecided, .pass] ∧
    (revised.map fun i => i.gap.need) = [.undecided, .undecided] :=
  ⟨rfl, rfl, rfl⟩

-- At the same observation point only the new left joint has been approved.
theorem left_only (a : Idea) (x y : Piece) :
    passable [oldRight x, oldRight y] ∧
    ¬ usable [judged (fresh a x.content) .pass, fresh x.content y.content] := by
  constructor
  · simp [passable, oldRight]
  · intro h
    have bad := h (fresh x.content y.content) (by simp)
    cases bad

theorem both_checked (a : Idea) (x y : Piece) :
    usable [judged (fresh a x.content) .pass, judged (fresh x.content y.content) .pass] := by
  simp [usable, judged]

-- A second route can conceal the revised path's pending right joint.
theorem alternate_support (a c b : Idea) (other : List Joint) :
    let left := judged (fresh a c) .pass
    let right := fresh c b
    ((usable [left, right] ∨ usable other) ↔ usable other) ∧
      usable [left, judged right .pass] := by
  simp [usable, judged, fresh]

end Cognition.FoundationReview
