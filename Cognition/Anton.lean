import Cognition.Continuity

/- 安东综合征研究稿。原型及临床假说由落辰焉提出，AI (OpenAI Codex) 形式化。
   Conditional results in the existing calculus. A usable path is eligible
   for consideration. The separate sufficiency check is still required.
   No clinical measurement, neural location or recovery rule is assumed. -/
namespace Cognition.Anton
open Cognition.Continuity

-- The same contradiction can be investigated at different positions.
-- d: local detail, v: current visual provenance, g: general visual ability.
-- Variables refer to occurrences at distinct positions in a list.
def accepted (d v g : Joint) : List Joint :=
  [judged d .pass, judged v .pass, judged g .pass]

theorem repair_scope (d v g : Joint) :
    usable (accepted d v g) ∧
    ¬ usable [questioned d, judged v .pass, judged g .pass] ∧
    usable [judged v .pass, judged g .pass] ∧
    ¬ usable [judged d .pass, questioned v] ∧
    usable [judged g .pass] ∧
    usable [judged d .pass, judged v .pass] ∧
    ¬ usable [questioned g] := by
  simp [usable, accepted, judged, questioned]

-- An objection located at the visual provenance link may reopen it
-- without altering the active material or an earlier public answer.
theorem reopen_source (s : View) (r : Policy) (b : Attempt) (d v g : Joint)
    (net : s.net = accepted d v g) (seen : b ∈ s.insights)
    (hidden : v.gap.noticed = false) (locate : r.expose s b (judged v .pass)) :
    ∃ t, History r s t ∧ t.active = s.active ∧ t.reports = s.reports ∧
      t.net = [judged d .pass, questioned (judged v .pass), judged g .pass] ∧
      ¬ usable t.net ∧ usable [judged g .pass] := by
  have step := Change.identify (r := r) s b [judged d .pass] (judged v .pass)
    [judged g .pass] seen net hidden locate
  exact ⟨_, .more (.same s) step, rfl, rfl, rfl, by simp [usable, questioned, judged]⟩

-- A failing detail can be removed while the available link between
-- "I saw it" and "I can see" is stored and used again before any report.
def afterDrop (s : View) (v g : Joint) :=
  {s with net := [judged v .pass, judged g .pass]}

theorem local_withdrawal_and_reuse (s : View) (r : Policy) (d v g : Joint)
    (x : Record) (net : s.net = accepted d v g)
    (drop : r.withdraw s (judged d .pass))
    (fromG : x.origin = judged g .pass)
    (save : r.organize (afterDrop s v g) x)
    (again : r.recall (file (afterDrop s v g) x) x) :
    ∃ t, History r s t ∧ t.net = [judged v .pass, judged g .pass] ∧
      usable t.net ∧ x ∈ t.stored ∧ x.reusable ∈ t.pool ∧ t.reports = s.reports := by
  have h : History r s (afterDrop s v g) :=
    .more (.same s) (.retract s [] (judged d .pass)
      [judged v .pass, judged g .pass] net drop)
  have h' : History r s (file (afterDrop s v g) x) :=
    .more h (.store _ x (by simp [afterDrop, fromG]) save)
  have h'' : History r s (recallInto (file (afterDrop s v g) x) x) :=
    .more h' (.reuse _ x (by simp [file]) again)
  exact ⟨_, h'', rfl, by simp [recallInto, file, afterDrop, usable, judged]⟩

-- Inserting any provenance evidence forces two fresh assessments, even
-- when the old relation passed. This says nothing about their outcomes.
theorem insert_evidence (d v g : Joint) (e : Idea) :
    let xs := splitAt [judged d .pass] (judged v .pass) e [judged g .pass]
    ¬ usable xs ∧ usable [judged d .pass, judged g .pass] := by
  simp [splitAt, usable, fresh, judged]

end Cognition.Anton
