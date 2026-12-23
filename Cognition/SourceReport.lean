import Cognition.Continuity

/- 09. 落辰焉提出连续认知原型。AI (OpenAI Codex) wrote the analysis
   and these proofs. Printed aggregates: Loftus & Palmer (1974), Tables 2–3,
   doi:10.1016/S0022-5371(74)80011-3. The 1974 bin allocations are feasibility
   witnesses. The later paired table is credited separately. Integer intervals include both tie endpoints. -/
namespace Cognition.SourceReport
open Cognition.Continuity

-- The event estimate is untouched by a change to the separate source joint.
-- This is a projection of joint values, not a fitted transition law.
theorem distinct_targets (estimate : Joint) (detail origin : Idea) :
    let j := fresh detail origin
    let a := (estimate, judged j .pass)
    let b := (estimate, judged j .pursue)
    a.1 = b.1 ∧ a.2.gap.noticed = b.2.gap.noticed ∧
    a.2.gap.need ≠ b.2.gap.need ∧ judged b.2 .pass = a.2 := by
  simp [judged, fresh]

-- In matched groups use counts, or probabilities on a common integer scale.
-- C is candidate acceptance before the provenance check. R counts removals.
theorem report_order (c₁ c₀ r₁ r₀ : Nat) (a : r₁ ≤ c₁) (b : r₀ ≤ c₀) :
    (c₁ - r₁ > c₀ - r₀ ↔ c₁ + r₀ > c₀ + r₁) ∧
    (c₁ - r₁ = c₀ - r₀ ↔ c₁ + r₀ = c₀ + r₁) ∧
    (c₁ - r₁ < c₀ - r₀ ↔ c₁ + r₀ < c₀ + r₁) := by
  omega

-- Same final count for any admissible number of removals.
theorem hidden_removals (n y r : Nat) (room : y + r ≤ n) :
    ∃ c ≤ n, r ≤ c ∧ c - r = y := by
  exact ⟨y+r, room, by omega, by omega⟩

-- If two ordered bins have a common separating risk bound, the sum of
-- the two absolute discrepancies must cover any observed inversion.
theorem inversion_cost (lo hi threshold e₁ e₂ : Nat)
    (left : lo ≤ threshold + e₁) (right : threshold ≤ hi + e₂) :
    lo ≤ hi + (e₁ + e₂) := by omega

theorem printed_contrasts :
    16 * 2 = 32 ∧ 7 * 2 = 14 ∧ 6 * 2 = 12 ∧
    (9 - 6) + (27 - 9) + (41 - 25) + (62 - 50) = 49 ∧
    27 - 25 = 2 := by decide

-- r is the printed probability times 100, n the bin size and y its yes count.
def fits (r n y : Nat) : Prop :=
  0 < n ∧ y ≤ n ∧ 2*r*n ≤ 200*y+n ∧ 200*y ≤ 2*r*n+n

def loose (r n y : Nat) : Prop :=
  0 < n ∧ y ≤ n ∧ r*n ≤ 100*y+n ∧ 100*y ≤ r*n+n

-- Each lower bound follows from strict neighboring rational bounds.
theorem min09 (n y : Nat) (h : fits 9 n y) : 1 ≤ y ∧ 11 ≤ n := by
  unfold fits at h
  have a : 0 < y ∧ 10*y < n := by omega
  omega

theorem min27 (n y : Nat) (h : fits 27 n y) : 3 ≤ y ∧ 11 ≤ n := by
  unfold fits at h
  have a : n < 4*y ∧ 7*y < 2*n := by omega
  omega

theorem min41 (n y : Nat) (h : fits 41 n y) : 7 ≤ y ∧ 17 ≤ n := by
  unfold fits at h
  have a : 2*n < 5*y ∧ 12*y < 5*n := by omega
  omega

theorem min62 (n y : Nat) (h : fits 62 n y) : 5 ≤ y ∧ 8 ≤ n := by
  unfold fits at h
  have a : 3*n < 5*y ∧ 3*y < 2*n := by omega
  omega

-- Even allowing a subset of the 50 people, the yes total cannot exceed 16.
theorem only_subset (a b c d u v w x : Nat)
    (p : fits 9 a u) (q : fits 27 b v) (r : fits 41 c w) (s : fits 62 d x)
    (total : u+v+w+x ≤ 16) :
    u = 1 ∧ v = 3 ∧ w = 7 ∧ x = 5 ∧
    a = 11 ∧ b = 11 ∧ c = 17 ∧ d = 8 := by
  have ha := min09 a u p
  have hb := min27 b v q
  have hc := min41 c w r
  have hd := min62 d x s
  have eq : u = 1 ∧ v = 3 ∧ w = 7 ∧ x = 5 := by omega
  obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
  unfold fits at p q r s
  omega

theorem subset_possible :
    fits 9 11 1 ∧ fits 27 11 3 ∧ fits 41 17 7 ∧ fits 62 8 5 ∧
    11+11+17+8 = 47 ∧ 1+3+7+5 = 16 := by
  unfold fits
  decide

theorem not_all_fifty (a b c d u v w x : Nat)
    (p : fits 9 a u) (q : fits 27 b v) (r : fits 41 c w) (s : fits 62 d x)
    (total : u+v+w+x ≤ 16) : a+b+c+d ≠ 50 := by
  have e := only_subset a b c d u v w x p q r s total
  omega

theorem hit_possible :
    fits 6 16 1 ∧ fits 9 22 2 ∧ fits 25 8 2 ∧ fits 50 4 2 ∧
    16+22+8+4 = 50 ∧ 1+2+2+2 = 7 := by
  unfold fits
  decide

theorem wider_possible :
    loose 9 11 1 ∧ loose 27 19 5 ∧ loose 41 12 5 ∧ loose 62 8 5 ∧
    11+19+12+8 = 50 ∧ 1+5+5+5 = 16 := by
  unfold loose
  decide

-- At one percentage point of tolerance, equality would require 13/50.
-- A nonempty bin smaller than 50 cannot have that empirical proportion.
theorem strict_crossing (a b u v : Nat) (small : a < 50)
    (lo : loose 27 a u) (hi : loose 25 b v) : v*a < u*b := by
  unfold loose at lo hi
  have lower : 13*a ≤ 50*u := by omega
  have ne : 13*a ≠ 50*u := by omega
  have upper : 50*v ≤ 13*b := by omega
  have first := Nat.mul_le_mul_right a upper
  have last := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_ne lower ne) hi.1
  rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm b a] at first
  rw [Nat.mul_assoc, Nat.mul_assoc] at last
  omega

-- In the specification a later organization can be used first. Access to
-- both records is a hypothesis. No report need intervene between uses.
theorem reuse_in_reverse_order (s : View) (r : Policy) (o x : Record)
    (old : o ∈ s.stored) (site : x.origin ∈ s.net) (ok : r.organize s x)
    (useNew : r.recall (file s x) x)
    (useOld : r.recall (recallInto (file s x) x) o) :
    ∃ t, History r s t ∧ o ∈ t.stored ∧ x ∈ t.stored ∧
      x.reusable ∈ t.pool ∧ o.reusable ∈ t.pool ∧ t.reports = s.reports := by
  have h : History r s (file s x) := .more (.same s) (.store s x site ok)
  have h' : History r s (recallInto (file s x) x) :=
    .more h (.reuse _ x (by simp [file]) useNew)
  have h'' : History r s (recallInto (recallInto (file s x) x) o) :=
    .more h' (.reuse _ o (by simp [recallInto, file, old]) useOld)
  exact ⟨_, h'', by simp [recallInto, file, old]⟩

-- If D has more misinformation per opportunity but less per mention,
-- D must have strictly more mentions per opportunity. No real division.
theorem reversal_requires_more_mentions (md mu nd nu sd su : Nat)
    (overall : mu * nd < md * nu) (within : md * su < mu * sd)
    (pos : 0 < nd) (mentions : 0 < sd) : su * nd < sd * nu := by
  have h₁ := Nat.mul_lt_mul_of_pos_right within pos
  have h₂ := Nat.mul_lt_mul_of_pos_right overall mentions
  apply Nat.lt_of_mul_lt_mul_left (a := md)
  simp only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] at h₁ h₂ ⊢
  exact Nat.lt_trans h₁ h₂

-- Derived counts from Shao et al., PLOS Biology (2026), S1 Data, sheet 3,
-- doi:10.1371/journal.pbio.3003886.s001, CC BY 4.0. Row pairing is external.
structure Row where
  original : Nat
  omitted : Nat
  silent : Nat
  foil : Nat
  mis : Nat

def Row.detail (v : Row) := v.original + v.foil + v.mis
def Row.mentioned (v : Row) := v.detail + v.omitted
def Row.total (v : Row) := v.mentioned + v.silent

def orig : Row := ⟨685,36,36,9,38⟩
def scene : Row := ⟨98,841,238,24,122⟩
def silent : Row := ⟨105,414,1294,9,114⟩
def other : Row := ⟨11,9,2,19,6⟩
def prior : Row := ⟨3,2,2,0,11⟩

theorem paired_counts :
    orig.total + scene.total + silent.total + other.total + prior.total = 4128 ∧
    orig.mis + scene.mis + silent.mis + other.mis = 280 ∧
    280 + prior.mis = 291 ∧ orig.original = 685 ∧
    scene.total = 1323 ∧ silent.total = 1936 ∧
    scene.mentioned = 1085 ∧ silent.mentioned = 642 ∧
    scene.detail = 244 ∧ silent.detail = 228 := by decide

theorem change_of_denominator :
    scene.mis * silent.total > silent.mis * scene.total ∧
    scene.mis * silent.mentioned < silent.mis * scene.mentioned ∧
    scene.detail * silent.mentioned < silent.detail * scene.mentioned ∧
    2 * scene.mis = scene.detail ∧ 2 * silent.mis = silent.detail := by decide

-- Even the adverse bounds after removing up to two 12-scene events
-- preserve both strict directions. The equality has no such guarantee.
theorem deletion_bounds :
    (scene.mis - 24) * (silent.total - 24) > silent.mis * scene.total ∧
    scene.mis * silent.mentioned < (silent.mis - 24) * (scene.mentioned - 24) := by
  decide

end Cognition.SourceReport
