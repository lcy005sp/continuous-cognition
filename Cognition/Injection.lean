import Cognition.Foundation

/- 原型与构想由落辰焉提出，形式化由 AI 完成。
   B01. A proposed training intervention, not a consequence of the psychological
   specification. No premise here asserts a transition or a gain in a real model. -/
namespace Cognition.Injection

-- The question stream, answer quality and fitting time have separate coordinates.
structure Batch where
  systemId : Nat
  questionQuality : Nat
  scorable : Prop

structure Episode where
  first : Batch
  incoming : Batch
  lowCeiling : Nat
  highFloor : Nat
  standard : Nat
  minimumRise : Nat
  ownScore : Nat → Nat
  generatedWithoutTeacherAnswer : Nat → Prop
  firstStillTraining : Nat → Prop

-- At checkpoint t+1 only two past/current measurements enter the crossing rule.
def emerging (e : Episode) (t : Nat) : Prop :=
  e.ownScore t < e.standard ∧ e.standard ≤ e.ownScore (t+1) ∧
  e.ownScore t + e.minimumRise ≤ e.ownScore (t+1) ∧
  e.generatedWithoutTeacherAnswer t ∧ e.generatedWithoutTeacherAnswer (t+1) ∧
  e.firstStillTraining (t+1)

def inject (e : Episode) (t : Nat) : Prop :=
  e.first.scorable ∧ e.incoming.scorable ∧
  e.first.questionQuality ≤ e.lowCeiling ∧ e.lowCeiling < e.highFloor ∧
  e.highFloor ≤ e.incoming.questionQuality ∧
  e.first.systemId ≠ e.incoming.systemId ∧ emerging e t ∧
  ∀ u, u < t → ¬ emerging e u

theorem direction (e : Episode) (t : Nat) (h : inject e t) :
    e.first.questionQuality < e.incoming.questionQuality ∧
    e.first.systemId ≠ e.incoming.systemId ∧ e.ownScore t < e.ownScore (t+1) := by
  rcases h with ⟨_,_,lo,sep,hi,distinct,⟨before,after,_⟩,_⟩
  exact ⟨by omega, distinct, by omega⟩

theorem one_entry_per_episode (e : Episode) (t u : Nat) (ht : inject e t) (hu : inject e u) :
    t = u := by
  rcases ht with ⟨_,_,_,_,_,_,atT,firstT⟩
  rcases hu with ⟨_,_,_,_,_,_,atU,firstU⟩
  have h1 : ¬ t < u := fun lt => firstU t lt atT
  have h2 : ¬ u < t := fun lt => firstT u lt atU
  omega

-- Even the best marginal answers leave the paired readout unconstrained if
-- the admissible predictor class contains both extensions.
structure Predictor (A B Answer : Type) where
  single : Sum A B → Answer
  compare : A → B → Bool

theorem separate_scores_leave_comparison_free {A B Answer : Type}
    (f : Sum A B → Answer) (r : A → B → Bool) (a : A) (b : B)
    (score : (Sum A B → Answer) → Int) :
    ∃ p q : Predictor A B Answer, p.single = f ∧ q.single = f ∧
      score p.single = score q.single ∧ p.compare a b ≠ q.compare a b := by
  refine ⟨⟨f,r⟩, ⟨f,fun x y => !(r x y)⟩, rfl, rfl, rfl, ?_⟩
  change r a b ≠ !(r a b)
  cases r a b <;> decide

-- Four crossed pairs in the order 00,01,10,11. Flipping either member
-- changes the validity label, with both members reused equally often.
def correct (x y : Bool) : Nat := if x = y then 1 else 0

def blockScore (f : Bool → Bool → Bool) (d : Bool) : Nat :=
  correct (f false false) d + correct (f false true) (!d) +
  correct (f true false) (!d) + correct (f true true) d

theorem one_sided_ceiling (p : Bool → Bool) (d : Bool) :
    blockScore (fun x _ => p x) d = 2 ∧ blockScore (fun _ y => p y) d = 2 := by
  dsimp only [blockScore]
  cases d <;> cases p false <;> cases p true <;> decide

theorem both_sides_required (f : Bool → Bool → Bool) (d : Bool)
    (h : 2 < blockScore f d) :
    (¬ ∃ p : Bool → Bool, f = fun x _ => p x) ∧
    (¬ ∃ p : Bool → Bool, f = fun _ y => p y) := by
  constructor
  · rintro ⟨p, rfl⟩
    rw [(one_sided_ceiling p d).1] at h
    omega
  · rintro ⟨p, rfl⟩
    rw [(one_sided_ceiling p d).2] at h
    omega

-- Optional narrower timing hypothesis. This monitor is not an entry
-- requirement for the primary self-generated answer experiment.
structure Monitor where
  fit : Nat
  ready : Nat
  earliest : Nat
  latest : Nat
  width : Nat
  observed : fit ≤ ready
  coherent : earliest ≤ latest

-- g is the time of sustained transfer on the no-injection continuation.
-- A controller may use the two forecast bounds but cannot observe g in advance.
def hit (m : Monitor) (t g : Nat) : Prop :=
  m.ready ≤ t ∧ t < g ∧ g ≤ t + m.width

def robust (m : Monitor) (t : Nat) : Prop :=
  ∀ g, m.earliest ≤ g → g ≤ m.latest → hit m t g

theorem endpoints (m : Monitor) (t : Nat) :
    robust m t ↔ m.ready ≤ t ∧ t < m.earliest ∧ m.latest ≤ t + m.width := by
  constructor
  · intro h
    have a := h m.earliest (Nat.le_refl _) m.coherent
    have b := h m.latest m.coherent (Nat.le_refl _)
    exact ⟨a.1, a.2.1, b.2.2⟩
  · rintro ⟨ready, before, close⟩ g lo hi
    exact ⟨ready, Nat.lt_of_lt_of_le before lo, Nat.le_trans hi close⟩

theorem window_exists (m : Monitor) :
    (∃ t, robust m t) ↔ m.ready < m.earliest ∧ m.latest < m.earliest + m.width := by
  constructor
  · rintro ⟨t, h⟩
    have bounds := (endpoints m t).mp h
    omega
  · intro h
    refine ⟨m.earliest - 1, (endpoints m _).mpr ?_⟩
    omega

-- No fallback is silently relabelled a successful early intervention.
def trigger (m : Monitor) : Option Nat :=
  if m.ready < m.earliest ∧ m.latest < m.earliest + m.width
  then some (max m.ready (m.latest - m.width))
  else none

theorem first_safe_time (m : Monitor) (t : Nat) (h : trigger m = some t) :
    robust m t ∧ ∀ u, robust m u → t ≤ u := by
  unfold trigger at h
  split at h
  · have eq := Option.some.inj h
    constructor
    · apply (endpoints m t).mpr
      omega
    · intro u hu
      have bound := (endpoints m u).mp hu
      omega
  · contradiction

theorem no_guarantee (m : Monitor) :
    trigger m = none ↔ ¬ ∃ t, robust m t := by
  rw [window_exists]
  unfold trigger
  split <;> simp_all

-- A matched pair of learners a,b and the two injection times x,y.
-- A positive contrast rejects a purely additive explanation, not all rivals.
def contrast (ax ay bx by' : Int) : Int := ax + by' - ay - bx

theorem additive_cancellation (a b x y ax ay bx by' : Int) :
    contrast (a+x+ax) (a+y+ay) (b+x+bx) (b+y+by') = contrast ax ay bx by' := by
  unfold contrast
  omega

-- Table 5 in Wang Yang et al. (2026), math then science minus the reverse.
-- Values in tenths of a percentage point.
theorem domain_order :
    (833 : Int) - 778 = 55 ∧ (408 : Int) - 254 = 154 := by
  decide

-- Tenths of a percentage point, Table 9 in Wettig et al. (2024).
-- High-to-low required expertise minus low-to-high, in published column order.
def differences : List Int := [-14, 7, 27, -17, -44, 10, 18, -9, 7, 8]
def net : Int := differences.foldl (· + ·) 0
def leaveOneOut : List Int := differences.map (fun d => net - d)

theorem ordering_summary :
    differences.length = 10 ∧ (differences.filter (· > 0)).length = 6 ∧
    net = -7 ∧ leaveOneOut = [7,-14,-34,10,37,-17,-25,2,-14,-15] := by
  decide

-- Each of the nine retained differences can move by at most one tenth.
-- Identifying guaranteed signs uses only an absolute bound on their total error.
theorem rounding_margin (displayed error : Int) (lo : -9 ≤ error) (hi : error ≤ 9) :
    (9 < displayed → 0 < displayed + error) ∧
    (displayed < -9 → displayed + error < 0) := by
  omega

theorem stable_reversals :
    (leaveOneOut.filter (· > 9)).length = 2 ∧
    (leaveOneOut.filter (· < -9)).length = 6 := by
  decide

-- Reopening a previously passed link determines a local need, not a tool choice.
def queryWorthwhile (g : Gap) (passive retrieved cost : Int) : Prop :=
  g.need = .pursue ∧ passive + cost < retrieved

theorem passive_ambiguity (e : Link) (tail : Line) (s cost ceiling : Int)
    (pay : 0 < cost) (room : s + cost < ceiling) :
    ∃ z : Link, reopen [] e tail = z :: tail ∧ z.gap.noticed = true ∧
      z.gap.need = .pursue ∧
      ¬ queryWorthwhile z.gap s s cost ∧ queryWorthwhile z.gap s ceiling cost := by
  refine ⟨{e with gap := ⟨.pursue, true⟩}, rfl, rfl, rfl, ?_, ⟨rfl, room⟩⟩
  intro h
  have impossible := h.2
  omega

-- The output law may itself be a probability distribution. The state can include
-- arbitrarily large logs, but only the visible projection is used by the endpoint.
theorem reset_invariance {StateT Event View Query Law : Type}
    (step : StateT → Event → StateT) (read : StateT → View)
    (serve : View → Query → Law) (stable : ∀ s x, read (step s x) = read s)
    (s : StateT) (h : List Event) (q : Query) :
    serve (read (h.foldl step s)) q = serve (read s) q := by
  induction h generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih (step s x), stable]

-- If the two trigger times coincide, swapping them supplies no contrast.
theorem coincident_times (y : Nat → Nat → Int) (a b t : Nat) :
    contrast (y a t) (y a t) (y b t) (y b t) = 0 := by
  unfold contrast
  omega

end Cognition.Injection
