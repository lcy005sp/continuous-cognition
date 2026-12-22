import Cognition.Continuity

/- B02. 落辰焉 supplied the architecture. AI supplied this specification
   and its proofs. No claims about hidden model states, empirical costs, or
   the ability of particular models to find relevance are encoded here. -/
namespace Cognition.Peripheral
open Cognition.Continuity

-- Simultaneous capacity and the accumulated chain are distinct. This
-- fragment starts after retrieval, with a queue of available pieces.
def staged (s : View) (ps : List Piece) : View :=
  {s with working := [], pool := ps}

def nextLink (s : View) (a : Idea) (p : Piece) : View :=
  {s with net := judged (fresh a p.content) .pass :: s.net}

-- These guards concern just the proposed sequence. They do not assert
-- that every sequence will pass local checks or solve a real task.
def enabled (r : Policy) (s : View) (a : Idea) : List Piece → Prop
  | [] => True
  | p :: ps =>
    let picked := {s with pool := ps, working := [p]}
    let attached := {staged s ps with net := fresh a p.content :: s.net}
    r.select (staged s (p :: ps)) [p] ∧ r.check picked p .keep ∧
    r.attach picked p a ∧ r.judge attached (fresh a p.content) .pass ∧
    enabled r (nextLink s a p) p.content ps

theorem serial_extension (r : Policy) (width : r.width = 1)
    (initial s : View) (a : Idea) (ps : List Piece)
    (prior : History r initial (staged s ps)) (ok : enabled r s a ps) :
    ∃ t, History r initial t ∧ t.working = [] ∧ t.pool = [] ∧
      t.net.length = s.net.length + ps.length := by
  induction ps generalizing s a with
  | nil => exact ⟨staged s [], prior, rfl, rfl, rfl⟩
  | cons p ps ih =>
    obtain ⟨sel, check, attach, judge, rest⟩ := ok
    let picked := {s with pool := ps, working := [p]}
    let attached := {staged s ps with net := fresh a p.content :: s.net}
    have h1 : Change r (staged s (p :: ps)) picked :=
      .take _ [p] ps (List.Perm.refl _) (by simp) sel (by simp [staged, width])
    have h2 : Change r picked attached :=
      .attach _ p [] .keep p a (List.Perm.refl _) check .kept attach
    have h3 : Change r attached (staged (nextLink s a p) ps) :=
      .assess _ [] (fresh a p.content) s.net .pass rfl judge
    obtain ⟨t, run, free, empty, size⟩ :=
      ih (nextLink s a p) p.content (.more (.more (.more prior h1) h2) h3) rest
    refine ⟨t, run, free, empty, ?_⟩
    simp only [nextLink, List.length_cons] at size ⊢
    omega

-- A deferred candidate can be useful only after a later revision. Take
-- the newest k records. The earlier candidate has no duplicate or other
-- route back in this retention experiment.
theorem retention_threshold (p : Piece) (newer : List Piece)
    (unique : p ∉ newer) (k : Nat) :
    p ∈ (newer ++ [p]).take k ↔ newer.length < k := by
  induction newer generalizing k with
  | nil => cases k <;> simp
  | cons a xs ih =>
    have ne : p ≠ a := fun h => unique (by simp [h])
    have absent : p ∉ xs := fun h => unique (List.mem_cons_of_mem _ h)
    cases k with
    | zero => simp
    | succ k => simp [ne, ih absent k]

-- A restricted search problem. The next proposal can depend on all past
-- misses. A success terminates the search. The proposal can encode an
-- entire finite combination, including a final answer. Randomness is fixed.
abbrev Search := List Nat → Nat

def tested (choose : Search) (hit : Nat → Bool) (past : List Nat) : Nat → List Nat
  | 0 => []
  | n + 1 =>
    let a := choose past
    if hit a then [a] else a :: tested choose hit (a :: past) n

def negative (choose : Search) (past : List Nat) (n : Nat) :=
  tested choose (fun _ => false) past n

-- Prior to a hit every response is identical. The run succeeds exactly
-- for targets on the all-negative path, even for adaptive choice.
theorem hit_iff_covered (choose : Search) (past : List Nat) (n x : Nat) :
    x ∈ tested choose (fun a => decide (a = x)) past n ↔
    x ∈ negative choose past n := by
  unfold negative
  induction n generalizing past with
  | zero => simp [tested]
  | succ n ih =>
    by_cases h : choose past = x
    · simp [tested, h]
    · simp [tested, h, ih]

def upper : List Nat → Nat
  | [] => 0
  | a :: xs => a + 1 + upper xs

theorem below_upper (x : Nat) (xs : List Nat) (h : x ∈ xs) : x < upper xs := by
  induction xs with
  | nil => cases h
  | cons a tail ih =>
    simp only [upper]
    rcases List.mem_cons.mp h with rfl | e
    · omega
    · have := ih e
      omega

-- For every finite allocation there exists a missed target. The target
-- may depend on the allocation. This does not exhibit an unsolvable task.
theorem no_uniform_finite_guarantee (choose : Search) (n : Nat) :
    ∃ x, x ∉ tested choose (fun a => decide (a = x)) [] n := by
  let x := upper (negative choose [] n)
  refine ⟨x, ?_⟩
  rw [hit_iff_covered]
  intro h
  exact Nat.lt_irrefl x (below_upper x _ h)

-- An excluded distinction cannot be recovered just by pooling attempts
-- that all lack it. New coverage is counted after screening, not at emission.
theorem pooled_coverage (trials : List (List Nat)) (x : Nat) :
    x ∈ trials.join ↔ ∃ run ∈ trials, x ∈ run := by
  induction trials with
  | nil => simp
  | cons a tail ih => simp [List.join, ih]

-- Individual sources may each fail the conjunction while a downstream
-- user can access both inputs. Accessibility alone does not implement the
-- operation that combines them.
def together (a b : Nat) (xs : List Nat) : Prop := a ∈ xs ∧ b ∈ xs

theorem complementary_sources (a b : Nat) (xs ys : List Nat)
    (ax : a ∈ xs) (bx : b ∉ xs) (ay : a ∉ ys) (byy : b ∈ ys) :
    ¬ together a b xs ∧ ¬ together a b ys ∧ together a b (xs ++ ys) := by
  refine ⟨fun h => bx h.2, fun h => ay h.1, ?_, ?_⟩
  · simp [ax]
  · simp [byy]

-- The producer takes only its own state. Fix the external input and randomness
-- in that state. Dispatch time and requested prefix length can still vary.
def supply {S : Type} (step : S → Piece × S) (s : S) : Nat → List Piece
  | 0 => []
  | n + 1 => (step s).1 :: supply step (step s).2 n

theorem common_prefix {S : Type} (step : S → Piece × S) (s : S) (n extra : Nat) :
    (supply step s (n + extra)).take n = supply step s n := by
  induction n generalizing s with
  | zero => simp [supply]
  | succ n ih => simp [Nat.succ_add, supply, ih]

-- Task access alone cannot make the class of possible strategies weaker.
theorem unrestricted_can_copy {S : Type} (step : S → Piece × S) :
    ∃ policy : View → S → Piece × S, ∀ task s n,
      supply (policy task) s n = supply step s n := by
  exact ⟨fun _ => step, fun _ _ _ => rfl⟩

structure Window where
  focus : Joint
  nearby : List Joint
  evidence : List Piece

inductive Vote where
  | discard
  | inspect
  | forward
  deriving DecidableEq, Inhabited

-- Equality of versions is meaningful only with a complete read set and
-- versions that change on every relevant edit and are never recycled.
abbrev Clock := Nat → Nat

structure Ticket where
  site : Joint
  candidate : Piece
  cells : List Nat
  versions : List Nat

def issue (clock : Clock) (cells : List Nat) (w : Window) (p : Piece) : Ticket :=
  ⟨w.focus, p, cells, cells.map clock⟩

def current (clock : Clock) (t : Ticket) : Prop :=
  t.cells.map clock = t.versions

theorem validity_exact (old now : Clock) (cells : List Nat) (w : Window) (p : Piece) :
    current now (issue old cells w p) ↔ ∀ i ∈ cells, now i = old i := by
  change cells.map now = cells.map old ↔ _
  induction cells with
  | nil => simp
  | cons a tail ih => simp [ih]

-- Inspect requests a wider view of the site. The raw candidate is retained
-- on the screening side only. A ticket is a proposal, never a graph edit.
inductive Delivery where
  | nothing
  | reread (site : Joint)
  | offer (ticket : Ticket)

def screen (judge : Window → Piece → Vote) (w : Window) (p : Piece)
    (whenRead : Clock) (cells : List Nat) : Delivery :=
  match judge w p with
  | .discard => .nothing
  | .inspect => .reread w.focus
  | .forward => .offer (issue whenRead cells w p)

def receiveIf (s : View) (now : Clock) (limit : Nat) : Delivery → Option View
  | .nothing => none
  | .reread _ => none
  | .offer t =>
    if s.stuck = true ∧ t.site ∈ s.net ∧ t.cells.map now = t.versions ∧
       s.working.length < limit then
      some {s with working := t.candidate :: s.working}
    else none

theorem admission_exact (judge : Window → Piece → Vote) (w : Window) (p : Piece)
    (old now : Clock) (cells : List Nat) (s u : View) (limit : Nat) :
    receiveIf s now limit (screen judge w p old cells) = some u ↔
      judge w p = .forward ∧ s.stuck = true ∧ w.focus ∈ s.net ∧
      (∀ i ∈ cells, now i = old i) ∧ s.working.length < limit ∧
      {s with working := p :: s.working} = u := by
  have hv : cells.map now = cells.map old ↔ ∀ i ∈ cells, now i = old i :=
    validity_exact old now cells w p
  cases h : judge w p <;> simp [screen, h, receiveIf, issue, hv, and_assoc]

theorem admission_preserves_impasse (judge : Window → Piece → Vote)
    (w : Window) (p : Piece) (old now : Clock) (cells : List Nat)
    (s u : View) (limit : Nat)
    (h : receiveIf s now limit (screen judge w p old cells) = some u) :
    u.net = s.net ∧ u.reports = s.reports ∧ u.stuck = true ∧
      u.working.length ≤ limit ∧ u.working = p :: s.working := by
  obtain ⟨_, blocked, _, _, room, rfl⟩ :=
    (admission_exact judge w p old now cells s u limit).mp h
  exact ⟨rfl, rfl, blocked, room, rfl⟩

-- During screening the main process can store a relation and reuse it.
-- An unrelated change does not invalidate a ticket if its read set is
-- complete and its versions still agree. The producer's state is separate.
theorem screening_during_reuse {S : Type} (step : S → Piece × S) (seed : S)
    (r : Policy) (s : View) (x : Record)
    (known : x.origin ∈ s.net) (org : r.organize s x)
    (again : r.recall (file s x) x)
    (w : Window) (site : w.focus ∈ s.net) (blocked : s.stuck = true)
    (judge : Window → Piece → Vote) (yes : judge w (step seed).1 = .forward)
    (old now : Clock) (cells : List Nat) (valid : ∀ i ∈ cells, now i = old i)
    (room : s.working.length < r.width) :
    ∃ v u, History r s v ∧
      receiveIf v now r.width (screen judge w (step seed).1 old cells) = some u ∧
      x ∈ u.stored ∧ x.reusable ∈ u.pool ∧ (step seed).1 ∈ u.working ∧
      u.net = s.net ∧ u.stuck = true ∧ u.reports = s.reports := by
  let v := recallInto (file s x) x
  have hv : History r s v :=
    .more (.more (.same s) (.store s x known org))
      (.reuse _ x (List.mem_cons_self _ _) again)
  refine ⟨v, { v with working := (step seed).1 :: v.working }, hv, ?_,
    List.mem_cons_self _ _, List.mem_cons_self _ _, List.mem_cons_self _ _,
    rfl, blocked, rfl⟩
  exact (admission_exact _ _ _ _ _ _ _ _ _).mpr ⟨yes, blocked, site, valid, room, rfl⟩

-- Even a passed old relation cannot authorize the two new relations.
theorem splice_requires_review (l r : List Joint) (j : Joint) (p : Piece) :
    ¬ usable (Continuity.splitAt l j p.content r) ∧
    (fresh j.left p.content).gap.need = .undecided ∧
    (fresh p.content j.right).gap.need = .undecided := by
  exact ⟨(split_resets_both l r j p.content).2.2.2, rfl, rfl⟩

-- X describes the full situation, W everything visible to the decision rule,
-- possibly a whole transcript. A is any prescribed action, including a vote.
-- The existence result has no efficiency or learnability guarantee.
theorem exact_screen_iff {X W A : Type} [Inhabited A]
    (observe : X → W) (target : X → A) :
    (∃ decideAt : W → A, ∀ x, decideAt (observe x) = target x) ↔
    (∀ x y, observe x = observe y → target x = target y) := by
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  constructor
  · intro existsRule x y e
    obtain ⟨f, hf⟩ := existsRule
    rw [← hf x, ← hf y, e]
  · intro h
    let f : W → A := fun w =>
      if p : ∃ x, observe x = w then target (Classical.choose p) else default
    refine ⟨f, ?_⟩
    intro x
    have p : ∃ y, observe y = observe x := ⟨x, rfl⟩
    simp only [f, dif_pos p]
    exact h _ x (Classical.choose_spec p)

-- Any common finite stream leaves two indistinguishable situations tied
-- if no distinguishing evidence reaches the filter. The label concerns
-- one fixed proposal, after allowing the filter to read the whole stream.
theorem more_candidates_cannot_separate {X W S A : Type}
    (observe : X → W) (target : X → A) (x y : X)
    (same : observe x = observe y) (opposite : target x ≠ target y)
    (step : S → Piece × S) (seed : S) (n : Nat)
    (f : W → List Piece → A) :
    f (observe x) (supply step seed n) ≠ target x ∨
    f (observe y) (supply step seed n) ≠ target y := by
  by_cases hit : f (observe x) (supply step seed n) = target x
  · right
    rw [← same, hit]
    exact opposite
  · exact Or.inl hit

-- A sound first pass may defer. Useful is a fixed independent binary
-- criterion, not the filter's own score. The statements are about the
-- support of possible situations and do not enumerate that support.
def safeVote {X W : Type} (obs : X → W) (useful : X → Prop)
    (g : W → Vote) : Prop :=
  ∀ x, (g (obs x) = .forward → useful x) ∧
       (g (obs x) = .discard → ¬ useful x)

def mixed {X W : Type} (obs : X → W) (useful : X → Prop) (w : W) : Prop :=
  (∃ x, obs x = w ∧ useful x) ∧ (∃ y, obs y = w ∧ ¬ useful y)

theorem forced_inspection {X W : Type} (obs : X → W) (useful : X → Prop)
    (g : W → Vote) (safe : safeVote obs useful g) (w : W)
    (conflict : mixed obs useful w) : g w = .inspect := by
  obtain ⟨⟨x, hx, good⟩, ⟨y, hy, bad⟩⟩ := conflict
  cases v : g w with
  | inspect => rfl
  | forward => exact False.elim (bad ((safe y).1 (by rw [hy, v])))
  | discard => exact False.elim ((safe x).2 (by rw [hx, v]) good)

theorem least_inspection {X W : Type} (obs : X → W) (useful : X → Prop) :
    ∃ g : W → Vote, safeVote obs useful g ∧
      ∀ w, g w = .inspect ↔ mixed obs useful w := by
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  let g : W → Vote := fun w =>
    if mixed obs useful w then .inspect
    else if ∃ x, obs x = w ∧ useful x then .forward else .discard
  refine ⟨g, ?_, ?_⟩
  · intro x
    by_cases m : mixed obs useful (obs x)
    · simp [g, m]
    · by_cases hp : ∃ y, obs y = obs x ∧ useful y
      · have hx : useful x := Classical.byContradiction
          (fun h => m ⟨hp, x, rfl, h⟩)
        simp [g, m, hp, hx]
      · have hx : ¬ useful x := fun h => hp ⟨x, rfl, h⟩
        simp [g, m, hp, hx]
  · intro w
    by_cases m : mixed obs useful w
    · simp [g, m]
    · by_cases hp : ∃ y, obs y = w ∧ useful y <;> simp [g, m, hp]

-- Widening preserves all old information. It cannot introduce a new
-- ambiguity across contexts that the old view already distinguished.
theorem refinement {X W E : Type} (obs : X → W) (extra : X → E)
    (useful : X → Prop) (w : W) (e : E)
    (h : mixed (fun x => (obs x, extra x)) useful (w, e)) :
    mixed obs useful w := by
  obtain ⟨⟨x, hx, good⟩, ⟨y, hy, bad⟩⟩ := h
  exact ⟨⟨x, congrArg Prod.fst hx, good⟩, ⟨y, congrArg Prod.fst hy, bad⟩⟩

-- Count an uncached batch of distinct decision events. A flag may certify
-- only a subset of the conflicted inputs. Repeated cache hits are excluded
-- from the batch when using this as a cost bound.
def inspections {W : Type} (g : W → Vote) (xs : List W) :=
  (xs.filter (fun w => g w == .inspect)).length

theorem inspection_floor {X W : Type} (obs : X → W) (useful : X → Prop)
    (g : W → Vote) (safe : safeVote obs useful g)
    (flag : W → Bool) (cert : ∀ w, flag w = true → mixed obs useful w)
    (xs : List W) :
    (xs.filter flag).length ≤ inspections g xs := by
  unfold inspections
  induction xs with
  | nil => simp
  | cons w ws ih =>
    by_cases h : flag w = true
    · have hv := forced_inspection obs useful g safe w (cert w h)
      simp [List.filter_cons, h, hv, ih]
    · simp only [List.filter_cons, if_neg h]
      split
      · exact Nat.le_trans ih (Nat.le_succ _)
      · exact ih

-- Added cost is bounded below by a non-overlapping fixed part plus
-- a minimum per inspection. All quantities here refer to one resource.
theorem no_saving_at_floor {X W : Type} (obs : X → W) (useful : X → Prop)
    (g : W → Vote) (safe : safeVote obs useful g)
    (flag : W → Bool) (cert : ∀ w, flag w = true → mixed obs useful w)
    (xs : List W) (fixed unitCost added displaced : Nat)
    (charge : fixed + inspections g xs * unitCost ≤ added)
    (threshold : displaced ≤ fixed + (xs.filter flag).length * unitCost) :
    ¬ added < displaced := by
  have le := Nat.mul_le_mul_right unitCost (inspection_floor obs useful g safe flag cert xs)
  omega

-- Matched cohorts. Shared work, displaced baseline work and added work
-- must be measured with the same accounting conventions, including failures.
structure Totals where
  tokens : Nat
  compute : Nat
  successes : Nat

def combined (shared extra : Totals) : Totals :=
  ⟨shared.tokens + extra.tokens, shared.compute + extra.compute,
   shared.successes + extra.successes⟩

def dominates (a b : Totals) : Prop :=
  a.tokens < b.tokens ∧ a.compute < b.compute ∧ b.successes < a.successes

theorem break_even (shared added displaced : Totals) :
    dominates (combined shared added) (combined shared displaced) ↔
    (added.tokens < displaced.tokens ∧ added.compute < displaced.compute ∧
      displaced.successes < added.successes) := by
  unfold dominates combined
  simp

-- A successful first attempt costs more when every added unit is positive
-- and nothing would otherwise have been repeated.
theorem no_token_saving_without_displacement (shared added displaced : Totals)
    (noneSaved : displaced.tokens = 0) :
    ¬ dominates (combined shared added) (combined shared displaced) := by
  rw [break_even, noneSaved]
  simp

-- A change in retention alone affects availability in an exact lag interval.
theorem newly_retained (p : Piece) (newer : List Piece) (unique : p ∉ newer)
    (k₀ k₁ : Nat) :
    (p ∉ (newer ++ [p]).take k₀ ∧ p ∈ (newer ++ [p]).take k₁) ↔
      k₀ ≤ newer.length ∧ newer.length < k₁ := by
  have h₀ := retention_threshold p newer unique k₀
  have h₁ := retention_threshold p newer unique k₁
  exact and_congr (Iff.trans (not_congr h₀) Nat.not_lt) h₁

end Cognition.Peripheral
