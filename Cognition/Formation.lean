import Cognition.Continuity

/- 落辰焉 proposes selective strengthening of relations in use.
   AI supplied one conditional reading, not a claim about neural storage.
   Fix a task and its context. An Idea here identifies a state with all
   conditions needed for composition. Arbitrary causal claims need not compose.
   The reachability relation counts potential uses, not accuracy or truth. -/
namespace Cognition.Formation
open Cognition Cognition.Continuity

abbrev Pair := Idea × Idea
abbrev Score := Pair → Nat
abbrev Graph := Idea → Idea → Prop

def ends (x : Record) : Pair := (x.origin.left, x.origin.right)

-- An independently specified use criterion is required. Storage, attention
-- and mere recurrence by themselves cannot certify a successful use.
structure Reuse (r : Policy) (used : View → Record → View → Prop)
    (s : View) (x : Record) (t : View) : Prop where
  available : x ∈ s.stored
  selected : r.recall s x
  continued : History r (recallInto s x) t
  applied : used s x t

def boost (w : Score) (p : Pair) : Score :=
  fun q => if q = p then w q + 1 else w q

theorem one_reuse {r : Policy} {used : View → Record → View → Prop}
    {s t : View} {x : Record} (event : Reuse r used s x t)
    (room : s.working.length ≤ r.width) (w : Score) :
    Change r s (recallInto s x) ∧ t.working.length ≤ r.width ∧
    boost w (ends x) (ends x) = w (ends x) + 1 ∧
    ∀ q, q ≠ ends x → boost w (ends x) q = w q := by
  have start := Change.reuse (r := r) s x event.available event.selected
  refine ⟨start, width_history event.continued (width_change start room), ?_, ?_⟩
  · simp [boost]
  · intro q h; simp [boost, h]

-- Only the following optional readout law assigns a discrete boundary.
def enabled (allow : Graph) (k w : Score) : Graph :=
  fun a b => allow a b ∧ k (a,b) ≤ w (a,b)

inductive Reach (g : Graph) : Graph where
  | refl (x : Idea) : Reach g x x
  | step {x y z : Idea} : Reach g x y → g y z → Reach g x z

theorem join {g : Graph} {a b c : Idea} (l : Reach g a b) (r : Reach g b c) :
    Reach g a c := by
  induction r with
  | refl => exact l
  | step _ edge ih => exact .step (ih l) edge

theorem lift_path {g h : Graph} (sub : ∀ a b, g a b → h a b)
    {a b} (p : Reach g a b) : Reach h a b := by
  induction p with
  | refl => exact .refl _
  | step _ edge ih => exact .step ih (sub _ _ edge)

theorem below_boundary (allow : Graph) (k w : Score) (p : Pair)
    (low : w p + 1 < k p) :
    enabled allow k (boost w p) = enabled allow k w := by
  funext a b
  apply propext
  by_cases eq : (a,b) = p
  · have prev : w p < k p := by omega
    simp [enabled, boost, eq, Nat.not_le.mpr low, Nat.not_le.mpr prev]
  · simp [enabled, boost, eq]

def add (g : Graph) (u v : Idea) : Graph :=
  fun a b => g a b ∨ (a = u ∧ b = v)

theorem at_boundary (allow : Graph) (k w : Score) (u v : Idea)
    (ok : allow u v) (hit : k (u,v) = w (u,v) + 1) :
    enabled allow k (boost w (u,v)) = add (enabled allow k w) u v := by
  funext a b
  apply propext
  by_cases eq : (a,b) = (u,v)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    simp [add, enabled, boost, ok, hit]
  · have no : ¬(a = u ∧ b = v) := by simp_all
    simp [add, enabled, boost, eq, no]

-- Exact effect of adding one usable link. Old paths may contain cycles.
theorem one_link (g : Graph) (u v a b : Idea) :
    Reach (add g u v) a b ↔ Reach g a b ∨ (Reach g a u ∧ Reach g v b) := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl (.refl _)
    | @step x y z _ edge ih =>
      rcases edge with old | ⟨rfl, rfl⟩
      · rcases ih with direct | ⟨left, right⟩
        · exact .inl (.step direct old)
        · exact .inr ⟨left, .step right old⟩
      · rcases ih with direct | ⟨left, _⟩
        · exact .inr ⟨direct, .refl _⟩
        · exact .inr ⟨left, .refl _⟩
  · have incl : ∀ x y, g x y → add g u v x y := fun _ _ h => .inl h
    rintro (direct | ⟨left, right⟩)
    · exact lift_path incl direct
    · exact join (.step (lift_path incl left) (Or.inr ⟨rfl, rfl⟩)) (lift_path incl right)

def gained (g h : Graph) (p : Pair) := Reach h p.1 p.2 ∧ ¬ Reach g p.1 p.2

theorem gain_iff (g : Graph) (u v a b : Idea) :
    gained g (add g u v) (a,b) ↔ Reach g a u ∧ Reach g v b ∧ ¬ Reach g a b := by
  change (Reach (add g u v) a b ∧ ¬ Reach g a b) ↔ _
  rw [one_link]
  constructor
  · rintro ⟨(yes | ⟨l,r⟩), no⟩
    · exact (no yes).elim
    · exact ⟨l,r,no⟩
  · rintro ⟨l,r,no⟩; exact ⟨.inr ⟨l,r⟩, no⟩

theorem redundant_link (g : Graph) (u v : Idea) (old : Reach g u v) :
    ∀ p, ¬ gained g (add g u v) p := by
  rintro ⟨a,b⟩ h
  obtain ⟨l,r,no⟩ := (gain_iff g u v a b).mp h
  exact no (join (join l old) r)

def pairs : List Idea → List Idea → List Pair
  | [], _ => []
  | x :: xs, ys => ys.map (fun y => (x,y)) ++ pairs xs ys

theorem pair_mem (a b : Idea) (xs ys : List Idea) :
    (a,b) ∈ pairs xs ys ↔ a ∈ xs ∧ b ∈ ys := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    rw [pairs, List.mem_append, ih, List.mem_cons]
    constructor
    · rintro (row | ⟨ha,hb⟩)
      · obtain ⟨y,hy,eq⟩ := List.mem_map.mp row
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
        exact ⟨.inl rfl,hy⟩
      · exact ⟨.inr ha,hb⟩
    · rintro ⟨(rfl | ha),hb⟩
      · exact .inl (List.mem_map.mpr ⟨b,hb,rfl⟩)
      · exact .inr ⟨ha,hb⟩

theorem pair_length (xs ys : List Idea) :
    (pairs xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih => simp [pairs, ih, Nat.succ_mul, Nat.add_comm]

theorem pair_unique {xs ys : List Idea} (hx : xs.Nodup) (hy : ys.Nodup) :
    (pairs xs ys).Nodup := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    obtain ⟨notin, rest⟩ := List.nodup_cons.mp hx
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_map.mpr ?_, ih rest, ?_⟩
    · exact List.Pairwise.imp (fun h eq => h (Prod.mk.inj eq).2) hy
    · intro a ha b hb eq
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha
      subst b
      exact notin ((pair_mem x y xs ys).mp hb).1

-- A prespecified rectangle of previously unavailable tasks. Additional
-- pairs may be gained outside this rectangle; overlapping old pairs are
-- expressly excluded. The proof counts distinct pairs, not paths.
theorem block_gain (allow : Graph) (k w : Score) (u v : Idea)
    (ok : allow u v) (hit : k (u,v) = w (u,v) + 1)
    (xs ys : List Idea) (hx : xs.Nodup) (hy : ys.Nodup)
    (left : ∀ a ∈ xs, Reach (enabled allow k w) a u)
    (right : ∀ b ∈ ys, Reach (enabled allow k w) v b)
    (absent : ∀ a ∈ xs, ∀ b ∈ ys, ¬ Reach (enabled allow k w) a b) :
    (pairs xs ys).Nodup ∧ (pairs xs ys).length = xs.length * ys.length ∧
      ∀ p ∈ pairs xs ys, gained (enabled allow k w) (enabled allow k (boost w (u,v))) p := by
  rw [at_boundary allow k w u v ok hit]
  refine ⟨pair_unique hx hy, pair_length xs ys, ?_⟩
  rintro ⟨a,b⟩ h
  obtain ⟨ha,hb⟩ := (pair_mem a b xs ys).mp h
  exact (gain_iff _ _ _ _ _).mpr ⟨left a ha, right b hb, absent a ha b hb⟩

-- Baseline n steps of cost c+saving. Alternative n+extra steps of cost c.
-- Overhead counts all additional work outside the steps, in the same units.
theorem compute_saving (n extra c saving overhead : Nat) :
    (n + extra) * c + overhead < n * (c + saving) ↔
    extra * c + overhead < n * saving := by
  rw [Nat.add_mul, Nat.mul_add, Nat.add_assoc, Nat.add_lt_add_iff_left]

-- Negative control. An already connected pair cannot be newly reached.
theorem old_pair_excluded (g : Graph) (u v a b : Idea) (prior : Reach g a b) :
    ¬ gained g (add g u v) (a,b) := by
  intro h
  exact ((gain_iff g u v a b).mp h).2.2 prior

theorem overhead_blocks_saving (n extra c saving overhead : Nat)
    (high : n * saving ≤ overhead) :
    ¬ (n + extra) * c + overhead < n * (c + saving) := by
  rw [compute_saving]
  omega

-- Reach is computed in the learner's graph. The external criterion
-- may reject an otherwise reachable pair.
theorem mixed_gain (g : Graph) (valid : Graph) (u v a b c d : Idea)
    (inA : Reach g a u) (outB : Reach g v b) (beforeAB : ¬ Reach g a b)
    (inC : Reach g c u) (outD : Reach g v d) (beforeCD : ¬ Reach g c d)
    (ok : valid a b) (bad : ¬ valid c d) :
    gained g (add g u v) (a,b) ∧ gained g (add g u v) (c,d) ∧
      (a,b) ≠ (c,d) := by
  refine ⟨(gain_iff _ _ _ _ _).mpr ⟨inA,outB,beforeAB⟩,
    (gain_iff _ _ _ _ _).mpr ⟨inC,outD,beforeCD⟩, ?_⟩
  rintro h
  cases h
  exact bad ok

end Cognition.Formation
