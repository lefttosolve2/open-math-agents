import OMAReductions.R_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2_R2

/-!
For a balanced spanning family of cycles, match the cycles of order one
modulo three to adjacent cycles of order two modulo three. The paired
decomposition is possible whenever this matching covers the first class.
Thus any balanced family in the remaining case has a Hall obstruction.
-/

namespace OMA.R_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2_R2_H2_R1

open Finset
open OMA.S_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bd86bdee34a2c77d42485717c46a7efcc55367c3/reductions/opg-partition-of-a-cubic-3-connected-graphs-into-paths-of-length-2.R2.lean#L24-L28 (via LTS Wiki)
open scoped Classical in
private noncomputable def available {V : Type} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (center : Fin k → V) (S : Finset (Fin k)) : Finset V :=
  Finset.univ.filter fun v => v ∉ Set.range center ∧ ∃ i ∈ S, G.Adj (center i) v

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bd86bdee34a2c77d42485717c46a7efcc55367c3/reductions/opg-partition-of-a-cubic-3-connected-graphs-into-paths-of-length-2.R2.lean#L197-L203 (via LTS Wiki)
private def balanced {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ (n : ℕ) (len : Fin n → ℕ) (e : (Σ i, Fin (len i)) ≃ V),
    (∀ i, 3 ≤ len i) ∧
    (∀ (i : Fin n) (x y : Fin (len i)), y.val = (x.val + 1) % len i →
      G.Adj (e ⟨i,x⟩) (e ⟨i,y⟩)) ∧
    (Finset.univ.filter fun i => len i % 3 = 1).card =
      (Finset.univ.filter fun i => len i % 3 = 2).card

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bd86bdee34a2c77d42485717c46a7efcc55367c3/reductions/opg-partition-of-a-cubic-3-connected-graphs-into-paths-of-length-2.R2.lean#L207-L217 (via LTS Wiki)
private def paired {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ (n : ℕ) (a b : Fin n → ℕ) (e : (Σ i, Fin (a i) ⊕ Fin (b i)) ≃ V),
    (∀ i, 3 ≤ a i ∧
      ((b i = 0 ∧ a i % 3 = 0) ∨ (3 ≤ b i ∧ a i % 3 = 1 ∧ b i % 3 = 2))) ∧
    (∀ (i : Fin n) (x y : Fin (a i)), y.val = (x.val + 1) % a i →
      G.Adj (e ⟨i,Sum.inl x⟩) (e ⟨i,Sum.inl y⟩)) ∧
    (∀ (i : Fin n) (x y : Fin (b i)), y.val = (x.val + 1) % b i →
      G.Adj (e ⟨i,Sum.inr x⟩) (e ⟨i,Sum.inr y⟩)) ∧
    (∀ (i : Fin n) (x : Fin (a i)) (y : Fin (b i)),
      x.val + 1 = a i → y.val = 0 →
      G.Adj (e ⟨i,Sum.inl x⟩) (e ⟨i,Sum.inr y⟩))

private abbrev Residue {n : ℕ} (len : Fin n → ℕ) (r : ℕ) :=
  {i : Fin n // len i % 3 = r}

private abbrev Block {n : ℕ} (len : Fin n → ℕ) :=
  Residue len 0 ⊕ Residue len 1

private def firstIndex {n : ℕ} {len : Fin n → ℕ} : Block len → Fin n :=
  Sum.elim Subtype.val Subtype.val

private def secondLength {n : ℕ} {len : Fin n → ℕ}
    (matchCycles : Residue len 1 ≃ Residue len 2) : Block len → ℕ
  | Sum.inl _ => 0
  | Sum.inr i => len (matchCycles i).val

private noncomputable def allIndices {n : ℕ} (len : Fin n → ℕ) :
    Block len ⊕ Residue len 2 ≃ Fin n := by
  classical
  refine Equiv.ofBijective (Sum.elim firstIndex Subtype.val) ⟨?_, ?_⟩
  · rintro ((i | i) | i) ((j | j) | j) h <;> change i.val = j.val at h
    all_goals first
      | cases Subtype.ext h
        rfl
      | have hi := i.property
        have hj := j.property
        rw [h] at hi
        omega
  · intro i
    have hr := Nat.mod_lt (len i) (by decide : 0 < 3)
    interval_cases h : len i % 3
    · exact ⟨Sum.inl (Sum.inl ⟨i,h⟩), rfl⟩
    · exact ⟨Sum.inl (Sum.inr ⟨i,h⟩), rfl⟩
    · exact ⟨Sum.inr ⟨i,h⟩, rfl⟩

private noncomputable def joinBlocks {n : ℕ} {len : Fin n → ℕ}
    (f : Residue len 1 ≃ Residue len 2) :
    (Σ i : Block len, Fin (len (firstIndex i)) ⊕ Fin (secondLength f i)) ≃
      (Σ i : Fin n, Fin (len i)) := by
  letI : IsEmpty (Σ i : Residue len 0, Fin (secondLength f (Sum.inl i))) :=
    ⟨fun p => Fin.elim0 p.2⟩
  let right : (Σ i : Block len, Fin (secondLength f i)) ≃
      (Σ i : Residue len 2, Fin (len i.val)) :=
    (Equiv.sumSigmaDistrib _).trans ((Equiv.emptySum _ _).trans
      (Equiv.sigmaCongrLeft (β := fun i : Residue len 2 => Fin (len i.val)) f))
  exact (Equiv.sigmaSumDistrib _ _).trans ((Equiv.sumCongr (Equiv.refl _) right).trans
    ((Equiv.sumSigmaDistrib (fun i => Fin (len (allIndices len i)))).symm.trans
      (Equiv.sigmaCongrLeft (β := fun i => Fin (len i)) (allIndices len))))

private def rotate {n : ℕ} (s : Fin n) : Fin n ≃ Fin n := by
  letI := s.neZero
  exact Equiv.addRight s

private theorem rotate_val {n : ℕ} (s x : Fin n) : (rotate s x).val = (x.val + s.val) % n := by
  rfl

private theorem rotate_succ {n : ℕ} (s x y : Fin n) (h : y.val = (x.val + 1) % n) :
    (rotate s y).val = ((rotate s x).val + 1) % n := by
  simp only [rotate_val, h, Nat.mod_add_mod]
  congr 1
  omega

private def after {n : ℕ} (x : Fin n) : Fin n :=
  ⟨(x.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)⟩

private theorem rotate_last {n : ℕ} (x z : Fin n) (hz : z.val + 1 = n) :
    rotate (after x) z = x := by
  apply Fin.ext
  rw [rotate_val, show (after x).val = (x.val+1)%n from rfl, Nat.add_mod_mod]
  rw [show z.val + (x.val+1) = n + x.val by omega, Nat.add_mod_left, Nat.mod_eq_of_lt x.isLt]

private theorem rotate_zero {n : ℕ} (y z : Fin n) (hz : z.val = 0) :
    rotate y z = y := by
  apply Fin.ext
  rw [rotate_val, hz, Nat.zero_add, Nat.mod_eq_of_lt y.isLt]

private abbrev AdjCycles {V : Type} {n : ℕ} {len : Fin n → ℕ}
    (G : SimpleGraph V) (e : (Σ i, Fin (len i)) ≃ V) (i j : Fin n) : Prop :=
  ∃ (x : Fin (len i)) (y : Fin (len j)), G.Adj (e ⟨i,x⟩) (e ⟨j,y⟩)

private theorem paired_of_matching {V : Type} [Fintype V] {n : ℕ} {len : Fin n → ℕ}
    {G : SimpleGraph V} (e : (Σ i, Fin (len i)) ≃ V)
    (large : ∀ i, 3 ≤ len i)
    (cycle : ∀ (i : Fin n) (x y : Fin (len i)), y.val = (x.val + 1) % len i →
      G.Adj (e ⟨i,x⟩) (e ⟨i,y⟩))
    (f : Residue len 1 ≃ Residue len 2)
    (edges : ∀ i, AdjCycles G e i.val (f i).val) : paired G := by
  classical
  choose x y joining using edges
  let turnLeft : ∀ i : Block len, Fin (len (firstIndex i)) ≃ Fin (len (firstIndex i)) :=
    fun i => match i with
      | Sum.inl _ => Equiv.refl _
      | Sum.inr j => rotate (after (x j))
  let turnRight : ∀ i : Block len, Fin (secondLength f i) ≃ Fin (secondLength f i) :=
    fun i => match i with
      | Sum.inl _ => Equiv.refl _
      | Sum.inr j => rotate (y j)
  let ordered := (Equiv.sigmaCongrRight
    (fun i => Equiv.sumCongr (turnLeft i) (turnRight i))).trans ((joinBlocks f).trans e)
  let index := (Fintype.equivFin (Block len)).symm
  refine ⟨_, (fun i => len (firstIndex (index i))), (fun i => secondLength f (index i)),
    (Equiv.sigmaCongrLeft index).trans ordered, ?_, ?_, ?_, ?_⟩
  · intro i
    cases hi : index i with
    | inl j =>
      simpa [hi, firstIndex, secondLength] using
        (show 3 ≤ len j.val ∧ (0 = (0 : ℕ) ∧ len j.val % 3 = 0 ∨
          3 ≤ 0 ∧ len j.val % 3 = 1 ∧ 0 % 3 = 2) from ⟨large j.val, Or.inl ⟨rfl,j.property⟩⟩)
    | inr j =>
      simp only [hi, firstIndex, Sum.elim_inr, secondLength]
      exact ⟨large j.val, Or.inr ⟨large (f j).val, j.property, (f j).property⟩⟩
  · suffices step : ∀ (j : Block len) (u v : Fin (len (firstIndex j))),
        v.val = (u.val + 1) % len (firstIndex j) →
        G.Adj (ordered ⟨j, Sum.inl u⟩) (ordered ⟨j, Sum.inl v⟩) from
      fun i => step (index i)
    rintro (j | j) u v h
    · exact cycle j.val u v h
    · exact cycle j.val _ _ (rotate_succ (after (x j)) u v h)
  · suffices step : ∀ (j : Block len) (u v : Fin (secondLength f j)),
        v.val = (u.val + 1) % secondLength f j →
        G.Adj (ordered ⟨j, Sum.inr u⟩) (ordered ⟨j, Sum.inr v⟩) from
      fun i => step (index i)
    rintro (j | j) u v h
    · exact Fin.elim0 u
    · exact cycle (f j).val _ _ (rotate_succ (y j) u v h)
  · suffices step : ∀ (j : Block len) (u : Fin (len (firstIndex j)))
        (v : Fin (secondLength f j)), u.val + 1 = len (firstIndex j) → v.val = 0 →
        G.Adj (ordered ⟨j, Sum.inl u⟩) (ordered ⟨j, Sum.inr v⟩) from
      fun i => step (index i)
    rintro (j | j) u v hu hv
    · exact Fin.elim0 v
    · change G.Adj (e ⟨j.val, rotate (after (x j)) u⟩) (e ⟨(f j).val, rotate (y j) v⟩)
      rw [rotate_last (x j) u hu, rotate_zero (y j) v hv]
      exact joining j

open scoped Classical in
private noncomputable def opposite {V : Type} {n : ℕ} {len : Fin n → ℕ}
    (G : SimpleGraph V) (e : (Σ i, Fin (len i)) ≃ V) (i : Residue len 1) :
    Finset (Residue len 2) :=
  univ.filter (fun j => AdjCycles G e i.val j.val)

private theorem hall_defect {V : Type} [Fintype V] {n : ℕ} {len : Fin n → ℕ}
    {G : SimpleGraph V} (e : (Σ i, Fin (len i)) ≃ V) (large : ∀ i, 3 ≤ len i)
    (cycle : ∀ (i : Fin n) (x y : Fin (len i)), y.val = (x.val + 1) % len i →
      G.Adj (e ⟨i,x⟩) (e ⟨i,y⟩))
    (balancedCounts : Fintype.card (Residue len 1) = Fintype.card (Residue len 2))
    (noPair : ¬ paired G) :
    ∃ S : Finset (Residue len 1), (S.biUnion (opposite G e)).card < S.card := by
  classical
  by_contra missing
  have hall (S : Finset (Residue len 1)) : S.card ≤ (S.biUnion (opposite G e)).card :=
    le_of_not_gt (fun short => missing ⟨S,short⟩)
  obtain ⟨f, injective, feeds⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' (opposite G e)).mp hall
  let bij := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨injective, balancedCounts⟩)
  apply noPair (paired_of_matching e large cycle bij ?_)
  intro i
  exact (Finset.mem_filter.mp (feeds i)).2

private def centerCondition {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : Fin k → V, Function.Injective c ∧
    ∀ S : Finset (Fin k), 2 * S.card ≤ (available G c S).card

/-- A balanced family has a residue-one cycle with no adjacent residue-two cycle. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
    Fintype.card V = 3 * k → G.IsRegularOfDegree 3 → IsKConnected G 3 → ¬ paired G →
    ∀ (n : ℕ) (len : Fin n → ℕ) (e : (Σ i, Fin (len i)) ≃ V),
    (∀ i, 3 ≤ len i) →
    (∀ (i : Fin n) (x y : Fin (len i)), y.val = (x.val + 1) % len i →
      G.Adj (e ⟨i,x⟩) (e ⟨i,y⟩)) →
    Fintype.card (Residue len 1) = Fintype.card (Residue len 2) →
    (∃ i : Residue len 1, opposite G e i = ∅) →
    centerCondition G k

/-- Each residue-one cycle has an opposite neighbor, but a set of at least two
such cycles has fewer neighbors than members. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
    Fintype.card V = 3 * k → G.IsRegularOfDegree 3 → IsKConnected G 3 → ¬ paired G →
    ∀ (n : ℕ) (len : Fin n → ℕ) (e : (Σ i, Fin (len i)) ≃ V),
    (∀ i, 3 ≤ len i) →
    (∀ (i : Fin n) (x y : Fin (len i)), y.val = (x.val + 1) % len i →
      G.Adj (e ⟨i,x⟩) (e ⟨i,y⟩)) →
    Fintype.card (Residue len 1) = Fintype.card (Residue len 2) →
    (∀ i : Residue len 1, (opposite G e i).Nonempty) →
    (∃ S : Finset (Residue len 1), 2 ≤ S.card ∧ (S.biUnion (opposite G e)).card < S.card) →
    centerCondition G k

theorem main : H1 → H2 →
    OMA.R_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2_R2.H2 := by
  classical
  intro isolated collective V _ G _ k hc reg connected bal noPair
  change balanced G at bal
  change ¬ paired G at noPair
  change centerCondition G k
  obtain ⟨n,len,e,large,cycle,eq⟩ := bal
  have same : Fintype.card (Residue len 1) = Fintype.card (Residue len 2) := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    -- The subtypes are the corresponding filters of all cycle indices.
    exact eq
  by_cases empty : ∃ i : Residue len 1, opposite G e i = ∅
  · exact isolated V G k hc reg connected noPair n len e large cycle same empty
  · have nonempty (i : Residue len 1) : (opposite G e i).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (fun hi => empty ⟨i,hi⟩)
    obtain ⟨S, deficient⟩ := hall_defect e large cycle same noPair
    have size : 2 ≤ S.card := by
      by_contra! small
      have one : S.card = 1 := by omega
      obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp one
      have positive := Finset.card_pos.mpr (nonempty i)
      simp only [Finset.singleton_biUnion, Finset.card_singleton] at deficient
      omega
    exact collective V G k hc reg connected noPair n len e large cycle same nonempty
      ⟨S,size,deficient⟩

end OMA.R_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2_R2_H2_R1
