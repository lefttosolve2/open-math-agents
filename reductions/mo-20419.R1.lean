import OMAStatements.S_mo_20419
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Block

-- Credit: @bigdegenenergy
namespace OMA.R_mo_20419_R1

open OMA.S_mo_20419 (HasOneDimFiltration jordanBlock)
open scoped BigOperators

/-- An adapted basis for a complete strict flag. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ) (F : Fin (n + 1) → Submodule K (Fin n → K)),
    (∀ i : Fin n, F i.castSucc ≤ F i.succ) →
    (∀ i : Fin n, ∃ v ∈ F i.succ, v ∉ F i.castSucc) →
    ∃ b : Module.Basis (Fin n) K (Fin n → K),
      (∀ i : Fin n, b i ∈ F i.succ) ∧
      (∀ i : Fin n, ∀ v ∈ F i.castSucc, b.repr v i = 0)

/-- Dedekind independence for the functions underlying algebra characters. -/
def H2 : Prop :=
  ∀ (K A : Type) [Field K] [Ring A] [Algebra K A],
    LinearIndependent K (fun f : A →ₐ[K] K => (f : A → K))

/-- Polynomial evaluation on upper triangular matrices preserves triangularity and
    evaluates the polynomial on the diagonal entry by entry. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ) (M : Matrix (Fin n) (Fin n) K),
    M.IsUpperTriangular → ∀ p : Polynomial K,
      (Polynomial.aeval M p).IsUpperTriangular ∧
      (∀ i : Fin n, Polynomial.aeval M p i i = Polynomial.aeval (M i i) p)

/-- Every nonzero invariant subspace of a Jordan block contains its first coordinate line. -/
def H4 : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ) (hn : 0 < n) (lam : K)
    (U : Submodule K (Fin n → K)),
    (∀ v ∈ U, (jordanBlock n lam).mulVec v ∈ U) → U ≠ ⊥ →
    Pi.single (⟨0, hn⟩ : Fin n) (1 : K) ∈ U

section

private lemma trace_of_flag (h : H1) (K A : Type) [Field K] [Ring A] [Algebra K A] (n : ℕ)
    (ρ : A →ₐ[K] Matrix (Fin n) (Fin n) K) (χ : Fin n → (A →ₐ[K] K))
    (hf : HasOneDimFiltration ρ χ) (a : A) : (ρ a).trace = ∑ i : Fin n, χ i a := by
  obtain ⟨F, _, _, hle, hstrict, hact⟩ := hf
  obtain ⟨b, hb, hzero⟩ := h K n F hle hstrict
  rw [← Matrix.trace_toLin'_eq, LinearMap.trace_eq_matrix_trace _ b, Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Matrix.toLin'_apply]
  have hz := hzero i _ (hact i a (b i) (hb i))
  apply sub_eq_zero.mp
  simpa [map_sub, map_smul, Module.Basis.repr_self] using hz

private lemma multiset_sum_of_fn {α V : Type*} [AddCommMonoid V] {n : ℕ}
    (u : Fin n → α) (f : α → V) :
    ((Multiset.ofList (List.ofFn u)).map f).sum = ∑ i, f (u i) := by
  change ((List.ofFn u).map f).sum = _
  rw [List.map_ofFn, List.sum_ofFn]
  rfl

private lemma multiset_of_sums {K ι V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (f : ι → V) (hf : LinearIndependent K f)
    (m₁ m₂ : Multiset ι) (he : (m₁.map f).sum = (m₂.map f).sum) : m₁ = m₂ := by
  classical
  let s := m₁.toFinset ∪ m₂.toFinset
  have hsum (m : Multiset ι) (hm : m.toFinset ⊆ s) :
      (m.map f).sum = ∑ i ∈ s, (m.count i : K) • f i := by
    rw [Finset.sum_multiset_map_count, Finset.sum_subset hm]
    · simp only [Nat.cast_smul_eq_nsmul]
    · intro i _ hi
      simp [Multiset.count_eq_zero.mpr (fun hmem => hi (Multiset.mem_toFinset.mpr hmem))]
  rw [hsum m₁ Finset.subset_union_left, hsum m₂ Finset.subset_union_right] at he
  have hz : ∑ i ∈ s, ((m₁.count i : K) - (m₂.count i : K)) • f i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, he, sub_self]
  apply Multiset.ext.mpr
  intro i
  by_cases hi : i ∈ s
  · exact Nat.cast_injective (R := K) (sub_eq_zero.mp ((linearIndependent_iff'.mp hf) s _ hz i hi))
  · have h₁ : i ∉ m₁ := fun h => hi (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr h))
    have h₂ : i ∉ m₂ := fun h => hi (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr h))
    simp [Multiset.count_eq_zero.mpr h₁, Multiset.count_eq_zero.mpr h₂]

private lemma jordan_upper {K : Type} [Field K] (n : ℕ) (lam : K) :
    (jordanBlock n lam).IsUpperTriangular := by
  intro i j hij
  have hval : j.val < i.val := hij
  have hne : i ≠ j := ne_of_gt hij
  have hnot : i.val + 1 ≠ j.val := by omega
  simp [jordanBlock, hne, hnot]

private lemma scalar_upper {K : Type} [Field K] (n : ℕ) (lam : K) :
    (lam • (1 : Matrix (Fin n) (Fin n) K)).IsUpperTriangular := by
  intro i j hij
  have hne : i ≠ j := ne_of_gt hij
  rw [Matrix.smul_apply, Matrix.one_apply_ne hne, smul_zero]

private lemma jordan_flag (h : H3) {K : Type} [Field K] (n : ℕ) (lam : K) :
    HasOneDimFiltration (Polynomial.aeval (jordanBlock n lam)) (fun _ => Polynomial.aeval lam) := by
  let F : Fin (n + 1) → Submodule K (Fin n → K) := fun k =>
    Submodule.pi {j : Fin n | k.val ≤ j.val} (fun _ => (⊥ : Submodule K K))
  have hF (k : Fin (n + 1)) (v : Fin n → K) :
      v ∈ F k ↔ ∀ j : Fin n, k.val ≤ j.val → v j = 0 := by
    simp [F, Submodule.mem_pi]
  refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
  · apply le_antisymm _ bot_le
    intro v hv
    rw [Submodule.mem_bot]
    funext j
    exact (hF 0 v).mp hv j (Nat.zero_le _)
  · apply le_antisymm le_top _
    intro v _
    apply (hF _ _).mpr
    intro j hj
    have := j.isLt
    change n ≤ j.val at hj
    omega
  · intro i v hv
    apply (hF _ _).mpr
    intro j hj
    exact (hF _ _).mp hv j (Nat.le_of_succ_le hj)
  · intro i
    refine ⟨Pi.single i 1, (hF _ _).mpr ?_, ?_⟩
    · intro j hj
      have hne : j ≠ i := by
        intro he
        subst j
        exact Nat.not_succ_le_self _ hj
      simp [Pi.single, hne]
    · intro hv
      exact (one_ne_zero : (1 : K) ≠ 0) (by simpa using (hF _ _).mp hv i (Nat.le_refl _))
  · intro i p v hv
    apply (hF _ _).mpr
    intro j hj
    let M := Polynomial.aeval (jordanBlock n lam) p
    obtain ⟨htri, hd⟩ := h K n (jordanBlock n lam) (jordan_upper n lam) p
    have hj' : i.val ≤ j.val := hj
    have hmul : M.mulVec v j = M j j * v j := by
      change (∑ k, M j k * v k) = M j j * v j
      apply Finset.sum_eq_single j
      · intro k _ hne
        by_cases hk : k < j
        · exact mul_eq_zero.mpr (Or.inl (htri hk))
        · have hjk : j < k := lt_of_le_of_ne (le_of_not_gt hk) (Ne.symm hne)
          have hjkv : j.val < k.val := hjk
          exact mul_eq_zero.mpr (Or.inr ((hF _ _).mp hv k (by change i.val + 1 ≤ k.val; omega)))
      · simp
    change M.mulVec v j - Polynomial.aeval lam p * v j = 0
    rw [hmul, show M j j = Polynomial.aeval lam p by simpa [M, jordanBlock] using hd j, sub_self]

private lemma jordan_not_scalar {K : Type} [Field K] (n : ℕ) (hn : 2 ≤ n) (lam : K) :
    ¬ ∃ P : Matrix (Fin n) (Fin n) K,
        IsUnit P ∧ P * jordanBlock n lam = (lam • (1 : Matrix (Fin n) (Fin n) K)) * P := by
  rintro ⟨P, hP, he⟩
  have eq : jordanBlock n lam = lam • (1 : Matrix (Fin n) (Fin n) K) := by
    apply hP.mul_left_cancel
    simpa [smul_mul_assoc, mul_smul_comm] using he
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hne : i ≠ j := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  have h01 : i.val + 1 = j.val := rfl
  have hh := congrArg (fun M : Matrix (Fin n) (Fin n) K => M i j) eq
  change jordanBlock n lam i j = (lam • (1 : Matrix (Fin n) (Fin n) K)) i j at hh
  rw [Matrix.smul_apply, Matrix.one_apply_ne hne, smul_zero] at hh
  simp [jordanBlock, hne, h01] at hh

end

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_20419.main := by
  intro h₁ h₂ h₃ h₄
  refine ⟨trace_of_flag h₁, ?_, ?_⟩
  · intro K A _ _ _ _ n ρ₁ ρ₂ χ₁ χ₂ hf₁ hf₂
    have ht₁ := trace_of_flag h₁ K A n ρ₁ χ₁ hf₁
    have ht₂ := trace_of_flag h₁ K A n ρ₂ χ₂ hf₂
    let f : (A →ₐ[K] K) → (A → K) := fun χ => χ
    have hs (χ : Fin n → (A →ₐ[K] K)) (a : A) :
        ((Multiset.ofList (List.ofFn χ)).map f).sum a = ∑ i, χ i a := by
      rw [multiset_sum_of_fn]
      simp [f, Finset.sum_apply]
    constructor
    · intro he
      apply multiset_of_sums f (h₂ K A)
      funext a
      rw [hs, hs, ← ht₁, ← ht₂, he]
    · intro he a
      rw [ht₁, ht₂, ← hs, ← hs, he]
  · intro K _ n hn lam
    refine ⟨jordan_flag h₃ n lam, ?_, ?_, jordan_not_scalar n hn lam⟩
    · intro p
      unfold Matrix.trace
      apply Finset.sum_congr rfl
      intro i _
      simp only [Matrix.diag_apply]
      rw [(h₃ K n _ (jordan_upper n lam) p).2 i, (h₃ K n _ (scalar_upper n lam) p).2 i]
      simp [jordanBlock]
    · intro U W hU hW _ hmeet
      by_cases hu : U = ⊥
      · exact Or.inl hu
      by_cases hw : W = ⊥
      · exact Or.inr hw
      have hn' : 0 < n := by omega
      have hv : Pi.single (⟨0, hn'⟩ : Fin n) (1 : K) ∈ U ⊓ W :=
        ⟨h₄ K n hn' lam U hU hu, h₄ K n hn' lam W hW hw⟩
      rw [hmeet, Submodule.mem_bot] at hv
      exact ((one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun hv (⟨0, hn'⟩ : Fin n))).elim

end OMA.R_mo_20419_R1
