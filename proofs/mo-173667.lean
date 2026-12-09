import OMAStatements.S_mo_173667
import Mathlib

namespace MO173667

open LieModule LieAlgebra
open scoped TensorProduct

universe u v

theorem key_alg {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {L : Type v} [LieRing L] [LieAlgebra k L] [IsSolvable L] :
    ∀ (n : ℕ) (V : Type v) [AddCommGroup V] [Module k V] [LieRingModule L V] [LieModule k L V]
      [FiniteDimensional k V], Module.finrank k V = n →
      ∀ x y z : L, LinearMap.trace k V (toEnd k L V x ∘ₗ toEnd k L V ⁅y, z⁆) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ _ _ hn x y z
  rcases subsingleton_or_nontrivial V with hV | hV
  · rw [Subsingleton.elim (toEnd k L V x ∘ₗ toEnd k L V ⁅y, z⁆) 0, map_zero]
  obtain ⟨χ, hχ⟩ := exists_nontrivial_weightSpace_of_isSolvable k L V
  set N := weightSpace V (χ : L → k) with hN
  have hzero : ∀ m ∈ N, ⁅⁅y, z⁆, m⁆ = 0 := by
    intro m hm
    rw [mem_weightSpace] at hm
    rw [lie_lie, hm z, hm y, lie_smul, lie_smul, hm y, hm z, smul_smul, smul_smul, mul_comm,
      sub_self]
  have hker : N.toSubmodule ≤ LinearMap.ker (toEnd k L V x ∘ₗ toEnd k L V ⁅y, z⁆) := fun m hm => by
    show ⁅x, ⁅⁅y, z⁆, m⁆⁆ = 0
    rw [hzero m hm, lie_zero]
  have h2 : N.toSubmodule.mkQ ∘ₗ N.toSubmodule.liftQ _ hker =
      toEnd k L (V ⧸ N) x ∘ₗ toEnd k L (V ⧸ N) ⁅y, z⁆ := by
    apply Submodule.linearMap_qext
    ext m
    rfl
  have h3 := LinearMap.trace_comp_comm' (N.toSubmodule.liftQ _ hker) N.toSubmodule.mkQ
  rw [Submodule.liftQ_mkQ, h2] at h3
  rw [← h3]
  haveI : FiniteDimensional k (V ⧸ N) := inferInstanceAs (FiniteDimensional k (V ⧸ N.toSubmodule))
  have hpos : 0 < Module.finrank k N := Module.finrank_pos
  have hsum := Submodule.finrank_quotient_add_finrank N.toSubmodule
  have hlt : Module.finrank k (V ⧸ N) < n := by
    have : Module.finrank k (V ⧸ N) = Module.finrank k (V ⧸ N.toSubmodule) := rfl
    have h3 : Module.finrank k N = Module.finrank k N.toSubmodule := rfl
    omega
  exact ih _ hlt (V ⧸ N) rfl x y z


theorem solvable_killing {K : Type} [Field K] [CharZero K] {L : Type} [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] [IsSolvable L] (x y z : L) :
    killingForm K L x ⁅y, z⁆ = 0 := by
  let A := AlgebraicClosure K
  have hbc : killingForm A (A ⊗[K] L) ((1 : A) ⊗ₜ x) ((1 : A) ⊗ₜ ⁅y, z⁆) =
      algebraMap K A (killingForm K L x ⁅y, z⁆) := by
    have := LieModule.traceForm_baseChange K L L A
    unfold killingForm
    rw [this, LinearMap.BilinForm.baseChange_tmul, mul_one, Algebra.algebraMap_eq_smul_one]
  have h0 : killingForm A (A ⊗[K] L) ((1 : A) ⊗ₜ x) ((1 : A) ⊗ₜ ⁅y, z⁆) = 0 := by
    have hb : (1 : A) ⊗ₜ[K] ⁅y, z⁆ = ⁅(1 : A) ⊗ₜ[K] y, (1 : A) ⊗ₜ[K] z⁆ := by
      rw [LieAlgebra.ExtendScalars.bracket_tmul, mul_one]
    rw [hb, killingForm_apply_apply]
    exact key_alg _ (A ⊗[K] L) rfl _ _ _
  exact (FaithfulSMul.algebraMap_injective K A) ((hbc.symm.trans h0).trans (map_zero _).symm)


open OMA.S_mo_173667

section S
variable {K L ι : Type} [Field K] [LieRing L] [LieAlgebra K L] [Fintype ι] [DecidableEq ι]

lemma g_eq [FiniteDimensional K L] (T : Module.Basis ι K L) (j m : ι) :
    g T j m = killingForm K L (T m) (T j) := by
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace K T, Matrix.trace]
  unfold g
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag, LinearMap.toMatrix_apply]
  simp only [LinearMap.coe_comp, Function.comp_apply, ad_apply]
  have h1 : ⁅T j, T i⁆ = - ∑ k, C T i j k • T k := by
    rw [← lie_skew]; congr 1; exact (T.sum_repr _).symm
  have h2 : ∀ k, ⁅T m, T k⁆ = -⁅T k, T m⁆ := fun k => (lie_skew _ _).symm
  rw [h1, lie_neg, lie_sum]
  simp only [lie_smul, h2, smul_neg, Finset.sum_neg_distrib, neg_neg, map_sum, map_smul,
    Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul, C]

lemma S_eq [FiniteDimensional K L] (T : Module.Basis ι K L) (i j m : ι) :
    S T i j m = killingForm K L (T m) ⁅T i, T j⁆ := by
  unfold S
  simp_rw [g_eq]
  conv_rhs => rw [← T.sum_repr ⁅T i, T j⁆]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, smul_eq_mul, C]

lemma S_zero_iff [FiniteDimensional K L] (T : Module.Basis ι K L) :
    (∀ i j m, S T i j m = 0) ↔ ∀ a b c : L, killingForm K L a ⁅b, c⁆ = 0 := by
  constructor
  · intro h a b c
    simp_rw [S_eq] at h
    rw [← T.sum_repr a, ← T.sum_repr b, ← T.sum_repr c]
    simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, map_smul, LinearMap.sum_apply,
      Finset.sum_apply, LinearMap.smul_apply, h, smul_zero, Finset.sum_const_zero]
  · exact fun h i j m => (S_eq T i j m).trans (h _ _ _)

end S

end MO173667

theorem OMA.solution : type_of% @OMA.S_mo_173667.main := by
  intro K _ _ L _ _ _ _ ι _ T
  classical
  rw [MO173667.S_zero_iff]
  constructor
  · intro h
    apply LieAlgebra.isSolvable_of_killingForm_apply_lie_eq_zero (R := K)
    intro x y hy
    have hy' : y ∈ LieSubmodule.toSubmodule
        (⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ : LieSubmodule K L L) := hy
    rw [LieSubmodule.lieIdeal_oper_eq_linear_span'] at hy'
    refine (Submodule.span_le.mpr ?_ : _ ≤ LinearMap.ker (LieModule.traceForm K L L x)) hy'
    rintro _ ⟨a, -, b, -, rfl⟩
    exact h x a b
  · exact fun _ a b c => MO173667.solvable_killing a b c
