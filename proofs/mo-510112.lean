import OMAStatements.S_mo_510112
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_510112.main := by
  intro K V _ _ _ _ A x observe h i
  have hmon : A.charpoly.Monic := LinearMap.charpoly_monic A
  have hdeg : A.charpoly.natDegree = Module.finrank K V := LinearMap.charpoly_natDegree A
  have hCH : Polynomial.aeval A A.charpoly = 0 := LinearMap.aeval_self_charpoly A
  have key : A ^ i = Polynomial.aeval A ((Polynomial.X ^ i) %ₘ A.charpoly) := by
    have e := Polynomial.modByMonic_add_div (Polynomial.X ^ i) A.charpoly
    have e2 : Polynomial.aeval A ((Polynomial.X : Polynomial K) ^ i) = A ^ i := by simp
    have e3 : Polynomial.aeval A ((Polynomial.X : Polynomial K) ^ i) =
        Polynomial.aeval A ((Polynomial.X ^ i) %ₘ A.charpoly) := by
      conv_lhs => rw [← e]
      rw [map_add, map_mul, hCH, zero_mul, add_zero]
    rw [← e2, e3]
  rw [key]
  by_cases hn : Module.finrank K V = 0
  · have : Subsingleton V := Module.finrank_zero_iff.mp hn
    rw [Subsingleton.elim ((Polynomial.aeval A ((Polynomial.X ^ i) %ₘ A.charpoly)) x) 0,
      map_zero]
  · have hne1 : A.charpoly ≠ 1 := by
      intro h1
      rw [h1, Polynomial.natDegree_one] at hdeg
      omega
    have hlt : ((Polynomial.X ^ i) %ₘ A.charpoly).natDegree < Module.finrank K V := by
      rw [← hdeg]
      exact Polynomial.natDegree_modByMonic_lt _ hmon hne1
    have sumapp : ∀ (s : Finset ℕ) (f : ℕ → V →ₗ[K] V), (∑ j ∈ s, f j) x = ∑ j ∈ s, f j x := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, LinearMap.add_apply, ih]
    rw [Polynomial.aeval_eq_sum_range' hlt, sumapp, map_sum]
    apply Finset.sum_eq_zero
    intro j hj
    rw [LinearMap.smul_apply, map_smul, h j (Finset.mem_range.mp hj), smul_zero]
