import OMAStatements.S_mo_304189
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_304189.main := by
  intro k _
  constructor
  · rw [eq_top_iff, ← RatFunc.adjoin_X]
    apply IntermediateField.adjoin_simple_le_iff.mpr
    have hF : (RatFunc.X ^ 6 + RatFunc.X ^ 2 : RatFunc k) ∈ IntermediateField.adjoin k
        {(RatFunc.X ^ 6 + RatFunc.X ^ 2 : RatFunc k), (RatFunc.X ^ 3 : RatFunc k)} :=
      IntermediateField.subset_adjoin _ _ (by simp)
    have hG : (RatFunc.X ^ 3 : RatFunc k) ∈ IntermediateField.adjoin k
        {(RatFunc.X ^ 6 + RatFunc.X ^ 2 : RatFunc k), (RatFunc.X ^ 3 : RatFunc k)} :=
      IntermediateField.subset_adjoin _ _ (by simp)
    have h2 : (RatFunc.X ^ 2 : RatFunc k) ∈ IntermediateField.adjoin k
        {(RatFunc.X ^ 6 + RatFunc.X ^ 2 : RatFunc k), (RatFunc.X ^ 3 : RatFunc k)} := by
      convert sub_mem hF (pow_mem hG 2) using 1
      ring
    have e : (RatFunc.X : RatFunc k) = RatFunc.X ^ 3 / RatFunc.X ^ 2 := by
      have hx : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
      field_simp
    convert div_mem hG h2 using 1
  · intro htop
    have hle : Algebra.adjoin k
        {(Polynomial.X ^ 6 + Polynomial.X ^ 2 : Polynomial k), (Polynomial.X ^ 3 : Polynomial k)} ≤
        ({ carrier := {p : Polynomial k | p.coeff 1 = 0}
           mul_mem' := by
             intro p q hp hq
             simp only [Set.mem_ofPred_eq] at hp hq ⊢
             rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ]
             simp [hp, hq]
           one_mem' := by simp [Polynomial.coeff_one]
           add_mem' := by
             intro p q hp hq
             simp only [Set.mem_ofPred_eq] at hp hq ⊢
             rw [Polynomial.coeff_add, hp, hq, add_zero]
           zero_mem' := by simp
           algebraMap_mem' := by
             intro c
             simp [Polynomial.coeff_C] } : Subalgebra k (Polynomial k)) := by
      apply Algebra.adjoin_le
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · show Polynomial.coeff _ 1 = 0
        simp [Polynomial.coeff_X_pow]
      · show Polynomial.coeff _ 1 = 0
        simp [Polynomial.coeff_X_pow]
    have hX : (Polynomial.X : Polynomial k) ∈ Algebra.adjoin k
        {(Polynomial.X ^ 6 + Polynomial.X ^ 2 : Polynomial k), (Polynomial.X ^ 3 : Polynomial k)} := by
      rw [htop]
      exact Algebra.mem_top
    have := hle hX
    change Polynomial.coeff (Polynomial.X : Polynomial k) 1 = 0 at this
    simp at this
