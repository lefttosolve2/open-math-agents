import OMAStatements.S_mo_368264
import Mathlib

/-!
Take `f = X³ + X = X (X² + 1)` with roots `i, -i, 0`, so `L = ℚ(i) ≠ ℚ`, and `P = X₁`: then `t = i` generates
`L`, while the value `t^σ = x_{σ(1)}` is the same for the identity and for the transposition of the two other
indices.
-/

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_368264.main := by
  have e0 : (![Complex.I, -Complex.I, 0] : Fin 3 → ℂ) 0 = Complex.I := rfl
  have e1 : (![Complex.I, -Complex.I, 0] : Fin 3 → ℂ) 1 = -Complex.I := rfl
  have e2 : (![Complex.I, -Complex.I, 0] : Fin 3 → ℂ) 2 = 0 := rfl
  refine ⟨3, X ^ 3 + X, ![Complex.I, -Complex.I, 0], by norm_num, ?_, ?_, ?_, MvPolynomial.X 0, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp [Complex.ext_iff] at h; try norm_num at h)
  · have hI : (C Complex.I : ℂ[X]) ^ 2 = -1 := by
      rw [← C_pow, Complex.I_sq]; simp
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Fin.prod_univ_three]
    rw [e0, e1, e2, C_neg, C_0]
    linear_combination X * hI
  · intro h
    have hmem : Complex.I ∈ IntermediateField.adjoin ℚ (Set.range ![Complex.I, -Complex.I, 0]) :=
      IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩
    rw [h, IntermediateField.mem_bot] at hmem
    obtain ⟨q, hq⟩ := hmem
    have := congrArg Complex.im hq
    simp at this
  · unfold OMA.S_mo_368264.IsResolvent
    rw [MvPolynomial.aeval_X, e0]
    have hI : Complex.I ∈ IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ) :=
      IntermediateField.subset_adjoin _ _ rfl
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy]
      exact IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hI
      · exact neg_mem hI
      · exact zero_mem _
  · intro hinj
    have key : OMA.S_mo_368264.conjValue ![Complex.I, -Complex.I, 0] (MvPolynomial.X 0) 1 =
        OMA.S_mo_368264.conjValue ![Complex.I, -Complex.I, 0] (MvPolynomial.X 0) (Equiv.swap 1 2) := by
      simp [OMA.S_mo_368264.conjValue, Equiv.swap_apply_of_ne_of_ne]
    exact absurd (hinj key) (by decide)
