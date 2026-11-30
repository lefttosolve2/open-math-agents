import OMAStatements.S_mo_368264
import Mathlib

namespace OMA.X_mo_368264
open Polynomial Complex

theorem prod_eq (ζ : ℂ) (hζ : ζ ^ 2 = I) :
    ((X ^ 4 + 1 : ℚ[X]).map (algebraMap ℚ ℂ)) =
      ∏ i, (X - C (![ζ, -ζ, I * ζ, -(I * ζ)] i)) := by
  rw [Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_one, map_neg, map_mul]
  have hc : (C ζ) ^ 2 = C I := by rw [← C_pow, hζ]
  have hI : (C I : ℂ[X]) ^ 2 = -1 := by rw [← C_pow, I_sq, C_neg, C_1]
  linear_combination ((C ζ) ^ 2 * X ^ 2 - (C ζ) ^ 4 + 1) * hI + ((C ζ) ^ 2 + C I) * hc

end OMA.X_mo_368264

open OMA.X_mo_368264 Complex Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_368264.main := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq I two_pos
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ; exact I_ne_zero hζ.symm
  set x : Fin 4 → ℂ := ![ζ, -ζ, I * ζ, -(I * ζ)] with hx
  refine ⟨4, X ^ 4 + 1, x, by norm_num, ?_, prod_eq ζ hζ, ?_, MvPolynomial.X 0, ?_, ?_⟩
  · have hc : Function.Injective (![1, -1, I, -I] : Fin 4 → ℂ) := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff] at h ⊢ <;> norm_num at h
    have hx' : x = fun i => (![1, -1, I, -I] : Fin 4 → ℂ) i * ζ := by
      funext i; fin_cases i <;> simp [x]
    rw [hx']
    exact (mul_left_injective₀ hζ0).comp hc
  · intro hbot
    have hmem : ζ ∈ IntermediateField.adjoin ℚ (Set.range x) :=
      IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
    rw [hbot, IntermediateField.mem_bot] at hmem
    obtain ⟨q, hq⟩ := hmem
    have h2 : ((q : ℂ)) ^ 2 = I := by rw [← hζ, ← hq]; simp
    have := congrArg Complex.im h2
    simp [sq] at this
  · show IntermediateField.adjoin ℚ {MvPolynomial.aeval x (MvPolynomial.X 0)} =
      IntermediateField.adjoin ℚ (Set.range x)
    rw [MvPolynomial.aeval_X]
    apply le_antisymm
    · apply IntermediateField.adjoin.mono
      rintro _ rfl
      exact ⟨0, rfl⟩
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      have hz : ζ ∈ IntermediateField.adjoin ℚ {x 0} := IntermediateField.mem_adjoin_simple_self ℚ _
      have hI : I ∈ IntermediateField.adjoin ℚ {x 0} := by
        rw [← hζ]; exact pow_mem hz 2
      fin_cases i
      · exact hz
      · exact neg_mem hz
      · exact mul_mem hI hz
      · exact neg_mem (mul_mem hI hz)
  · intro hinj
    have h := @hinj 1 (Equiv.swap 2 3) (by
      simp [OMA.S_mo_368264.conjValue, MvPolynomial.aeval_X, Function.comp, Equiv.swap_apply_of_ne_of_ne])
    have := congrArg (fun σ : Equiv.Perm (Fin 4) => σ 2) h
    simp at this
