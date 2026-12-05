import OMAStatements.S_mo_259798
import Mathlib

open scoped ComplexOrder Matrix

theorem OMA.solution : type_of% @OMA.S_mo_259798.main := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : OMA.S_mo_259798.A →ₗ[ℂ] ℂ, ∀ a, ψ a = a 0 0 :=
    ⟨{ toFun := fun a => a 0 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
      fun _ => rfl⟩
  have hstar1 : star (!![1, 0; 0, 0] : OMA.S_mo_259798.A) = !![1, 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
  have hstar2 : star (!![0, 0; 0, 1] : OMA.S_mo_259798.A) = !![0, 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
  have hstarv : star (!![0, 0; 1, 0] : OMA.S_mo_259798.A) = !![0, 1; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
  have hstarp : star (!![1/2, 1/2; 1/2, 1/2] : OMA.S_mo_259798.A) = !![1/2, 1/2; 1/2, 1/2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
  have hmul1 : (!![1, 0; 0, 0] : OMA.S_mo_259798.A) * !![1, 0; 0, 0] = !![1, 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hmul2 : (!![0, 0; 0, 1] : OMA.S_mo_259798.A) * !![0, 0; 0, 1] = !![0, 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hmulp : (!![1/2, 1/2; 1/2, 1/2] : OMA.S_mo_259798.A) * !![1/2, 1/2; 1/2, 1/2]
      = !![1/2, 1/2; 1/2, 1/2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hv1 : (!![0, 1; 0, 0] : OMA.S_mo_259798.A) * !![0, 0; 1, 0] = !![1, 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hv2 : (!![0, 0; 1, 0] : OMA.S_mo_259798.A) * !![0, 1; 0, 0] = !![0, 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨ψ, ?_, ?_, ?_, ?_⟩
  · simp [hψ]
  · intro n X
    have key : (star X * X).map ψ
        = (Matrix.of fun (kl : Fin n × Fin 2) (i : Fin n) => X kl.1 i kl.2 0)ᴴ
          * (Matrix.of fun (kl : Fin n × Fin 2) (i : Fin n) => X kl.1 i kl.2 0) := by
      ext i j
      simp [Matrix.mul_apply, hψ, Fintype.sum_prod_type, Matrix.sum_apply, Matrix.star_apply]
    rw [key]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  · refine ⟨⟨!![1/2, 1/2; 1/2, 1/2], hstarp, hmulp⟩, ?_⟩
    simp only [hψ]
    norm_num
  · rintro ⟨r, h1, h2, h3⟩
    have e := h1 ⟨!![1, 0; 0, 0], hstar1, hmul1⟩ ⟨!![0, 0; 0, 1], hstar2, hmul2⟩
      ⟨!![0, 0; 1, 0], by rw [hstarv]; exact hv1, by rw [hstarv]; exact hv2⟩
    have e1 := h3 ⟨!![1, 0; 0, 0], hstar1, hmul1⟩ (by simp [hψ])
    have e2 := h2 ⟨!![0, 0; 0, 1], hstar2, hmul2⟩ (by simp [hψ])
    omega
