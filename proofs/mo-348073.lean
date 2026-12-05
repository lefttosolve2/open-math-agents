import OMAStatements.S_mo_348073

namespace OMA.P_mo_348073

open Matrix

theorem solution : type_of% @OMA.S_mo_348073.main := by
  intro B _
  rintro ⟨f, hinj, hA⟩
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 1]
  have hdet : A.det ≠ 0 := by
    simp [A, Matrix.det_fin_two]
  obtain ⟨c, hc⟩ := hA A hdet
  let e₀ : Fin 2 → ℝ := ![1, 0]
  let e₁ : Fin 2 → ℝ := ![0, 1]
  have he₀ : e₀ ≠ 0 := by
    intro h0
    have := congrFun h0 0
    norm_num [e₀] at this
  have he₁ : e₁ ≠ 0 := by
    intro h0
    have := congrFun h0 1
    norm_num [e₁] at this
  have hAe₁ : A *ᵥ e₁ = e₁ := by
    ext i
    fin_cases i <;> simp [A, e₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hAe₀ : A *ᵥ e₀ = ![2, 0] := by
    ext i
    fin_cases i <;> simp [A, e₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hc0 : c = 0 := by
    have h1 := hc e₁ he₁
    rw [hAe₁] at h1
    have h2 : f e₁ + 0 = f e₁ + c := by simpa using h1
    exact (add_left_cancel h2).symm
  have h2 := hc e₀ he₀
  rw [hc0, add_zero] at h2
  have heq : A *ᵥ e₀ = e₀ := hinj h2
  rw [hAe₀] at heq
  have h00 := congrFun heq 0
  norm_num [e₀] at h00

end OMA.P_mo_348073

theorem OMA.solution : type_of% @OMA.S_mo_348073.main :=
  OMA.P_mo_348073.solution
