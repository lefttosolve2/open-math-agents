import OMAStatements.S_mo_346449

open Matrix OMA.S_mo_346449

theorem OMA.solution : type_of% @OMA.S_mo_346449.main := by
  intro m n hm hn _ A B hA _ h
  let S := B * A⁻¹ * Bᵀ
  let hS := schurHermitian hA B
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have h₁ : ∀ i, leastEigenvalue hm hS ≤ hS.eigenvalues i := by
    intro i
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have h₂ : (m : ℝ) * leastEigenvalue hm hS ≤ S.trace := by
    rw [Matrix.IsHermitian.trace_eq_sum_eigenvalues hS]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h₁ i)
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  exact ((le_div_iff₀ hp).2 (by simpa [mul_comm] using h₂)).trans h
