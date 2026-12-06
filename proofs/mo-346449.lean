import OMAStatements.S_mo_346449

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_346449.main := by
  intro m n hm hn _ A B hA _ htr
  let hS := OMA.S_mo_346449.schurHermitian hA B
  have hsum : (B * A⁻¹ * Bᵀ).trace = ∑ i : Fin m, hS.eigenvalues i :=
    hS.trace_eq_sum_eigenvalues
  have hle : ∀ i : Fin m, OMA.S_mo_346449.leastEigenvalue hm hS ≤ hS.eigenvalues i := by
    intro i
    unfold OMA.S_mo_346449.leastEigenvalue
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hmul : (m : ℝ) * OMA.S_mo_346449.leastEigenvalue hm hS ≤ (B * A⁻¹ * Bᵀ).trace := by
    calc (m : ℝ) * OMA.S_mo_346449.leastEigenvalue hm hS
      _ = ∑ _i : Fin m, OMA.S_mo_346449.leastEigenvalue hm hS := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i : Fin m, hS.eigenvalues i := Finset.sum_le_sum fun i _ => hle i
      _ = (B * A⁻¹ * Bᵀ).trace := hsum.symm
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmean : OMA.S_mo_346449.leastEigenvalue hm hS ≤ (B * A⁻¹ * Bᵀ).trace / m :=
    (le_div_iff₀ hm0).mpr (by linarith)
  exact hmean.trans htr
