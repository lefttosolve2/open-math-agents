import OMAStatements.S_mo_361022

open Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361022.main) := fun h => by
  let P : ℂ[X] := X ^ 2 - C 2⁻¹ * X + C 4⁻¹
  have hd : P.natDegree = 2 := by dsimp [P]; compute_degree!
  have hr (w : ℂ) (hw : P.IsRoot w) : ‖w‖ = 2⁻¹ := by
    have h1 : w ^ 2 - 2⁻¹ * w + 4⁻¹ = 0 := by simpa [P, IsRoot] using hw
    have h3 : ‖w‖ ^ 3 = 2⁻¹ ^ 3 := by
      rw [← norm_pow, show w ^ 3 = -8⁻¹ by linear_combination (w + 2⁻¹) * h1]; norm_num
    exact (pow_left_inj₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 h3
  have key := h P 2⁻¹ (fun e => by simp [e] at hd) (by norm_num) (by norm_num) hr 1 (by simp)
  simp [OMA.S_mo_361022.conjRecip, hd, Finset.sum_range_succ, map_ofNat, P] at key
  norm_num at key
