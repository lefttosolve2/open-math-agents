import OMAStatements.S_arxiv_2408_06470

open NormedSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_06470.main := by
  intro X _ _ _ _ Xh _ K Kh S _ _ _ _ _ hKS f fh ell u uh q alpha L
    huK huhKh huhS hq halpha hvi hvid hmono hLpos hLip
  dsimp only
  set q' := q / (q - 1)
  set Rh := max ‖u‖ ‖uh‖
  set C := (1 / q') * (2 / (q * alpha)) ^ (1 / (q - 1)) * L Rh ^ q'
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hq'0 : 0 < q' := div_pos hq0 hq1
  have hqa : 0 < q * alpha := mul_pos hq0 halpha
  have hRh_nn : 0 ≤ Rh := le_trans (norm_nonneg u) (le_max_left _ _)
  have hLRh_pos : 0 < L Rh := hLpos Rh hRh_nn
  have hpoint : ∀ vh ∈ Kh,
      alpha / 2 * ‖u - uh‖ ^ q - (f u - ell) (u - uh) ≤
        (f u - ell) (vh - u) + (f uh - fh uh) (uh - vh) + C * ‖vh - u‖ ^ q' := by
    intro vh hvh
    have hmon := hmono u (hKS huK) uh huhS
    have hdis := hvid vh hvh
    have hlip := hLip Rh u (hKS huK) uh huhS (le_max_left _ _) (le_max_right _ _)
    have hdecomp : (f u - f uh) (u - uh) =
        (f u - ell) (u - uh) + (ell (vh - uh) - fh uh (vh - uh)) +
        (f uh - fh uh) (uh - vh) + (f u - ell) (vh - u) + (f u - f uh) (u - vh) := by
      have h1 : u - uh = (vh - uh) + (u - vh) := by abel
      have h2 : vh - u = -(u - vh) := by abel
      have h3 : uh - vh = -(vh - uh) := by abel
      simp only [ContinuousLinearMap.sub_apply, map_sub, h2, h3, map_neg]
      ring
    have hcs : (f u - f uh) (u - vh) ≤ L Rh * ‖u - uh‖ * ‖vh - u‖ := by
      calc (f u - f uh) (u - vh)
          ≤ ‖(f u - f uh) (u - vh)‖ := le_abs_self _
        _ ≤ ‖f u - f uh‖ * ‖u - vh‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (L Rh * ‖u - uh‖) * ‖u - vh‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
        _ = L Rh * ‖u - uh‖ * ‖vh - u‖ := by rw [norm_sub_rev u vh]
    have hyoung : L Rh * ‖u - uh‖ * ‖vh - u‖ ≤ alpha / 2 * ‖u - uh‖ ^ q + C * ‖vh - u‖ ^ q' := by
      have hsum : 1 / q + 1 / q' = 1 := by
        dsimp only [q']; field_simp [hq0.ne', hq1.ne']; ring
      let A : ℝ := (q * alpha / 2) * ‖u - uh‖ ^ q
      let B : ℝ := (2 / (q * alpha)) ^ (1 / (q - 1)) * L Rh ^ q' * ‖vh - u‖ ^ q'
      have hA_nn : 0 ≤ A := mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)
      have hB_nn : 0 ≤ B := mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg hLRh_pos.le _)) (Real.rpow_nonneg (norm_nonneg _) _)
      have hgm := Real.geom_mean_le_arith_mean2_weighted (by positivity : 0 ≤ 1 / q)
        (by positivity : 0 ≤ 1 / q') hA_nn hB_nn hsum
      have hAq : A ^ (1 / q) = (q * alpha / 2) ^ (1 / q) * ‖u - uh‖ := by
        dsimp only [A]
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (norm_nonneg _) _),
            ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq0.ne', Real.rpow_one]
      have hBq' : B ^ (1 / q') = (2 / (q * alpha)) ^ (1 / q) * L Rh * ‖vh - u‖ := by
        dsimp only [B]
        have hexp : (1 / (q - 1)) * (1 / q') = 1 / q := by
          dsimp only [q']; field_simp [hq0.ne', hq1.ne']
        rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (by positivity) _)
              (Real.rpow_nonneg hLRh_pos.le _)) (Real.rpow_nonneg (norm_nonneg _) _),
            Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hLRh_pos.le _),
            ← Real.rpow_mul (by positivity), hexp,
            ← Real.rpow_mul hLRh_pos.le, mul_one_div_cancel hq'0.ne', Real.rpow_one,
            ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq'0.ne', Real.rpow_one]
      have hprod1 : (q * alpha / 2) ^ (1 / q) * (2 / (q * alpha)) ^ (1 / q) = 1 := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        have : (q * alpha / 2) * (2 / (q * alpha)) = 1 := by field_simp [hqa.ne']
        rw [this, Real.one_rpow]
      have hlhs : A ^ (1 / q) * B ^ (1 / q') = L Rh * ‖u - uh‖ * ‖vh - u‖ := by
        rw [hAq, hBq']
        calc (q * alpha / 2) ^ (1 / q) * ‖u - uh‖ * ((2 / (q * alpha)) ^ (1 / q) * L Rh * ‖vh - u‖)
            = ((q * alpha / 2) ^ (1 / q) * (2 / (q * alpha)) ^ (1 / q)) * (L Rh * ‖u - uh‖ * ‖vh - u‖) := by ring
          _ = L Rh * ‖u - uh‖ * ‖vh - u‖ := by rw [hprod1, one_mul]
      have hrhs : 1 / q * A + 1 / q' * B = alpha / 2 * ‖u - uh‖ ^ q + C * ‖vh - u‖ ^ q' := by
        dsimp only [A, B, C]
        field_simp [hq0.ne']
      linarith
    linarith
  have hle_inf : alpha / 2 * ‖u - uh‖ ^ q - (f u - ell) (u - uh) ≤
      sInf ((fun vh : X => (f u - ell) (vh - u) + (f uh - fh uh) (uh - vh) + C * ‖vh - u‖ ^ q') '' Kh) := by
    refine le_csInf ⟨_, uh, huhKh, rfl⟩ ?_
    rintro _ ⟨vh, hvh, rfl⟩
    exact hpoint vh hvh
  linarith
