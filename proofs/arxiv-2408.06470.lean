import OMAStatements.S_arxiv_2408_06470

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_06470.main := by
  intro X _ _ _ _ Xh _ K Kh S _ _ _ _ _ hKS f fh ell u uh q alpha L
    huK huhKh huhS hq halpha _ hvi_h hcoerc hLpos hLip
  dsimp only
  set q' : ℝ := q / (q - 1)
  set Rh : ℝ := max ‖u‖ ‖uh‖
  set C : ℝ := (1 / q') * (2 / (q * alpha)) ^ (1 / (q - 1)) * L Rh ^ q'
  have hq1 : 0 < q - 1 := by linarith
  have hq0 : 0 < q := by linarith
  have hq'0 : 0 < q' := div_pos hq0 hq1
  have hqa0 : 0 < q * alpha := mul_pos hq0 halpha
  have hRh0 : 0 ≤ Rh := le_trans (norm_nonneg u) (le_max_left _ _)
  have hLRh0 : 0 < L Rh := hLpos Rh hRh0
  have hhc : q.HolderConjugate q' := by
    rw [Real.holderConjugate_iff]
    refine ⟨hq, ?_⟩
    dsimp only [q']
    field_simp
    ring
  have hbound : ∀ vh ∈ Kh,
      alpha / 2 * ‖u - uh‖ ^ q - (f u - ell) (u - uh) ≤
        (f u - ell) (vh - u) + (f uh - fh uh) (uh - vh) + C * ‖vh - u‖ ^ q' := by
    intro vh hvh
    have hc := hcoerc u (hKS huK) uh huhS
    have hvh_ineq := hvi_h vh hvh
    have hsplit : (f u - f uh) (u - uh) = (f u - f uh) (u - vh) + (f u - f uh) (vh - uh) := by
      have : u - uh = (u - vh) + (vh - uh) := by abel
      rw [this, map_add]
    have hident : (f u - ell) (u - uh) + (f u - ell) (vh - u) + (f uh - fh uh) (uh - vh) =
        (f u - f uh) (vh - uh) + (fh uh (vh - uh) - ell (vh - uh)) := by
      have h1 : (f u - ell) (u - uh) + (f u - ell) (vh - u) = (f u - ell) (vh - uh) := by
        rw [← map_add]
        have : (u - uh) + (vh - u) = vh - uh := by abel
        rw [this]
      have h2 : (f uh - fh uh) (uh - vh) = -((f uh - fh uh) (vh - uh)) := by
        rw [← map_neg]
        congr 1
        abel
      rw [h1, h2]
      simp only [ContinuousLinearMap.sub_apply]
      ring
    have hlip_u : ‖f u - f uh‖ ≤ L Rh * ‖u - uh‖ :=
      hLip Rh u (hKS huK) uh huhS (le_max_left _ _) (le_max_right _ _)
    have hterm : (f u - f uh) (u - vh) ≤ L Rh * ‖u - uh‖ * ‖vh - u‖ := by
      calc
        (f u - f uh) (u - vh) ≤ |(f u - f uh) (u - vh)| := le_abs_self _
        _ = ‖(f u - f uh) (u - vh)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖f u - f uh‖ * ‖u - vh‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (L Rh * ‖u - uh‖) * ‖u - vh‖ := mul_le_mul_of_nonneg_right hlip_u (norm_nonneg _)
        _ = L Rh * ‖u - uh‖ * ‖vh - u‖ := by rw [norm_sub_rev u vh]
    set a : ℝ := (q * alpha / 2) ^ (1 / q) * ‖u - uh‖
    set b : ℝ := (2 / (q * alpha)) ^ (1 / q) * L Rh * ‖vh - u‖
    have ha0 : 0 ≤ a := mul_nonneg (Real.rpow_nonneg (by positivity) _) (norm_nonneg _)
    have hb0 : 0 ≤ b := mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) hLRh0.le) (norm_nonneg _)
    have hab : a * b = L Rh * ‖u - uh‖ * ‖vh - u‖ := by
      have hprod : (q * alpha / 2) ^ (1 / q) * (2 / (q * alpha)) ^ (1 / q) = 1 := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        have : q * alpha / 2 * (2 / (q * alpha)) = 1 := by field_simp
        rw [this, Real.one_rpow]
      calc
        a * b = ((q * alpha / 2) ^ (1 / q) * (2 / (q * alpha)) ^ (1 / q)) *
            (L Rh * ‖u - uh‖ * ‖vh - u‖) := by ring
        _ = L Rh * ‖u - uh‖ * ‖vh - u‖ := by rw [hprod, one_mul]
    have ha_pow : a ^ q / q = alpha / 2 * ‖u - uh‖ ^ q := by
      dsimp only [a]
      rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (norm_nonneg _),
        ← Real.rpow_mul (by positivity)]
      have : (1 / q) * q = 1 := one_div_mul_cancel hq0.ne'
      rw [this, Real.rpow_one]
      field_simp
    have hb_pow : b ^ q' / q' = C * ‖vh - u‖ ^ q' := by
      dsimp only [b, C]
      rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (by positivity) _) hLRh0.le) (norm_nonneg _),
        Real.mul_rpow (Real.rpow_nonneg (by positivity) _) hLRh0.le,
        ← Real.rpow_mul (by positivity)]
      have : (1 / q) * q' = 1 / (q - 1) := by
        dsimp only [q']
        field_simp
      rw [this]
      ring
    have hyoung : L Rh * ‖u - uh‖ * ‖vh - u‖ ≤ alpha / 2 * ‖u - uh‖ ^ q + C * ‖vh - u‖ ^ q' := by
      rw [← hab, ← ha_pow, ← hb_pow]
      exact Real.young_inequality_of_nonneg ha0 hb0 hhc
    linarith
  have hne : ((fun vh : X => (f u - ell) (vh - u) +
      (f uh - fh uh) (uh - vh) + C * ‖vh - u‖ ^ q') '' Kh).Nonempty :=
    ⟨_, ⟨uh, huhKh, rfl⟩⟩
  have hinf : alpha / 2 * ‖u - uh‖ ^ q - (f u - ell) (u - uh) ≤
      sInf ((fun vh : X => (f u - ell) (vh - u) +
        (f uh - fh uh) (uh - vh) + C * ‖vh - u‖ ^ q') '' Kh) := by
    refine le_csInf hne ?_
    rintro _ ⟨vh, hvh, rfl⟩
    exact hbound vh hvh
  linarith
