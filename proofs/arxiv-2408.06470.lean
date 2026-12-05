import OMAStatements.S_arxiv_2408_06470
import Mathlib

/-!
By `le_csInf` it suffices to bound the error by the sum of terms at each discrete vh in Kh.
Strong monotonicity, an exact linear identity, the discrete inequality at vh and the Lipschitz
bound give alpha * a ^ q ≤ T1 + T2 + T3 + L Rh * a * b; Young's inequality with weight
t = (q * alpha / 2) ^ (1 / q) absorbs half of the left side.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_06470.main := by
  intro X _ _ _ _ _ _ K Kh S _ _ _ _ _ hKS f fh ell u uh q alpha L hu huh huhS hq halpha _
    hVIh hmono hLpos hLip q' Rh C
  have hne : ((fun vh : X => (f u - ell) (vh - u) + (f uh - fh uh) (uh - vh) +
      C * ‖vh - u‖ ^ q') '' Kh).Nonempty := ⟨_, uh, huh, rfl⟩
  rw [← sub_le_iff_le_add']
  apply le_csInf hne
  rintro _ ⟨vh, hvh, rfl⟩
  show alpha / 2 * ‖u - uh‖ ^ q - (f u - ell) (u - uh) ≤
    (f u - ell) (vh - u) + (f uh - fh uh) (uh - vh) + C * ‖vh - u‖ ^ q'
  have hq0 : 0 < q := by linarith
  have hq0' : q ≠ 0 := hq0.ne'
  have hq1 : q - 1 ≠ 0 := by linarith
  have hmono' := hmono u (hKS hu) uh huhS
  have hd := hVIh vh hvh
  have hRh : 0 ≤ Rh := le_trans (norm_nonneg u) (le_max_left _ _)
  have hLip' : ‖f u - f uh‖ ≤ L Rh * ‖u - uh‖ :=
    hLip Rh u (hKS hu) uh huhS (le_max_left _ _) (le_max_right _ _)
  have hLh : 0 < L Rh := hLpos Rh hRh
  have hop : (f u - f uh) (u - vh) ≤ ‖f u - f uh‖ * ‖u - vh‖ :=
    le_trans (le_abs_self _) (by rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _)
  have hprod : (f u - f uh) (u - vh) ≤ L Rh * ‖u - uh‖ * ‖vh - u‖ := by
    rw [norm_sub_rev u vh] at hop
    exact le_trans hop (mul_le_mul_of_nonneg_right hLip' (norm_nonneg _))
  have hid : (f u - f uh) (u - uh) = (f u - ell) (u - uh) + (f u - ell) (vh - u) +
      (f uh - fh uh) (uh - vh) + (f u - f uh) (u - vh) +
      (ell (vh - uh) - fh uh (vh - uh)) := by
    simp only [map_sub, sub_apply]
    ring
  -- Young's inequality
  have hc : 0 < q * alpha / 2 := div_pos (mul_pos hq0 halpha) two_pos
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = (q * alpha / 2) ^ (1 / q) := ⟨_, rfl⟩
  have ht : 0 < t := by rw [ht_def]; exact Real.rpow_pos_of_pos hc _
  have ha : 0 ≤ ‖u - uh‖ := norm_nonneg _
  have hb : 0 ≤ ‖vh - u‖ := norm_nonneg _
  have hpq : q.HolderConjugate q' := (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  have hq'pos : 0 < q' := div_pos hq0 (by linarith)
  have hy := Real.young_inequality_of_nonneg (mul_nonneg ht.le ha)
    (div_nonneg (mul_nonneg hLh.le hb) ht.le) hpq
  have h1 : (t * ‖u - uh‖) * (L Rh * ‖vh - u‖ / t) = L Rh * ‖u - uh‖ * ‖vh - u‖ := by
    linear_combination (L Rh * ‖u - uh‖ * ‖vh - u‖) * mul_inv_cancel₀ ht.ne'
  have htq : t ^ q = q * alpha / 2 := by
    rw [ht_def, ← Real.rpow_mul hc.le, one_div_mul_cancel hq0', Real.rpow_one]
  have h2 : (t * ‖u - uh‖) ^ q / q = alpha / 2 * ‖u - uh‖ ^ q := by
    rw [Real.mul_rpow ht.le ha, htq]
    linear_combination (alpha / 2 * ‖u - uh‖ ^ q) * mul_inv_cancel₀ hq0'
  have hexp : 1 / q * q' = 1 / (q - 1) := by
    show 1 / q * (q / (q - 1)) = 1 / (q - 1)
    linear_combination (q - 1)⁻¹ * mul_inv_cancel₀ hq0'
  have htq' : t ^ q' = (q * alpha / 2) ^ (1 / (q - 1)) := by
    rw [ht_def, ← Real.rpow_mul hc.le, hexp]
  have hP : 0 < (q * alpha / 2) ^ (1 / (q - 1)) := Real.rpow_pos_of_pos hc _
  have hinv : (2 / (q * alpha)) ^ (1 / (q - 1)) = ((q * alpha / 2) ^ (1 / (q - 1)))⁻¹ := by
    rw [← inv_div, Real.inv_rpow hc.le]
  have hC : C = (1 / q') * (2 / (q * alpha)) ^ (1 / (q - 1)) * L Rh ^ q' := rfl
  have h3 : (L Rh * ‖vh - u‖ / t) ^ q' / q' = C * ‖vh - u‖ ^ q' := by
    rw [Real.div_rpow (mul_nonneg hLh.le hb) ht.le, Real.mul_rpow hLh.le hb, htq', hC, hinv]
    ring
  have hyoung : L Rh * ‖u - uh‖ * ‖vh - u‖ ≤ alpha / 2 * ‖u - uh‖ ^ q + C * ‖vh - u‖ ^ q' := by
    rw [← h1, ← h2, ← h3]
    exact hy
  linarith
