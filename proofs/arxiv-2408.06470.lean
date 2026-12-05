import OMAStatements.S_arxiv_2408_06470
import Mathlib

/-- Young inequality with the explicit constant of the theorem. -/
theorem OMA.young_aux (a b Lc q alpha : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : 0 < Lc)
    (hq : 1 < q) (halpha : 0 < alpha) :
    Lc * a * b ≤ alpha / 2 * a ^ q +
      (1 / (q / (q - 1))) * (2 / (q * alpha)) ^ (1 / (q - 1)) * Lc ^ (q / (q - 1)) *
        b ^ (q / (q - 1)) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hs : 0 < q * alpha / 2 := by positivity
  have hconj : q.HolderConjugate (q / (q - 1)) := Real.HolderConjugate.conjExponent hq
  have hA : 0 ≤ (q * alpha / 2) ^ (1 / q) * a := mul_nonneg (Real.rpow_nonneg hs.le _) ha
  have hB : 0 ≤ (q * alpha / 2) ^ (-(1 / q)) * (Lc * b) :=
    mul_nonneg (Real.rpow_nonneg hs.le _) (mul_nonneg hL.le hb)
  have hY := Real.young_inequality_of_nonneg hA hB hconj
  have h1 : (q * alpha / 2) ^ (1 / q) * a * ((q * alpha / 2) ^ (-(1 / q)) * (Lc * b))
      = Lc * a * b := by
    have h11 : (q * alpha / 2) ^ (1 / q) * (q * alpha / 2) ^ (-(1 / q)) = 1 := by
      rw [← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero]
    calc (q * alpha / 2) ^ (1 / q) * a * ((q * alpha / 2) ^ (-(1 / q)) * (Lc * b))
        = ((q * alpha / 2) ^ (1 / q) * (q * alpha / 2) ^ (-(1 / q))) * (Lc * a * b) := by ring
      _ = Lc * a * b := by rw [h11, one_mul]
  have h2 : ((q * alpha / 2) ^ (1 / q) * a) ^ q / q = alpha / 2 * a ^ q := by
    rw [Real.mul_rpow (Real.rpow_nonneg hs.le _) ha, ← Real.rpow_mul hs.le,
      one_div_mul_cancel hq0.ne', Real.rpow_one]
    field_simp
  have h3 : ((q * alpha / 2) ^ (-(1 / q)) * (Lc * b)) ^ (q / (q - 1)) / (q / (q - 1)) =
      (1 / (q / (q - 1))) * (2 / (q * alpha)) ^ (1 / (q - 1)) * Lc ^ (q / (q - 1)) *
        b ^ (q / (q - 1)) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hs.le _) (mul_nonneg hL.le hb),
      Real.mul_rpow hL.le hb, ← Real.rpow_mul hs.le]
    have e : -(1 / q) * (q / (q - 1)) = -(1 / (q - 1)) := by
      field_simp
    have e2 : (q * alpha / 2)⁻¹ = 2 / (q * alpha) := by
      field_simp
    rw [e, Real.rpow_neg hs.le, ← Real.inv_rpow hs.le, e2]
    ring
  rw [h1, h2, h3] at hY
  exact hY

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_06470.main := by
  intro X _ _ _ hrefl Xh _ K Kh S hKc hKconv hKhc hKhconv hKhX hKS f fh ell u uh q alpha L
    hu huh huhS hq halpha hvi hvih hmono hLpos hLip
  intro q' Rh C
  have hne : ((fun vh : X => (f u - ell) (vh - u) +
      (f uh - fh uh) (uh - vh) + C * ‖vh - u‖ ^ q') '' Kh).Nonempty :=
    ⟨_, uh, huh, rfl⟩
  have key : alpha / 2 * ‖u - uh‖ ^ q - (f u - ell) (u - uh) ≤
      sInf ((fun vh : X => (f u - ell) (vh - u) +
        (f uh - fh uh) (uh - vh) + C * ‖vh - u‖ ^ q') '' Kh) := by
    apply le_csInf hne
    rintro _ ⟨vh, hvh, rfl⟩
    have h1 := hmono u (hKS hu) uh huhS
    have h2 := hvih vh hvh
    have h3 : (f u - f uh) (u - uh) ≤ (f u - ell) (u - uh) + (f u - ell) (vh - u) +
        (f uh - fh uh) (uh - vh) + (f uh - f u) (vh - u) := by
      simp only [ContinuousLinearMap.sub_apply, map_sub] at h2 ⊢
      linarith
    have h4a : (f uh - f u) (vh - u) ≤ ‖f uh - f u‖ * ‖vh - u‖ := by
      have h := (f uh - f u).le_opNorm (vh - u)
      rw [Real.norm_eq_abs] at h
      exact le_trans (le_abs_self _) h
    have hRh : 0 ≤ Rh := le_trans (norm_nonneg u) (le_max_left _ _)
    have h4b := hLip Rh uh huhS u (hKS hu) (le_max_right _ _) (le_max_left _ _)
    have h4 : (f uh - f u) (vh - u) ≤ L Rh * ‖u - uh‖ * ‖vh - u‖ := by
      rw [norm_sub_rev u uh]
      exact le_trans h4a (mul_le_mul_of_nonneg_right h4b (norm_nonneg _))
    have h5 := OMA.young_aux ‖u - uh‖ ‖vh - u‖ (L Rh) q alpha (norm_nonneg _) (norm_nonneg _)
      (hLpos Rh hRh) hq halpha
    have hC : C * ‖vh - u‖ ^ q' = (1 / (q / (q - 1))) * (2 / (q * alpha)) ^ (1 / (q - 1)) *
        L Rh ^ (q / (q - 1)) * ‖vh - u‖ ^ (q / (q - 1)) := rfl
    show alpha / 2 * ‖u - uh‖ ^ q - (f u - ell) (u - uh) ≤
      (f u - ell) (vh - u) + (f uh - fh uh) (uh - vh) + C * ‖vh - u‖ ^ q'
    rw [hC]
    linarith
  linarith
