import OMAStatements.S_arxiv_2408_06470
import Mathlib

namespace OMA.P2408

lemma young (α q M a b : ℝ) (hq : 1 < q) (hα : 0 < α) (hM : 0 ≤ M) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    M * a * b ≤ α / 2 * a ^ q + (1 / (q / (q - 1))) * (2 / (q * α)) ^ (1 / (q - 1)) *
      M ^ (q / (q - 1)) * b ^ (q / (q - 1)) := by
  have hc : q.HolderConjugate (q / (q - 1)) := Real.HolderConjugate.conjExponent hq
  have hq0 : q ≠ 0 := by linarith
  have hq1 : q - 1 ≠ 0 := by linarith
  have hk0 : 0 < q * α / 2 := by positivity
  have hδ0 : 0 < (q * α / 2) ^ (1 / q) := Real.rpow_pos_of_pos hk0 _
  have hy := Real.young_inequality_of_nonneg (mul_nonneg hδ0.le ha)
    (div_nonneg (mul_nonneg hM hb) hδ0.le) hc
  have e1 : (q * α / 2) ^ (1 / q) * a * (M * b / (q * α / 2) ^ (1 / q)) = M * a * b := by
    field_simp
  have e2 : ((q * α / 2) ^ (1 / q) * a) ^ q / q = α / 2 * a ^ q := by
    rw [Real.mul_rpow hδ0.le ha, ← Real.rpow_mul hk0.le, one_div_mul_cancel hq0, Real.rpow_one]
    field_simp
  have e3 : (M * b / (q * α / 2) ^ (1 / q)) ^ (q / (q - 1)) / (q / (q - 1)) =
      (1 / (q / (q - 1))) * (2 / (q * α)) ^ (1 / (q - 1)) * M ^ (q / (q - 1)) *
        b ^ (q / (q - 1)) := by
    rw [Real.div_rpow (mul_nonneg hM hb) hδ0.le, Real.mul_rpow hM hb, ← Real.rpow_mul hk0.le]
    have h1 : 1 / q * (q / (q - 1)) = 1 / (q - 1) := by
      field_simp
    have h2 : (2 / (q * α)) ^ (1 / (q - 1)) = ((q * α / 2) ^ (1 / (q - 1)))⁻¹ := by
      rw [show 2 / (q * α) = (q * α / 2)⁻¹ by field_simp, Real.inv_rpow hk0.le]
    have h3 : 0 < (q * α / 2) ^ (1 / (q - 1)) := Real.rpow_pos_of_pos hk0 _
    rw [h1, h2]
    field_simp
  rw [e1, e2, e3] at hy
  exact hy

end OMA.P2408

open NormedSpace in
theorem OMA.solution : type_of% @OMA.S_arxiv_2408_06470.main := by
  intro X _ _ _ hrefl Xh _ K Kh S hK hKc hKh hKhc hKhX hKS f fh ell u uh q alpha L hu huh huhS
    hq halpha hcont hdisc hmono hLpos hlip
  intro q' Rh C
  have hRh : 0 ≤ Rh := le_max_of_le_left (norm_nonneg _)
  have hM : 0 < L Rh := hLpos Rh hRh
  have hlipu : ‖f u - f uh‖ ≤ L Rh * ‖u - uh‖ :=
    hlip Rh u (hKS hu) uh huhS (le_max_left _ _) (le_max_right _ _)
  have hmon := hmono u (hKS hu) uh huhS
  have key : ∀ vh ∈ Kh, alpha / 2 * ‖u - uh‖ ^ q - (f u - ell) (u - uh) ≤
      (f u - ell) (vh - u) + (f uh - fh uh) (uh - vh) + C * ‖vh - u‖ ^ q' := by
    intro vh hvh
    have hd := hdisc vh hvh
    have hop : (f u - f uh) (u - vh) ≤ L Rh * ‖u - uh‖ * ‖vh - u‖ := by
      calc (f u - f uh) (u - vh) ≤ ‖(f u - f uh) (u - vh)‖ := by
            rw [Real.norm_eq_abs]
            exact le_abs_self _
        _ ≤ ‖f u - f uh‖ * ‖u - vh‖ := (f u - f uh).le_opNorm _
        _ ≤ L Rh * ‖u - uh‖ * ‖vh - u‖ := by
            rw [norm_sub_rev u vh]
            gcongr
    have hy := OMA.P2408.young alpha q (L Rh) ‖u - uh‖ ‖vh - u‖ hq halpha hM.le (norm_nonneg _)
      (norm_nonneg _)
    have lin : (f u - f uh) (u - uh) = (f u - ell) (u - uh) + (f u - ell) (vh - u) +
        (ell - f uh) (vh - uh) + (f u - f uh) (u - vh) := by
      simp only [ContinuousLinearMap.sub_apply, map_sub]
      ring
    have lin2 : (ell - f uh) (vh - uh) ≤ (f uh - fh uh) (uh - vh) := by
      simp only [ContinuousLinearMap.sub_apply, map_sub] at hd ⊢
      linarith
    have hCb : C * ‖vh - u‖ ^ q' = (1 / (q / (q - 1))) * (2 / (q * alpha)) ^ (1 / (q - 1)) *
        L Rh ^ (q / (q - 1)) * ‖vh - u‖ ^ (q / (q - 1)) := rfl
    linarith
  have hne : ((fun vh : X => (f u - ell) (vh - u) + (f uh - fh uh) (uh - vh) +
      C * ‖vh - u‖ ^ q') '' Kh).Nonempty := ⟨_, uh, huh, rfl⟩
  have := le_csInf hne (by
    rintro _ ⟨vh, hvh, rfl⟩
    exact key vh hvh)
  linarith
