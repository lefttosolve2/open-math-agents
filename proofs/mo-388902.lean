import OMAStatements.S_mo_388902
import Mathlib

namespace OMA.P388902

theorem der (a b c d z : ℂ) (h : a * d - b * c = 1) (hz : c * z + d ≠ 0) :
    deriv (fun x : ℂ => (a * x + b) / (c * x + d)) z = 1 / (c * z + d) ^ 2 := by
  have h1 : HasDerivAt (fun x : ℂ => a * x + b) a z := by
    simpa using ((hasDerivAt_id z).const_mul a).add_const b
  have h2 : HasDerivAt (fun x : ℂ => c * x + d) c z := by
    simpa using ((hasDerivAt_id z).const_mul c).add_const d
  have h3 : HasDerivAt (fun x : ℂ => (a * x + b) / (c * x + d))
      ((a * (c * z + d) - (a * z + b) * c) / (c * z + d) ^ 2) z := h1.div h2 hz
  rw [h3.deriv]
  congr 1
  linear_combination h

theorem nrm (u : ℂ) (hu : u ≠ 0) : ‖(1 / u ^ 2) ^ (1 / 2 : ℂ)‖ = 1 / ‖u‖ := by
  have hne : (1 / u ^ 2) ≠ 0 := by simpa using hu
  rw [Complex.norm_cpow_of_ne_zero hne]
  simp only [one_div, norm_inv, norm_pow, Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im,
    Complex.one_im]
  norm_num
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  rw [← Real.rpow_natCast, ← Real.rpow_neg hpos.le, ← Real.rpow_mul hpos.le]
  norm_num [Real.rpow_neg_one]

theorem key (a b c d z w : ℂ) (h : a * d - b * c = 1) (hz : c * z + d ≠ 0) (hw : c * w + d ≠ 0) :
    ‖(a * z + b) / (c * z + d) - (a * w + b) / (c * w + d)‖ =
      ‖z - w‖ *
        ‖(deriv (fun x : ℂ => (a * x + b) / (c * x + d)) z) ^ (1 / 2 : ℂ)‖ *
        ‖(deriv (fun x : ℂ => (a * x + b) / (c * x + d)) w) ^ (1 / 2 : ℂ)‖ := by
  rw [der a b c d z h hz, der a b c d w h hw, nrm _ hz, nrm _ hw]
  have : (a * z + b) / (c * z + d) - (a * w + b) / (c * w + d) = (z - w) / ((c * z + d) * (c * w + d)) := by
    rw [div_sub_div _ _ hz hw]
    congr 1
    linear_combination (z - w) * h
  rw [this, norm_div, norm_mul]
  have h1 : 0 < ‖c * z + d‖ := norm_pos_iff.mpr hz
  have h2 : 0 < ‖c * w + d‖ := norm_pos_iff.mpr hw
  field_simp

end OMA.P388902

theorem OMA.solution : type_of% @OMA.S_mo_388902.main := OMA.P388902.key
