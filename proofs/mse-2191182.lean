import OMAStatements.S_mse_2191182
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2191182.main := by
  intro f hf hpos
  have hdf : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hbdd : BddBelow (Set.range (deriv f)) := by
    by_contra hnb
    rw [Real.sInf_of_not_bddBelow hnb] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = sInf (Set.range (deriv f)) := ⟨_, rfl⟩
  rw [← hδ] at hpos
  have hle : ∀ x, δ ≤ deriv f x := fun x => by rw [hδ]; exact csInf_le hbdd ⟨x, rfl⟩
  have hδ0 : δ ≠ 0 := hpos.ne'
  have hq : 0 ≤ |f 0| / δ := div_nonneg (abs_nonneg _) hpos.le
  have h1 := mul_sub_le_image_sub_of_le_deriv hdf hle (show (0 : ℝ) ≤ |f 0| / δ + 1 by linarith)
  have h2 := mul_sub_le_image_sub_of_le_deriv hdf hle (show -(|f 0| / δ + 1) ≤ 0 by linarith)
  have hk : δ * (|f 0| / δ) = |f 0| := by field_simp
  have hab : f 0 ≤ |f 0| := le_abs_self _
  have hab' : -f 0 ≤ |f 0| := neg_le_abs _
  have hfx1 : 0 ≤ f (|f 0| / δ + 1) := by nlinarith
  have hfx2 : f (-(|f 0| / δ + 1)) ≤ 0 := by nlinarith
  obtain ⟨c, -, hc⟩ := intermediate_value_Icc (show -(|f 0| / δ + 1) ≤ |f 0| / δ + 1 by linarith)
    hdf.continuous.continuousOn ⟨hfx2, hfx1⟩
  exact ⟨c, hc⟩
