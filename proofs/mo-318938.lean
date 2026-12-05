import OMAStatements.S_mo_318938
import Mathlib

/-! Testing the hypothesis on `Finsupp.single i 1` gives `weight i = dim i`. Then
`weight i = (dim i)⁻¹` means `dim i * dim i = 1`, that is `dim i = 1` for a positive integer. -/

theorem OMA.solution : type_of% @OMA.S_mo_318938.main := by
  intro ι dim weight hd _ h
  have key : ∀ i, weight i = (dim i : ℝ) := by
    intro i
    have h1 := h (Finsupp.single i 1)
    have e1 : (Finsupp.single i (1 : ℝ)).sum (fun i a => weight i * a) = weight i * 1 :=
      Finsupp.sum_single_index (mul_zero _)
    have e2 : (Finsupp.single i (1 : ℝ)).sum (fun i a => (dim i : ℝ) * a) = (dim i : ℝ) * 1 :=
      Finsupp.sum_single_index (mul_zero _)
    rw [e1, e2, mul_one, mul_one] at h1
    exact h1
  refine ⟨key, ⟨fun h2 i => ?_, fun h2 i => ?_⟩⟩
  · have h3 := h2 i
    rw [key i] at h3
    have hpos : (0 : ℝ) < (dim i : ℝ) := Nat.cast_pos.mpr (hd i)
    have h4 : (dim i : ℝ) * (dim i : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
    rw [← h3] at h4
    rcases mul_self_eq_one_iff.mp h4 with h5 | h5
    · exact_mod_cast h5
    · linarith
  · rw [key i, h2 i]
    norm_num
