import OMAStatements.S_mse_3041799
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3041799.main := by
  intro R _ a b c h1 h2 h3
  have hba : b * a - a * b = -c := by rw [← h1]; abel
  have hcb : c * b - b * c = -a := by rw [← h2]; abel
  have hac : a * c - c * a = -b := by rw [← h3]; abel
  refine ⟨?_, ?_, ?_⟩
  · have k : (a ^ 2 + b ^ 2 + c ^ 2) * a - a * (a ^ 2 + b ^ 2 + c ^ 2) =
        b * (b * a - a * b) + (b * a - a * b) * b + c * (c * a - a * c) + (c * a - a * c) * c := by
      noncomm_ring
    rw [hba, h3] at k
    have k2 : (a ^ 2 + b ^ 2 + c ^ 2) * a - a * (a ^ 2 + b ^ 2 + c ^ 2) = 0 := by
      rw [k]
      noncomm_ring
    exact sub_eq_zero.mp k2
  · have k : (a ^ 2 + b ^ 2 + c ^ 2) * b - b * (a ^ 2 + b ^ 2 + c ^ 2) =
        a * (a * b - b * a) + (a * b - b * a) * a + c * (c * b - b * c) + (c * b - b * c) * c := by
      noncomm_ring
    rw [h1, hcb] at k
    have k2 : (a ^ 2 + b ^ 2 + c ^ 2) * b - b * (a ^ 2 + b ^ 2 + c ^ 2) = 0 := by
      rw [k]
      noncomm_ring
    exact sub_eq_zero.mp k2
  · have k : (a ^ 2 + b ^ 2 + c ^ 2) * c - c * (a ^ 2 + b ^ 2 + c ^ 2) =
        a * (a * c - c * a) + (a * c - c * a) * a + b * (b * c - c * b) + (b * c - c * b) * b := by
      noncomm_ring
    rw [hac, h2] at k
    have k2 : (a ^ 2 + b ^ 2 + c ^ 2) * c - c * (a ^ 2 + b ^ 2 + c ^ 2) = 0 := by
      rw [k]
      noncomm_ring
    exact sub_eq_zero.mp k2
