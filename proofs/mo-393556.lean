import OMAStatements.S_mo_393556
import Mathlib

private lemma disk_image (w : ℂ) : (∃ z : ℂ, z.re ≤ 0 ∧ Complex.exp z = w) ↔ w ≠ 0 ∧ ‖w‖ ≤ 1 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨Complex.exp_ne_zero z, by simpa [Complex.norm_exp] using (Real.exp_le_exp.mpr hz)⟩
  · rintro ⟨hw, hn⟩
    exact ⟨Complex.log w, by rw [Complex.log_re]; exact Real.log_nonpos (norm_nonneg _) hn, Complex.exp_log hw⟩

theorem OMA.solution : type_of% @OMA.S_mo_393556.main := by
  refine ⟨disk_image, ?_⟩
  intro z n
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
