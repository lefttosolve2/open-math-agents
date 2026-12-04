import OMAStatements.S_mo_240052
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_240052.main := by
  intro H _ _ _ b lam T hT psi hc hp f hf
  have hpos : ∀ n : ℕ, 0 < ∫ t in (0 : ℝ)..T, psi t * Real.exp (-lam n * (T - t)) := by
    intro n
    apply intervalIntegral.intervalIntegral_pos_of_pos_on _ _ hT
    · exact (hc.mul (by fun_prop)).intervalIntegrable 0 T
    · intro t ht
      exact mul_pos (hp t ⟨ht.1.le, ht.2.le⟩) (Real.exp_pos _)
  have hz : ∀ n : ℕ, inner ℝ (b n) f = 0 := by
    intro n
    have h := hf n
    rw [inner_smul_right] at h
    rw [real_inner_comm]
    exact (mul_eq_zero.mp h).resolve_left (hpos n).ne'
  have hr : b.repr f = 0 := by
    ext n
    rw [b.repr_apply_apply, hz n]
    simp
  exact b.repr.map_eq_zero_iff.mp hr
