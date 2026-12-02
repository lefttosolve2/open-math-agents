import OMAStatements.S_mo_333367
import Mathlib

theorem l4_one_333367 : OMA.S_mo_333367.l4norm 1 (fun _ => 1) = 1 := by
  have ht : ∀ θ : ℝ, OMA.S_mo_333367.trig 1 (fun _ => 1) θ = 1 := by
    intro θ
    simp [OMA.S_mo_333367.trig]
  unfold OMA.S_mo_333367.l4norm
  simp only [ht, norm_one, one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
  rw [div_self (by positivity), Real.one_rpow]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_333367.main) := by
  rintro ⟨c, hc, h⟩
  have := h 1 one_pos (fun _ => 1) (fun _ => Or.inl rfl)
  rw [l4_one_333367] at this
  linarith
