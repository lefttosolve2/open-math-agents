import OMAStatements.S_mo_240052

namespace OMA.P_mo_240052

open MeasureTheory Set InnerProductSpace

theorem solution : type_of% @OMA.S_mo_240052.main := by
  intro H _ _ _ b lam T hT psi hc hp f hf
  have hcoeff_pos : ∀ n : ℕ, 0 < ∫ t in (0 : ℝ)..T, psi t * Real.exp (-lam n * (T - t)) := by
    intro n
    let g : ℝ → ℝ := fun t => psi t * Real.exp (-lam n * (T - t))
    have hg_cont : Continuous g := by fun_prop
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hT.le⟩ hg_cont.continuousOn
    have hm_pos : 0 < g t₀ := mul_pos (hp t₀ ht₀) (Real.exp_pos _)
    have hle : (∫ _t in (0 : ℝ)..T, g t₀) ≤ ∫ t in (0 : ℝ)..T, g t :=
      intervalIntegral.integral_mono_on hT.le intervalIntegrable_const
        (hg_cont.intervalIntegrable 0 T) (fun t ht => hmin ht)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
    linarith [mul_pos hT hm_pos]
  have horth : ∀ n : ℕ, ⟪f, b n⟫_ℝ = 0 := by
    intro n
    have h := hf n
    rw [inner_smul_right] at h
    exact (mul_eq_zero.mp h).resolve_left (hcoeff_pos n).ne'
  apply b.repr.injective
  ext n
  rw [b.repr_apply_apply, map_zero]
  simpa [real_inner_comm] using horth n

end OMA.P_mo_240052

theorem OMA.solution : type_of% @OMA.S_mo_240052.main :=
  OMA.P_mo_240052.solution
