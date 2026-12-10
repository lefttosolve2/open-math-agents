import OMAStatements.S_mo_359145
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_359145.main := by
  intro X H _ _ _ eval _ hinf ε hε hε1 C
  set K : Submodule ℝ H := Submodule.span ℝ (C : Set H)
  haveI : FiniteDimensional ℝ K := FiniteDimensional.span_finset ℝ C
  have hK : K ≠ ⊤ := by
    intro h
    apply hinf
    have : FiniteDimensional ℝ (⊤ : Submodule ℝ H) := h ▸ inferInstance
    exact Module.Finite.equiv (LinearEquiv.ofTop ⊤ rfl)
  have hKo : Kᗮ ≠ ⊥ := by
    intro h
    apply hK
    rw [← Submodule.orthogonal_orthogonal K, h, Submodule.bot_orthogonal_eq_top]
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKo
  refine ⟨(‖v‖⁻¹) • v, ?_, fun c hc => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  · set f := (‖v‖⁻¹) • v
    have hf1 : ‖f‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
    have hfo : f ∈ Kᗮ := Kᗮ.smul_mem _ hv
    have hcK : c ∈ K := Submodule.subset_span hc
    have hin : inner ℝ c f = 0 := (Submodule.mem_orthogonal K f).mp hfo c hcK
    have : ‖f - c‖ ^ 2 = ‖f‖ ^ 2 + ‖c‖ ^ 2 := by
      rw [@norm_sub_sq_real, real_inner_comm, hin]; ring
    rw [dist_eq_norm]
    have h2 : 1 ≤ ‖f - c‖ := by
      rw [hf1] at this
      nlinarith [norm_nonneg (f - c), sq_nonneg ‖c‖]
    linarith
