import OMAStatements.S_mo_304539
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_304539.main := by
  intro G V _ _ _ _ _ ρ hirr
  refine ⟨(Fintype.card G : ℝ)⁻¹ * ∑ g, ‖ρ g⁻¹‖, by positivity, ?_⟩
  intro B ε hε hB
  set S : V →L[ℂ] V := ∑ g, ρ g⁻¹ * B * ρ g with hS
  have hcomm : ∀ h, S * ρ h = ρ h * S := by
    intro h
    rw [hS, Finset.sum_mul, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun g => ?_)
    simp only [Equiv.coe_mulRight, mul_inv_rev, map_mul]
    have h1 : ρ h * ρ h⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    calc ρ g⁻¹ * B * ρ g * ρ h = (ρ h * ρ h⁻¹) * ρ g⁻¹ * B * (ρ g * ρ h) := by
          rw [h1]; simp [mul_assoc]
      _ = _ := by simp [mul_assoc]
  -- Schur
  obtain ⟨μ, hμ⟩ : ∃ μ : ℂ, S = μ • (1 : V →L[ℂ] V) := by
    rcases subsingleton_or_nontrivial V with hV | hV
    · exact ⟨0, by ext v; simp [Subsingleton.elim v 0]⟩
    · obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (S : V →ₗ[ℂ] V)
      refine ⟨μ, ?_⟩
      have hinv : ∀ g v, v ∈ Module.End.eigenspace (S : V →ₗ[ℂ] V) μ →
          ρ g v ∈ Module.End.eigenspace (S : V →ₗ[ℂ] V) μ := by
        intro g v hv
        rw [Module.End.mem_eigenspace_iff] at hv ⊢
        have := congrArg (fun T : V →L[ℂ] V => T v) (hcomm g)
        change S (ρ g v) = ρ g (S v) at this
        simp only [ContinuousLinearMap.coe_coe] at hv ⊢
        rw [this, hv, map_smul]
      rcases hirr _ hinv with h | h
      · exact absurd h hμ
      · ext v
        have hv : v ∈ Module.End.eigenspace (S : V →ₗ[ℂ] V) μ := by rw [h]; trivial
        rw [Module.End.mem_eigenspace_iff] at hv
        simpa using hv
  have hcard : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨μ / Fintype.card G, ?_⟩
  have hsum : ∑ g, ρ g⁻¹ * (ρ g * B - B * ρ g) = (Fintype.card G : ℂ) • B - S := by
    have h2 : ∀ g, ρ g⁻¹ * (ρ g * B - B * ρ g) = B - ρ g⁻¹ * B * ρ g := by
      intro g
      rw [mul_sub, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul, mul_assoc]
    simp only [h2]
    rw [hS, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  have key : B - (μ / Fintype.card G) • (1 : V →L[ℂ] V)
      = (Fintype.card G : ℂ)⁻¹ • ∑ g, ρ g⁻¹ * (ρ g * B - B * ρ g) := by
    rw [hsum, hμ, smul_sub, smul_smul, inv_mul_cancel₀ hcard, one_smul, smul_smul, div_eq_inv_mul]
  rw [key, norm_smul, mul_assoc]
  have hc : ‖(Fintype.card G : ℂ)⁻¹‖ = (Fintype.card G : ℝ)⁻¹ := by simp
  rw [hc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun g _ => ?_))
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [norm_sub_rev]; exact hB g
