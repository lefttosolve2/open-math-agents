import OMAStatements.S_mo_304539
import Mathlib

-- Proof against the statement in pull request 123852: average B over the group, apply Schur.

namespace OMA.S_mo_304539.W

variable {G V : Type} [Group G] [Fintype G] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V]

theorem rho_inv (ρ : G →* (V →L[ℂ] V)) (g : G) : ρ g⁻¹ * ρ g = 1 := by
  rw [← map_mul, inv_mul_cancel, map_one]

theorem schur (ρ : G →* (V →L[ℂ] V))
    (hirr : ∀ W : Submodule ℂ V, (∀ g v, v ∈ W → ρ g v ∈ W) → W = ⊥ ∨ W = ⊤)
    (T : V →L[ℂ] V) (hT : ∀ g, T * ρ g = ρ g * T) : ∃ lam : ℂ, T = lam • (1 : V →L[ℂ] V) := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue (T : V →ₗ[ℂ] V)
  refine ⟨lam, ?_⟩
  let W : Submodule ℂ V := LinearMap.ker ((T : V →ₗ[ℂ] V) - lam • LinearMap.id)
  have hW : ∀ g v, v ∈ W → ρ g v ∈ W := by
    intro g v hv
    simp only [W, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, ContinuousLinearMap.coe_coe] at hv ⊢
    have h1 : T (ρ g v) = ρ g (T v) := by
      have := congrArg (fun F : V →L[ℂ] V => F v) (hT g)
      simpa using this
    rw [h1, sub_eq_zero.mp hv, map_smul, sub_self]
  rcases hirr W hW with h | h
  · exfalso
    obtain ⟨v, hv⟩ := hlam.exists_hasEigenvector
    have : v ∈ W := by
      simp only [W, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply]
      rw [hv.apply_eq_smul, sub_self]
    rw [h] at this
    exact hv.2 ((Submodule.mem_bot ℂ).mp this)
  · ext v
    have : v ∈ W := by rw [h]; trivial
    simp only [W, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, ContinuousLinearMap.coe_coe] at this
    simpa [sub_eq_zero] using this

theorem sol : ∀ (G V : Type) [Group G] [Fintype G] [NormedAddCommGroup V] [NormedSpace ℂ V]
      [FiniteDimensional ℂ V] (ρ : G →* (V →L[ℂ] V)),
      (∀ W : Submodule ℂ V, (∀ g v, v ∈ W → ρ g v ∈ W) → W = ⊥ ∨ W = ⊤) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : V →L[ℂ] V) (ε : ℝ), 0 ≤ ε →
        (∀ g, ‖B * ρ g - ρ g * B‖ ≤ ε) →
        ∃ lam : ℂ, ‖B - lam • (1 : V →L[ℂ] V)‖ ≤ C * ε := by
  intro G V _ _ _ _ _ ρ hirr
  set K : ℝ := ∑ g, ‖ρ g‖ with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg (fun g _ => norm_nonneg _)
  have hKg : ∀ g, ‖ρ g‖ ≤ K := fun g =>
    Finset.single_le_sum (f := fun g => ‖ρ g‖) (fun g _ => norm_nonneg _) (Finset.mem_univ g)
  refine ⟨K, hK0, fun B ε hε hB => ?_⟩
  set n : ℕ := Fintype.card G with hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos
  set Bbar : V →L[ℂ] V := ((n : ℂ)⁻¹) • ∑ g, ρ g⁻¹ * B * ρ g with hBbar
  have hcomm : ∀ h, Bbar * ρ h = ρ h * Bbar := by
    intro h
    simp only [hBbar, smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight h) _ _ ?_
    intro g
    simp only [Equiv.coe_mulRight]
    rw [mul_inv_rev, map_mul, map_mul]
    have e2 : ρ h * ρ h⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    calc ρ g⁻¹ * B * ρ g * ρ h = (ρ h * ρ h⁻¹) * (ρ g⁻¹ * B * (ρ g * ρ h)) := by
          rw [e2, one_mul]; simp only [mul_assoc]
      _ = ρ h * (ρ h⁻¹ * ρ g⁻¹ * B * (ρ g * ρ h)) := by simp only [mul_assoc]
  obtain ⟨lam, hlam⟩ := schur ρ hirr Bbar hcomm
  refine ⟨lam, ?_⟩
  rw [← hlam]
  have hdiff : B - Bbar = ((n : ℂ)⁻¹) • ∑ g, (B - ρ g⁻¹ * B * ρ g) := by
    rw [hBbar, Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ, ← hn,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hn0.ne'), one_smul]
  have hterm : ∀ g, ‖B - ρ g⁻¹ * B * ρ g‖ ≤ K * ε := by
    intro g
    have e : B - ρ g⁻¹ * B * ρ g = ρ g⁻¹ * (ρ g * B - B * ρ g) := by
      rw [mul_sub, ← mul_assoc, rho_inv, one_mul, mul_assoc]
    rw [e]
    calc ‖ρ g⁻¹ * (ρ g * B - B * ρ g)‖ ≤ ‖ρ g⁻¹‖ * ‖ρ g * B - B * ρ g‖ := norm_mul_le _ _
      _ ≤ K * ε := by
        apply mul_le_mul (hKg _) _ (norm_nonneg _) hK0
        rw [norm_sub_rev]; exact hB g
  rw [hdiff, norm_smul]
  calc ‖((n : ℂ)⁻¹)‖ * ‖∑ g, (B - ρ g⁻¹ * B * ρ g)‖
      ≤ ‖((n : ℂ)⁻¹)‖ * ∑ g : G, K * ε := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun g _ => hterm g))
    _ = K * ε := by
        rw [Finset.sum_const, Finset.card_univ, ← hn, nsmul_eq_mul, norm_inv, Complex.norm_natCast]
        field_simp

end OMA.S_mo_304539.W

theorem OMA.solution : type_of% @OMA.S_mo_304539.main := OMA.S_mo_304539.W.sol
