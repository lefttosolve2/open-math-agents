import OMAStatements.S_mo_304539

-- Credit: @Oceanswave

/-!
# Quantitative Schur's lemma via Reynolds averaging (MO 304539)

For an irreducible finite-dimensional complex representation `ρ : G →* (V →L[ℂ] V)` of a finite
group `G`, the Reynolds average `Φ = |G|⁻¹ ∑ g, ρ g * B * ρ g⁻¹` commutes with `ρ`. By Schur's
lemma (using existence of an eigenvalue over `ℂ` in finite dimensions when `V` is nontrivial),
`Φ = lam • 1` for some `lam : ℂ`. Rewriting `B - Φ = |G|⁻¹ ∑ g, (B * ρ g - ρ g * B) * ρ g⁻¹`
yields `‖B - lam • 1‖ ≤ (|G|⁻¹ ∑ g, ‖ρ g⁻¹‖) * ε`.
-/

namespace OMA.P_mo_304539

lemma reynolds_comm {G V : Type} [Group G] [Fintype G] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (ρ : G →* (V →L[ℂ] V)) (B : V →L[ℂ] V) (h : G) :
    ρ h * (((Fintype.card G : ℂ)⁻¹) • ∑ g : G, ρ g * B * ρ g⁻¹) =
      (((Fintype.card G : ℂ)⁻¹) • ∑ g : G, ρ g * B * ρ g⁻¹) * ρ h := by
  rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
  change ρ h * (ρ g * B * ρ g⁻¹) = ρ (h * g) * B * ρ (h * g)⁻¹ * ρ h
  simp only [map_mul, mul_inv_rev, mul_assoc]
  have hcancel : ρ h⁻¹ * ρ h = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  rw [hcancel, mul_one]

lemma schur_scalar {G V : Type} [Group G] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (ρ : G →* (V →L[ℂ] V))
    (hirr : ∀ W : Submodule ℂ V, (∀ g v, v ∈ W → ρ g v ∈ W) → W = ⊥ ∨ W = ⊤)
    (Φ : V →L[ℂ] V) (hΦ : ∀ g : G, ρ g * Φ = Φ * ρ g) :
    ∃ lam : ℂ, Φ = lam • (1 : V →L[ℂ] V) := by
  by_cases hV : Nontrivial V
  · obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue Φ.toLinearMap
    have hinv : ∀ g v, v ∈ Module.End.eigenspace Φ.toLinearMap lam →
        ρ g v ∈ Module.End.eigenspace Φ.toLinearMap lam := by
      intro g v hv
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      change Φ (ρ g v) = lam • ρ g v
      have hv' : Φ v = lam • v := hv
      calc
        Φ (ρ g v) = (Φ * ρ g) v := rfl
        _ = (ρ g * Φ) v := by rw [← hΦ g]
        _ = ρ g (Φ v) := rfl
        _ = ρ g (lam • v) := by rw [hv']
        _ = lam • ρ g v := map_smul (ρ g) lam v
    have htop : Module.End.eigenspace Φ.toLinearMap lam = ⊤ :=
      (hirr _ hinv).resolve_left hlam
    refine ⟨lam, ?_⟩
    ext v
    have hv : v ∈ Module.End.eigenspace Φ.toLinearMap lam := by
      rw [htop]
      exact Submodule.mem_top
    exact Module.End.mem_eigenspace_iff.mp hv
  · have _ : Subsingleton V := not_nontrivial_iff_subsingleton.mp hV
    refine ⟨0, ?_⟩
    ext v
    exact Subsingleton.elim _ _

end OMA.P_mo_304539

theorem OMA.solution : type_of% @OMA.S_mo_304539.main := by
  intro G V _ _ _ _ _ ρ hirr
  refine ⟨(∑ g : G, ‖ρ g⁻¹‖) / (Fintype.card G : ℝ),
    div_nonneg (Finset.sum_nonneg fun g _ => norm_nonneg _) (Nat.cast_nonneg _), ?_⟩
  intro B ε _ hcomm
  set Φ : V →L[ℂ] V := ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, ρ g * B * ρ g⁻¹
  obtain ⟨lam, hlam⟩ := OMA.P_mo_304539.schur_scalar ρ hirr Φ (OMA.P_mo_304539.reynolds_comm ρ B)
  refine ⟨lam, ?_⟩
  have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hB_avg : B = ((Fintype.card G : ℂ)⁻¹) • ∑ _g : G, B := by
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hcard_ne, one_smul]
  have hsub : B - Φ = ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, (B * ρ g - ρ g * B) * ρ g⁻¹ := by
    conv_lhs => rw [hB_avg]
    rw [← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [sub_mul, mul_assoc B (ρ g) (ρ g⁻¹), ← map_mul, mul_inv_cancel, map_one, mul_one]
  calc
    ‖B - lam • (1 : V →L[ℂ] V)‖ = ‖B - Φ‖ := by rw [← hlam]
    _ = ‖((Fintype.card G : ℂ)⁻¹)‖ * ‖∑ g : G, (B * ρ g - ρ g * B) * ρ g⁻¹‖ := by
      rw [hsub, norm_smul]
    _ = (Fintype.card G : ℝ)⁻¹ * ‖∑ g : G, (B * ρ g - ρ g * B) * ρ g⁻¹‖ := by
      rw [norm_inv, Complex.norm_natCast]
    _ ≤ (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ‖(B * ρ g - ρ g * B) * ρ g⁻¹‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ε * ‖ρ g⁻¹‖ := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => ?_)
        (inv_nonneg.mpr (Nat.cast_nonneg _))
      calc
        ‖(B * ρ g - ρ g * B) * ρ g⁻¹‖ ≤ ‖B * ρ g - ρ g * B‖ * ‖ρ g⁻¹‖ := norm_mul_le _ _
        _ ≤ ε * ‖ρ g⁻¹‖ := mul_le_mul_of_nonneg_right (hcomm g) (norm_nonneg _)
    _ = ((∑ g : G, ‖ρ g⁻¹‖) / (Fintype.card G : ℝ)) * ε := by
      rw [← Finset.mul_sum]
      ring
