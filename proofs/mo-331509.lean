import OMAStatements.S_mo_331509

namespace OMA.P_mo_331509
open OMA.S_mo_331509 MeasureTheory

theorem solution :
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ],
      ∀ (Y : Submodule ℝ (Lp ℝ 1 μ)) [FiniteDimensional ℝ Y],
      ∀ (f g : Lp ℝ 1 μ), g ∈ Y →
        ((∀ h ∈ Y, ‖f - g‖ ≤ ‖f - h‖) ↔
          ∃ ℓ : Lp ℝ 1 μ →L[ℝ] ℝ,
            ‖ℓ‖ ≤ 1 ∧ (∀ h ∈ Y, ℓ h = 0) ∧ ℓ (f - g) = ‖f - g‖) := by
  intro Ω _ μ _ Y _ f g hg
  constructor
  · intro hbest
    by_cases hfg : f - g = 0
    · refine ⟨0, by simp, fun _ _ => rfl, by rw [hfg]; simp⟩
    · have hnotY : f - g ∉ Y := by
        intro hmem
        have hfY : f ∈ Y := by
          have : f = (f - g) + g := by abel
          rw [this]
          exact Y.add_mem hmem hg
        have hle := hbest f hfY
        rw [sub_self, norm_zero] at hle
        exact hfg (norm_le_zero_iff.mp hle)
      let Z : Submodule ℝ (Lp ℝ 1 μ) := Y ⊔ Submodule.span ℝ {f - g}
      have hdecomp : ∀ z : Z, ∃! c : ℝ, (z : Lp ℝ 1 μ) - c • (f - g) ∈ Y := by
        intro ⟨z, hz⟩
        rcases Submodule.mem_sup.mp hz with ⟨y, hy, w, hw, rfl⟩
        rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
        refine ⟨c, by simpa using hy, fun c' hc' => ?_⟩
        by_contra hne
        have hdiff : (c - c') • (f - g) ∈ Y := by
          have heq : (c - c') • (f - g) = (y + c • (f - g) - c' • (f - g)) - y := by
            rw [sub_smul]; abel
          rw [heq]
          exact Y.sub_mem hc' hy
        have hmem : f - g ∈ Y := by
          have heq : f - g = (c - c')⁻¹ • ((c - c') • (f - g)) := by
            rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hne)), one_smul]
          rw [heq]
          exact Y.smul_mem _ hdiff
        exact hnotY hmem
      let coord : Z → ℝ := fun z => (hdecomp z).choose
      have hcoord_mem : ∀ z : Z, (z : Lp ℝ 1 μ) - coord z • (f - g) ∈ Y :=
        fun z => (hdecomp z).choose_spec.1
      have hcoord_uniq : ∀ (z : Z) (c : ℝ), (z : Lp ℝ 1 μ) - c • (f - g) ∈ Y → c = coord z :=
        fun z c hc => (hdecomp z).choose_spec.2 c hc
      let ℓ₀_lin : Z →ₗ[ℝ] ℝ :=
        { toFun := fun z => coord z * ‖f - g‖
          map_add' := fun z₁ z₂ => by
            have hc : coord (z₁ + z₂) = coord z₁ + coord z₂ := by
              symm
              apply hcoord_uniq
              have heq : ((z₁ + z₂ : Z) : Lp ℝ 1 μ) - (coord z₁ + coord z₂) • (f - g) =
                  ((z₁ : Lp ℝ 1 μ) - coord z₁ • (f - g)) + ((z₂ : Lp ℝ 1 μ) - coord z₂ • (f - g)) := by
                simp only [Submodule.coe_add, add_smul]; abel
              rw [heq]
              exact Y.add_mem (hcoord_mem z₁) (hcoord_mem z₂)
            rw [hc, add_mul]
          map_smul' := fun r z => by
            have hc : coord (r • z) = r * coord z := by
              symm
              apply hcoord_uniq
              have heq : ((r • z : Z) : Lp ℝ 1 μ) - (r * coord z) • (f - g) =
                  r • ((z : Lp ℝ 1 μ) - coord z • (f - g)) := by
                simp only [SetLike.val_smul, mul_smul, smul_sub]
              rw [heq]
              exact Y.smul_mem r (hcoord_mem z)
            simp only [RingHom.id_apply, smul_eq_mul, hc, mul_assoc] }
      have hbound : ∀ z : Z, ‖ℓ₀_lin z‖ ≤ 1 * ‖z‖ := by
        intro z
        rw [one_mul, Real.norm_eq_abs]
        change |coord z * ‖f - g‖| ≤ ‖(z : Lp ℝ 1 μ)‖
        by_cases hc : coord z = 0
        · simp [hc]
        · have hy : (z : Lp ℝ 1 μ) - coord z • (f - g) ∈ Y := hcoord_mem z
          set y := (z : Lp ℝ 1 μ) - coord z • (f - g)
          have hz_eq : (z : Lp ℝ 1 μ) = coord z • (f - (g - (coord z)⁻¹ • y)) := by
            rw [smul_sub, smul_sub, smul_smul, mul_inv_cancel₀ hc, one_smul]
            dsimp only [y]
            module
          have hmemY : g - (coord z)⁻¹ • y ∈ Y := Y.sub_mem hg (Y.smul_mem _ hy)
          have hle := hbest (g - (coord z)⁻¹ • y) hmemY
          rw [hz_eq, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)]
          exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      let ℓ₀ : StrongDual ℝ Z := ℓ₀_lin.mkContinuous 1 hbound
      obtain ⟨ℓ, hℓ_ext, hℓ_norm⟩ := exists_extension_norm_eq Z ℓ₀
      have hℓ_le : ‖ℓ‖ ≤ 1 := by
        rw [hℓ_norm]
        exact LinearMap.mkContinuous_norm_le ℓ₀_lin zero_le_one hbound
      refine ⟨ℓ, hℓ_le, ?_, ?_⟩
      · intro h hh
        have hZ : h ∈ Z := Submodule.mem_sup_left hh
        have h0 : coord ⟨h, hZ⟩ = 0 := (hcoord_uniq ⟨h, hZ⟩ 0 (by simpa using hh)).symm
        rw [hℓ_ext ⟨h, hZ⟩]
        change coord ⟨h, hZ⟩ * ‖f - g‖ = 0
        rw [h0, zero_mul]
      · have hZ : f - g ∈ Z := Submodule.mem_sup_right (Submodule.subset_span rfl)
        have h1 : coord ⟨f - g, hZ⟩ = 1 :=
          (hcoord_uniq ⟨f - g, hZ⟩ 1 (by simp)).symm
        rw [hℓ_ext ⟨f - g, hZ⟩]
        change coord ⟨f - g, hZ⟩ * ‖f - g‖ = ‖f - g‖
        rw [h1, one_mul]
  · rintro ⟨ℓ, hnorm, hann, hval⟩ h hh
    have hgh : g - h ∈ Y := Y.sub_mem hg hh
    have hℓeq : ℓ (f - g) = ℓ (f - h) := by
      have : f - h = (f - g) + (g - h) := by abel
      rw [this, map_add, hann (g - h) hgh, add_zero]
    calc ‖f - g‖ = ℓ (f - g) := hval.symm
      _ = ℓ (f - h) := hℓeq
      _ ≤ ‖ℓ (f - h)‖ := le_abs_self _
      _ ≤ ‖ℓ‖ * ‖f - h‖ := ℓ.le_opNorm (f - h)
      _ ≤ 1 * ‖f - h‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
      _ = ‖f - h‖ := one_mul _

end OMA.P_mo_331509

theorem OMA.solution : type_of% @OMA.S_mo_331509.main := OMA.P_mo_331509.solution
