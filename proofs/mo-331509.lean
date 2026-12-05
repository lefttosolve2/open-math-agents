import OMAStatements.S_mo_331509
import Mathlib

/-!
# Proof of Hahn-Banach characterization of best `L¹` approximation (`mo-331509`)

In `E = Lp ℝ 1 μ`, a point `g ∈ Y` minimizes `‖f - h‖` over `h ∈ Y` iff there exists
`ℓ : E →L[ℝ] ℝ` with `‖ℓ‖ ≤ 1`, `Y ⊆ ker ℓ`, and `ℓ (f - g) = ‖f - g‖`.
Reverse follows directly from `‖f - g‖ = ℓ (f - h) ≤ ‖ℓ‖ * ‖f - h‖`.
Forward extends the functional `y + c • (f - g) ↦ c * ‖f - g‖` on `Y ⊕ ℝ(f - g)`
by `exists_extension_norm_eq` (Hahn-Banach) when `f - g ≠ 0`, and uses `ℓ = 0` otherwise.
-/

namespace OMA.P_mo_331509

open MeasureTheory

private lemma solve_main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ],
      ∀ (Y : Submodule ℝ (Lp ℝ 1 μ)) [FiniteDimensional ℝ Y],
      ∀ (f g : Lp ℝ 1 μ), g ∈ Y →
        ((∀ h ∈ Y, ‖f - g‖ ≤ ‖f - h‖) ↔
          ∃ ℓ : Lp ℝ 1 μ →L[ℝ] ℝ,
            ‖ℓ‖ ≤ 1 ∧ (∀ h ∈ Y, ℓ h = 0) ∧ ℓ (f - g) = ‖f - g‖) := by
  intro Ω _ μ _ Y _ f g hg
  constructor
  · intro hmin
    by_cases hfg : f - g = 0
    · refine ⟨0, by norm_num, fun _ _ => rfl, ?_⟩
      simp [hfg]
    · have hnot : f - g ∉ Y := by
        intro hmem
        have hfY : f ∈ Y := by
          have : f = (f - g) + g := by abel
          rw [this]
          exact Y.add_mem hmem hg
        have hle : ‖f - g‖ ≤ 0 := by simpa using hmin f hfY
        exact hfg (norm_le_zero_iff.mp hle)
      let Ψ : (↥Y × ℝ) →ₗ[ℝ] Lp ℝ 1 μ :=
        { toFun := fun p => (p.1 : Lp ℝ 1 μ) + p.2 • (f - g)
          map_add' := fun a b => by
            simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]
            abel
          map_smul' := fun r a => by
            simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, smul_add,
              RingHom.id_apply, smul_smul, smul_eq_mul] }
      have hΨ_inj : Function.Injective Ψ := by
        rw [injective_iff_map_eq_zero]
        rintro ⟨y, c⟩ hyc
        change (y : Lp ℝ 1 μ) + c • (f - g) = 0 at hyc
        have hc : c = 0 := by
          by_contra hc0
          have hmem : f - g ∈ Y := by
            have heq : f - g = (-c⁻¹) • (y : Lp ℝ 1 μ) := by
              calc
                f - g = c⁻¹ • (c • (f - g)) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
                _ = c⁻¹ • (-(y : Lp ℝ 1 μ)) := by
                  rw [show c • (f - g) = -(y : Lp ℝ 1 μ) from eq_neg_of_add_eq_zero_right hyc]
                _ = (-c⁻¹) • (y : Lp ℝ 1 μ) := by rw [smul_neg, neg_smul]
            rw [heq]
            exact Y.smul_mem (-c⁻¹) y.2
          exact hnot hmem
        subst hc
        simp only [zero_smul, add_zero, ZeroMemClass.coe_eq_zero] at hyc
        subst hyc
        rfl
      let S : Subspace ℝ (Lp ℝ 1 μ) := LinearMap.range Ψ
      let e : S ≃ₗ[ℝ] (↥Y × ℝ) := (LinearEquiv.ofInjective Ψ hΨ_inj).symm
      let φ₀ : S →ₗ[ℝ] ℝ :=
        (‖f - g‖ • LinearMap.snd ℝ (↥Y) ℝ).comp e.toLinearMap
      have he_apply : ∀ (y : ↥Y) (c : ℝ) (hmem : (y : Lp ℝ 1 μ) + c • (f - g) ∈ S),
          e ⟨(y : Lp ℝ 1 μ) + c • (f - g), hmem⟩ = (y, c) := by
        intro y c hmem
        have hsym : (LinearEquiv.ofInjective Ψ hΨ_inj) (y, c) =
            ⟨(y : Lp ℝ 1 μ) + c • (f - g), hmem⟩ := Subtype.ext rfl
        rw [← hsym]
        exact (LinearEquiv.ofInjective Ψ hΨ_inj).symm_apply_apply (y, c)
      have hφ_bound : ∀ x : S, ‖φ₀ x‖ ≤ 1 * ‖x‖ := by
        rintro ⟨v, ⟨⟨y, c⟩, rfl⟩⟩
        have hmem : (y : Lp ℝ 1 μ) + c • (f - g) ∈ S := ⟨(y, c), rfl⟩
        have heq : φ₀ ⟨Ψ (y, c), ⟨(y, c), rfl⟩⟩ = c * ‖f - g‖ := by
          dsimp [φ₀]
          have hsub : (⟨Ψ (y, c), ⟨(y, c), rfl⟩⟩ : S) =
              ⟨(y : Lp ℝ 1 μ) + c • (f - g), hmem⟩ := rfl
          rw [hsub, he_apply y c hmem]
          simp [mul_comm]
        rw [heq, one_mul]
        change |c * ‖f - g‖| ≤ ‖(y : Lp ℝ 1 μ) + c • (f - g)‖
        by_cases hc : c = 0
        · simp [hc, norm_nonneg]
        · have hy_mem : g - c⁻¹ • (y : Lp ℝ 1 μ) ∈ Y :=
            Y.sub_mem hg (Y.smul_mem c⁻¹ y.2)
          have hle := hmin _ hy_mem
          have hrw : f - (g - c⁻¹ • (y : Lp ℝ 1 μ)) = (f - g) + c⁻¹ • (y : Lp ℝ 1 μ) := by abel
          rw [hrw] at hle
          have hmul : |c| * ‖f - g‖ ≤ |c| * ‖(f - g) + c⁻¹ • (y : Lp ℝ 1 μ)‖ :=
            mul_le_mul_of_nonneg_left hle (abs_nonneg c)
          calc
            |c * ‖f - g‖| = |c| * ‖f - g‖ := by
              rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
            _ ≤ |c| * ‖(f - g) + c⁻¹ • (y : Lp ℝ 1 μ)‖ := hmul
            _ = ‖c • ((f - g) + c⁻¹ • (y : Lp ℝ 1 μ))‖ := by
              rw [norm_smul, Real.norm_eq_abs]
            _ = ‖(y : Lp ℝ 1 μ) + c • (f - g)‖ := by
              congr 1
              rw [smul_add, smul_smul, mul_inv_cancel₀ hc, one_smul, add_comm]
      let φ : S →L[ℝ] ℝ := φ₀.mkContinuous 1 hφ_bound
      obtain ⟨ℓ, hℓ_ext, hℓ_norm⟩ := exists_extension_norm_eq S φ
      refine ⟨ℓ, hℓ_norm.le.trans (LinearMap.mkContinuous_norm_le φ₀ zero_le_one hφ_bound), ?_, ?_⟩
      · intro h hh
        have hmem : ((⟨h, hh⟩ : ↥Y) : Lp ℝ 1 μ) + (0 : ℝ) • (f - g) ∈ S :=
          ⟨(⟨h, hh⟩, 0), rfl⟩
        have hsub : (⟨h, by simpa using hmem⟩ : S) =
            ⟨((⟨h, hh⟩ : ↥Y) : Lp ℝ 1 μ) + (0 : ℝ) • (f - g), hmem⟩ := by
          ext; simp
        calc
          ℓ h = ℓ (⟨h, by simpa using hmem⟩ : S) := rfl
          _ = φ ⟨h, by simpa using hmem⟩ := hℓ_ext _
          _ = φ₀ ⟨((⟨h, hh⟩ : ↥Y) : Lp ℝ 1 μ) + (0 : ℝ) • (f - g), hmem⟩ := by
            rw [hsub]; rfl
          _ = 0 := by
            dsimp [φ₀]
            rw [he_apply ⟨h, hh⟩ 0 hmem]
            simp
      · have hmem : ((0 : ↥Y) : Lp ℝ 1 μ) + (1 : ℝ) • (f - g) ∈ S :=
          ⟨(0, 1), rfl⟩
        have hsub : (⟨f - g, by simpa using hmem⟩ : S) =
            ⟨((0 : ↥Y) : Lp ℝ 1 μ) + (1 : ℝ) • (f - g), hmem⟩ := by
          ext; simp
        calc
          ℓ (f - g) = ℓ (⟨f - g, by simpa using hmem⟩ : S) := rfl
          _ = φ ⟨f - g, by simpa using hmem⟩ := hℓ_ext _
          _ = φ₀ ⟨((0 : ↥Y) : Lp ℝ 1 μ) + (1 : ℝ) • (f - g), hmem⟩ := by
            rw [hsub]; rfl
          _ = ‖f - g‖ := by
            change ‖f - g‖ * (e ⟨((0 : ↥Y) : Lp ℝ 1 μ) + (1 : ℝ) • (f - g), hmem⟩).2 = ‖f - g‖
            rw [he_apply 0 1 hmem]
            simp
  · rintro ⟨ℓ, hℓ_norm, hℓ_ker, hℓ_val⟩ h hh
    have hhg : ℓ (h - g) = 0 := hℓ_ker (h - g) (Y.sub_mem hh hg)
    have heq : ℓ (f - h) = ‖f - g‖ := by
      calc
        ℓ (f - h) = ℓ ((f - g) - (h - g)) := by congr 1; abel
        _ = ℓ (f - g) - ℓ (h - g) := map_sub ℓ _ _
        _ = ‖f - g‖ := by rw [hℓ_val, hhg, sub_zero]
    calc
      ‖f - g‖ = ℓ (f - h) := heq.symm
      _ ≤ ‖ℓ (f - h)‖ := Real.le_norm_self _
      _ ≤ ‖ℓ‖ * ‖f - h‖ := ℓ.le_opNorm (f - h)
      _ ≤ 1 * ‖f - h‖ := mul_le_mul_of_nonneg_right hℓ_norm (norm_nonneg _)
      _ = ‖f - h‖ := one_mul _

end OMA.P_mo_331509

theorem OMA.solution : type_of% @OMA.S_mo_331509.main :=
  OMA.P_mo_331509.solve_main
