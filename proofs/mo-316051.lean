import OMAStatements.S_mo_316051
import Mathlib

namespace OMA.P_mo_316051

open OMA.S_mo_316051 NumberField

lemma act_mul (K : Type) [Field K] [NumberField K] (σ τ : K ≃ₐ[ℚ] K) (x : (𝓞 K)ˣ) :
    act K (σ * τ) x = act K σ (act K τ x) := by
  apply Units.ext
  simp [act, mul_smul]

lemma comm_id {G : Type} [CommGroup G] (X Y Z V : G) :
    X * Z * V = X * Y * (Z * V * Y⁻¹) := by
  rw [mul_comm (Z * V) Y⁻¹, mul_assoc X Y, mul_inv_cancel_left, mul_assoc]

end OMA.P_mo_316051

open OMA.S_mo_316051 OMA.P_mo_316051 NumberField in
theorem OMA.solution : type_of% @OMA.S_mo_316051.main := by
  intro K _ _ _ _ _hcomm p _ χ _ d _ k η hη σ n hn
  obtain ⟨ν, c, hc, u, rfl⟩ := hη
  have hdvd : ∀ τ : K ≃ₐ[ℚ] K, ((p ^ k : ℕ) : ℤ) ∣ c (τ * σ) - n * c τ := by
    intro τ
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [hc, hn, map_mul, Units.val_mul]
    ring
  choose m hm using hdvd
  refine ⟨(∏ τ, act K τ⁻¹ ν ^ m τ) * act K σ u * u ^ (-n), ?_⟩
  have hre : ∏ τ : K ≃ₐ[ℚ] K, act K (σ * τ⁻¹) ν ^ c τ = ∏ τ, act K τ⁻¹ ν ^ c (τ * σ) := by
    rw [← Equiv.prod_comp (Equiv.mulRight σ)]
    apply Finset.prod_congr rfl
    intro τ _
    simp [mul_inv_rev]
  have hact : ∀ τ : K ≃ₐ[ℚ] K, act K σ (act K τ⁻¹ ν) = act K (σ * τ⁻¹) ν := by
    intro τ
    rw [act_mul]
  have hsplit : ∀ τ : K ≃ₐ[ℚ] K, act K τ⁻¹ ν ^ c (τ * σ)
      = (act K τ⁻¹ ν ^ c τ) ^ n * (act K τ⁻¹ ν ^ m τ) ^ (p ^ k) := by
    intro τ
    have h1 : c (τ * σ) = c τ * n + m τ * ((p ^ k : ℕ) : ℤ) := by linarith [hm τ]
    rw [h1, zpow_add, zpow_mul, zpow_mul, zpow_natCast]
  have hu : (u ^ (-n)) ^ (p ^ k) = ((u ^ (p ^ k)) ^ n)⁻¹ := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_neg]
    congr 1
    ring
  rw [map_mul, map_prod, map_pow]
  simp only [map_zpow, hact]
  rw [hre]
  simp only [hsplit]
  rw [Finset.prod_mul_distrib, Finset.prod_zpow, Finset.prod_pow, mul_zpow, mul_pow, mul_pow, hu]
  exact comm_id _ _ _ _
