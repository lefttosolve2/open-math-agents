import OMAStatements.S_mo_316051
import Mathlib

/-!
# Proof of mo-316051: Action of Gal(K/ℚ) on the χ-idempotent part of units modulo p^k-th powers

Applies the group-action identity `act K σ (act K τ⁻¹ ν) = act K (σ * τ⁻¹) ν`, reindexes
the product over `Gal(K/ℚ)` by right multiplication by `σ` so `σ * (τ * σ)⁻¹ = τ⁻¹`, and
uses multiplicativity of `χ` and `PadicInt.toZModPow k` to relate exponents modulo `p^k`.
-/

namespace OMA.P_mo_316051

open OMA.S_mo_316051 NumberField

private lemma act_mul (K : Type) [Field K] [NumberField K] (σ τ : K ≃ₐ[ℚ] K)
    (x : (𝓞 K)ˣ) : act K (σ * τ) x = act K σ (act K τ x) := by
  ext
  rfl

theorem main_proof : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    [NumberField.IsTotallyReal K],
    (∀ σ τ : K ≃ₐ[ℚ] K, σ * τ = τ * σ) →
    ∀ (p : ℕ) [Fact p.Prime] (χ : (K ≃ₐ[ℚ] K) →* ℤ_[p]ˣ), χ ≠ 1 →
    ∀ (d : ℤ_[p]), d * (Nat.card (K ≃ₐ[ℚ] K) : ℤ_[p]) = 1 →
    ∀ (k : ℕ) (η : (𝓞 K)ˣ), InChiPart K p χ d k η →
    ∀ (σ : K ≃ₐ[ℚ] K) (n : ℤ), (n : ZMod (p ^ k)) = PadicInt.toZModPow k (χ σ : ℤ_[p]) →
      ∃ u : (𝓞 K)ˣ, act K σ η = η ^ n * u ^ (p ^ k) := by
  intro K _ _ _ _ _ p _ χ _ d _ k η ⟨ν, c, hc, u0, hη⟩ σ n hn
  have hc_cong : ∀ τ : K ≃ₐ[ℚ] K, ∃ q : ℤ, c (τ * σ) = c τ * n + (p ^ k : ℕ) * q := by
    intro τ
    have hmod : (c (τ * σ) : ZMod (p ^ k)) = ((c τ * n : ℤ) : ZMod (p ^ k)) := by
      calc (c (τ * σ) : ZMod (p ^ k))
          = PadicInt.toZModPow k (d * ↑(χ (τ * σ))) := hc (τ * σ)
        _ = PadicInt.toZModPow k d *
              (PadicInt.toZModPow k (χ τ : ℤ_[p]) * PadicInt.toZModPow k (χ σ : ℤ_[p])) := by
            rw [map_mul χ τ σ, Units.val_mul, map_mul, map_mul]
        _ = (PadicInt.toZModPow k d * PadicInt.toZModPow k (χ τ : ℤ_[p])) *
              PadicInt.toZModPow k (χ σ : ℤ_[p]) := (mul_assoc _ _ _).symm
        _ = PadicInt.toZModPow k (d * ↑(χ τ)) * PadicInt.toZModPow k (χ σ : ℤ_[p]) := by
            rw [← map_mul]
        _ = (c τ : ZMod (p ^ k)) * (n : ZMod (p ^ k)) := by rw [← hc τ, ← hn]
        _ = ((c τ * n : ℤ) : ZMod (p ^ k)) := by push_cast; rfl
    have hdvd : ((p ^ k : ℕ) : ℤ) ∣ c (τ * σ) - c τ * n := by
      have hsub : ((c (τ * σ) - c τ * n : ℤ) : ZMod (p ^ k)) = 0 := by
        push_cast at hmod ⊢
        rw [hmod, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub
    obtain ⟨q, hq⟩ := hdvd
    exact ⟨q, by linarith⟩
  choose q hq using hc_cong
  have hact_prod : act K σ (∏ τ : K ≃ₐ[ℚ] K, act K τ⁻¹ ν ^ c τ) =
      ∏ τ : K ≃ₐ[ℚ] K, act K τ⁻¹ ν ^ c (τ * σ) := by
    rw [map_prod]
    refine (Fintype.prod_equiv (Equiv.mulRight σ) _ _ fun τ => ?_).symm
    have hmul : (Equiv.mulRight σ) τ = τ * σ := rfl
    rw [hmul, map_zpow]
    congr 1
    rw [← act_mul, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
  have hsplit : ∏ τ : K ≃ₐ[ℚ] K, act K τ⁻¹ ν ^ c (τ * σ) =
      (∏ τ : K ≃ₐ[ℚ] K, act K τ⁻¹ ν ^ c τ) ^ n *
      (∏ τ : K ≃ₐ[ℚ] K, act K τ⁻¹ ν ^ q τ) ^ (p ^ k) := by
    have hterm : ∀ τ : K ≃ₐ[ℚ] K, act K τ⁻¹ ν ^ c (τ * σ) =
        (act K τ⁻¹ ν ^ c τ) ^ n * (act K τ⁻¹ ν ^ q τ) ^ (p ^ k) := by
      intro τ
      rw [hq τ, zpow_add, mul_comm ((p ^ k : ℕ) : ℤ) (q τ), zpow_mul, zpow_mul, zpow_natCast]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_zpow, Finset.prod_pow]
  refine ⟨u0⁻¹ ^ n * (∏ τ : K ≃ₐ[ℚ] K, act K τ⁻¹ ν ^ q τ) * act K σ u0, ?_⟩
  rw [hη, map_mul, map_pow, hact_prod, hsplit, mul_zpow, mul_pow, mul_pow]
  simp only [← zpow_natCast, inv_zpow, ← zpow_mul]
  rw [mul_comm ((p ^ k : ℕ) : ℤ) n]
  group

end OMA.P_mo_316051

theorem OMA.solution : type_of% @OMA.S_mo_316051.main := OMA.P_mo_316051.main_proof
