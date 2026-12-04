import OMAStatements.S_mo_309781
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_309781.main := by
  intro N hN φ
  have hform : ∀ σ : MulAut (Multiplicative ℤ), ∀ n : ℤ,
      σ (Multiplicative.ofAdd n) =
        Multiplicative.ofAdd (n * Multiplicative.toAdd (σ (Multiplicative.ofAdd 1))) := by
    intro σ n
    have e : Multiplicative.ofAdd n = (Multiplicative.ofAdd (1 : ℤ)) ^ n := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_zpow, toAdd_ofAdd, toAdd_ofAdd, smul_eq_mul, mul_one]
    rw [e, map_zpow]
    apply Multiplicative.toAdd.injective
    rw [toAdd_zpow, toAdd_ofAdd, smul_eq_mul]
  have hsq : ∀ σ : MulAut (Multiplicative ℤ), σ * σ = 1 := by
    intro σ
    set a := Multiplicative.toAdd (σ (Multiplicative.ofAdd 1)) with ha
    set b := Multiplicative.toAdd (σ⁻¹ (Multiplicative.ofAdd 1)) with hb
    have hab : b * a = 1 := by
      have h1 := hform σ b
      have h2 : σ (Multiplicative.ofAdd b) = Multiplicative.ofAdd 1 := by
        simp [b]
      rw [h2] at h1
      exact (Multiplicative.ofAdd.injective h1).symm
    have haa : a * a = 1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' hab with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> norm_num
    refine MulEquiv.ext (fun x => ?_)
    rw [MulAut.mul_apply, MulAut.one_apply, ← ofAdd_toAdd x, hform σ, hform σ, mul_assoc, haa, mul_one]
  apply MonoidHom.ext
  intro g
  rw [MonoidHom.one_apply]
  obtain ⟨k, rfl⟩ := hN
  have hg : g ^ (2 * k + 1) = 1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hp : (φ g) ^ (2 * k + 1) = 1 := by rw [← map_pow, hg, map_one]
  rw [pow_succ, pow_mul, sq, hsq, one_pow, one_mul] at hp
  exact hp
