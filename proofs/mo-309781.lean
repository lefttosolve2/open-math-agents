import OMAStatements.S_mo_309781
import Mathlib

theorem OMA.aux_apply (τ : MulAut (Multiplicative ℤ)) (x : Multiplicative ℤ) :
    Multiplicative.toAdd (τ x)
      = Multiplicative.toAdd x * Multiplicative.toAdd (τ (Multiplicative.ofAdd (1 : ℤ))) := by
  have hx : x = Multiplicative.ofAdd (1 : ℤ) ^ (Multiplicative.toAdd x) := by
    rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
  conv_lhs => rw [hx]
  rw [map_zpow, toAdd_zpow, smul_eq_mul]

theorem OMA.aux_sq (σ : MulAut (Multiplicative ℤ)) : σ ^ 2 = 1 := by
  have h1 := OMA.aux_apply σ (σ.symm (Multiplicative.ofAdd (1 : ℤ)))
  rw [MulEquiv.apply_symm_apply, toAdd_ofAdd] at h1
  have hu : Multiplicative.toAdd (σ (Multiplicative.ofAdd (1 : ℤ))) = 1 ∨
      Multiplicative.toAdd (σ (Multiplicative.ofAdd (1 : ℤ))) = -1 := by
    apply Int.eq_one_or_neg_one_of_mul_eq_one (v := Multiplicative.toAdd (σ.symm (Multiplicative.ofAdd (1 : ℤ))))
    rw [mul_comm]
    exact h1.symm
  apply MulEquiv.ext
  intro x
  rw [sq, MulAut.mul_apply, MulAut.one_apply]
  apply Multiplicative.toAdd.injective
  rw [OMA.aux_apply σ (σ x), OMA.aux_apply σ x]
  rcases hu with hu | hu <;> rw [hu] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_309781.main := by
  intro N hN φ
  apply MonoidHom.ext
  intro g
  rw [MonoidHom.one_apply]
  obtain ⟨m, rfl⟩ := hN
  have hg : g ^ (2 * m + 1) = 1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have h1 : (φ g) ^ (2 * m + 1) = 1 := by
    rw [← map_pow, hg, map_one]
  have h2 := OMA.aux_sq (φ g)
  rw [pow_succ, pow_mul, h2, one_pow, one_mul] at h1
  exact h1
