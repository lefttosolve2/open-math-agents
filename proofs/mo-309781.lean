import OMAStatements.S_mo_309781
import Mathlib

theorem OMA.mo309781_aut (a : MulAut (Multiplicative ℤ)) : a * a = 1 := by
  set c := Multiplicative.toAdd (a (Multiplicative.ofAdd 1)) with hc
  have hform : ∀ n : ℤ, a (Multiplicative.ofAdd n) = Multiplicative.ofAdd (n * c) := by
    intro n
    have e : Multiplicative.ofAdd n = (Multiplicative.ofAdd (1 : ℤ)) ^ n := by
      rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
    rw [e, map_zpow]
    apply Multiplicative.toAdd.injective
    rw [toAdd_zpow, hc, toAdd_ofAdd, smul_eq_mul]
  obtain ⟨m, hm⟩ := a.surjective (Multiplicative.ofAdd 1)
  have hm' : Multiplicative.toAdd m * c = 1 := by
    have h1 := hform (Multiplicative.toAdd m)
    rw [ofAdd_toAdd, hm] at h1
    have h2 := congrArg Multiplicative.toAdd h1
    rw [toAdd_ofAdd, toAdd_ofAdd] at h2
    exact h2.symm
  have hc2 : c * c = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (show c * Multiplicative.toAdd m = 1 by
      rw [mul_comm]; exact hm') with h | h <;> rw [h] <;> norm_num
  refine MulEquiv.ext fun x => ?_
  rw [MulAut.mul_apply, MulAut.one_apply]
  have e := hform (Multiplicative.toAdd x)
  rw [ofAdd_toAdd] at e
  rw [e, hform, mul_assoc, hc2, mul_one, ofAdd_toAdd]

theorem OMA.solution : type_of% @OMA.S_mo_309781.main := by
  intro N hN φ
  refine MonoidHom.ext fun x => ?_
  rw [MonoidHom.one_apply]
  have hx : x ^ N = 1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have h1 : φ x ^ N = 1 := by rw [← map_pow, hx, map_one]
  obtain ⟨k, hk⟩ := hN
  subst hk
  calc φ x = (φ x * φ x) ^ k * φ x := by rw [OMA.mo309781_aut, one_pow, one_mul]
    _ = φ x ^ (2 * k + 1) := by rw [pow_succ, pow_mul, sq]
    _ = 1 := h1
