import OMAStatements.S_mo_309781
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Data.ZMod.Basic

private theorem intAddEquiv_apply (e : ℤ ≃+ ℤ) (z : ℤ) :
    e z = z * e 1 := by
  have h := map_zsmul e z (1 : ℤ)
  change e (z * 1) = z * e 1 at h
  rwa [mul_one] at h

private theorem intMulAut_sq (a : MulAut (Multiplicative ℤ)) : a ^ 2 = 1 := by
  let e : ℤ ≃+ ℤ := (MulAutMultiplicative ℤ a).toAdd
  have hunit : e.symm 1 * e 1 = 1 := by
    rw [← intAddEquiv_apply e, e.apply_symm_apply]
  have hsquare : e 1 * e 1 = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hunit with ⟨_, h⟩ | ⟨_, h⟩
    · rw [h, one_mul]
    · rw [h, neg_mul_neg, one_mul]
  apply MulEquiv.ext
  intro z
  rw [pow_two]
  change e (e z.toAdd) = z.toAdd
  calc
    e (e z.toAdd) = (z.toAdd * e 1) * e 1 := by
      rw [intAddEquiv_apply e (e z.toAdd), intAddEquiv_apply e z.toAdd]
    _ = z.toAdd := by rw [mul_assoc, hsquare, mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_309781.main := by
  intro N hN φ
  apply MonoidHom.ext
  intro x
  change φ x = 1
  have hx : x ^ N = 1 := by
    change N • x.toAdd = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hpow : (φ x) ^ N = 1 := by
    rw [← map_pow, hx, map_one]
  obtain ⟨k, hk⟩ := hN
  have hodd : (φ x) ^ (2 * k + 1) = 1 :=
    (congrArg (fun n : ℕ => (φ x) ^ n) hk).symm.trans hpow
  rwa [pow_add, pow_mul, intMulAut_sq, one_pow, one_mul, pow_one] at hodd
