import OMAStatements.S_mo_309781
import Mathlib

namespace Mo309781Proof

lemma aut_sq (σ : MulAut (Multiplicative ℤ)) : σ * σ = 1 := by
  set k : ℤ := Multiplicative.toAdd (σ (Multiplicative.ofAdd 1)) with hk
  have hform : ∀ n : ℤ, σ (Multiplicative.ofAdd n) = Multiplicative.ofAdd (n * k) := by
    intro n
    have h1 : Multiplicative.ofAdd n = (Multiplicative.ofAdd (1 : ℤ)) ^ n := by
      rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
    rw [h1, map_zpow]
    have h2 : σ (Multiplicative.ofAdd 1) = Multiplicative.ofAdd k := rfl
    rw [h2, ← ofAdd_zsmul, smul_eq_mul]
  obtain ⟨m, hm⟩ := σ.surjective (Multiplicative.ofAdd 1)
  have hm' : Multiplicative.toAdd m * k = 1 := by
    have := hform (Multiplicative.toAdd m)
    rw [ofAdd_toAdd, hm] at this
    exact (Multiplicative.ofAdd.injective this).symm
  have hk2 : k * k = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hm' with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> norm_num
  ext x
  rw [MulAut.mul_apply, MulAut.one_apply, ← ofAdd_toAdd x, hform, hform, mul_assoc, hk2, mul_one]

end Mo309781Proof

theorem OMA.solution : type_of% @OMA.S_mo_309781.main := by
  intro N hN φ
  refine MonoidHom.ext fun x => ?_
  rw [MonoidHom.one_apply]
  obtain ⟨m, hm⟩ := hN
  have hxN : x ^ N = 1 := by
    rw [← ofAdd_toAdd x, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero]
  have h1 : φ x ^ N = 1 := by rw [← map_pow, hxN, map_one]
  have h2 : φ x ^ 2 = 1 := by rw [sq]; exact Mo309781Proof.aut_sq _
  have key : ∀ y : MulAut (Multiplicative ℤ), y ^ (2 * m + 1) = 1 → y ^ 2 = 1 → y = 1 := by
    intro y hy1 hy2
    rw [pow_succ, pow_mul, hy2, one_pow, one_mul] at hy1
    exact hy1
  exact key _ (by rw [← hm]; exact h1) h2
