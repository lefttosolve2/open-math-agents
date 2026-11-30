import OMAStatements.S_mo_309781
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Group.Int.Units

-- Every automorphism f of ℤ is n ↦ n c with c = ±1, so f² = 1. For g ∈ ℤ/Nℤ, g^N = 1, so
-- φ(g)^N = φ(g)^2 = 1 and φ(g) = φ(g)^gcd(N, 2) = 1 for odd N.

namespace OMA.P309781

theorem aut_sq (f : MulAut (Multiplicative ℤ)) : f ^ 2 = 1 := by
  have hf : ∀ n : ℤ, f (Multiplicative.ofAdd n) =
      Multiplicative.ofAdd (n * (f (Multiplicative.ofAdd 1)).toAdd) := by
    intro n
    have e : Multiplicative.ofAdd n = (Multiplicative.ofAdd (1 : ℤ)) ^ n := by
      rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
    rw [e, map_zpow]
    conv_lhs => rw [← ofAdd_toAdd (f (Multiplicative.ofAdd 1)), ← ofAdd_zsmul, smul_eq_mul]
  set c := (f (Multiplicative.ofAdd 1)).toAdd with hc
  obtain ⟨d, hd⟩ : ∃ d : ℤ, f.symm (Multiplicative.ofAdd 1) = Multiplicative.ofAdd d :=
    ⟨_, (ofAdd_toAdd _).symm⟩
  have hdc : d * c = 1 := by
    have := congrArg f hd
    rw [MulEquiv.apply_symm_apply, hf] at this
    exact (Multiplicative.ofAdd.injective this).symm
  have hcc : c * c = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdc with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> rfl
  ext x
  rw [pow_two, MulAut.mul_apply, MulAut.one_apply]
  rw [← ofAdd_toAdd x, hf, hf, mul_assoc, hcc, mul_one]

end OMA.P309781

open OMA.P309781 in
theorem OMA.solution : type_of% @OMA.S_mo_309781.main := by
  intro N hN φ
  refine MonoidHom.ext fun g => ?_
  have hgN : g ^ N = 1 := by
    rw [← ofAdd_toAdd g, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero]
  have h1 : φ g ^ N = 1 := by rw [← map_pow, hgN, map_one]
  have h2 : φ g ^ 2 = 1 := aut_sq _
  have hg : Nat.gcd N 2 = 1 := Nat.coprime_two_right.2 hN
  have := (pow_gcd_eq_one (a := φ g) (m := N) (n := 2)).2 ⟨h1, h2⟩
  rw [hg, pow_one] at this
  rw [this, MonoidHom.one_apply]
