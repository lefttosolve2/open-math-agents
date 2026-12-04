import OMAStatements.S_mo_309781
import Mathlib

-- Every automorphism f of the infinite cyclic group is x -> x^u with u a unit of Z,
-- so f^2 = 1. Every element x of Multiplicative (ZMod N) has x^N = 1. With N odd,
-- phi x = (phi x)^N * ((phi x)^2)^(-k) = 1.

theorem OMA.sq_eq_one (f : MulAut (Multiplicative ℤ)) : f * f = 1 := by
  set u : ℤ := Multiplicative.toAdd (f (Multiplicative.ofAdd 1)) with hu
  have hf : ∀ n : ℤ, f (Multiplicative.ofAdd n) = Multiplicative.ofAdd (n * u) := by
    intro n
    have h1 : (Multiplicative.ofAdd n : Multiplicative ℤ) = (Multiplicative.ofAdd 1) ^ n := by
      rw [← ofAdd_zsmul]; simp
    rw [h1, map_zpow]
    have h2 : f (Multiplicative.ofAdd 1) = Multiplicative.ofAdd u := by
      rw [hu]; rfl
    rw [h2, ← ofAdd_zsmul]
    simp
  obtain ⟨y, hy⟩ := f.surjective (Multiplicative.ofAdd 1)
  have h3 := hf (Multiplicative.toAdd y)
  rw [ofAdd_toAdd, hy] at h3
  have h4 : Multiplicative.toAdd y * u = 1 := (Multiplicative.ofAdd.injective h3).symm
  have h5 : IsUnit u := IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h4)
  have h6 : u * u = 1 := by
    rcases Int.isUnit_iff.mp h5 with h | h <;> rw [h] <;> norm_num
  ext x
  have hx : x = Multiplicative.ofAdd (Multiplicative.toAdd x) := rfl
  rw [MulAut.mul_apply, MulAut.one_apply, hx, hf, hf, mul_assoc, h6, mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_309781.main := by
  intro N hN φ
  refine MonoidHom.ext fun x => ?_
  rw [MonoidHom.one_apply]
  have h1 : x ^ N = 1 := by
    have : x ^ N = Multiplicative.ofAdd (N • Multiplicative.toAdd x) := rfl
    rw [this]
    simp
  have h2 : (φ x) ^ N = 1 := by
    rw [← map_pow, h1, map_one]
  have h3 : (φ x) ^ 2 = 1 := by
    rw [sq]; exact OMA.sq_eq_one (φ x)
  obtain ⟨k, hk⟩ := hN
  have h4 : (φ x) ^ (2 * k + 1) = 1 := hk ▸ h2
  rw [pow_succ, pow_mul, h3, one_pow, one_mul] at h4
  exact h4
