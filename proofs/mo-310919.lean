import OMAStatements.S_mo_310919
import Mathlib

-- Problem: mo-310919, the class of σ(m²) mod 4 for an odd perfect number p^k m² in Euler's form.
-- Credit: @ivillar
--
-- σ(p^k) σ(m²) = 2 p^k m². With k = 4j + 1, σ(p^k) = 1 + p + ... + p^(4j+1) is congruent to
-- (1 + p)(2j + 1) mod 8 (pair the terms; p² ≡ 1 mod 8). Writing σ(p^k) = 2T, T σ(m²) = p^k m² ≡ 1 mod 4, so
-- σ(m²) ≡ T mod 4, and T mod 4 is read off from p mod 8 and j mod 2, i.e. from p and k mod 8.

namespace MO310919

open Finset

lemma geom2 (p : ℕ) (hp : p % 8 = 1 ∨ p % 8 = 5) :
    ∀ t : ℕ, (∑ i ∈ range (2 * t), p ^ i) % 8 = ((1 + p) * t) % 8 := by
  have hsq : p ^ 2 % 8 = 1 := by
    have h := Nat.pow_mod p 2 8
    rcases hp with h' | h' <;> rw [h'] at h <;> norm_num at h <;> exact h
  have hev : ∀ t : ℕ, p ^ (2 * t) % 8 = 1 := by
    intro t
    have h := Nat.pow_mod (p ^ 2) t 8
    rw [hsq, one_pow] at h
    rw [pow_mul]
    omega
  have hod : ∀ t : ℕ, p ^ (2 * t + 1) % 8 = p % 8 := by
    intro t
    have h := Nat.mul_mod (p ^ (2 * t)) p 8
    rw [hev t, one_mul, Nat.mod_mod] at h
    rw [pow_succ]
    exact h
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    have e : 2 * (t + 1) = 2 * t + 1 + 1 := by ring
    rw [e, sum_range_succ, sum_range_succ]
    have h1 := hev t
    have h2 := hod t
    have hr : (1 + p) * (t + 1) = (1 + p) * t + 1 + p := by ring
    rw [hr]
    omega

end MO310919

open ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_mo_310919.main := by
  intro p k m hp hp4 hk4 hcop hodd hperf
  have hcop' : Nat.Coprime (p ^ k) (m ^ 2) := Nat.Coprime.pow k 2 hcop
  have hmul : sigma 1 (p ^ k * m ^ 2) = sigma 1 (p ^ k) * sigma 1 (m ^ 2) :=
    isMultiplicative_sigma.map_mul_of_coprime hcop'
  rw [sigma_one_apply_prime_pow hp] at hmul
  have hm : Odd m := (Nat.odd_pow_iff two_ne_zero).mp (Nat.odd_mul.mp hodd).2
  have hm2 : m ^ 2 % 4 = 1 := by
    obtain ⟨t, ht⟩ := hm
    have : m ^ 2 = 4 * (t * t + t) + 1 := by rw [ht]; ring
    rw [this]
    omega
  have hpk : p ^ k % 4 = 1 := by
    have h := Nat.pow_mod p k 4
    rw [hp4, one_pow] at h
    omega
  have hp8 : p % 8 = 1 ∨ p % 8 = 5 := by omega
  obtain ⟨j, hj⟩ : ∃ j, k = 4 * j + 1 := ⟨k / 4, by omega⟩
  have hk2 : k + 1 = 2 * (2 * j + 1) := by omega
  have hSmod : (∑ i ∈ Finset.range (k + 1), p ^ i) % 8 = ((1 + p) * (2 * j + 1)) % 8 := by
    rw [hk2]; exact MO310919.geom2 p hp8 (2 * j + 1)
  generalize hS : (∑ i ∈ Finset.range (k + 1), p ^ i) = S at hSmod hmul
  generalize hs : sigma 1 (m ^ 2) = s at hmul ⊢
  -- S % 8 is 2 or 6, according to p and k mod 8
  have hS8 : (S % 8 = 2 ∧ p % 8 = k % 8) ∨ (S % 8 = 6 ∧ p % 8 = (k + 4) % 8) := by
    have hm8 := Nat.mul_mod (1 + p) (2 * j + 1) 8
    have h2j : (2 * j + 1) % 8 = 1 ∨ (2 * j + 1) % 8 = 3 ∨ (2 * j + 1) % 8 = 5 ∨
        (2 * j + 1) % 8 = 7 := by omega
    have h1p : (1 + p) % 8 = 2 ∨ (1 + p) % 8 = 6 := by omega
    rcases h1p with h1p | h1p <;> rcases h2j with h | h | h | h <;> rw [h1p, h] at hm8 <;> omega
  obtain ⟨T, hT⟩ : ∃ T, S = 2 * T := ⟨S / 2, by omega⟩
  have hTs : T * s = p ^ k * m ^ 2 := by
    have h := hperf
    rw [hmul, hT] at h
    have : 2 * (T * s) = 2 * (p ^ k * m ^ 2) := by rw [← h]; ring
    omega
  have hX : (p ^ k * m ^ 2) % 4 = 1 := by
    have h := Nat.mul_mod (p ^ k) (m ^ 2) 4
    rw [hpk, hm2] at h
    omega
  have hTs4 := Nat.mul_mod T s 4
  rw [hTs, hX] at hTs4
  have hs4 : s % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rcases hS8 with ⟨h8, hpk8⟩ | ⟨h8, hpk8⟩
  · have hT4 : T % 4 = 1 := by omega
    rw [hT4] at hTs4
    omega
  · have hT4 : T % 4 = 3 := by omega
    rw [hT4] at hTs4
    omega
