import OMAStatements.S_oeis_a397307
import Mathlib

/-!
# A397307: primes `n - 2^k` versus representations `n = p + 2^k`

The map `k ↦ n - 2^k` is a bijection from the exponents `k ≥ 1` with `n - 2^k` prime onto the primes
`p` with `p + 2^k = n` for some `k ≥ 1`. A prime value `n - 2^k ≥ 2` forces `2^k ≤ n`, so
`(n - 2^k) + 2^k = n`; the map is injective because `2^k` determines `k`; and a representation
`p + 2^k = n` gives back `k` with `n - 2^k = p`.
-/

namespace OMA.PA397307

open OMA.S_oeis_a397307

theorem main' : ∀ n : ℕ, 1 ≤ n → a n = (primeRepresentations n).card := by
  intro n _
  classical
  unfold a exponents primeRepresentations
  apply Finset.card_bij (fun k _ => n - 2 ^ k)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    obtain ⟨hkn, hk1, hp⟩ := hk
    have hle : 2 ^ k ≤ n := by
      by_contra h
      have : n - 2 ^ k = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [this] at hp
      exact Nat.not_prime_zero hp
    refine ⟨Nat.lt_succ_of_le (Nat.sub_le n _), hp, k, hkn, hk1, Nat.sub_add_cancel hle⟩
  · intro k₁ hk₁ k₂ hk₂ h
    simp only [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
    have h1 : 2 ^ k₁ ≤ n := by
      by_contra hc
      have : n - 2 ^ k₁ = 0 := Nat.sub_eq_zero_of_le (by omega)
      exact Nat.not_prime_zero (this ▸ hk₁.2.2)
    have h2 : 2 ^ k₂ ≤ n := by
      by_contra hc
      have : n - 2 ^ k₂ = 0 := Nat.sub_eq_zero_of_le (by omega)
      exact Nat.not_prime_zero (this ▸ hk₂.2.2)
    have hpow : 2 ^ k₁ = 2 ^ k₂ := by
      generalize 2 ^ k₁ = A at *
      generalize 2 ^ k₂ = B at *
      omega
    exact Nat.pow_right_injective le_rfl hpow
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨_, hpp, k, hk, hk1, hsum⟩ := hp
    refine ⟨k, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨hk, hk1, ?_⟩
      rw [show n - 2 ^ k = p by rw [← hsum]; exact Nat.add_sub_cancel _ _]
      exact hpp
    · show n - 2 ^ k = p
      rw [← hsum]; exact Nat.add_sub_cancel _ _

end OMA.PA397307

theorem OMA.solution : type_of% @OMA.S_oeis_a397307.main := OMA.PA397307.main'
