import OMAReductions.R_oeis_a294730_R1
import Mathlib

/-!
# Classification of multiples of 6 with `2n` divisors (for prime `n`)

If `0 < m`, `6 ∣ m`, `n.Prime`, and `m.divisors.card = 2 * n`, then `2` and `3` belong to
`m.primeFactors`, so `2 * n = (e₂ + 1) * (e₃ + 1) * ∏_{p ≠ 2, 3} (e_p + 1)` with `e₂, e₃ ≥ 1`.
Primality of `n` forces `m.primeFactors = {2, 3}` and `{e₂ + 1, e₃ + 1} = {2, n}`, giving
`m = 3 * 2 ^ (n - 1)` or `m = 2 * 3 ^ (n - 1)`.
-/

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_oeis_a294730_R1.H1 := by
  intro m n hm0 h6m hn hdiv
  have hmne : m ≠ 0 := hm0.ne'
  have h2m : 2 ∣ m := dvd_trans (by decide : 2 ∣ 6) h6m
  have h3m : 3 ∣ m := dvd_trans (by decide : 3 ∣ 6) h6m
  have h2mem : 2 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2m, hmne⟩
  have h3mem : 3 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3m, hmne⟩
  have he2 : 1 ≤ m.factorization 2 := Nat.prime_two.factorization_pos_of_dvd hmne h2m
  have he3 : 1 ≤ m.factorization 3 := Nat.prime_three.factorization_pos_of_dvd hmne h3m
  have hprod : ∏ p ∈ m.primeFactors, (m.factorization p + 1) = 2 * n := by
    rw [← Nat.card_divisors hmne, hdiv]
  have hsub : ({2, 3} : Finset ℕ) ⊆ m.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption
  have hsplit : (m.factorization 2 + 1) * (m.factorization 3 + 1) *
      ∏ p ∈ m.primeFactors \ {2, 3}, (m.factorization p + 1) = 2 * n := by
    have h1 := (Finset.prod_sdiff hsub (f := fun p => m.factorization p + 1)).symm
    rw [Finset.prod_pair (by decide : (2 : ℕ) ≠ 3)] at h1
    rw [mul_comm, ← h1, hprod]
  let a := m.factorization 2 + 1
  let b := m.factorization 3 + 1
  let R := ∏ p ∈ m.primeFactors \ {2, 3}, (m.factorization p + 1)
  have ha2 : 2 ≤ a := by dsimp [a]; omega
  have hb2 : 2 ≤ b := by dsimp [b]; omega
  have hsplit' : a * b * R = 2 * n := hsplit
  have hR1 : R = 1 := by
    by_contra hRne
    have hR0 : 0 < R := Finset.prod_pos fun p _ => Nat.succ_pos _
    have hR2 : 2 ≤ R := by omega
    have hn_le : n ∣ a ∨ n ∣ b * R := by
      have hndvd : n ∣ a * (b * R) := ⟨2, by rw [← mul_assoc, hsplit', mul_comm]⟩
      exact hn.dvd_mul.mp hndvd
    have hn_pos : 0 < n := hn.pos
    rcases hn_le with hna | hnbR
    · have hna_ge : n ≤ a := Nat.le_of_dvd (by omega) hna
      have h4 : 4 * n ≤ a * b * R := by
        calc 4 * n = n * 2 * 2 := by ring
          _ ≤ a * b * R := Nat.mul_le_mul (Nat.mul_le_mul hna_ge hb2) hR2
      omega
    · rcases hn.dvd_mul.mp hnbR with hnb | hnR
      · have hnb_ge : n ≤ b := Nat.le_of_dvd (by omega) hnb
        have h4 : 4 * n ≤ a * b * R := by
          calc 4 * n = 2 * n * 2 := by ring
            _ ≤ a * b * R := Nat.mul_le_mul (Nat.mul_le_mul ha2 hnb_ge) hR2
        omega
      · have hnR_ge : n ≤ R := Nat.le_of_dvd (by omega) hnR
        have h4 : 4 * n ≤ a * b * R := by
          calc 4 * n = 2 * 2 * n := by ring
            _ ≤ a * b * R := Nat.mul_le_mul (Nat.mul_le_mul ha2 hb2) hnR_ge
        omega
  have hab_eq : a * b = 2 * n := by
    rw [hR1, mul_one] at hsplit'
    exact hsplit'
  have hpf_eq : m.primeFactors = {2, 3} := by
    apply Finset.Subset.antisymm _ hsub
    intro p hp
    by_contra hpnot
    have hp_sdiff : p ∈ m.primeFactors \ {2, 3} := Finset.mem_sdiff.mpr ⟨hp, hpnot⟩
    have hpe : 1 ≤ m.factorization p :=
      (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hmne (Nat.dvd_of_mem_primeFactors hp)
    have hdvd : m.factorization p + 1 ∣ R := Finset.dvd_prod_of_mem _ hp_sdiff
    rw [hR1] at hdvd
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have hm_fac : m = 2 ^ m.factorization 2 * 3 ^ m.factorization 3 := by
    have h1 := Nat.prod_factorization_pow_eq_self hmne
    rw [Finsupp.prod, Nat.support_factorization, hpf_eq,
      Finset.prod_pair (by decide : (2 : ℕ) ≠ 3)] at h1
    exact h1.symm
  have hcases : (a = n ∧ b = 2) ∨ (a = 2 ∧ b = n) := by
    have hndvd : n ∣ a * b := ⟨2, by rw [hab_eq, mul_comm]⟩
    rcases hn.dvd_mul.mp hndvd with hna | hnb
    · obtain ⟨k, hk⟩ := hna
      have hk_pos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | h
        · simp at hk
        · exact h
      have hkb : k * b = 2 := by
        have : n * (k * b) = n * 2 := by rw [← mul_assoc, ← hk, hab_eq, mul_comm]
        exact Nat.eq_of_mul_eq_mul_left hn.pos this
      have hk1 : k = 1 := by nlinarith
      left
      exact ⟨by rw [hk, hk1, mul_one], by rw [hk1, one_mul] at hkb; exact hkb⟩
    · obtain ⟨k, hk⟩ := hnb
      have hk_pos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | h
        · simp at hk
        · exact h
      have hka : k * a = 2 := by
        have : n * (k * a) = n * 2 := by
          calc n * (k * a) = a * (n * k) := by ring
            _ = a * b := by rw [← hk]
            _ = n * 2 := by rw [hab_eq, mul_comm]
        exact Nat.eq_of_mul_eq_mul_left hn.pos this
      have hk1 : k = 1 := by nlinarith
      right
      exact ⟨by rw [hk1, one_mul] at hka; exact hka, by rw [hk, hk1, mul_one]⟩
  rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · left
    have h2 : m.factorization 2 = n - 1 := by dsimp [a] at ha; omega
    have h3 : m.factorization 3 = 1 := by dsimp [b] at hb; omega
    rw [hm_fac, h2, h3, pow_one, mul_comm]
  · right
    have h2 : m.factorization 2 = 1 := by dsimp [a] at ha; omega
    have h3 : m.factorization 3 = n - 1 := by dsimp [b] at hb; omega
    rw [hm_fac, h2, h3, pow_one]
