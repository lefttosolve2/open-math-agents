import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R3_H1_R1
import Mathlib

/-!
# Step Erdos1052.erdos_1052.R2.H2.R10.H2.R3.H1.R1.H1

A prime divisor of `2 ^ a + 1` is never congruent to `7` modulo `8`.  If `p ≡ 7 (mod 8)`
then `2` is a quadratic residue mod `p` (`ZMod.exists_sq_eq_two_iff`), so
`2 ^ (p / 2) ≡ 1 (mod p)` by Euler's criterion (`ZMod.euler_criterion`).  But
`2 ^ a ≡ -1 (mod p)` forces the multiplicative order of `2` mod `p` to divide `2 * a`
while not dividing `a`, hence to be even — impossible, since it divides the odd
number `p / 2`.  Therefore `(1 + p).factorization 2 ≤ 2`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R3_H1_R1.H1 := by
  intro a p hp hdvd
  rcases Nat.eq_zero_or_pos a with ha0 | ha
  · -- a = 0: 2 ^ 0 + 1 = 2, so p = 2 and the goal valuation is 0
    subst ha0
    have hp2 : p = 2 := by
      have h : p ∣ 2 := by simpa using hdvd
      rcases (Nat.dvd_prime Nat.prime_two).mp h with h1 | h1
      · exact absurd h1 (by have := hp.two_le; omega)
      · exact h1
    rw [hp2]
    have h3 : ¬ (2 : ℕ) ∣ 3 := by decide
    rw [show (1 + 2 : ℕ) = 3 from rfl, Nat.factorization_eq_zero_of_not_dvd h3]
    exact Nat.zero_le _
  · -- main case: a ≥ 1
    by_contra hcon
    have hp2 : p ≠ 2 := by
      intro he
      subst he
      obtain ⟨b, hb⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
      subst hb
      rw [Nat.pow_succ] at hdvd
      omega
    have h3 : 3 ≤ (1 + p).factorization 2 := by omega
    have h8 : (2 : ℕ) ^ 3 ∣ 1 + p :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two
        (by exact ne_of_gt (by omega) : (1 : ℕ) + p ≠ 0)).mpr h3
    rw [show (2 : ℕ) ^ 3 = 8 from by norm_num] at h8
    obtain ⟨m, hm⟩ := h8
    have hp8 : p % 8 = 7 := by omega
    have : Fact p.Prime := ⟨hp⟩
    have hne2 : (2 : ZMod p) ≠ 0 := by
      intro hc
      have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hc
      rcases (Nat.dvd_prime Nat.prime_two).mp hd2 with h1 | h1
      · exact absurd h1 (by have := hp.two_le; omega)
      · exact hp2 h1
    -- 2 is a square mod p (p ≡ 7 mod 8), so Euler gives 2 ^ (p/2) ≡ 1
    have hsq : IsSquare (2 : ZMod p) := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inr hp8)
    have heuler : (2 : ZMod p) ^ (p / 2) = 1 := (ZMod.euler_criterion p hne2).mp hsq
    -- work with the unit u of value 2 in (ZMod p)ˣ
    let u : (ZMod p)ˣ := Units.mk0 (2 : ZMod p) hne2
    have huval : ∀ n : ℕ, ((u ^ n : (ZMod p)ˣ) : ZMod p) = (2 : ZMod p) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, Units.val_mul, ih, Units.val_mk0, pow_succ]
    -- 2 ^ a ≡ -1 (mod p)
    have hneg : (2 : ZMod p) ^ a = -1 := by
      have h0 : (((2 ^ a + 1 : ℕ) : ZMod p)) = 0 := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) p).mpr hdvd
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at h0
      norm_num at h0
      exact eq_neg_of_add_eq_zero_left h0
    -- the order of u divides p / 2 (Euler) and 2 * a, but not a (2 ^ a ≡ -1 ≠ 1)
    have hum : (u : (ZMod p)ˣ) ^ (p / 2) = 1 := by
      have hv : ((u ^ (p / 2) : (ZMod p)ˣ) : ZMod p) = 1 := by rw [huval]; exact heuler
      exact Units.ext hv
    have ht2 : orderOf u ∣ 2 * a := by
      rw [orderOf_dvd_iff_pow_eq_one]
      have hv : ((u ^ (2 * a) : (ZMod p)ˣ) : ZMod p) = 1 := by
        rw [huval]
        have hsq2 : (2 : ZMod p) ^ (2 * a) = ((2 : ZMod p) ^ a) ^ 2 := by
          have hexp : (2 : ℕ) * a = a + a := by ring
          rw [hexp, pow_add, pow_two]
        rw [hsq2, hneg]
        norm_num
      exact Units.ext hv
    have htnot : ¬ orderOf u ∣ a := by
      intro htd
      have hu1 : (u : (ZMod p)ˣ) ^ a = 1 := orderOf_dvd_iff_pow_eq_one.mp htd
      have hc2 : ((u ^ a : (ZMod p)ˣ) : ZMod p) = 1 := by rw [hu1]; simp
      rw [huval, hneg] at hc2
      -- -1 = 1 in ZMod p, so 2 = 0, so p = 2, contradiction
      have h12 : (1 : ZMod p) = (-1 : ZMod p) := hc2.symm
      have hzero : ((2 : ℕ) : ZMod p) = 0 := by
        calc (2 : ZMod p) = 1 + 1 := by norm_num
          _ = (-1 : ZMod p) + 1 := by rw [← h12]
          _ = 0 := by ring
      rcases (Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp hzero) with h1 | h1
      · exact absurd h1 (by have := hp.two_le; omega)
      · exact hp2 h1
    -- the order divides the odd number p / 2, hence is odd; but t ∣ 2 * a, t ∤ a makes it even
    rcases Nat.mod_two_eq_zero_or_one (orderOf u) with hz | ho
    · have hk : orderOf u = 2 * (orderOf u / 2) := by omega
      have htp2 : orderOf u ∣ p / 2 := by
        rw [orderOf_dvd_iff_pow_eq_one]
        exact hum
      obtain ⟨c, hc⟩ := htp2
      have hpo : p / 2 % 2 = 1 := by omega
      rw [hc, hk] at hpo
      have hd2 : 2 ∣ (2 * (orderOf u / 2) * c) := ⟨orderOf u / 2 * c, by ring⟩
      have hz2 : (2 * (orderOf u / 2) * c) % 2 = 0 := (Nat.dvd_iff_mod_eq_zero).mp hd2
      omega
    · have hc2 : (orderOf u).Coprime 2 := Nat.coprime_two_right.mpr ⟨orderOf u / 2, by omega⟩
      have ht2' : orderOf u ∣ a * 2 := by rw [Nat.mul_comm]; exact ht2
      exact htnot (hc2.dvd_of_dvd_mul_right ht2')
