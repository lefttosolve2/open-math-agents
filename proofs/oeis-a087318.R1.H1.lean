import OMAReductions.R_oeis_a087318_R1
import Mathlib

-- 45 = 3^2 * 5 and 63 = 3^2 * 7 have prime signature {2, 1}; a number m with that signature is a^2 * b
-- with a, b prime. For 45^k + 1, and for 63^k + 1 with k even, m is 2 mod 4 and 1 mod 3, which forces
-- b = 2 and then 2 a^2 = 1 mod 3, impossible. For 63^k + 1 with k odd, 8 divides m and m > 8, which no
-- a^2 * b with a, b prime satisfies.

theorem OMA.solution : OMA.R_oeis_a087318_R1.H1 := by
  have hsig : ∀ q : ℕ, q.Prime → q ≠ 3 →
      OMA.S_oeis_a087318.primeSignature (3 ^ 2 * q) = 2 ::ₘ {1} := by
    intro q hq hq3
    have h9 : (3 : ℕ) ^ 2 ≠ 0 := by norm_num
    have hfac : (3 ^ 2 * q).factorization = Finsupp.single 3 2 + Finsupp.single q 1 := by
      rw [Nat.factorization_mul h9 hq.ne_zero, Nat.factorization_pow,
        Nat.prime_three.factorization, hq.factorization]
      simp
    have hsup : (3 ^ 2 * q).factorization.support = {3, q} := by
      rw [Nat.support_factorization, Nat.primeFactors_mul h9 hq.ne_zero,
        Nat.primeFactors_pow 3 (two_ne_zero), Nat.prime_three.primeFactors, hq.primeFactors]
      exact (Finset.insert_eq 3 {q}).symm
    have hval : ({3, q} : Finset ℕ).val = 3 ::ₘ {q} :=
      Finset.insert_val_of_notMem (by simpa using hq3.symm)
    unfold OMA.S_oeis_a087318.primeSignature
    rw [hsup, hfac, hval]
    simp [Finsupp.single_apply, hq3.symm]
  have hcore : ∀ m : ℕ, OMA.S_oeis_a087318.primeSignature m = 2 ::ₘ {1} → m ≠ 0 →
      ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a ^ 2 * b := by
    intro m hm hm0
    unfold OMA.S_oeis_a087318.primeSignature at hm
    obtain ⟨a, ha, hfa, hrest⟩ := (Multiset.map_eq_cons _ _ _ _).mpr hm
    obtain ⟨b, hb, hfb⟩ := Multiset.map_eq_singleton.mp hrest
    have hs : m.factorization.support.val = a ::ₘ {b} := by
      rw [← hb, Multiset.cons_erase ha]
    have hap : a.Prime := by
      by_contra h
      rw [Nat.factorization_eq_zero_of_not_prime m h] at hfa
      omega
    have hbp : b.Prime := by
      by_contra h
      rw [Nat.factorization_eq_zero_of_not_prime m h] at hfb
      omega
    have hprod : (m.factorization.support.val.map (fun p => p ^ m.factorization p)).prod = m :=
      Nat.prod_factorization_pow_eq_self hm0
    rw [hs] at hprod
    simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
      Multiset.prod_singleton, hfa, hfb, pow_one] at hprod
    exact ⟨a, b, hap, hbp, hprod.symm⟩
  have harith : ∀ a b : ℕ, a.Prime → b.Prime →
      ¬ ((a ^ 2 * b) % 4 = 2 ∧ (a ^ 2 * b) % 3 = 1) ∧
      ¬ ((a ^ 2 * b) % 8 = 0 ∧ 8 < a ^ 2 * b) := by
    intro a b ha hb
    rcases ha.eq_two_or_odd with rfl | ha2
    · have h4 : (2 : ℕ) ^ 2 = 4 := by norm_num
      rw [h4]
      rcases hb.eq_two_or_odd with rfl | hb2
      · constructor <;> omega
      · constructor <;> omega
    · have h8 : a ^ 2 % 8 = 1 := by
        have : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
        rcases this with h | h | h | h <;> simp [Nat.pow_mod, h]
      have h3 : a ^ 2 % 3 = 0 ∨ a ^ 2 % 3 = 1 := by
        have : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
        rcases this with h | h | h <;> simp [Nat.pow_mod, h]
      generalize a ^ 2 = A at h8 h3 ⊢
      rcases hb.eq_two_or_odd with rfl | hb2
      · constructor <;> omega
      · have hodd : (A * b) % 2 = 1 := by
          have hA : A % 2 = 1 := by omega
          simp [Nat.mul_mod, hA, hb2]
        generalize A * b = M at hodd ⊢
        constructor <;> omega
  have h45 : OMA.S_oeis_a087318.primeSignature 45 = 2 ::ₘ {1} := by
    have h := hsig 5 Nat.prime_five (by norm_num)
    rwa [show (3 : ℕ) ^ 2 * 5 = 45 by norm_num] at h
  have h63 : OMA.S_oeis_a087318.primeSignature 63 = 2 ::ₘ {1} := by
    have h := hsig 7 (by norm_num) (by norm_num)
    rwa [show (3 : ℕ) ^ 2 * 7 = 63 by norm_num] at h
  intro n hn k hk heq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl
  · rw [h45] at heq
    obtain ⟨a, b, ha, hb, hm⟩ := hcore _ heq (Nat.succ_ne_zero _)
    have h1 := (harith a b ha hb).1
    rw [← hm] at h1
    have e4 : 45 ^ k % 4 = 1 := by rw [Nat.pow_mod]; norm_num
    have e3 : 45 ^ k % 3 = 0 := by
      obtain ⟨c, hc⟩ := dvd_pow (show 3 ∣ 45 by norm_num) (by omega : k ≠ 0)
      omega
    exact h1 ⟨by omega, by omega⟩
  · rw [h63] at heq
    obtain ⟨a, b, ha, hb, hm⟩ := hcore _ heq (Nat.succ_ne_zero _)
    have h1 := harith a b ha hb
    rw [← hm] at h1
    have e3 : 63 ^ k % 3 = 0 := by
      obtain ⟨c, hc⟩ := dvd_pow (show 3 ∣ 63 by norm_num) (by omega : k ≠ 0)
      omega
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have e4 : 63 ^ (j + j) % 4 = 1 := by
        rw [← two_mul, pow_mul, Nat.pow_mod]; norm_num
      exact h1.1 ⟨by omega, by omega⟩
    · have e8 : 63 ^ (2 * j + 1) % 8 = 7 := by
        rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
      have hbig : 63 ≤ 63 ^ (2 * j + 1) :=
        calc 63 = 63 ^ 1 := by norm_num
          _ ≤ 63 ^ (2 * j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      generalize 63 ^ (2 * j + 1) = X at e8 hbig h1
      exact h1.2 ⟨by omega, by omega⟩
