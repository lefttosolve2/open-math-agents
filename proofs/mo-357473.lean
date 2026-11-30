import OMAStatements.S_mo_357473
import Mathlib

lemma ge3_357473 (N p : ℕ) (hN : Odd N) (hp : p ∈ N.primeFactors) : 3 ≤ p ∧ p % 2 = 1 := by
  have h1 := Nat.odd_iff.mp (hN.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
  have h2 := (Nat.prime_of_mem_primeFactors hp).two_le
  omega

lemma small_357473 (N p : ℕ) (hN : Odd N) (hp : p ∈ N.primeFactors) (h : p < 13) :
    p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have h3 := ge3_357473 N p hN hp
  obtain ⟨h3, hodd⟩ := h3
  interval_cases p <;> first | omega | norm_num at hpp

lemma bound_357473 (x y z : ℕ) (hy : 3 ≤ y ∧ y % 2 = 1) (hz : 3 ≤ z ∧ z % 2 = 1) (h : y ≠ z)
    (hl : x * (y * z) < 195) : x < 13 := by
  have h15 : 15 ≤ y * z := by
    have h5 : 5 ≤ y ∨ 5 ≤ z := by omega
    rcases h5 with h5 | h5
    · exact Nat.mul_le_mul h5 hz.1
    · rw [mul_comm]
      exact Nat.mul_le_mul h5 hy.1
  have := Nat.mul_le_mul_left x h15
  omega

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_357473.main := by
  have p3 : Nat.Prime 3 := by norm_num
  have p5 : Nat.Prime 5 := by norm_num
  have p7 : Nat.Prime 7 := by norm_num
  have p13 : Nat.Prime 13 := by norm_num
  refine ⟨⟨⟨⟨by decide, p7.prime.squarefree, ?_⟩, ?_⟩, ?_⟩,
    ⟨⟨⟨by decide, ?_, ?_⟩, ?_⟩, ?_⟩, ⟨⟨⟨by decide, ?_, ?_⟩, ?_⟩, ?_⟩⟩
  · simp [p7.primeFactors]
  · intro n h
    have key : ∀ m < 8, m + Nat.totient m ≠ 7 := by decide +kernel
    exact key n (by omega) h
  · rintro N ⟨⟨ho, hs, hc⟩, hno⟩
    by_contra hlt
    have : N = 1 ∨ N = 3 ∨ N = 5 := by
      have := Nat.odd_iff.mp ho
      omega
    rcases this with rfl | rfl | rfl
    · simp at hc
    · exact hno 2 (by decide +kernel)
    · exact hno 3 (by decide +kernel)
  · show Squarefree (5 * 7)
    exact (Nat.squarefree_mul (by norm_num : Nat.Coprime 5 7)).mpr
      ⟨p5.prime.squarefree, p7.prime.squarefree⟩
  · rw [show (35 : ℕ) = 5 * 7 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
      p5.primeFactors, p7.primeFactors] <;> rfl
  · intro n h
    have key : ∀ m < 36, m + Nat.totient m ≠ 35 := by decide +kernel
    exact key n (by omega) h
  · rintro N ⟨⟨ho, hs, hc⟩, hno⟩
    by_contra hlt
    have hlt' : N < 35 := by omega
    obtain ⟨a, b, hab, hs2⟩ := Finset.card_eq_two.mp hc
    have ha : a ∈ N.primeFactors := by
      rw [hs2]
      simp
    have hb : b ∈ N.primeFactors := by
      rw [hs2]
      simp
    have hp := Nat.prod_primeFactors_of_squarefree hs
    rw [hs2, Finset.prod_pair hab] at hp
    subst hp
    have ga := ge3_357473 _ a ho ha
    have gb := ge3_357473 _ b ho hb
    have la : a < 13 := by nlinarith [Nat.mul_le_mul_left a gb.1]
    have lb : b < 13 := by nlinarith [Nat.mul_le_mul_right b ga.1]
    have : a * b = 15 ∨ a * b = 21 ∨ a * b = 33 := by
      rcases small_357473 _ a ho ha la with rfl | rfl | rfl | rfl <;>
        rcases small_357473 _ b ho hb lb with rfl | rfl | rfl | rfl <;>
        first | omega | exact absurd rfl hab
    have w9 : 9 + Nat.totient 9 = 15 := by decide +kernel
    have w11 : 11 + Nat.totient 11 = 21 := by decide +kernel
    have w17 : 17 + Nat.totient 17 = 33 := by decide +kernel
    rcases this with h | h | h
    · exact hno 9 (by rw [h]; exact w9)
    · exact hno 11 (by rw [h]; exact w11)
    · exact hno 17 (by rw [h]; exact w17)
  · show Squarefree (3 * 5 * 13)
    exact (Nat.squarefree_mul (by norm_num : Nat.Coprime (3 * 5) 13)).mpr
      ⟨(Nat.squarefree_mul (by norm_num : Nat.Coprime 3 5)).mpr
        ⟨p3.prime.squarefree, p5.prime.squarefree⟩, p13.prime.squarefree⟩
  · rw [show (195 : ℕ) = 3 * 5 * 13 by norm_num,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      p3.primeFactors, p5.primeFactors, p13.primeFactors] <;> rfl
  · intro n h
    have key : ∀ m < 196, m + Nat.totient m ≠ 195 := by decide +kernel
    exact key n (by omega) h
  · rintro N ⟨⟨ho, hs, hc⟩, hno⟩
    by_contra hlt
    have hlt' : N < 195 := by omega
    obtain ⟨a, b, c, hab, hac, hbc, hs3⟩ := Finset.card_eq_three.mp hc
    have ha : a ∈ N.primeFactors := by
      rw [hs3]
      simp
    have hb : b ∈ N.primeFactors := by
      rw [hs3]
      simp
    have hc' : c ∈ N.primeFactors := by
      rw [hs3]
      simp
    have hp := Nat.prod_primeFactors_of_squarefree hs
    rw [hs3, Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc] at hp
    subst hp
    have ga := ge3_357473 _ a ho ha
    have gb := ge3_357473 _ b ho hb
    have gc := ge3_357473 _ c ho hc'
    have la : a < 13 := bound_357473 a b c gb gc hbc hlt'
    have lb : b < 13 := bound_357473 b a c ga gc hac (by rw [mul_left_comm]; exact hlt')
    have lc : c < 13 := bound_357473 c a b ga gb hab (by
      have e : c * (a * b) = a * (b * c) := by ring
      rw [e]
      exact hlt')
    have : a * (b * c) = 105 ∨ a * (b * c) = 165 := by
      rcases small_357473 _ a ho ha la with rfl | rfl | rfl | rfl <;>
        rcases small_357473 _ b ho hb lb with rfl | rfl | rfl | rfl <;>
        rcases small_357473 _ c ho hc' lc with rfl | rfl | rfl | rfl <;>
        first | omega | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc
    have w53 : 53 + Nat.totient 53 = 105 := by decide +kernel
    have w83 : 83 + Nat.totient 83 = 165 := by decide +kernel
    rcases this with h | h
    · exact hno 53 (by rw [h]; exact w53)
    · exact hno 83 (by rw [h]; exact w83)
