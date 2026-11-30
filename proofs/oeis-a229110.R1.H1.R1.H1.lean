import OMAReductions.R_oeis_a229110_R1_H1_R1

-- Step oeis-a229110.R1.H1.R1.H1: no odd square is perfect.
-- The divisors of an odd number are odd, so sigma(n) has the parity of the number of divisors,
-- and a square has an odd number of divisors (a product of factors 2e + 1). So sigma(n) is odd, 2n is even.

namespace OMA_a229110_H1

open Finset

lemma sigmaFun_eq (n : ℕ) (hn : n ≠ 0) :
    OMA.S_oeis_a229110.sigmaFun n = ∑ d ∈ n.divisors, d := by
  unfold OMA.S_oeis_a229110.sigmaFun
  congr 1
  ext d
  simp only [mem_filter, mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨_, h⟩
    exact ⟨Nat.dvd_of_mod_eq_zero h, hn⟩
  · rintro ⟨h, _⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero hn), Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h⟩,
      Nat.mod_eq_zero_of_dvd h⟩

lemma card_divisors_sq_odd (m : ℕ) (hm : m ≠ 0) : Odd (m ^ 2).divisors.card := by
  rw [Nat.card_divisors (pow_ne_zero 2 hm)]
  apply Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one
  intro p _
  rw [Nat.factorization_pow]
  simp only [Finsupp.smul_apply, smul_eq_mul]
  exact ⟨m.factorization p, by ring⟩

lemma sum_odd_parity (s : Finset ℕ) (h : ∀ d ∈ s, d % 2 = 1) :
    (∑ d ∈ s, d) % 2 = s.card % 2 := by
  rw [Finset.sum_nat_mod, Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul, mul_one]

theorem main : OMA.R_oeis_a229110_R1_H1_R1.H1 := by
  intro n hodd hsq
  obtain ⟨m, rfl⟩ := hsq
  have hn : m * m ≠ 0 := by
    rintro h
    rw [h] at hodd
    exact absurd hodd (by decide)
  have hm : m ≠ 0 := by rintro rfl; simp at hn
  rw [sigmaFun_eq _ hn]
  intro heq
  have hdiv : ∀ d ∈ (m * m).divisors, d % 2 = 1 := by
    intro d hd
    have hdvd := Nat.dvd_of_mem_divisors hd
    have : Odd d := Odd.of_dvd_nat hodd hdvd
    exact Nat.odd_iff.mp this
  have hpar := sum_odd_parity _ hdiv
  have hcard : Odd (m * m).divisors.card := by
    have := card_divisors_sq_odd m hm
    rwa [sq] at this
  rw [heq, Nat.odd_iff.mp hcard] at hpar
  omega

end OMA_a229110_H1

theorem OMA.solution : OMA.R_oeis_a229110_R1_H1_R1.H1 := OMA_a229110_H1.main
