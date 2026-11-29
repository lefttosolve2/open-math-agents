import OMAStatements.S_oeis_a066919
import Mathlib

/-!
Reduction oeis-a066919.R1 of A066919 (phi on even numbers, sigma on odd numbers, reach 1).

Two facts carry the whole iteration except for one obstruction.
* From an even number the map is phi, phi of a number above 2 is even and smaller, and
  phi 2 = 1; so every even starting value reaches 1 (strong induction).
* For odd n, sigma n is odd only when n is a perfect square: sigma n is the product of the
  geometric sums 1 + p + ... + p^e over the prime powers p^e of n, and for odd p such a sum
  has the parity of e + 1.  So an odd non-square goes to an even number in one step.
What is left is exactly the obstruction named in the OEIS entry: the orbit of an odd square
greater than 1 must leave the odd squares (that is, some iterate is even).  This is split by
the shape of the starting square: prime powers p^(2a) (where sigma p^(2a) a square is the
Nagell-Ljunggren equation) and squares with at least two distinct prime factors.
-/

namespace OMA.R_oeis_a066919_R1

open OMA.S_oeis_a066919

/-- Odd squares greater than 1 that are prime powers eventually reach an even number. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → Odd n → IsSquare n → n.primeFactors.card = 1 →
  ∃ k : ℕ, Even (step^[k] n)

/-- Odd squares with at least two distinct prime factors eventually reach an even number. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → Odd n → IsSquare n → 2 ≤ n.primeFactors.card →
  ∃ k : ℕ, Even (step^[k] n)

lemma step_pos (m : ℕ) (hm : 0 < m) : 0 < step m := by
  unfold step
  split_ifs
  · exact Nat.totient_pos.mpr hm
  · unfold sigma
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega

lemma iter_pos (k : ℕ) : ∀ m : ℕ, 0 < m → 0 < step^[k] m := by
  induction k with
  | zero => intro m hm; simpa using hm
  | succ k ih =>
    intro m hm
    rw [Function.iterate_succ_apply]
    exact ih _ (step_pos m hm)

lemma even_reach (m : ℕ) : 0 < m → Even m → ∃ k : ℕ, step^[k] m = 1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm he
    have h2 : m % 2 = 0 := Nat.even_iff.mp he
    have hs : step m = Nat.totient m := by unfold step; rw [if_pos h2]
    rcases Nat.lt_or_ge m 3 with hlt | hge
    · have hm2 : m = 2 := by omega
      subst hm2
      exact ⟨1, by simp [hs]⟩
    · have hlt : Nat.totient m < m := Nat.totient_lt m (by omega)
      have hp : 0 < Nat.totient m := Nat.totient_pos.mpr hm
      have hev : Even (Nat.totient m) := Nat.totient_even (by omega)
      obtain ⟨k, hk⟩ := ih _ hlt hp hev
      exact ⟨k + 1, by rw [Function.iterate_succ_apply, hs]; exact hk⟩

lemma geom_mod (p : ℕ) (hp : p % 2 = 1) (m : ℕ) :
    (∑ k ∈ Finset.range m, p ^ k) % 2 = m % 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    have : p ^ m % 2 = 1 := by rw [Nat.pow_mod, hp]; simp
    rw [this]
    omega

lemma sq_of_sigma_odd (n : ℕ) (hn : Odd n) (hs : ¬ Even (sigma n)) : IsSquare n := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  unfold sigma at hs
  rw [Nat.sum_divisors hn0] at hs
  have hfac : ∀ p ∈ n.primeFactors, n.factorization p % 2 = 0 := by
    intro p hp
    have hpo : p % 2 = 1 := by
      have hd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      exact Nat.odd_iff.mp (Odd.of_dvd_nat hn hd)
    have hodd : (∑ k ∈ Finset.range (n.factorization p + 1), p ^ k) % 2 = 1 := by
      by_contra hc
      apply hs
      apply even_iff_two_dvd.mpr
      exact dvd_trans (by omega) (Finset.dvd_prod_of_mem _ hp)
    rw [geom_mod p hpo] at hodd
    omega
  refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
  rw [← sq, ← Finset.prod_pow]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [← pow_mul]
  congr 1
  have := hfac p hp
  omega

lemma odd_nonsq_even (n : ℕ) (hn : Odd n) (hs : ¬ IsSquare n) : Even (step n) := by
  have h2 : ¬ n % 2 = 0 := by have := Nat.odd_iff.mp hn; omega
  have : step n = sigma n := by unfold step; rw [if_neg h2]
  rw [this]
  by_contra hc
  exact hs (sq_of_sigma_odd n hn hc)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a066919.main := by
  intro h1 h2 n hn
  rcases Nat.even_or_odd n with he | ho
  · exact even_reach n hn he
  · rcases Nat.lt_or_ge 1 n with hgt | hle
    · have hev : ∃ k : ℕ, Even (step^[k] n) := by
        by_cases hsq : IsSquare n
        · have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hgt
          have hc : 0 < n.primeFactors.card := Finset.card_pos.mpr hne
          rcases Nat.lt_or_ge n.primeFactors.card 2 with hc1 | hc2
          · exact h1 n hgt ho hsq (by omega)
          · exact h2 n hgt ho hsq hc2
        · exact ⟨1, by simpa using odd_nonsq_even n ho hsq⟩
      obtain ⟨k, hk⟩ := hev
      obtain ⟨j, hj⟩ := even_reach _ (iter_pos k n hn) hk
      exact ⟨j + k, by rw [Function.iterate_add_apply]; exact hj⟩
    · have : n = 1 := by omega
      exact ⟨0, by simp [this]⟩

end OMA.R_oeis_a066919_R1
