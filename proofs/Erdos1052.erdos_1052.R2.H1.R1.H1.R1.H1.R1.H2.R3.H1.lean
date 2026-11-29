import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1_H2_R3.H1 := by
  intro n _hn
  dsimp only
  intro _hS ha
  set a := n.factorization 2
  let f : ℕ → ℕ := fun k => if k = 6 ∨ k = 10 ∨ k = 14 then 5 else if k = 12 then 17 else 3
  have hf_prime : ∀ k : ℕ, (f k).Prime := by
    intro k
    dsimp only [f]
    split_ifs <;> decide
  have hgcd : ∀ x y : Fin 15, y.val < x.val → y.val ∣ x.val →
      Nat.gcd (2 ^ x.val + 1) (2 ^ y.val + 1) ∣ f x.val ^ 2 := by
    decide
  refine Finset.card_le_one.mpr ?_
  intro p hp q hq
  have hp_eq : ∀ r ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).filter
      (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) < 2 * a ∧
        2 ^ (a.factorization 2 + 1) ∣ p - 1 ∧
        ∃ d ∈ Finset.range a, d ∣ a ∧ p ∣ 2 ^ d + 1), r = f a := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hrR, hra, _, _, d, hd_lt, hd_dvd, hrd⟩
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hrR).1
    have hd_lt' : d < a := Finset.mem_range.mp hd_lt
    have hdiv_gcd : r ∣ Nat.gcd (2 ^ a + 1) (2 ^ d + 1) := Nat.dvd_gcd hra hrd
    have hgcd_dvd : Nat.gcd (2 ^ a + 1) (2 ^ d + 1) ∣ f a ^ 2 :=
      hgcd ⟨a, by omega⟩ ⟨d, by omega⟩ hd_lt' hd_dvd
    have hr_dvd_f : r ∣ f a := hr_prime.dvd_of_dvd_pow (hdiv_gcd.trans hgcd_dvd)
    exact (Nat.prime_dvd_prime_iff_eq hr_prime (hf_prime a)).mp hr_dvd_f
  exact (hp_eq p hp).trans (hp_eq q hq).symm
