import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R3
import Mathlib

/-!
A repeated prime fed by a simple prime is odd, so it is 1 or 3 mod 4.
Each residue gets its own bound on the supplied power.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R3_H3_R1

private theorem mod4_of_odd_prime {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) :
    q % 4 = 1 ∨ q % 4 = 3 := by
  have hodd : q % 2 = 1 := by
    rcases Nat.Prime.eq_two_or_odd hq with rfl | h
    · exact absurd rfl h2
    · exact h
  have hlt : q % 4 < 4 := Nat.mod_lt q (by decide)
  have hd : 2 ∣ 4 := by decide
  have hmod : (q % 4) % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd q hd, hodd]
  omega

private theorem le_sum (a b : ℕ) : a ≤ a + b ∧ b ≤ a + b := by
  omega

def H1 : Prop :=
  (∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)) →
  (∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1) →
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card → ∀ q ∈ R, (∃ p ∈ S, q ∣ p + 1) →
      q % 4 = 1 →
      q ^ min (n.factorization q) (∑ p ∈ S, (p + 1).factorization q) ≤ M

def H2 : Prop :=
  (∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)) →
  (∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1) →
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card → ∀ q ∈ R, (∃ p ∈ S, q ∣ p + 1) →
      q % 4 = 3 →
      q ^ min (n.factorization q) (∑ p ∈ S, (p + 1).factorization q) ≤ M

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R3.H3 := by
  intro h1 h3
  intro hcop hled
  obtain ⟨M1, k1⟩ := h1 hcop hled
  obtain ⟨M3, k3⟩ := h3 hcop hled
  refine ⟨M1 + M3, ?_⟩
  intro n hn S R hcard q hq hfeed
  have hs := le_sum M1 M3
  have hmem : q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) := hq
  obtain ⟨hfac, hcond⟩ := Finset.mem_filter.mp hmem
  have hprime : q.Prime := Nat.prime_of_mem_primeFactors hfac
  rcases mod4_of_odd_prime hprime hcond.1 with h4 | h4
  · exact (k1 n hn hcard q hq hfeed h4).trans hs.1
  · exact (k3 n hn hcard q hq hfeed h4).trans hs.2

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R3_H3_R1
