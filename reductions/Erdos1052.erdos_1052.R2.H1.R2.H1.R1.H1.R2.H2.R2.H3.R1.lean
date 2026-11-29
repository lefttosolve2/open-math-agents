import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2_H2_R2
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2_H2_R2_H3_R1

open Polynomial

-- A root of exact order prime to the residue characteristic belongs to
-- a single cyclotomic factor, even over the prime-square quotient.
def H1 : Prop :=
  ∀ p q d : ℕ, p.Prime → 0 < d → ¬ p ∣ d →
    orderOf (q : ZMod (p ^ 2)) = d →
    (p : ℤ) ^ 2 ∣ (cyclotomic d ℤ).eval (q : ℤ)

-- The linear factor occurs at odd exponents.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)).card →
    ∀ q ∈ n.primeFactors, ¬ 2 ∣ n.factorization q →
    ∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ^ 2 ∣ (q : ℤ) + 1 → p ≤ B

-- Higher factors have an index dividing twice the exponent and congruence
-- class one for the square prime divisor modulo that index.
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)).card →
    ∀ q ∈ n.primeFactors, ∀ d : ℕ, 2 < d → d ∣ 2 * n.factorization q →
    ¬ d ∣ n.factorization q → ∀ p : ℕ, p.Prime → d ∣ p - 1 →
    (p : ℤ) ^ 2 ∣ (cyclotomic d ℤ).eval (q : ℤ) → p ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2_H2_R2.H3 := by
  intro hroot ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max B C, ?_⟩
  intro n hn hc p hp ho q hq hpos hdouble hsingle hpow
  let d := orderOf (q : ZMod (p ^ 2))
  have hd : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one hpow
  have hlt : d < p := (Nat.le_of_dvd (by have := hp.two_le; omega) hd).trans_lt
    (by have := hp.two_le; omega)
  have hne : d ≠ 0 := hpos
  have hnot : ¬ p ∣ d := fun h => hlt.not_ge (Nat.le_of_dvd (by omega) h)
  have hval := hroot p q d hp (by omega) hnot rfl
  change ¬ d ∣ n.factorization q at hsingle
  have hone : d ≠ 1 := by
    intro h
    exact hsingle (h ▸ one_dvd _)
  by_cases htwo : d = 2
  · rw [htwo] at hval hsingle
    apply (hB n hn hc q hq hsingle p hp ho _).trans (le_max_left B C)
    simpa [cyclotomic_two] using hval
  · exact (hC n hn hc q hq d (by omega) hdouble hsingle p hp hd hval).trans (le_max_right B C)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2_H2_R2_H3_R1
