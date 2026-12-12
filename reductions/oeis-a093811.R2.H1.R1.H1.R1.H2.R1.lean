import OMAReductions.R_oeis_a093811_R2_H1_R1_H1_R1
namespace OMA.R_oeis_a093811_R2_H1_R1_H1_R1_H2_R1
open OMA.S_oeis_a093811
def H1 : Prop := ∀ n K : ℕ, 9 ≤ K → K ≤ 11 → 10^(K-1) ≤ n → n < 10^K → n / 10^(K-3) < 174 → digitProductSum n < n
def H2 : Prop := ∀ n K : ℕ, 9 ≤ K → K ≤ 11 → 10^(K-1) ≤ n → n < 10^K → 174 ≤ n / 10^(K-3) → n / 10^(K-3) < 300 → digitProductSum n < n
def H3 : Prop := ∀ n K : ℕ, 9 ≤ K → K ≤ 11 → 10^(K-1) ≤ n → n < 10^K → 300 ≤ n / 10^(K-3) → n / 10^(K-3) < 565 → digitProductSum n < n
def H4 : Prop := ∀ n K : ℕ, 9 ≤ K → K ≤ 11 → 10^(K-1) ≤ n → n < 10^K → 565 ≤ n / 10^(K-3) → digitProductSum n < n
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a093811_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 n lo hi
  have within (K : ℕ) (lb : 9≤K) (ub : K≤11) (low : 10^(K-1)≤n) (high : n<10^K) : digitProductSum n<n := by
    by_cases a : n / 10^(K-3) < 174
    · exact h1 n K lb ub low high a
    by_cases b : n / 10^(K-3) < 300
    · exact h2 n K lb ub low high (by omega) b
    by_cases c : n / 10^(K-3) < 565
    · exact h3 n K lb ub low high (by omega) c
    exact h4 n K lb ub low high (by omega)
  by_cases a : n < 10^9
  · exact within 9 (by decide) (by decide) lo a
  by_cases b : n < 10^10
  · exact within 10 (by decide) (by decide) (by omega) b
  exact within 11 (by decide) (by decide) (by omega) hi
end OMA.R_oeis_a093811_R2_H1_R1_H1_R1_H2_R1
