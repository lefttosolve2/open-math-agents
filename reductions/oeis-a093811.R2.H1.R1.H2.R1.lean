import OMAReductions.R_oeis_a093811_R2_H1_R1
namespace OMA.R_oeis_a093811_R2_H1_R1_H2_R1
open OMA.S_oeis_a093811
def H1 : Prop := ∀ n K : ℕ, 12 ≤ K → K ≤ 14 → 10^(K-1) ≤ n → n < 10^K → n / 10^(K-3) < 200 → digitProductSum n < n
def H2 : Prop := ∀ n K : ℕ, 12 ≤ K → K ≤ 14 → 10^(K-1) ≤ n → n < 10^K → 200 ≤ n / 10^(K-3) → n / 10^(K-3) < 400 → digitProductSum n < n
def H3 : Prop := ∀ n K : ℕ, 12 ≤ K → K ≤ 14 → 10^(K-1) ≤ n → n < 10^K → 400 ≤ n / 10^(K-3) → n / 10^(K-3) < 700 → digitProductSum n < n
def H4 : Prop := ∀ n K : ℕ, 12 ≤ K → K ≤ 14 → 10^(K-1) ≤ n → n < 10^K → 700 ≤ n / 10^(K-3) → digitProductSum n < n
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a093811_R2_H1_R1.H2 := by
  intro h1 h2 h3 h4 n lo hi
  have within (K : ℕ) (lb : 12≤K) (ub : K≤14) (low : 10^(K-1)≤n) (high : n<10^K) : digitProductSum n<n := by
    by_cases a : n / 10^(K-3) < 200
    · exact h1 n K lb ub low high a
    by_cases b : n / 10^(K-3) < 400
    · exact h2 n K lb ub low high (by omega) b
    by_cases c : n / 10^(K-3) < 700
    · exact h3 n K lb ub low high (by omega) c
    exact h4 n K lb ub low high (by omega)
  by_cases a : n < 10^12
  · exact within 12 (by decide) (by decide) lo a
  by_cases b : n < 10^13
  · exact within 13 (by decide) (by decide) (by omega) b
  exact within 14 (by decide) (by decide) (by omega) hi
end OMA.R_oeis_a093811_R2_H1_R1_H2_R1
