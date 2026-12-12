import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5

-- Reduction ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R5.H3.R1 of step ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R5.H3

/-!
# Exact prime-dilation reduction for the Tao–Teräväinen Liouville indicator correlation

Applies complete multiplicativity of the Liouville function (`λ(p * m) = -λ(m)`) and evenness of
`k` (`(-1)^k = 1`) to rewrite the weighted indicator sum
`∑_{1 ≤ n ≤ N} (p * 1_{p∣n} - 1) λ(n) ∏_{i : Fin k} λ(n + a p g_i)`
as the explicit difference
`-p * ∑_{1 ≤ m ≤ ⌊N/p⌋} λ(m) ∏_{i} λ(m + a g_i) - ∑_{1 ≤ n ≤ N} λ(n) ∏_{i} λ(n + a p g_i)`,
eliminating the divisibility indicator from `ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R5.H3`.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5_H3_R1

/-- Exact Tao–Teräväinen Liouville prime-dilation identity: for every prime `p`, even `k`, shift
profile `g : Fin k → ℕ`, and `a, N : ℕ`, the `(p * 1_{p∣n} - 1)`-weighted correlation equals the
negative sum of the rescaled un-dilated correlation up to `N / p` and the dilated correlation up
to `N`. -/
def H1 : Prop :=
  ∀ (k : ℕ), Even k → ∀ (g : Fin k → ℕ) (a p N : ℕ), p.Prime →
    ∑ n ∈ Finset.Icc (1 : ℕ) N, ((p : ℝ) * (if p ∣ n then 1 else 0) - 1) *
        (ArithmeticFunction.liouville n : ℝ) *
          ∏ i : Fin k, (ArithmeticFunction.liouville (n + a * p * g i) : ℝ) =
      -((p : ℝ) * ∑ m ∈ Finset.Icc (1 : ℕ) (N / p),
          (ArithmeticFunction.liouville m : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (m + a * g i) : ℝ)) -
        ∑ n ∈ Finset.Icc (1 : ℕ) N,
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + a * p * g i) : ℝ)

/-- Indicator-free prime-averaged correlation bound for even-length Liouville tuples. -/
def H2 : Prop :=
  ∀ k : ℕ, Even k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i, 0 < g i) →
    ∀ ε : ℝ, 0 < ε → ∀ a : ℕ, 1 ≤ a → ∃ L : ℕ, ∀ H₁ : ℕ, L ≤ H₁ → ∃ L' : ℕ, ∀ H₂ : ℕ, L' ≤ H₂ →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∑ p ∈ (Finset.Ioc H₁ H₂).filter Nat.Prime,
          |(-((p : ℝ) * ∑ m ∈ Finset.Icc (1 : ℕ) (N / p),
              (ArithmeticFunction.liouville m : ℝ) *
                ∏ i : Fin k, (ArithmeticFunction.liouville (m + a * g i) : ℝ)) -
            ∑ n ∈ Finset.Icc (1 : ℕ) N,
              (ArithmeticFunction.liouville n : ℝ) *
                ∏ i : Fin k, (ArithmeticFunction.liouville (n + a * p * g i) : ℝ)) / (N : ℝ)| / p ≤
          ε * ∑ p ∈ (Finset.Ioc H₁ H₂).filter Nat.Prime, 1 / (p : ℝ)

theorem main : H1 → H2 →
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5.H3 := by
  intro hid hbound k hk g hmono hpos ε hε a ha
  obtain ⟨L, hL⟩ := hbound k hk g hmono hpos ε hε a ha
  refine ⟨L, fun H₁ hH₁ => ?_⟩
  obtain ⟨L', hL'⟩ := hL H₁ hH₁
  refine ⟨L', fun H₂ hH₂ => ?_⟩
  obtain ⟨N₀, hN₀⟩ := hL' H₂ hH₂
  refine ⟨N₀, fun N hN => ?_⟩
  have hcongr : ∑ p ∈ (Finset.Ioc H₁ H₂).filter Nat.Prime,
      |(∑ n ∈ Finset.Icc (1 : ℕ) N, ((p : ℝ) * (if p ∣ n then 1 else 0) - 1) *
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + a * p * g i) : ℝ)) / (N : ℝ)| / p =
      ∑ p ∈ (Finset.Ioc H₁ H₂).filter Nat.Prime,
        |(-((p : ℝ) * ∑ m ∈ Finset.Icc (1 : ℕ) (N / p),
            (ArithmeticFunction.liouville m : ℝ) *
              ∏ i : Fin k, (ArithmeticFunction.liouville (m + a * g i) : ℝ)) -
          ∑ n ∈ Finset.Icc (1 : ℕ) N,
            (ArithmeticFunction.liouville n : ℝ) *
              ∏ i : Fin k, (ArithmeticFunction.liouville (n + a * p * g i) : ℝ)) / (N : ℝ)| / p := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hid k hk g a p N (Finset.mem_filter.mp hp).2]
  rw [hcongr]
  exact hN₀ N hN

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5_H3_R1
