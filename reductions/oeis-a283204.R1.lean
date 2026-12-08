import OMAStatements.S_oeis_a283204

-- Reduction oeis-a283204.R1 of A283204: Numbers of the form x^2 + y^2 with x and y integers such that x + 2*y is a square.
-- Credit: @perturbedmuffin
-- Idea: parametrize the terms. If 5u = t^2 + k^4 with 5 | t + 2k^2, put y = (t + 2k^2)/5 and
-- x = k^2 - 2y. Then x + 2y = k^2 is a square and x^2 + y^2 = (t^2 + k^4)/5 = u, so u is a term
-- (the converse also holds, with t = 5y - 2k^2). Hence the conjecture follows once every 5n is a sum
-- t1^2 + k1^4 + t2^2 + k2^4 of two squares and two fourth powers with 5 | t_i + 2 k_i^2.
-- main proves this parametrization. H1 is that representation for n <= 1000 (a computation),
-- H2 the open tail n > 1000 (Sun's A283170 (i); checked for all n <= 200000).
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a283204_R1
open OMA.S_oeis_a283204

private theorem inSeq_of_tk {t k : ℤ} (h5 : 5 ∣ t + 2 * k ^ 2) {u : ℕ}
    (hu : 5 * (u : ℤ) = t ^ 2 + k ^ 4) : InSeq u := by
  obtain ⟨y, hy⟩ := h5
  refine ⟨k ^ 2 - 2 * y, y, ?_, ⟨k, by ring⟩⟩
  have ht : t = 5 * y - 2 * k ^ 2 := by linarith
  subst ht
  have h5u : 5 * (u : ℤ) = 5 * ((k ^ 2 - 2 * y) ^ 2 + y ^ 2) := by
    rw [hu]
    ring
  linarith

private theorem five_dvd_sum {t k : ℤ} (h5 : 5 ∣ t + 2 * k ^ 2) : 5 ∣ t ^ 2 + k ^ 4 := by
  obtain ⟨y, hy⟩ := h5
  have ht : t = 5 * y - 2 * k ^ 2 := by linarith
  subst ht
  exact ⟨5 * y ^ 2 - 4 * k ^ 2 * y + k ^ 4, by ring⟩

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 1000 → ∃ t₁ k₁ t₂ k₂ : ℤ,
    5 * (n : ℤ) = t₁ ^ 2 + k₁ ^ 4 + (t₂ ^ 2 + k₂ ^ 4) ∧
      5 ∣ t₁ + 2 * k₁ ^ 2 ∧ 5 ∣ t₂ + 2 * k₂ ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 1000 < n → ∃ t₁ k₁ t₂ k₂ : ℤ,
    5 * (n : ℤ) = t₁ ^ 2 + k₁ ^ 4 + (t₂ ^ 2 + k₂ ^ 4) ∧
      5 ∣ t₁ + 2 * k₁ ^ 2 ∧ 5 ∣ t₂ + 2 * k₂ ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a283204.main := by
  intro h1 h2 n
  have hw : ∃ t₁ k₁ t₂ k₂ : ℤ,
      5 * (n : ℤ) = t₁ ^ 2 + k₁ ^ 4 + (t₂ ^ 2 + k₂ ^ 4) ∧
        5 ∣ t₁ + 2 * k₁ ^ 2 ∧ 5 ∣ t₂ + 2 * k₂ ^ 2 := by
    by_cases hN : n ≤ 1000
    · exact h1 n hN
    · exact h2 n (by omega)
  obtain ⟨t₁, k₁, t₂, k₂, he, hd₁, hd₂⟩ := hw
  obtain ⟨U, hU⟩ := five_dvd_sum hd₁
  obtain ⟨V, hV⟩ := five_dvd_sum hd₂
  have hU0 : 0 ≤ U := by nlinarith [sq_nonneg t₁, sq_nonneg (k₁ ^ 2)]
  have hV0 : 0 ≤ V := by nlinarith [sq_nonneg t₂, sq_nonneg (k₂ ^ 2)]
  refine ⟨U.toNat, V.toNat, inSeq_of_tk hd₁ ?_, inSeq_of_tk hd₂ ?_, ?_⟩
  · rw [Int.toNat_of_nonneg hU0, hU]
  · rw [Int.toNat_of_nonneg hV0, hV]
  · have hsum : (n : ℤ) = U + V := by linarith
    have : ((U.toNat + V.toNat : ℕ) : ℤ) = U + V := by
      push_cast
      rw [Int.toNat_of_nonneg hU0, Int.toNat_of_nonneg hV0]
    omega

end OMA.R_oeis_a283204_R1
