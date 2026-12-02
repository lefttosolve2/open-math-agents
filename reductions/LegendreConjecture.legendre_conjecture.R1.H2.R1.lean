import OMAReductions.R_LegendreConjecture_legendre_conjecture_R1

-- Reduction LegendreConjecture.legendre_conjecture.R1.H2.R1
-- of step LegendreConjecture.legendre_conjecture.R1.H2
-- Credit: @galkatz373

/-!
# Short-interval von Mangoldt decomposition and square-free prime-power separation for LegendreConjecture.legendre_conjecture.R1.H2

For every `n > 1000`, we decompose the short-interval Chebyshev `ψ`-increment
`∑ m ∈ Finset.Ioo (n ^ 2) ((n + 1) ^ 2), Λ(m)`:
1. **Unconditional square-freedom of `Ioo (n ^ 2) ((n + 1) ^ 2)`:** no perfect square `r ^ 2`
   lies strictly between `n ^ 2` and `(n + 1) ^ 2`, so every non-prime `m ∈ Ioo (n ^ 2) ((n + 1) ^ 2)`
   contributing to `Λ(m)` is a higher prime power `p ^ k` with `k ≥ 3` (not a square).
2. **Splitting `ψ` into primes and higher prime powers:**
   - `H1` (**Short-interval von Mangoldt lower bound**):
     `4 * (Nat.log 2 n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) < ∑ m ∈ Finset.Ioo (n ^ 2) ((n + 1) ^ 2), Λ(m)`.
   - `H2` (**Unconditional higher-prime-power upper bound**):
     `∑ m ∈ (Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter (fun m => ¬ m.Prime ∧ ¬ IsSquare m), Λ(m) ≤ 4 * (Nat.log 2 n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)`.
3. Subtracting `H2` from `H1` forces `0 < ∑_{prime} Λ(m)`, hence the existence of a prime
   `p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2)`.
-/

namespace OMA.R_LegendreConjecture_legendre_conjecture_R1_H2_R1

open Finset ArithmeticFunction

private theorem not_isSquare_of_mem_Ioo_sq {n m : ℕ} (hlo : n ^ 2 < m) (hhi : m < (n + 1) ^ 2) :
    ¬ IsSquare m := by
  rintro ⟨r, rfl⟩
  have h1 : n < r := by nlinarith only [hlo]
  have h2 : r < n + 1 := by nlinarith only [hhi]
  omega

/-- Short-interval von Mangoldt lower bound: the Chebyshev `ψ`-increment on `(n ^ 2, (n + 1) ^ 2)`
exceeds `4 * log₂(n) * log(n + 1)` for all `n > 1000`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000 < n →
    4 * (Nat.log 2 n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) <
      ∑ m ∈ Finset.Ioo (n ^ 2) ((n + 1) ^ 2), ArithmeticFunction.vonMangoldt m

/-- Unconditional higher-prime-power upper bound: the non-prime, non-square contribution to
`∑ m ∈ Ioo (n ^ 2) ((n + 1) ^ 2), Λ(m)` is at most `4 * log₂(n) * log(n + 1)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n →
    ∑ m ∈ (Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter (fun m => ¬ m.Prime ∧ ¬ IsSquare m),
        ArithmeticFunction.vonMangoldt m ≤
      4 * (Nat.log 2 n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)

theorem main : H1 → H2 → OMA.R_LegendreConjecture_legendre_conjecture_R1.H2 := by
  classical
  intro hPsi hPow n hn
  let I := Finset.Ioo (n ^ 2) ((n + 1) ^ 2)
  let P := I.filter (fun m => m.Prime)
  let C := I.filter (fun m => ¬ m.Prime ∧ ¬ IsSquare m)
  have hdisj : Disjoint P C := by
    rw [Finset.disjoint_left]
    intro m hmP hmC
    exact (Finset.mem_filter.mp hmC).2.1 (Finset.mem_filter.mp hmP).2
  have hunion : P ∪ C = I := by
    ext m
    simp only [P, C, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
    · intro hm
      by_cases hp : m.Prime
      · exact Or.inl ⟨hm, hp⟩
      · have hI := Finset.mem_Ioo.mp hm
        exact Or.inr ⟨hm, hp, not_isSquare_of_mem_Ioo_sq hI.1 hI.2⟩
  have hsum_split : ∑ m ∈ P, vonMangoldt m + ∑ m ∈ C, vonMangoldt m = ∑ m ∈ I, vonMangoldt m := by
    rw [← Finset.sum_union hdisj, hunion]
  have hP_pos : 0 < ∑ m ∈ P, vonMangoldt m := by
    have h1 := hPsi n hn
    have h2 := hPow n hn
    linarith only [hsum_split, h1, h2]
  have hP_ne : P.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hP_pos
    exact lt_irrefl 0 hP_pos
  obtain ⟨p, hp⟩ := hP_ne
  have hpf := Finset.mem_filter.mp hp
  have hI := Finset.mem_Ioo.mp hpf.1
  exact ⟨p, ⟨hI.1, hI.2⟩, hpf.2⟩

end OMA.R_LegendreConjecture_legendre_conjecture_R1_H2_R1
