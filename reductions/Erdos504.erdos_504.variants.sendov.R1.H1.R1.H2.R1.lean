import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1
import Mathlib

/-!
Reduction of the discrete second-band bound `Erdos504.erdos_504.variants.sendov.R1.H1.R1.H2`
(`N <= 2 ^ (n - 1) + 2 ^ (n - 3)` for labellings with `(TB)+(NZ)+(WA)`, `M = 2 * n - 1` labels) to a
statement about apexes of maximal angles.

Directions live in `Z / 2M`: `dir p q` is the direction of the ray from `p` to `q`, namely the label
`a p q` when `p < q` and `a q p + M` when `q < p`. Two rays of one point never differ by `M - 1`, `M`
or `M + 1`, so the largest angle at a point is `M - 2` steps. Call `p` an apex of class `c` when it
has such a maximal angle placed around `c`: rays in directions `c - 1` and `c + 1 + M`, or in
directions `c - 1 + M` and `c + 1` (all mod `2M`). The set in `H1` and `H2` is the set of apexes of
class `c` (the two conditions `dir p q + 1 ≡ c` and `dir p q + 1 ≡ c + M` say `dir p q ≡ c - 1` and
`dir p q ≡ c - 1 + M`).

- `H1` (apex inequality, uses only `(NZ)+(WA)`): for every class `c < M`,
  `N <= 2 ^ (n - 1) + #(apexes of class c)`.
- `H2` (the open part): some class `c < M` has at most `2 ^ (n - 3)` apexes.
- `main : H1 -> H2 -> OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1.H2`.

Evidence for `H2` (computer checks, not proofs): no counterexample for `n = 4` (all `N`) and `n = 5`
(SAT for `N <= 18`; for `N = 19, 20` every family of pairwise compatible side vectors has a class
with at most 4 sign changes); in every known extremal labelling (`n = 3, 4, 5`) the minimum over the
classes is exactly `2 ^ (n - 3)`. `H2` is stronger than the parent statement: at `N = 5 * 2 ^ (n - 3)`
it holds with equality for every class that attains the minimum.

-- Credit: @Ezio99
-/

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ {n N : ℕ}, 4 ≤ n → ∀ (a : Fin N → Fin N → Fin (2 * n - 1)),
    (∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j) →
    (∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2)) →
    (∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2)) →
    let dir : Fin N → Fin N → ℕ :=
      fun p q => if p < q then (a p q : ℕ) else (a q p : ℕ) + (2 * n - 1)
    ∀ c : ℕ, c < 2 * n - 1 →
      N ≤ 2 ^ (n - 1) + {p : Fin N | ∃ q r : Fin N, q ≠ p ∧ r ≠ p ∧
        ((dir p q + 1 ≡ c [MOD 2 * (2 * n - 1)] ∧
            dir p r ≡ c + 1 + (2 * n - 1) [MOD 2 * (2 * n - 1)]) ∨
         (dir p q + 1 ≡ c + (2 * n - 1) [MOD 2 * (2 * n - 1)] ∧
            dir p r ≡ c + 1 [MOD 2 * (2 * n - 1)]))}.ncard

def H2 : Prop :=
  ∀ {n N : ℕ}, 4 ≤ n → ∀ (a : Fin N → Fin N → Fin (2 * n - 1)),
    (∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j)) →
    (∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j) →
    (∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2)) →
    (∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2)) →
    let dir : Fin N → Fin N → ℕ :=
      fun p q => if p < q then (a p q : ℕ) else (a q p : ℕ) + (2 * n - 1)
    ∃ c : ℕ, c < 2 * n - 1 ∧
      {p : Fin N | ∃ q r : Fin N, q ≠ p ∧ r ≠ p ∧
        ((dir p q + 1 ≡ c [MOD 2 * (2 * n - 1)] ∧
            dir p r ≡ c + 1 + (2 * n - 1) [MOD 2 * (2 * n - 1)]) ∨
         (dir p q + 1 ≡ c + (2 * n - 1) [MOD 2 * (2 * n - 1)] ∧
            dir p r ≡ c + 1 [MOD 2 * (2 * n - 1)]))}.ncard ≤ 2 ^ (n - 3)

theorem main : H1 → H2 → OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1.H2 := by
  intro h1 h2 n N hn a hTB hNZ hWAR hWAL
  obtain ⟨c, hc, hcard⟩ := h2 hn a hTB hNZ hWAR hWAL
  have hle := h1 hn a hNZ hWAR hWAL c hc
  omega

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R1
