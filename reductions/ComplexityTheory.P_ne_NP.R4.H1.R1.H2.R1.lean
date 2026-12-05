import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R1
import Mathlib

/-!
# Image-Fiber Aggregation & Dyadic Security-Exponent Reduction (`P_ne_NP.R4.H1.R1.H2.R1`)

We deepen `OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1.H2` (existence of a polynomial-time one-way
function secure against deterministic polynomial-advice inverters) via:

1. **Exact Image-Fiber Partition & Security-Exponent Monotonicity (`H1`)**:
   - **(Image-Fiber Aggregation)**: for any `f`, `invert`, `n`, and fixed coin string `r`, the
     number of inverted inputs `x : Fin n → Bool` equals the sum of fiber cardinalities
     `#{x | f (List.ofFn x) = y}` over all inverted images `y ∈ image(f)` satisfying
     `f (invert (n, y, List.ofFn r)) = y`;
   - **(Exponent Monotonicity)**: for `k₁ ≤ k₂` and `1 ≤ n`, `(1 : ℚ) / (n : ℚ) ^ k₂ ≤ 1 / (n : ℚ) ^ k₁`.
2. **Fiber-Aggregated Dyadic-Exponent One-Way Function Core (`H2`)**: restricts security
   exponents strictly to powers of two `k = 2 ^ m` and expresses the inversion numerator directly
   as the image-fiber sum over inverted outputs `y`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R1

open Finset

/-- Exact image-fiber aggregation of inverted inputs and rational inverse-power monotonicity. -/
def H1 : Prop :=
  (∀ (f : List Bool → List Bool) (invert : ℕ × List Bool × List Bool → List Bool)
    (n m : ℕ) (r : Fin m → Bool),
    (Finset.univ.filter fun x : Fin n → Bool =>
      let y := f (List.ofFn x)
      f (invert (n, y, List.ofFn r)) = y).card =
    ∑ y ∈ ((Finset.univ : Finset (Fin n → Bool)).image (fun x => f (List.ofFn x))).filter
        (fun y => f (invert (n, y, List.ofFn r)) = y),
      (Finset.univ.filter fun x : Fin n → Bool => f (List.ofFn x) = y).card) ∧
  (∀ (k₁ k₂ n : ℕ), k₁ ≤ k₂ → 1 ≤ n →
    (1 : ℚ) / (n : ℚ) ^ k₂ ≤ (1 : ℚ) / (n : ℚ) ^ k₁)

/-- Dyadic-exponent (`k = 2 ^ m`), image-fiber-aggregated deterministic one-way function core. -/
def H2 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∃ f : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧
    ∀ (invert : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
      Nonempty (Turing.TM2ComputableInPolyTime enc id invert) →
      ∀ j : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∀ r : Fin (coins.eval n) → Bool,
        (((∑ y ∈ ((Finset.univ : Finset (Fin n → Bool)).image (fun x => f (List.ofFn x))).filter
            (fun y => f (invert (n, y, List.ofFn r)) = y),
          (Finset.univ.filter fun x : Fin n → Bool => f (List.ofFn x) = y).card : ℕ) : ℚ) /
            (2 : ℚ) ^ n) < 1 / (n : ℚ) ^ (2 ^ j)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1.H2 := by
  rintro ⟨hagg, hmono⟩ ⟨f, hf, hsec⟩
  refine ⟨f, hf, fun invert coins hi k => ?_⟩
  obtain ⟨N, hN, hbound⟩ := hsec invert coins hi k
  refine ⟨N, hN, fun n hn r => ?_⟩
  rw [hagg f invert n (coins.eval n) r]
  exact lt_of_lt_of_le (hbound n hn r) (hmono k (2 ^ k) n Nat.lt_two_pow_self.le (by omega))

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R1
