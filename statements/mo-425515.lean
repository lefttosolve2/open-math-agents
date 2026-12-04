import Mathlib

/-!
# Extracting successive blocks from an ℓp-like sequence

Source: https://mathoverflow.net/questions/425515
Credit: @futurum-dev

For 1 < p < ∞, a Banach space X with an isomorphism T from ℓp of distortion
less than C is given the basis T eᵢ. Given b ≥ 1, n and ε > 0, is there a
length D such that every b-equivalent copy of the length-D ℓp basis has n
successive normalized coefficient blocks whose sums are within total error ε
of successive blocks of the given basis? The answer is no, over either scalar
field. Indices start at zero. Support in a finite interval is tested in the
coordinates of T. Only the first D source vectors and first n target blocks
of the sequences below are used.
-/

namespace OMA.S_mo_425515

abbrev SeqSpace (𝕜 : Type) (p : ENNReal) [NormedAddCommGroup 𝕜] := lp (fun _ : ℕ => 𝕜) p

def part {𝕜 : Type} [Zero 𝕜] (r : ℕ → ℕ) (c : ℕ → 𝕜) (i j : ℕ) : 𝕜 :=
  if r i ≤ j ∧ j < r (i + 1) then c j else 0

theorem main : ∀ (𝕜 : Type) [RCLike 𝕜],
    ¬ ∀ (p : ENNReal) [Fact (1 ≤ p)], 1 < p → p ≠ ⊤ →
      ∀ C b : ℝ, 1 ≤ C → 1 ≤ b → ∀ n : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ D : ℕ, ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
        (T : SeqSpace 𝕜 p ≃L[𝕜] X), ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ < C →
        ∀ u : ℕ → X, (∀ a : ℕ → 𝕜,
          b ^ (-p.toReal) * ∑ j ∈ Finset.range D, ‖a j‖ ^ p.toReal ≤
            ‖∑ j ∈ Finset.range D, a j • u j‖ ^ p.toReal ∧
          ‖∑ j ∈ Finset.range D, a j • u j‖ ^ p.toReal ≤
            b ^ p.toReal * ∑ j ∈ Finset.range D, ‖a j‖ ^ p.toReal) →
        ∃ (r : ℕ → ℕ) (c : ℕ → 𝕜) (q : ℕ → ℕ) (z : ℕ → X),
          r 0 = 0 ∧ r n ≤ D ∧ (∀ i < n, r i < r (i+1)) ∧
          (∀ i < n, (∑ j ∈ Finset.range D, ‖part r c i j‖ ^ p.toReal) = 1) ∧
          (∀ i < n, q i < q (i+1) ∧ z i ≠ 0 ∧ ∀ k,
            k < q i ∨ q (i+1) ≤ k → (T.symm (z i)) k = 0) ∧
          (∑ i ∈ Finset.range n,
            ‖(∑ j ∈ Finset.range D, part r c i j • u j) - z i‖) ≤ ε := by
  sorry

end OMA.S_mo_425515
