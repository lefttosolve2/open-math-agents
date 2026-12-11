import Mathlib

/-!
# Elementary symmetric inputs for a permutation-invariant network

Source: https://mathoverflow.net/questions/410079

The complete question asks whether, for the coordinate-permutation action of
`S₄` on `ℝ⁴`, one should replace the four raw inputs by elementary symmetric
polynomials before feeding them to the network. The preceding discussion of
`Sₙ` gives the motivation. The live post shows no answers or comments.

The four displayed features require one correction: the quadratic feature must
also contain `x₁ x₄`. Yarotsky's Proposition 2.3 (arXiv:1804.10306) places the
activation around each affine combination of features. The transfer below
uses the usual compact-set approximation property of that activation, supplied
in the paper by Theorem 2.1 for continuous nonpolynomial activations. For the
exponential activation, the approximation is proved directly.

The construction works in every finite dimension. With the omitted term, even
an arbitrary function of the printed features cannot approximate every
continuous invariant on compact sets.
-/

namespace OMA.S_mo_410079

open scoped BigOperators

abbrev Input (d : ℕ) := Fin d → ℝ

/-- Coordinate `i` is the elementary symmetric polynomial of degree `i + 1`. -/
noncomputable def features {d : ℕ} (x : Input d) : Input d :=
  fun i => ∑ s ∈ (Finset.univ : Finset (Fin d)).powersetCard (i.val + 1), ∏ j ∈ s, x j

/-- The four elementary symmetric features written explicitly, in degree order. -/
noncomputable def fourFeatures (x : Input 4) : Input 4 :=
  ![x 0 + x 1 + x 2 + x 3,
    x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3,
    x 0 * x 1 * x 2 + x 0 * x 1 * x 3 + x 0 * x 2 * x 3 + x 1 * x 2 * x 3,
    x 0 * x 1 * x 2 * x 3]

/-- The quadratic feature as printed in the question. -/
noncomputable def printedQuadratic (x : Input 4) : ℝ :=
  x 0 * x 1 + x 0 * x 2 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3

/-- The four inputs as printed in the question. -/
noncomputable def printedFeatures (x : Input 4) : Input 4 :=
  ![fourFeatures x 0, printedQuadratic x, fourFeatures x 2, fourFeatures x 3]

def invariant {d : ℕ} (f : Input d → ℝ) : Prop :=
  ∀ (x : Input d) (π : Equiv.Perm (Fin d)), f (x ∘ π) = f x

/-- A scalar shallow network with activation `σ` and `N` hidden units. -/
noncomputable def network {d : ℕ} (σ : ℝ → ℝ) (N : ℕ) (c : Fin N → ℝ)
    (w : Fin N → Input d) (b : Fin N → ℝ) (z : Input d) : ℝ :=
  ∑ n, c n * σ ((∑ i, w n i * z i) + b n)

/-- Ordinary uniform approximation on every compact input set. -/
def ordinaryApproximation (d : ℕ) (σ : ℝ → ℝ) : Prop :=
  ∀ (g : C(Input d, ℝ)) (L : Set (Input d)), IsCompact L →
    ∀ ε : ℝ, 0 < ε →
      ∃ (N : ℕ) (c : Fin N → ℝ) (w : Fin N → Input d) (b : Fin N → ℝ),
        ∀ z ∈ L, |network σ N c w b z - g z| < ε

/-- Uniform approximation by networks whose inputs are elementary symmetric features. -/
def invariantApproximation (d : ℕ) (σ : ℝ → ℝ) : Prop :=
  ∀ (f : C(Input d, ℝ)) (K : Set (Input d)), invariant f → IsCompact K →
    ∀ ε : ℝ, 0 < ε →
      ∃ (N : ℕ) (c : Fin N → ℝ) (w : Fin N → Input d) (b : Fin N → ℝ),
        invariant (network σ N c w b ∘ features) ∧
        ∀ x ∈ K, |network σ N c w b (features x) - f x| < ε

theorem main :
    (∀ x : Input 4, features x = fourFeatures x) ∧
    (∀ x, features x 1 = printedQuadratic x + x 0 * x 3) ∧
    (¬ invariant printedQuadratic) ∧
    (∃ (f : C(Input 4, ℝ)) (K : Set (Input 4)), invariant f ∧ IsCompact K ∧
      ∀ g : Input 4 → ℝ, ∃ x ∈ K, (1 / 2 : ℝ) ≤ |g (printedFeatures x) - f x|) ∧
    (∀ (d : ℕ) (x y : Input d),
      features x = features y ↔ ∃ π : Equiv.Perm (Fin d), y = x ∘ π) ∧
    (∀ (d : ℕ) (f : C(Input d, ℝ)) (K : Set (Input d)), invariant f → IsCompact K →
      ∃ g : C(Input d, ℝ), ∀ x ∈ K, g (features x) = f x) ∧
    (∀ d σ, ordinaryApproximation d σ → invariantApproximation d σ) ∧
    (∀ d, invariantApproximation d Real.exp) := by
  sorry

end OMA.S_mo_410079
