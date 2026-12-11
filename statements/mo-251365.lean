import Mathlib

/-!
# A local global principle over function fields

Source: Felipe Voloch, https://mathoverflow.net/questions/251365

For each prime $p$, fix a place of $\bar{\mathbb{Q}}$ extending $p$ so elements of
$\bar{\mathbb{Q}}$ integral over $\mathbb{Z}$ can be reduced modulo $p$ to $\bar{\mathbb{F}}_p$.
Given a smooth projective variety $X$ over $\bar{\mathbb{Q}}(t)$, reducing the coefficients of
its defining equations modulo $p$ yields $X_p$ over $\bar{\mathbb{F}}_p(t)$ for all but finitely
many primes $p$. The question asks whether $X(\bar{\mathbb{Q}}(t)) = \emptyset$ if and only if
$X_p(\bar{\mathbb{F}}_p(t)) = \emptyset$ for all but finitely many primes $p$.

Here we state the universal claim for positive-dimensional smooth, geometrically irreducible
projective hypersurfaces $V_+(F) \subset \mathbb{P}^n$ defined over
$\mathbb{Z}[t] \subset \bar{\mathbb{Q}}(t)$ (for which reduction modulo $p$ is canonical and
independent of the chosen place over $p$) whose reductions $V_+(F_p)$ are smooth and
geometrically irreducible for all sufficiently large primes $p$. Since this restricts the
universal quantifier to a subclass of smooth projective varieties over $\bar{\mathbb{Q}}(t)$,
disproving `main` refutes the full question.
-/

namespace OMA.S_mo_251365

/-- Canonical coefficient map from `ℤ[t]` to the rational function field `K(t)`. -/
noncomputable def coeffMap (K : Type*) [Field K] : Polynomial ℤ →+* RatFunc K :=
  (algebraMap (Polynomial K) (RatFunc K)).comp (Polynomial.mapRingHom (Int.castRingHom K))

/-- Image of `F ∈ ℤ[t][X₀, …, Xₙ]` in `K(t)[X₀, …, Xₙ]`. -/
noncomputable def polyOverRatFunc (K : Type*) [Field K] {n : ℕ}
    (F : MvPolynomial (Fin (n + 1)) (Polynomial ℤ)) :
    MvPolynomial (Fin (n + 1)) (RatFunc K) :=
  MvPolynomial.map (coeffMap K) F

/-- Base change of `F` to the algebraic closure `AlgebraicClosure (K(t))`. -/
noncomputable def polyOverGeom (K : Type*) [Field K] {n : ℕ}
    (F : MvPolynomial (Fin (n + 1)) (Polynomial ℤ)) :
    MvPolynomial (Fin (n + 1)) (AlgebraicClosure (RatFunc K)) :=
  MvPolynomial.map
    (algebraMap (RatFunc K) (AlgebraicClosure (RatFunc K)))
    (polyOverRatFunc K F)

/-- Exact affine-chart Jacobian smoothness of the projective hypersurface `V₊(F) ⊂ ℙⁿ` over
`AlgebraicClosure (K(t))`: on every standard chart `xⱼ ≠ 0`, some other partial derivative
`∂ᵢF(x)` (`i ≠ j`) is nonzero. -/
def IsSmoothProjHypersurface (K : Type*) [Field K] {n : ℕ}
    (F : MvPolynomial (Fin (n + 1)) (Polynomial ℤ)) : Prop :=
  ∀ x : Fin (n + 1) → AlgebraicClosure (RatFunc K),
    (∃ j, x j ≠ 0) →
    MvPolynomial.eval x (polyOverGeom K F) = 0 →
    ∀ j, x j ≠ 0 → ∃ i, i ≠ j ∧
      MvPolynomial.eval x (MvPolynomial.pderiv i (polyOverGeom K F)) ≠ 0

/-- Geometric irreducibility of `V₊(F)` over `AlgebraicClosure (K(t))`. -/
def IsGeomIrreducible (K : Type*) [Field K] {n : ℕ}
    (F : MvPolynomial (Fin (n + 1)) (Polynomial ℤ)) : Prop :=
  Irreducible (polyOverGeom K F)

/-- Nonemptiness of `V₊(F)(K(t))` in `ℙⁿ(K(t))`. -/
def HasProjPoint (K : Type*) [Field K] {n : ℕ}
    (F : MvPolynomial (Fin (n + 1)) (Polynomial ℤ)) : Prop :=
  ∃ x : Fin (n + 1) → RatFunc K,
    (∃ i, x i ≠ 0) ∧ MvPolynomial.eval x (polyOverRatFunc K F) = 0

/-- Proposed local-global principle over function fields (restricted to smooth geometrically
irreducible projective hypersurfaces over `ℤ[t]` of dimension `≥ 1`). -/
theorem main :
    ∀ (n d : ℕ), 2 ≤ n → 1 ≤ d →
      ∀ F : MvPolynomial (Fin (n + 1)) (Polynomial ℤ),
        F.IsHomogeneous d →
        IsSmoothProjHypersurface (AlgebraicClosure ℚ) F →
        IsGeomIrreducible (AlgebraicClosure ℚ) F →
        (∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
          IsSmoothProjHypersurface (AlgebraicClosure (ZMod p)) F ∧
          IsGeomIrreducible (AlgebraicClosure (ZMod p)) F) →
        (¬ HasProjPoint (AlgebraicClosure ℚ) F ↔
          ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
            ¬ HasProjPoint (AlgebraicClosure (ZMod p)) F) := by
  sorry

end OMA.S_mo_251365
