import Mathlib

/-!
# On a claim of L. Denis about a Siegel Lemma in function fields

Source: https://mathoverflow.net/questions/492567
Credit: @bufoproover

Let F be a finite field of cardinality q, and write T for the indeterminate
of F(T). Let Ω be the completion of an algebraic closure of F((1/T))
for the extension of the infinity valuation, with absolute value normalized
by |T|_Ω = q. The formalization models F((1/T)) by the completion of F(T)
at infinity. It specifies the normalized valuation on the algebraic closure
by its restriction to that completion: a nonzero element of additive
valuation -k has absolute value q^k.

Let m and n be positive integers. For 1 ≤ i ≤ m and 1 ≤ j ≤ n, let aᵢⱼ
belong to an algebraic closure of F(T), and suppose that every conjugate
of every aᵢⱼ has Ω-norm at most q^U, where U is real. Conjugates are the
roots in Ω of the minimal polynomial over F(T). Assume that the field K
generated over F(T) by all the aᵢⱼ is finite of degree d. Let H be the
set of all F(T)-algebra homomorphisms K → Ω, without a separability
assumption.

The claim quoted in the post is that if X and l are nonnegative integers
and n(X+1) > q^(ldm), then there are polynomials x₁, …, xₙ in F[T],
each of degree at most X and not all zero, such that for every τ in H
and every row i,
  |∑ⱼ τ(aᵢⱼ)xⱼ|_Ω ≤ q^(X-l-1) max_{i',j',σ∈H} |σ(aᵢ'ⱼ')|_Ω.
The sum runs over all n columns, and the maximum runs over all rows,
columns, and embeddings. Lean uses Fin m and Fin n for the two index
ranges and the supremum for the maximum of this finite nonempty family.
The zero polynomial has degree −∞, the xⱼ are mapped to Ω through F(T),
and subtraction in X-l-1 is integer subtraction.
-/

namespace OMA.S_mo_492567

open scoped BigOperators

noncomputable abbrev omegaAlgebra (F : Type*) [Field F] [DecidableEq (RatFunc F)]
    (v : Valuation (AlgebraicClosure (RatFunc.CompletionAtInfty F)) NNReal) :
    Algebra (RatFunc F) v.Completion :=
  let ι : WithVal v →+* v.Completion := UniformSpace.Completion.coeRingHom
  (ι.comp ((WithVal.equiv v).symm.toRingHom.comp
    ((algebraMap (RatFunc.CompletionAtInfty F)
      (AlgebraicClosure (RatFunc.CompletionAtInfty F))).comp
      (algebraMap (RatFunc F) (RatFunc.CompletionAtInfty F))))).toAlgebra

noncomputable def omegaNorm (F : Type*) [Field F] [DecidableEq (RatFunc F)]
    (v : Valuation (AlgebraicClosure (RatFunc.CompletionAtInfty F)) NNReal)
    (z : v.Completion) : ℝ :=
  ((Valued.v : Valuation v.Completion NNReal) z : ℝ)

theorem main :
    ∀ (F : Type*) [Field F] [Fintype F],
    letI : DecidableEq (RatFunc F) := Classical.decEq _
    let q := Fintype.card F
    let w : Valuation (RatFunc.CompletionAtInfty F)
        (WithZero (Multiplicative ℤ)) := Valued.v
    ∀ (v : Valuation (AlgebraicClosure (RatFunc.CompletionAtInfty F)) NNReal),
    (∀ (z : RatFunc.CompletionAtInfty F) (k : ℤ),
      w z = WithZero.exp k →
        (v (algebraMap (RatFunc.CompletionAtInfty F)
          (AlgebraicClosure (RatFunc.CompletionAtInfty F)) z) : ℝ) = (q : ℝ) ^ k) →
    letI := omegaAlgebra F v
    ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (a : Fin m × Fin n → AlgebraicClosure (RatFunc F)) (U : ℝ),
    (∀ (ij : Fin m × Fin n) (b : v.Completion),
      Polynomial.IsRoot
        ((minpoly (RatFunc F) (a ij)).map (algebraMap (RatFunc F) v.Completion)) b →
      omegaNorm F v b ≤ Real.rpow (q : ℝ) U) →
    let K := IntermediateField.adjoin (RatFunc F) (Set.range a)
    let aK : Fin m × Fin n → K := fun ij =>
      ⟨a ij, IntermediateField.subset_adjoin (RatFunc F) (Set.range a)
        (Set.mem_range_self ij)⟩
    FiniteDimensional (RatFunc F) K →
    let d := Module.finrank (RatFunc F) K
    let H := K →ₐ[RatFunc F] v.Completion
    ∀ (X l : ℕ), q ^ (l * d * m) < n * (X + 1) →
    ∃ x : Fin n → Polynomial F,
      (∀ j, (x j).degree ≤ (X : WithBot ℕ)) ∧
      (∃ j, x j ≠ 0) ∧
      ∀ (τ : H) (i : Fin m),
        omegaNorm F v
          (∑ j : Fin n, τ (aK (i, j)) *
            algebraMap (RatFunc F) v.Completion
              (algebraMap (Polynomial F) (RatFunc F) (x j))) ≤
          (q : ℝ) ^ ((X : ℤ) - (l : ℤ) - 1) *
            (⨆ (σ : H) (i' : Fin m) (j' : Fin n),
              omegaNorm F v (σ (aK (i', j')))) := by
  sorry

end OMA.S_mo_492567
