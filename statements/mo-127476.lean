import Mathlib

/-!
# Analogy between the exterior power and the power set

Source: https://mathoverflow.net/questions/127476 (Martin Brandenburg; CC BY-SA)
Credit: @itsreiji

The question first collects the analogies between, on the one hand, the power set `P(X)` of a
set `X` (`P(X)` = finite subsets of `X`, `P_n(X)` = `n`-element subsets) with union, and on the
other hand the exterior algebra `Λ(M) = ⊕_n Λ^n(M)` of a module `M` over a commutative ring
with the wedge product:

* `P(X) = ⨿_n P_n(X)` and `Λ(M) = ⊕_n Λ^n(M)`;
* `P(X ⨿ Y) = P(X) × P(Y)` and `Λ(M ⊕ N) = Λ(M) ⊗ Λ(N)`;
* the categorified Vandermonde identity `P_n(X ⨿ Y) = ⨿_{p+q=n} P_p(X) × P_q(Y)` and
  `Λ^n(M ⊕ N) = ⊕_{p+q=n} Λ^p(M) ⊗ Λ^q(N)`;
* `(P(X), ∪)` is a commutative monoid and `(Λ(M), ∧)` is a graded-commutative algebra,
  i.e. a commutative monoid object in the tensor category of graded modules with the
  twisted symmetry;
* if `M` is free with (ordered) basis `X`, then `Λ(M)` is free with basis `P(X)` and
  `Λ^n(M)` is free with basis `P_n(X)`; in particular `dim Λ^n(M) = dim P_n(X)`;
* if `T` is a commutative monoid, monoid homomorphisms `P(X) → T` correspond to maps
  `f : X → T` with `f(x)² = f(x)`, and if `A` is a graded-commutative algebra, algebra
  homomorphisms `Λ(M) → A` correspond to module homomorphisms `f : M → A₁` with
  `f(x)² = 0` (or `f(x)f(y) + f(y)f(x) = 0`).

It then asks: is there a notion of exterior algebra for certain cocomplete ⊗-categories,
including categories of modules and the category of sets, and in the latter case do we get the
power set?

What is stated here (`main`): every item of that list that is a precise statement, for an
arbitrary commutative ring `R`, an arbitrary set `X` and arbitrary `R`-modules `M`, `N`, with
Mathlib's definitions (`Finset X`, `ExteriorAlgebra R M`, `⋀[R]^n M`, `⨁`, `⊗`, `⊔`); the
free-basis item with `Module.Basis`, the dimension deduction included; and the two universal
properties. The final question is open-ended (it asks for a definition and whether it
specializes to the power set); no single proposition captures it, and the power set being
the analogue is exactly what the items above say.

Reading choices:
* `P(X)` is `Finset X`, the set of finite subsets, as the question says for infinite `X`;
  `P_n(X)` is `{s : Finset X // s.card = n}`; `X ⨿ Y` is `X ⊕ Y`; `∪` is the lattice join.
* `Λ^n(M)` is `⋀[R]^n M = ExteriorAlgebra.exteriorPower R n M` (the `n`-th power of the
  range of `ι`, so `⋀[R]^0 M ≃ₗ[R] R` and `⋀[R]^1 M ≃ₗ[R] M`), and `⊕` is `DirectSum`.
* The algebra statement `Λ(M ⊕ N) = Λ(M) ⊗ Λ(N)` holds for the graded (super) tensor
  product of graded algebras, not for the ordinary tensor product of algebras (for
  `R = ℝ`, `Λ(ℝ²)` and `Λ(ℝ) ⊗ Λ(ℝ)` are not isomorphic as algebras: in `Λ(ℝ) ⊗ Λ(ℝ)`
  some square of a degree-one element is nonzero, in `Λ(ℝ²)` none is). The graded tensor
  product of `Λ(M)` and `Λ(N)` is `Λ(M ⊕ N)` by the linear equivalences stated here (its
  degree-`n` part is `⊕_{p+q=n} Λ^p(M) ⊗ Λ^q(N)`, and `Λ(M) ⊗ Λ(N) ≅ Λ(M ⊕ N)` as graded
  vector spaces follows from the two decompositions), so the `⊕` identity of the question is
  what `main` states.
* `dim` is `Module.finrank`; `dim P_n(X)` is `X.choose n` for a finite `X` (`X.choose n` is
  `Nat.choose (Fintype.card X) n`).
* Graded commutativity of `Λ(M)` is stated elementwise: homogeneous `x ∈ Λ^m`,
  `y ∈ Λ^n` satisfy `y * x = (-1)^(m*n) • (x * y)`.
* The algebra-homomorphism item uses Mathlib's universal property
  `ExteriorAlgebra.lift`, for `A` a `ℤ`-graded `R`-algebra in Mathlib's sense
  (`𝓐 : ℤ → Submodule R A`, `GradedAlgebra 𝓐`), with `A₁ = 𝓐 1`: algebra homomorphisms
  `Λ(M) → A` carrying `ι x` into `A₁` with `ι x` squaring to zero correspond to
  `R`-linear maps `M → A₁` whose values square to zero. The universal property does not
  need `A` commutative, so the graded-commutativity assumption of the question is not
  repeated; the `f(x)f(y) + f(y)f(x) = 0` alternative is the second reading the question
  mentions.
-/

namespace OMA.S_mo_127476

open DirectSum
open scoped DirectSum TensorProduct

universe u v

/-- The family of `n`-element subsets `P_n(X)` of a set `X`. -/
abbrev PowFinset (X : Type u) (n : ℕ) := { s : Finset X // s.card = n }

/-- The power set of a type, with union, is a commutative monoid. -/
def powCommMonoid (X : Type u) [DecidableEq X] : CommMonoid (Finset X) where
  mul := (· ∪ ·)
  one := ∅
  mul_assoc := Finset.union_assoc
  one_mul := Finset.empty_union
  mul_one := Finset.union_empty
  mul_comm := Finset.union_comm

theorem main :
    -- P(X) = ⨿_n P_n(X)
    (∀ X : Type u, Nonempty (Finset X ≃ Σ n : ℕ, PowFinset X n)) ∧
    -- P(X ⨿ Y) = P(X) × P(Y)
    (∀ X Y : Type u, Nonempty (Finset (X ⊕ Y) ≃ Finset X × Finset Y)) ∧
    -- P_n(X ⨿ Y) = ⨿_{p+q=n} P_p(X) × P_q(Y)
    (∀ (X Y : Type u) (n : ℕ),
      Nonempty (PowFinset (X ⊕ Y) n ≃ Σ p : Fin (n + 1), PowFinset X (p : ℕ) × PowFinset Y (n - p))) ∧
    -- (P(X), ∪) is a commutative monoid
    (∀ X : Type u, [DecidableEq X] → Nonempty (CommMonoid (Finset X))) ∧
    -- monoid homomorphisms P(X) → T correspond to maps f : X → T with f x * f x = f x
    (∀ (X : Type u) [DecidableEq X] (T : Type u) [CommMonoid T],
      letI := powCommMonoid X
      Nonempty ((Finset X →* T) ≃ { f : X → T // ∀ x, f x * f x = f x })) ∧
    -- Λ(M) = ⊕_n Λ^n(M)
    (∀ (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M],
      Nonempty (ExteriorAlgebra R M ≃ₗ[R] ⨁ n : ℕ, ⋀[R]^n M)) ∧
    -- Λ^n(M ⊕ N) = ⊕_{p+q=n} Λ^p(M) ⊗ Λ^q(N)
    (∀ (R : Type u) [CommRing R] (M N : Type v) [AddCommGroup M] [Module R M]
      [AddCommGroup N] [Module R N] (n : ℕ),
      Nonempty (⋀[R]^n (M × N) ≃ₗ[R]
        ⨁ p : Fin (n + 1), ⋀[R]^(p : ℕ) M ⊗[R] ⋀[R]^(n - (p : ℕ)) N)) ∧
    -- (Λ(M), ∧) is graded-commutative: homogeneous elements satisfy y * x = (-1)^(m*n) • (x * y)
    (∀ (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
      (m n : ℕ) (x y : ExteriorAlgebra R M),
      x ∈ ⋀[R]^m M → y ∈ ⋀[R]^n M →
        y * x = (-1 : ℤ) ^ (m * n) • (x * y)) ∧
    -- M free with basis X: Λ(M) is free with basis P(X)
    (∀ (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
      (X : Type u) [LinearOrder X] (b : Module.Basis X R M),
      Nonempty (Module.Basis (Finset X) R (ExteriorAlgebra R M))) ∧
    -- M free with basis X: Λ^n(M) is free with basis P_n(X), so dim Λ^n(M) = dim P_n(X)
    (∀ (R : Type u) [CommRing R] [Nontrivial R] (M : Type v) [AddCommGroup M]
      [Module R M] (X : Type u) [Fintype X] [LinearOrder X]
      (b : Module.Basis X R M) (n : ℕ),
      Nonempty (Module.Basis (PowFinset X n) R (⋀[R]^n M)) ∧
        Module.finrank R (⋀[R]^n M) = Nat.choose (Fintype.card X) n) ∧
    -- Λ(M) → A corresponds to f : M → A₁ with f x * f x = 0
    (∀ (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
      (A : Type u) [Ring A] [Algebra R A] (𝓐 : ℤ → Submodule R A)
      [GradedAlgebra 𝓐],
      Nonempty ({ g : ExteriorAlgebra R M →ₐ[R] A //
          ∀ x : M, g (ExteriorAlgebra.ι R x) * g (ExteriorAlgebra.ι R x) = 0 ∧
            g (ExteriorAlgebra.ι R x) ∈ 𝓐 1 } ≃
        { f : M →ₗ[R] 𝓐 1 // ∀ x, ((f x : 𝓐 1) : A) * ((f x : 𝓐 1) : A) = 0 })) := by
  sorry

end OMA.S_mo_127476
