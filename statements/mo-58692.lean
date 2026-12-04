import Mathlib

/-!
# intersection theory

Source: https://mathoverflow.net/questions/58692
Credit: @bufoproover

Let X be a smooth threefold over ℂ, V a smooth divisor on X, and S₁ and
S₂ prime divisors on X. Let C be an integral curve not contained in V,
with intersection number a = C · V > 0. Assume both S₁ and S₂ have
multiplicity exactly b > 0 at the generic point of C. Use the local
reduction in the question, so that C and V meet set-theoretically only at p.

For the proper intersection case, the post motivates its question with
the expected equality Iₚ(V; S₁|V, S₂|V) = Iₚ(X; S₁, S₂, V) and the
lower bound a · b². The question is what bound holds for the residual
curves when the restrictions share a curve in V. Write Sᵢ|V = B + Bᵢ
for i = 1, 2, with addition of effective divisors, so local equations
multiply. The curves B, B₁, and B₂ need not be reduced or irreducible.
The residual curves have finite intersection, taken set-theoretically
to be just p as in the question. If c is the multiplicity of B at p,
the proposed bound is Iₚ(V; B₁, B₂) ≥ a · (b − c)². The subtraction
is in ℤ, with no assumption that c ≤ b.

The statement uses affine equations for the local intersection problem.
The prime ideal q is the generic point of C, and the maximal ideal m is
the closed point p. Multiplicity at a point means the adic order of a
defining equation in the local ring at that point: membership in the
indicated power of the maximal ideal but not the next power. For c one
can test the powers of the maximal ideal of p before localization,
since each positive power is primary. The common divisor B is nonempty,
and its multiplicity at p is zero if it misses p. Both intersection
numbers are lengths of the corresponding scheme-theoretic intersection
rings; since each intersection is supported only at p, their lengths
are the local lengths at p.
-/

namespace OMA.S_mo_58692

def HasAdicOrder {R : Type*} [CommRing R] (I : Ideal R) (f : R) (k : ℕ) : Prop :=
  f ∈ I ^ k ∧ f ∉ I ^ (k + 1)

theorem main :
    ∀ (A : Type*) [CommRing A] [IsDomain A] [Algebra ℂ A],
      Algebra.Smooth ℂ A →
      ringKrullDim A = 3 →
      ∀ (m q : Ideal A) [m.IsMaximal] [q.IsPrime] (v f₁ f₂ : A),
        ringKrullDim (A ⧸ q) = 1 →
        v ≠ 0 →
        v ∉ q →
        Prime f₁ →
        Prime f₂ →
        let J : Ideal A := Ideal.span {v}
        let D := A ⧸ J
        let π : A →+* D := Ideal.Quotient.mk J
        let n : Ideal D := Ideal.map π m
        let L : Ideal A := q ⊔ J
        let Aq := Localization.AtPrime q
        let mq := IsLocalRing.maximalIdeal Aq
        Algebra.Smooth ℂ D →
        L.radical = m →
        ∀ (g g₁ g₂ : D) (a b c : ℕ),
          g ∈ nonZeroDivisors D →
          ¬ IsUnit g →
          g₁ ∈ nonZeroDivisors D →
          g₂ ∈ nonZeroDivisors D →
          π f₁ = g * g₁ →
          π f₂ = g * g₂ →
          let K : Ideal D := Ideal.span {g₁, g₂}
          K.radical = n →
          Module.length A (A ⧸ L) = (a : ENat) →
          0 < a →
          0 < b →
          HasAdicOrder mq (algebraMap A Aq f₁) b →
          HasAdicOrder mq (algebraMap A Aq f₂) b →
          HasAdicOrder n g c →
          (Int.toNat ((a : ℤ) * ((b : ℤ) - (c : ℤ)) ^ 2) : ENat) ≤
            Module.length D (D ⧸ K) := by
  sorry

end OMA.S_mo_58692
