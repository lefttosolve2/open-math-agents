import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Analysis.Complex.Basic

/-!
# MO-373979: Strict Henselization vs base-change to algebraic closure

MathOverflow 373979 asks whether, for a smooth `k`-point `x` on a variety `X`
over a field `k` of characteristic `0`, the strict Henselization
`𝒪_{X,x}^{sh}` agrees with the base change `𝒪_{X,x}^{h} ⊗_k k̄` of the
Henselization `𝒪_{X,x}^{h}`.

We formalize three results directly using Mathlib's `TensorProduct`,
`IsLocalRing`, `IsLocalHom`, `Algebra.IsAlgebraic`, and `ℂ`:
1. If `(H, 𝔪_H)` is a local `k`-algebra whose residue field is `k` (modeling a
   `k`-rational point, i.e., `k → H → H/𝔪_H` is surjective) and `K / k` is any
   algebraic field extension (in particular `K = k̄`), then `TensorProduct k H K`
   is a local ring (`IsLocalRing (TensorProduct k H K)`).
2. Under the same hypotheses, `TensorProduct k H K` satisfies the universal
   property for local `k`-algebra homomorphisms: any local `k`-algebra map
   `φ : H →ₐ[k] B` and `k`-algebra map `σ : K →ₐ[k] B` into a local `k`-algebra
   `B` extend uniquely to a `k`-algebra homomorphism
   `Φ : TensorProduct k H K →ₐ[k] B`, which is automatically a local
   homomorphism (`IsLocalHom Φ`).
3. Cisinski's obstruction when `x` is not a `k`-rational point: for the
   non-trivial extension `ℂ / ℝ` (where `ℂ` is already a Henselian local
   `ℝ`-algebra), the base change `TensorProduct ℝ ℂ ℂ` is not even a local ring
   (`¬ IsLocalRing (TensorProduct ℝ ℂ ℂ)`).
-/

namespace OMA.S_mo_373979

/-- Part 1: Base change of a local `k`-algebra with residue field `k` along any
algebraic field extension `K / k` is again a local ring. -/
def part1_tensor_alg_ext_isLocalRing : Prop :=
  ∀ (k H K : Type) [Field k] [CommRing H] [IsLocalRing H] [Algebra k H]
    [Field K] [Algebra k K] [Algebra.IsAlgebraic k K],
    Function.Surjective ((IsLocalRing.residue H).comp (algebraMap k H)) →
    IsLocalRing (TensorProduct k H K)

/-- Part 2: Universal property for local `k`-algebra homomorphisms out of
`TensorProduct k H K`: any local `k`-algebra map `φ : H →ₐ[k] B` and
`k`-algebra map `σ : K →ₐ[k] B` into a local `k`-algebra `B` lift uniquely to
a `k`-algebra homomorphism `Φ : TensorProduct k H K →ₐ[k] B`, and `Φ` is
automatically a local homomorphism. -/
def part2_tensor_universal_local_hom : Prop :=
  ∀ (k H K B : Type) [Field k] [CommRing H] [IsLocalRing H] [Algebra k H]
    [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
    [CommRing B] [IsLocalRing B] [Algebra k B],
    Function.Surjective ((IsLocalRing.residue H).comp (algebraMap k H)) →
    ∀ (φ : H →ₐ[k] B) (σ : K →ₐ[k] B),
      IsLocalHom φ →
      ∃! Φ : TensorProduct k H K →ₐ[k] B,
        (∀ h : H, Φ (TensorProduct.tmul k h 1) = φ h) ∧
        (∀ c : K, Φ (TensorProduct.tmul k 1 c) = σ c) ∧
        IsLocalHom Φ

/-- Part 3 (Cisinski's counterexample): Without the `k`-rational point
assumption (residue field strictly larger than `k`), `TensorProduct ℝ ℂ ℂ` is
not a local ring. -/
def part3_cisinski_complex_tensor_not_local : Prop :=
  ¬ IsLocalRing (TensorProduct ℝ ℂ ℂ)

theorem main :
    part1_tensor_alg_ext_isLocalRing ∧
    part2_tensor_universal_local_hom ∧
    part3_cisinski_complex_tensor_not_local := by
  sorry

end OMA.S_mo_373979
