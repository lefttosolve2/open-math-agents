import Mathlib

/-!
# Criterion for constancy in Mazur's Eisenstein ideal paper

Source: https://mathoverflow.net/questions/285462
Credit: @bufoproover

Let N be a positive integer and p an odd prime not dividing N. Let G be a
finite étale admissible commutative p-group scheme over Spec ℤ[1/N].
Suppose that Frobenius at ℓ acts trivially on G for every prime ℓ such that
ℓ is not congruent to 1 modulo p and ℓ does not divide Np. Is G constant
over Spec ℤ[1/N]? The statement gives the affirmative answer, without
assuming that N is prime or that N is composite.

The finite étale group scheme is represented by its geometric generic fiber A
with a Galois action ρ through a finite Galois extension K of ℚ unramified at
every finite prime not dividing N. The extension need not be minimal.
Constancy over Spec ℤ[1/N] means that the entire action on A is trivial.

Admissibility means that there is a filtration by finite flat subgroup schemes
with successive quotients isomorphic over the base to ℤ/pℤ or μₚ. For an
étale G these quotients are étale, so μₚ cannot occur because p does not divide
N. Thus the filtration of A runs from the zero subgroup at index 0 to A at
index n, and each step from i to i + 1, for 0 ≤ i < n, has index p and
trivial action on the quotient. The length n may be zero.

Arithmetic Frobenius at a prime of K above ℓ induces the ℓ-th power map on
its residue field. Trivial action of Frobenius at ℓ means that every such
representative acts as the identity.
-/

namespace OMA.S_mo_285462

def EtaleAdmissible {Γ A : Type*} [Group Γ] [AddCommGroup A]
    (p : ℕ) (ρ : Γ →* MulAut (Multiplicative A)) : Prop :=
  ∃ (n : ℕ) (F : Fin (n + 1) → AddSubgroup A),
    F 0 = ⊥ ∧ F (Fin.last n) = ⊤ ∧
      ∀ i : Fin n,
        F i.castSucc ≤ F i.succ ∧
        (F i.castSucc).relIndex (F i.succ) = p ∧
        ∀ (σ : Γ) (a : A), a ∈ F i.succ →
          Multiplicative.toAdd (ρ σ (Multiplicative.ofAdd a)) - a ∈ F i.castSucc

theorem main :
    ∀ (N p : ℕ), 0 < N → p.Prime → Odd p → ¬ (p ∣ N) →
    ∀ (K : Type*) [Field K] [NumberField K] [Algebra ℚ K] [IsGalois ℚ K],
      (∀ ℓ : ℕ, ℓ.Prime → ¬ (ℓ ∣ N) →
        Algebra.IsUnramifiedIn (NumberField.RingOfIntegers K)
          (Ideal.span ({(ℓ : ℤ)} : Set ℤ))) →
    ∀ (A : Type*) [AddCommGroup A] [Finite A],
      IsPGroup p (Multiplicative A) →
    ∀ (ρ : (K ≃ₐ[ℚ] K) →* MulAut (Multiplicative A)),
      EtaleAdmissible (A := A) p ρ →
      (∀ ℓ : ℕ, ℓ.Prime → ¬ Nat.ModEq p ℓ 1 → ¬ (ℓ ∣ N * p) →
        ∀ (P : Ideal (NumberField.RingOfIntegers K)), P.IsPrime →
          P.LiesOver (Ideal.span ({(ℓ : ℤ)} : Set ℤ)) →
        ∀ σ : K ≃ₐ[ℚ] K,
          (galRestrict' ℤ (NumberField.RingOfIntegers K)
            (NumberField.RingOfIntegers K) σ.toAlgHom).IsArithFrobAt P →
          ρ σ = 1) →
      ∀ σ : K ≃ₐ[ℚ] K, ρ σ = 1 := by
  sorry

end OMA.S_mo_285462
