import Mathlib

open scoped TensorProduct

namespace OMA.S_mo_309287

/-- Scalar compatibility of the canonical map in the question, after
evaluating at a linear map v. On the source, s multiplies the first
tensor factor. On the target, s acts on v by precomposition. -/
def ScalarCompatible (R S M N : Type) [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] : Prop :=
  ∀ (s : S) (u : S ⊗[R] M →ₗ[R] N) (v : S →ₗ[R] M),
    u (s ⊗ₜ[R] v 1) = u (1 ⊗ₜ[R] v s)

/-- Surjectivity of the scalar map suffices in general. Over a field with
nontrivial M and N it is also necessary. In particular, being free of
finite rank does not suffice, already for a rank-one module over ℚ. -/
theorem main :
    (∀ (R S M N : Type) [CommRing R] [CommRing S] [Algebra R S]
      [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N],
      Function.Surjective (algebraMap R S) → ScalarCompatible R S M N) ∧
    (∀ (K S M N : Type) [Field K] [CommRing S] [Algebra K S]
      [AddCommGroup M] [Module K M] [Nontrivial M]
      [AddCommGroup N] [Module K N] [Nontrivial N],
      ScalarCompatible K S M N ↔ Function.Surjective (algebraMap K S)) ∧
    ¬ ScalarCompatible ℚ (ℚ × ℚ) ℚ ℚ := by
  sorry

end OMA.S_mo_309287
