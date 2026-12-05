import OMAStatements.S_mo_466197
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

private theorem finiteOfIntegralGenerators
    {k R A : Type*} [CommRing k] [CommRing R] [CommRing A]
    [Algebra k R] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
    (s : Finset A) (hs : Algebra.adjoin k (s : Set A) = ⊤)
    (h : ∀ x ∈ s, IsIntegral R x) : Module.Finite R A := by
  let S := Algebra.adjoin R (s : Set A)
  have hle : Algebra.adjoin k (s : Set A) ≤ S.restrictScalars k := by
    apply Algebra.adjoin_le
    intro x hx
    change x ∈ S
    exact Algebra.subset_adjoin hx
  rw [hs] at hle
  have _ : Module.Finite R S :=
    Algebra.finite_adjoin_of_finite_of_isIntegral s.finite_toSet h
  apply Module.Finite.of_surjective S.val.toLinearMap
  intro x
  exact ⟨⟨x, hle (show x ∈ (⊤ : Subalgebra k A) by simp)⟩, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_466197.main := by
  intro k A _ _ _ d a ha s hs
  let R := MvPolynomial (Fin d) k
  let _ : Algebra R A := (MvPolynomial.aeval a).toRingHom.toAlgebra
  change (Function.Injective (MvPolynomial.aeval a) ∧ Module.Finite R A) ↔
    ∀ x ∈ s, IsIntegral R x
  constructor
  · intro h x _
    have _ : Module.Finite R A := h.2
    exact IsIntegral.of_finite R x
  · intro h
    refine ⟨ha, ?_⟩
    have _ : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun r => by
      change algebraMap k A r = MvPolynomial.aeval a (MvPolynomial.C r)
      exact (MvPolynomial.aeval_C (f := a) r).symm
    exact finiteOfIntegralGenerators (R := R) s hs h
