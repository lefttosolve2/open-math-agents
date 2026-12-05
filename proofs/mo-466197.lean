import OMAStatements.S_mo_466197
import Mathlib

/-!
# Proof of OMA.S_mo_466197.main

Given an algebraically independent tuple `a : Fin d → A` over `k` and a finite
set `s : Finset A` generating `A` as a `k`-algebra:

* `(→)`: Since `A` is a finite module over `MvPolynomial (Fin d) k`, every
  element of `A` (in particular every `x ∈ s`) is integral over it.
* `(←)`: Algebraic independence of `a` directly implies injectivity of
  `MvPolynomial.aeval a`. Since `s` is finite and consists of integral elements
  over `MvPolynomial (Fin d) k`, `Algebra.adjoin (MvPolynomial (Fin d) k) (s : Set A)`
  has finitely generated underlying submodule over `MvPolynomial (Fin d) k`.
  Because `s` generates `A` over `k`, this subalgebra equals `⊤`, making `A`
  finite over `MvPolynomial (Fin d) k`.
-/

namespace OMA.P_mo_466197

private lemma adjoin_eq_top_of_tower {k R A : Type*} [Field k] [CommRing R] [CommRing A]
    [Algebra k A] [Algebra k R] [Algebra R A] [IsScalarTower k R A]
    (s : Set A) (hs : Algebra.adjoin k s = ⊤) : Algebra.adjoin R s = ⊤ := by
  have hmem : ∀ x ∈ Algebra.adjoin k s, x ∈ Algebra.adjoin R s := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy => exact Algebra.subset_adjoin hy
    | algebraMap c =>
        rw [IsScalarTower.algebraMap_apply k R A c]
        exact Subalgebra.algebraMap_mem _ _
    | add _ _ _ _ hx1 hx2 => exact Subalgebra.add_mem _ hx1 hx2
    | mul _ _ _ _ hx1 hx2 => exact Subalgebra.mul_mem _ hx1 hx2
  rw [eq_top_iff]
  intro x _
  exact hmem x (by rw [hs]; trivial)

private lemma module_finite_of_finite_integral_adjoin {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (s : Set A) (hsfin : s.Finite) (hs : Algebra.adjoin R s = ⊤)
    (hint : ∀ x ∈ s, IsIntegral R x) : Module.Finite R A := by
  rw [Module.finite_def]
  have htop : (⊤ : Submodule R A) = (⊤ : Subalgebra R A).toSubmodule := rfl
  rw [htop, ← hs]
  exact fg_adjoin_of_finite hsfin hint

end OMA.P_mo_466197

theorem OMA.solution : type_of% @OMA.S_mo_466197.main := by
  intro k A _ _ _ d a ha s hs f
  constructor
  · rintro ⟨_, hfin⟩ x _
    exact @Algebra.IsIntegral.isIntegral _ _ _ _ f.toRingHom.toAlgebra
      (@Algebra.IsIntegral.of_finite _ _ _ _ f.toRingHom.toAlgebra hfin) x
  · intro hint
    refine ⟨ha, ?_⟩
    have htower : @IsScalarTower k (MvPolynomial (Fin d) k) A _
        (let := f.toRingHom.toAlgebra; inferInstance) _ := by
      let : Algebra (MvPolynomial (Fin d) k) A := f.toRingHom.toAlgebra
      exact IsScalarTower.of_algebraMap_eq fun c => (MvPolynomial.aeval_C a c).symm
    have htop := @OMA.P_mo_466197.adjoin_eq_top_of_tower k (MvPolynomial (Fin d) k) A _ _ _ _ _
      f.toRingHom.toAlgebra htower (s : Set A) hs
    exact @OMA.P_mo_466197.module_finite_of_finite_integral_adjoin (MvPolynomial (Fin d) k) A _ _
      f.toRingHom.toAlgebra (s : Set A) s.finite_toSet htop hint
