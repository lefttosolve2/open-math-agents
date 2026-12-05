import OMAStatements.S_mo_469005
import Mathlib

open scoped TensorProduct

open Polynomial in
theorem OMA.aux_pi {R : Type*} [CommRing R] {ι : Type*} [Finite ι] {E : ι → Type*}
    [∀ i, CommRing (E i)] [∀ i, Algebra R (E i)] (x : ∀ i, E i)
    (h : ∀ i, IsIntegral R (x i)) : IsIntegral R x := by
  classical
  cases nonempty_fintype ι
  choose q hq hq0 using h
  refine ⟨∏ i, q i, monic_prod_of_monic _ _ (fun i _ => hq i), ?_⟩
  rw [← aeval_def]
  funext i
  have := aeval_algHom_apply (Pi.evalAlgHom R E i) x (∏ j, q j)
  simp only [Pi.evalAlgHom_apply] at this
  rw [Pi.zero_apply, ← this, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [aeval_def]; exact hq0 i)

theorem OMA.solution : type_of% @OMA.S_mo_469005.main := by
  intro p _ K L _ _ _ _ _ _ _ _ _ _ ι _ E _ _ _ _ _ e
  intro z
  letI : Algebra (integralClosure ℤ_[p] K ⊗[ℤ_[p]] integralClosure ℤ_[p] L) (K ⊗[ℚ_[p]] L) :=
    (OMA.S_mo_469005.integerTensorMap p K L).toRingHom.toAlgebra
  haveI : IsScalarTower ℤ_[p] (integralClosure ℤ_[p] K ⊗[ℤ_[p]] integralClosure ℤ_[p] L)
      (K ⊗[ℚ_[p]] L) :=
    IsScalarTower.of_algebraMap_eq
      (fun r => ((OMA.S_mo_469005.integerTensorMap p K L).commutes r).symm)
  haveI : Algebra.IsIntegral ℤ_[p] (integralClosure ℤ_[p] K ⊗[ℤ_[p]] integralClosure ℤ_[p] L) :=
    Algebra.IsIntegral.trans (R := ℤ_[p]) (integralClosure ℤ_[p] K)
  let e' : K ⊗[ℚ_[p]] L ≃ₐ[ℤ_[p]] (∀ i, E i) := e.restrictScalars ℤ_[p]
  constructor
  · intro hz i
    have h1 : IsIntegral ℤ_[p] z := isIntegral_trans z hz
    have h2 : IsIntegral ℤ_[p] (e' z) := h1.map e'
    exact h2.map (Pi.evalAlgHom ℤ_[p] E i)
  · intro h
    have h2 : IsIntegral ℤ_[p] (e' z) := OMA.aux_pi _ h
    have h1 : IsIntegral ℤ_[p] z := (isIntegral_algEquiv e').mp h2
    exact h1.tower_top
