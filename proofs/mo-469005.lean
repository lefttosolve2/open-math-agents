import OMAStatements.S_mo_469005
import Mathlib
open scoped TensorProduct
open OMA.S_mo_469005

theorem OMA.solution : type_of% @OMA.S_mo_469005.main := by
  intro p hp K L _ _ _ _ _ _ _ _ _ _ ι _ E _ _ _ _ _ e
  let T := integralClosure ℤ_[p] K ⊗[ℤ_[p]] integralClosure ℤ_[p] L
  let f := integerTensorMap p K L
  letI := f.toRingHom.toAlgebra
  haveI : IsScalarTower ℤ_[p] T (K ⊗[ℚ_[p]] L) :=
    IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  have hT : Algebra.IsIntegral ℤ_[p] T := by
    letI : Algebra.IsIntegral (integralClosure ℤ_[p] K) T := Algebra.IsIntegral.tensorProduct _ _ _
    exact Algebra.IsIntegral.trans (A := integralClosure ℤ_[p] K)
  intro z
  constructor
  · intro hz i
    have hz0 : IsIntegral ℤ_[p] z := isIntegral_trans _ hz
    exact hz0.map ((Pi.evalAlgHom ℤ_[p] E i).comp (e.restrictScalars ℤ_[p]).toAlgHom)
  · intro hz
    have hz0 : IsIntegral ℤ_[p] (e z) := by
      change ∃ q : Polynomial ℤ_[p], q.Monic ∧ Polynomial.eval₂ (algebraMap ℤ_[p] (∀ i, E i)) (e z) q = 0
      classical
      let qs : ι → Polynomial ℤ_[p] := fun i => Classical.choose (hz i)
      have hqm : ∀ i, (qs i).Monic := fun i => (Classical.choose_spec (hz i)).1
      have hqe : ∀ i, Polynomial.eval₂ (algebraMap ℤ_[p] (E i)) (e z i) (qs i) = 0 :=
        fun i => (Classical.choose_spec (hz i)).2
      letI := Fintype.ofFinite ι
      let q := ∏ i, qs i
      refine ⟨q, ?_, ?_⟩
      · exact Polynomial.monic_prod_of_monic _ _ (fun i hi => hqm i)
      · ext i
        change (Pi.evalAlgHom ℤ_[p] E i) (Polynomial.aeval (e z) q) = 0
        rw [← Polynomial.aeval_algHom_apply]
        dsimp only [q]
        rw [map_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (hqe i)
    have hz1 : IsIntegral ℤ_[p] z := by
      simpa using hz0.map (e.symm.restrictScalars ℤ_[p]).toAlgHom
    exact hz1.tower_top
