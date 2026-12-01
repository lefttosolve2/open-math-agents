import OMAStatements.S_mo_418785
import Mathlib

open IsLocalRing OMA.S_mo_418785
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_418785.main := by
  classical
  intro R _ _ _ n L
  let K := ResidueField R
  constructor
  · rintro ⟨b, μ, hb⟩
    apply top_unique
    intro w _
    choose x hx using fun i => residue_surjective (R := R) (w i)
    have he : w = ∑ i, residue R (b.repr x i) • (fun j => residue R (b i j)) := by
      funext j
      have h := congrArg (fun f : Fin n → R => residue R (f j)) (b.sum_repr x)
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hx] using h.symm
    rw [he]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨μ i, b i, hb i, rfl⟩
  · intro h
    obtain ⟨s, hs, hspan, hi⟩ := exists_linearIndependent K (eigenvectorReductions L)
    have hfull : ⊤ ≤ Submodule.span K (Set.range ((↑) : s → Fin n → K)) := by
      rw [Subtype.range_coe, hspan]
      exact h.ge
    let b := Module.Basis.mk hi hfull
    let d := Pi.basisFun K (Fin n)
    let e := b.indexEquiv d
    let c := b.reindex e
    have hc (i : Fin n) : c i ∈ eigenvectorReductions L := by
      simpa [c, Module.Basis.coe_reindex, b, Module.Basis.coe_mk] using hs (e.symm i).property
    choose μ v hv hred using hc
    let A : Matrix (Fin n) (Fin n) R := fun j i => v i j
    have hA : (residue R).mapMatrix A = d.toMatrix c := by
      ext j i
      change residue R (v i j) = (d.repr (c i)) j
      rw [Pi.basisFun_repr]
      exact congrFun (hred i) j
    have hu : IsUnit A.det := by
      apply isUnit_of_map_unit (residue R)
      rw [RingHom.map_det, hA, ← Module.Basis.det_apply]
      exact d.isUnit_det c
    let E := A.toLinearEquiv' (((Matrix.isUnit_iff_isUnit_det A).2 hu).invertible)
    let B := (Pi.basisFun R (Fin n)).map E
    have hB (i : Fin n) : B i = v i := by
      change A.mulVec ((Pi.basisFun R (Fin n)) i) = v i
      rw [Pi.basisFun_apply, Matrix.mulVec_single]
      change MulOpposite.op (1 : R) • (v i) = v i
      simp
    exact ⟨B, μ, fun i => by simpa only [hB] using hv i⟩
