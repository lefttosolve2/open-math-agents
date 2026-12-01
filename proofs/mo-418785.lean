import OMAStatements.S_mo_418785
import Mathlib

/-!
(⇒) Reduce the coordinates of any lift of `w` in an eigenbasis: `w` is a combination of the
reductions of the basis eigenvectors. (⇐) The reductions span `kⁿ`, so `n` of them form a basis
of `kⁿ`; lift them to eigenvectors `vᵢ`. The matrix with columns `vᵢ` has invertible reduction,
so its determinant is a unit of the local ring `R`, and the `vᵢ` form an eigenbasis of `Rⁿ`.
-/

open OMA.S_mo_418785
open IsLocalRing

theorem OMA.solution : type_of% @OMA.S_mo_418785.main := by
  intro R _ _ _ n L
  constructor
  · rintro ⟨b, μ, hb⟩
    rw [eq_top_iff]
    intro w _
    choose lift hlift using fun x : ResidueField R => residue_surjective (R := R) x
    have hw' : (fun i => residue R (lift (w i))) = w := funext fun i => hlift (w i)
    set w' : Fin n → R := fun i => lift (w i)
    rw [← hw']
    have : (fun i => residue R (w' i)) =
        ∑ j, residue R (b.repr w' j) • (fun i => residue R (b j i)) := by
      conv_lhs => rw [← b.sum_repr w']
      ext i
      simp [Finset.sum_apply, map_sum]
    rw [this]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨μ j, b j, hb j, rfl⟩)
  · intro hspan
    obtain ⟨T, hTS, hTspan, hTli⟩ :=
      exists_linearIndependent (ResidueField R) (eigenvectorReductions L)
    let B := Module.Basis.mk hTli (by rw [Subtype.range_coe, hTspan, hspan])
    haveI : Finite T := Module.Finite.finite_basis B
    letI : Fintype T := Fintype.ofFinite T
    have hcard : Fintype.card T = n := by
      have := Module.finrank_eq_card_basis B
      rw [Module.finrank_fin_fun] at this
      exact this.symm
    let e : Fin n ≃ T := (Fintype.equivFinOfCardEq hcard).symm
    have hS : ∀ i : Fin n, ∃ (μ : R) (v : Fin n → R), L v = μ • v ∧
        (fun j => residue R (v j)) = (e i).val := fun i => hTS (e i).2
    choose μ v hv using hS
    let A : Matrix (Fin n) (Fin n) R := Matrix.of fun j i => v i j
    have hcols : (A.map (residue R)).col = fun i => (e i).val := by
      funext i
      rw [← (hv i).2]
      rfl
    have hli : LinearIndependent (ResidueField R) (A.map (residue R)).col := by
      rw [hcols]
      exact hTli.comp e e.injective
    have hu : IsUnit (A.map (residue R)) := Matrix.linearIndependent_cols_iff_isUnit.1 hli
    have hdet : IsUnit A.det := by
      rw [← residue_ne_zero_iff_isUnit, RingHom.map_det]
      exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero
    letI : Invertible A := ((Matrix.isUnit_iff_isUnit_det A).2 hdet).invertible
    refine ⟨(Pi.basisFun R (Fin n)).map (A.toLinearEquiv' this), μ, fun i => ?_⟩
    have hb : (Pi.basisFun R (Fin n)).map (A.toLinearEquiv' this) i = v i := by
      ext j
      simp [Matrix.toLinearEquiv', A, Matrix.mulVec_single_one]
    rw [hb]
    exact (hv i).1
