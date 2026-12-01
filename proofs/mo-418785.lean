import OMAStatements.S_mo_418785
import Mathlib

namespace OMA.Aux_mo_418785
open IsLocalRing Matrix

theorem fwd {R : Type*} [CommRing R] [IsLocalRing R] {n : ℕ}
    (L : Module.End R (Fin n → R))
    (h : ∃ (b : Module.Basis (Fin n) R (Fin n → R)) (μ : Fin n → R),
      ∀ i, L (b i) = μ i • b i) :
    Submodule.span (ResidueField R) (OMA.S_mo_418785.eigenvectorReductions L) = ⊤ := by
  obtain ⟨b, μ, hb⟩ := h
  rw [eq_top_iff]
  intro w _
  choose v hv using fun i => residue_surjective (w i)
  have hw : w = ∑ i, residue R (b.repr v i) • (fun j => residue R (b i j)) := by
    funext j
    have := congrFun (b.sum_repr v) j
    rw [← hv j, ← this]
    simp [Finset.sum_apply, map_sum, map_mul]
  rw [hw]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨μ i, b i, hb i, rfl⟩

theorem bwd {R : Type*} [CommRing R] [IsLocalRing R] {n : ℕ}
    (L : Module.End R (Fin n → R))
    (h : Submodule.span (ResidueField R) (OMA.S_mo_418785.eigenvectorReductions L) = ⊤) :
    ∃ (b : Module.Basis (Fin n) R (Fin n → R)) (μ : Fin n → R),
      ∀ i, L (b i) = μ i • b i := by
  classical
  set S := OMA.S_mo_418785.eigenvectorReductions L with hSdef
  obtain ⟨s, hsS, hspan, hli⟩ := exists_linearIndependent (ResidueField R) S
  let B : Module.Basis s (ResidueField R) (Fin n → ResidueField R) :=
    Module.Basis.mk hli (by rw [Subtype.range_coe, hspan, h])
  let e : Fin n ≃ s := (B.indexEquiv (Pi.basisFun (ResidueField R) (Fin n))).symm
  have hmem : ∀ i, (e i : Fin n → ResidueField R) ∈ S := fun i => hsS (e i).2
  choose μ v hLv hred using hmem
  let V : Matrix (Fin n) (Fin n) R := Matrix.of v
  let W : Matrix (Fin n) (Fin n) (ResidueField R) := Matrix.of fun i => (e i : Fin n → ResidueField R)
  have hW : (residue R).mapMatrix V = W := by
    ext i j
    have := congrFun (hred i) j
    simpa [V, W] using this
  have hWu : IsUnit W := by
    rw [← Matrix.linearIndependent_rows_iff_isUnit]
    exact hli.comp e e.injective
  have hdet : IsUnit (residue R V.det) := by
    have : residue R V.det = W.det := by
      rw [← hW]; exact RingHom.map_det (residue R) V
    rw [this]
    exact (Matrix.isUnit_iff_isUnit_det _).1 hWu
  have hVd : IsUnit V.det := isUnit_of_map_unit (residue R) _ hdet
  have hVt : IsUnit Vᵀ.det := by rwa [Matrix.det_transpose]
  let E := Matrix.toLinearEquiv (Pi.basisFun R (Fin n)) Vᵀ hVt
  refine ⟨(Pi.basisFun R (Fin n)).map E, μ, fun i => ?_⟩
  have : ((Pi.basisFun R (Fin n)).map E) i = v i := by
    funext j
    simp [E, V, Matrix.toLinearEquiv, Matrix.toLin_eq_toLin', Matrix.toLin'_apply]
  rw [this]; exact hLv i

end OMA.Aux_mo_418785

theorem OMA.solution : type_of% @OMA.S_mo_418785.main := by
  intro R _ _ _ n L
  exact ⟨OMA.Aux_mo_418785.fwd L, OMA.Aux_mo_418785.bwd L⟩
