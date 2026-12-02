import OMAStatements.S_mo_303272
import Mathlib

namespace OMA.P_mo_303272
open OMA.S_mo_303272 CategoryTheory

theorem pull (G H : Multigraph) (f : Cover G H) (x : Fin H.n → ℤ) (hx : x ∈ lattice H) :
    x ∘ f.1 ∈ lattice G := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨y ∘ f.1, ?_⟩
  funext v
  obtain ⟨hval, hbij⟩ := f.2 v
  have hs : ∀ (K : Multigraph) (z : Fin K.n → ℤ) (u : Fin K.n),
      ((laplacian K).mulVecLin z) u =
        valence K u * z u - ∑ w ∈ Finset.univ.filter (fun w => 0 < K.multiplicity u w), z w := by
    intro K z u
    simp only [Matrix.mulVecLin_apply, laplacian, Matrix.sub_mulVec, Pi.sub_apply,
      Matrix.mulVec_diagonal, adjacency]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_filter]
  simp only [Function.comp_apply]
  rw [hs, hs, hval]
  congr 1
  apply Finset.sum_nbij f.1
  · intro a ha
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact hbij.mapsTo ha
  · intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact hbij.injOn ha hb hab
  · intro b hb
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    obtain ⟨a, ha, rfl⟩ := hbij.surjOn hb
    exact ⟨a, by simpa [neighbors] using ha, rfl⟩
  · intro a _; rfl

end OMA.P_mo_303272

open OMA.S_mo_303272 CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_303272.main := by
  let pb : ∀ {G H : Multigraph} (f : G ⟶ H), lattice H →+ lattice G := fun {G H} f =>
    { toFun := fun x => ⟨x.1 ∘ (f : Cover G H).1, OMA.P_mo_303272.pull G H f x.1 x.2⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨{ obj := fun G => AddCommGrpCat.of (ULift (lattice G.unop))
            map := fun {G H} f => AddCommGrpCat.ofHom
              (AddEquiv.ulift.symm.toAddMonoidHom.comp
                ((pb f.unop).comp AddEquiv.ulift.toAddMonoidHom))
            map_id := fun _ => rfl
            map_comp := fun _ _ => rfl },
    fun G => AddEquiv.ulift, fun G H f x => rfl⟩
