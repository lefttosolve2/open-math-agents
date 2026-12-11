import OMAStatements.S_mo_416366

open OMA.S_mo_416366

namespace OMA.P_mo_416366
open CategoryTheory

theorem retract_closed {C : Type u} [Category.{v} C] (S : SpectralData.{u,v,w,z} C)
    (P : C → Prop) (hiso : ∀ {A B}, (A ≅ B) → P A → P B)
    (hcol : ∀ j, (∀ i, P (S.obj j i)) → P (S.hcol j))
    {A W : C} (h : Retract A W) (hW : P W) : P A := by
  let e : W ⟶ W := h.r ≫ h.i
  have hee : e ≫ e = e := by
    simp only [e, Category.assoc, Retract.retract_assoc]
  have he : ∀ k, e ≫ S.inc e k = S.inc e k := by
    intro k
    rw [← S.step e k, ← Category.assoc, hee]
  have h0 : ∀ k, S.inc e k = S.inc e 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [← ih, ← S.step e k, he]
  have hP : P (S.hcol (S.tel e)) := by
    apply hcol
    intro i
    exact hiso (S.stages e i).some.symm hW
  obtain ⟨f, hf⟩ := S.lift e h.r (by simp [e])
  let g : A ⟶ S.hcol (S.tel e) := h.i ≫ S.inc e 0
  have hgf : g ≫ f = 𝟙 A := by
    simp only [g, Category.assoc, hf, h.retract]
  have : IsIso g := by
    apply S.whitehead
    intro n
    constructor
    · intro x y hxy
      have hx : (S.piS n).map f ((S.piS n).map g x) = x := by
        rw [← FunctorToTypes.map_comp_apply, hgf, FunctorToTypes.map_id_apply]
      have hy : (S.piS n).map f ((S.piS n).map g y) = y := by
        rw [← FunctorToTypes.map_comp_apply, hgf, FunctorToTypes.map_id_apply]
      rw [← hx, ← hy, hxy]
    · intro x
      obtain ⟨k, a, ha⟩ := S.represented e n x
      refine ⟨(S.piS n).map h.r a, ?_⟩
      rw [← ha, ← FunctorToTypes.map_comp_apply, h0 k, ← he 0]
      simp only [g, e, Category.assoc]
  exact hiso (asIso g).symm hP

end OMA.P_mo_416366

theorem OMA.solution : type_of% @OMA.S_mo_416366.main := by
  intro C _ S P hiso hfin hcol X
  have key : ∀ A, S.finite A → P A := by
    intro A hA
    let W := S.wedge S.sphere A
    have hWf : S.finite W := S.wedge_fin S.sphere_fin hA
    have h1 := hfin W hWf
    have r1 : CategoryTheory.Retract ((S.smash.obj (S.dual.obj (Opposite.op W))).obj A)
        ((S.smash.obj (S.dual.obj (Opposite.op W))).obj W) :=
      (S.right S.sphere A).map (S.smash.obj (S.dual.obj (Opposite.op W)))
    have h2 := OMA.P_mo_416366.retract_closed S P hiso hcol r1 h1
    have r2 : CategoryTheory.Retract ((S.smash.obj (S.dual.obj (Opposite.op S.sphere))).obj A)
        ((S.smash.obj (S.dual.obj (Opposite.op W))).obj A) :=
      (((S.left S.sphere A).op.map S.dual).map S.smash).map
        ((CategoryTheory.evaluation C C).obj A)
    have h3 := OMA.P_mo_416366.retract_closed S P hiso hcol r2 h2
    exact hiso (S.unitIso A) h3
  obtain ⟨j, hj, ⟨iso⟩⟩ := S.density X
  exact hiso iso (hcol j (fun i => key _ (hj i)))
