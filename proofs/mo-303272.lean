import OMAStatements.S_mo_303272

namespace OMA.S_mo_303272_Proof

open CategoryTheory OMA.S_mo_303272

theorem lap_comp (G H : Multigraph) (f : Cover G H) (y : Fin H.n → ℤ) :
    (laplacian H).mulVec y ∘ f.val = (laplacian G).mulVec (y ∘ f.val) := by
  funext v
  obtain ⟨hval, hbij⟩ := f.2 v
  simp only [Function.comp_apply, laplacian, Matrix.sub_mulVec, Pi.sub_apply,
    Matrix.mulVec_diagonal, hval]
  congr 1
  simp only [Matrix.mulVec, dotProduct, adjacency, Matrix.of_apply, ite_mul, one_mul,
    zero_mul]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  symm
  refine Finset.sum_nbij f.val ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact hbij.mapsTo (show a ∈ neighbors G v from ha)
  · intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_univ, true_and] at ha hb
    exact hbij.injOn (show a ∈ neighbors G v from ha) (show b ∈ neighbors G v from hb) hab
  · intro b hb
    simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hb
    obtain ⟨a, ha, rfl⟩ := hbij.surjOn (show b ∈ neighbors H (f.val v) from hb)
    refine ⟨a, ?_, rfl⟩
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    exact ha
  · intro a _
    rfl

theorem mem_comp (G H : Multigraph) (f : Cover G H) (x : lattice H) :
    x.val ∘ f.val ∈ lattice G := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, rfl⟩ := hx
  exact ⟨y ∘ f.val, (lap_comp G H f y).symm⟩

def pre (G H : Multigraph) (f : Cover G H) : lattice H →+ lattice G where
  toFun x := ⟨x.val ∘ f.val, mem_comp G H f x⟩
  map_zero' := rfl
  map_add' _ _ := rfl

universe u

def preU (G H : Multigraph) (f : Cover G H) :
    ULift.{u} (lattice H) →+ ULift.{u} (lattice G) :=
  AddEquiv.ulift.symm.toAddMonoidHom.comp ((pre G H f).comp AddEquiv.ulift.toAddMonoidHom)

noncomputable def F : Multigraphᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj G := AddCommGrpCat.of (ULift.{u} (lattice G.unop))
  map f := AddCommGrpCat.ofHom (preU _ _ f.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

theorem sol : ∃ (F : Multigraphᵒᵖ ⥤ AddCommGrpCat.{u})
      (e : ∀ G : Multigraph, F.obj (Opposite.op G) ≃+ lattice G),
      ∀ (G H : Multigraph) (f : G ⟶ H) (x : lattice H),
        (e G (F.map f.op ((e H).symm x))).val = x.val ∘ (f : Cover G H).val :=
  ⟨F, fun _ => AddEquiv.ulift, fun _ _ _ _ => rfl⟩

end OMA.S_mo_303272_Proof

theorem OMA.solution : type_of% @OMA.S_mo_303272.main := OMA.S_mo_303272_Proof.sol
