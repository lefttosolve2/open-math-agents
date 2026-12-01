import OMAStatements.S_mo_22456
import Mathlib

open CategoryTheory Opposite Set Topology Filter
open OMA.S_mo_22456
noncomputable section

private def Loc (X : Type) [TopologicalSpace X] (f : X → ℕ) :=
  ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ b, ∀ y ∈ V, f y ≤ b

private def Sec (X : TopCat) := {f : X → ℕ // Loc X f}

private def F : TopCatᵒᵖ ⥤ Type where
  obj X := Sec X.unop
  map g := TypeCat.ofHom fun f => ⟨fun x => f.val (g.unop x), by
    intro x
    obtain ⟨V,hV,hx,b,hb⟩ := f.property (g.unop x)
    exact ⟨g.unop ⁻¹' V, hV.preimage g.unop.hom.continuous, hx, b, fun y hy => hb _ hy⟩⟩

private theorem cover : ∀ (X : TopCat) (I : Type) (U : I → Set X),
    (⋃ i, U i) = univ → ((∀ i, IsOpen (U i)) ∨ (Finite I ∧ ∀ i, IsClosed (U i))) → gluesCover F U := by
  classical
  intro X I U hu hc s hs
  have hi (x : X) : ∃ i, x ∈ U i := mem_iUnion.mp (hu.symm ▸ mem_univ x)
  let k := fun x => (hi x).choose
  have hk (x : X) : x ∈ U (k x) := (hi x).choose_spec
  let f (x : X) := (s (k x)).val ⟨x,hk x⟩
  have hf (i : I) (x : U i) : f x = (s i).val x :=
    congrArg (fun z => z.val ⟨x.val,hk x,x.property⟩) (hs (k x) i)
  have hloc : Loc X f := by
    intro x
    have aux (i : I) (hx : x ∈ U i) : ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ b, ∀ y ∈ V, y ∈ U i → f y ≤ b := by
      obtain ⟨W,hW,hxW,b,hb⟩ := (s i).property ⟨x,hx⟩
      obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hW
      refine ⟨V,hV,hxW,b,fun y hy hyi => ?_⟩
      exact (hf i ⟨y,hyi⟩).trans_le (hb ⟨y,hyi⟩ hy)
    rcases hc with ho | ⟨hfin,hc⟩
    · obtain ⟨V,hV,hx,b,hb⟩ := aux (k x) (hk x)
      exact ⟨V ∩ U (k x),hV.inter (ho _),⟨hx,hk x⟩,b,fun y hy => hb y hy.1 hy.2⟩
    · let _ := Fintype.ofFinite I
      have h (i : I) : ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ b, ∀ y ∈ V, y ∈ U i → f y ≤ b := by
        by_cases hx : x ∈ U i
        · exact aux i hx
        · exact ⟨(U i)ᶜ,(hc i).isOpen_compl,hx,0,fun _ hy hU => (hy hU).elim⟩
      choose V hV hx b hb using h
      refine ⟨⋂ i, V i,isOpen_iInter_of_finite hV, mem_iInter.mpr hx,Finset.univ.sup b, fun y hy => ?_⟩
      exact (hb (k y) y (mem_iInter.mp hy _) (hk y)).trans (Finset.le_sup (Finset.mem_univ _))
  refine ⟨⟨f,hloc⟩,fun i => Subtype.ext (funext (hf i)),?_⟩
  intro t ht
  apply Subtype.ext
  funext x
  exact congrArg (fun z => z.val ⟨x,hk x⟩) (ht (k x))

private abbrev D (n : ℕ) := SSet.toTop.obj (SSet.stdSimplex.obj (SimplexCategory.mk n))

private theorem punct (p : D 1) (V : Set (D 1)) (hV : IsOpen V) (hp : p ∈ V) : ∃ q ∈ V, q ≠ p := by
  let e := (TopCat.homeoOfIso SSet.stdSimplex.toTopObjIsoI).trans TopCat.I.homeomorph
  have h : e.symm ⁻¹' V ∈ 𝓝 (e p) := (hV.preimage e.symm.continuous).mem_nhds (by simpa using hp)
  have hg := inter_mem (mem_nhdsWithin_of_mem_nhds h) (self_mem_nhdsWithin : {e p}ᶜ ∈ 𝓝[≠] (e p))
  obtain ⟨q,hq,hne⟩ := Filter.nonempty_of_mem hg
  exact ⟨e.symm q,hq,fun he => hne (by simpa using congrArg e he)⟩

theorem OMA.solution : type_of% @OMA.S_mo_22456.main := by
  classical
  intro hall
  let K : SSet := (SSet.stdSimplex ⋙ SSet.toTop).op ⋙ F
  obtain ⟨t,ht,-⟩ := hall F cover K (𝟙 K)
  let d := SimplexCategory.δ (n := 0) 0
  let j : D 0 ⟶ D 1 := SSet.toTop.map (SSet.stdSimplex.map d)
  let e := SimplexCategory.toTopHomeo.{0} (.mk 0)
  let v : D 0 := Classical.choice inferInstance
  have sub : Subsingleton (D 0) := e.toEquiv.subsingleton
  let p := j v
  let z : K.obj (op (.mk 0)) := ⟨fun _ => 0, fun _ => ⟨univ,isOpen_univ,trivial,0,fun _ _ => le_rfl⟩⟩
  let ev {n : SimplexCategory} (a : K.obj (op n)) := SSet.toTop.map (SSet.yonedaEquiv.symm a)
  obtain ⟨V,hV,hx,b,hb⟩ := t.property (ev z v)
  let a : K.obj (op (.mk 1)) := ⟨fun q => if q = p then 0 else b+1, fun _ => ⟨univ,isOpen_univ,trivial,b+1,fun y _ => by dsimp; split <;> omega⟩⟩
  have face : K.map d.op a = z := by
    apply Subtype.ext
    funext y
    change (if j y = p then 0 else b+1) = 0
    rw [sub.elim y v, if_pos rfl]
  have hcomp : j ≫ ev a = ev z := by
    change SSet.toTop.map _ ≫ SSet.toTop.map _ = _
    rw [← Functor.map_comp, SSet.yonedaEquiv_symm_naturality_left, face]
  have he : ev a p = ev z v := congrArg (fun g : D 0 ⟶ _ => g v) hcomp
  obtain ⟨q,hq,hne⟩ := punct p ((ev a) ⁻¹' V) (hV.preimage (ev a).hom.continuous) (show ev a p ∈ V from he ▸ hx)
  have heq := congrArg (fun s => s.val q) (ht _ a)
  change t.val (ev a q) = (if q = p then 0 else b+1) at heq
  have hle := hb _ hq
  rw [if_neg hne] at heq
  omega
