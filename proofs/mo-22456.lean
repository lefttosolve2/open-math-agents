import OMAStatements.S_mo_22456

namespace OMA.Mo22456

open CategoryTheory Opposite Set Simplicial OMA.S_mo_22456

def LocallyFiniteRange {X : Type} [TopologicalSpace X] (f : X → ℕ) : Prop :=
  ∀ x, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
    ∃ B : Finset ℕ, ∀ y ∈ V, f y ∈ B

abbrev Section (X : TopCat.{0}) : Type := {f : X → ℕ // LocallyFiniteRange f}

def sections : TopCat.{0}ᵒᵖ ⥤ Type where
  obj X := Section X.unop
  map g := TypeCat.ofHom fun s => ⟨s.val ∘ g.unop, by
    intro y
    obtain ⟨V, hV, hy, B, hB⟩ := s.property (g.unop y)
    exact ⟨g.unop ⁻¹' V, hV.preimage g.unop.hom.continuous, hy, B,
      fun z hz => hB (g.unop z) hz⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem locallyFiniteRange_of_cover {X : TopCat.{0}} {I : Type} (U : I → Set X)
    (hU : (⋃ i, U i) = univ)
    (hcover : (∀ i, IsOpen (U i)) ∨ (Finite I ∧ ∀ i, IsClosed (U i)))
    (f : X → ℕ) (hf : ∀ i, LocallyFiniteRange (fun x : U i => f x)) :
    LocallyFiniteRange f := by
  classical
  have hmem (y : X) : ∃ i, y ∈ U i := mem_iUnion.mp (hU ▸ mem_univ y)
  have relative (i : I) (x : X) (hx : x ∈ U i) :
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
        ∃ B : Finset ℕ, ∀ y ∈ V ∩ U i, f y ∈ B := by
    obtain ⟨W, hW, hxW, B, hB⟩ := hf i ⟨x, hx⟩
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hW
    exact ⟨V, hV, hxW, B, fun y hy => hB ⟨y, hy.2⟩ hy.1⟩
  intro x
  rcases hcover with hopen | ⟨hfinite, hclosed⟩
  · obtain ⟨i, hi⟩ := hmem x
    obtain ⟨V, hV, hxV, B, hB⟩ := relative i x hi
    exact ⟨V ∩ U i, hV.inter (hopen i), ⟨hxV, hi⟩, B, hB⟩
  · have around (i : I) : ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
        ∃ B : Finset ℕ, ∀ y ∈ V ∩ U i, f y ∈ B := by
      by_cases hx : x ∈ U i
      · exact relative i x hx
      · refine ⟨(U i)ᶜ, (hclosed i).isOpen_compl, hx, ∅, ?_⟩
        intro y hy
        exact (hy.1 hy.2).elim
    choose V hV hxV B hB using around
    let _ := Fintype.ofFinite I
    refine ⟨⋂ i, V i, isOpen_iInter_of_finite hV, mem_iInter.mpr hxV,
      Finset.univ.biUnion B, ?_⟩
    intro y hy
    obtain ⟨i, hi⟩ := hmem y
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hB i y ⟨mem_iInter.mp hy i, hi⟩⟩

theorem sections_gluesCover (X : TopCat.{0}) (I : Type) (U : I → Set X)
    (hU : (⋃ i, U i) = univ)
    (hcover : (∀ i, IsOpen (U i)) ∨ (Finite I ∧ ∀ i, IsClosed (U i))) :
    gluesCover (X := X) sections U := by
  classical
  intro s hs
  have hmem (y : X) : ∃ i, y ∈ U i := mem_iUnion.mp (hU ▸ mem_univ y)
  let f (y : X) : ℕ := (s (hmem y).choose).val ⟨y, (hmem y).choose_spec⟩
  have hres (i : I) (y : U i) : f y = (s i).val y := by
    have h := congrArg (fun (t : sections.obj (op (TopCat.of ↥(U (hmem y).choose ∩ U i)))) =>
      t.val ⟨y, (hmem y).choose_spec, y.property⟩) (hs (hmem y).choose i)
    exact h
  have hf : ∀ i, LocallyFiniteRange (fun x : U i => f x) := by
    intro i
    have heq : (fun x : U i => f x) = (s i).val := funext (hres i)
    rw [heq]
    exact (s i).property
  refine ⟨⟨f, locallyFiniteRange_of_cover U hU hcover f hf⟩, ?_, ?_⟩
  · intro i
    exact Subtype.ext (funext (hres i))
  · intro t ht
    apply Subtype.ext
    funext y
    obtain ⟨i, hy⟩ := hmem y
    exact (congrArg (fun (r : sections.obj (op (TopCat.of (U i)))) => r.val ⟨y, hy⟩)
      (ht i)).trans (hres i ⟨y, hy⟩).symm

theorem edge_near {p : SSet.toTop.{0}.obj (SSet.stdSimplex.obj ⦋1⦌)}
    {V : Set (SSet.toTop.{0}.obj (SSet.stdSimplex.obj ⦋1⦌))}
    (hV : IsOpen V) (hp : p ∈ V) : ∃ z ∈ V, z ≠ p := by
  let e := SimplexCategory.toTopHomeo.{0} ⦋1⦌
  have hW := hV.preimage e.symm.continuous
  have hw : e p ∈ e.symm ⁻¹' V := by simpa using hp
  have other : ∃ z ∈ e.symm ⁻¹' V, z ≠ e p := by
    by_contra! h
    have heq : e.symm ⁻¹' V = {e p} :=
      Subset.antisymm (fun z hz => h z hz) (singleton_subset_iff.mpr hw)
    have huniv : ({e p} : Set _) = univ :=
      IsClopen.eq_univ ⟨isClosed_singleton, heq ▸ hW⟩ ⟨e p, mem_singleton (e p)⟩
    obtain ⟨z, hz⟩ := exists_ne (e p)
    exact hz (show z ∈ ({e p} : Set _) from huniv ▸ mem_univ z)
  obtain ⟨z, hz, hzp⟩ := other
  exact ⟨e.symm z, hz, fun h => hzp (by simpa using congrArg e h)⟩

theorem sections_fail_simplices : ¬ gluesSimplices sections := by
  classical
  intro h
  let K : SSet := (SSet.stdSimplex ⋙ SSet.toTop).op ⋙ sections
  let d : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ (0 : Fin 2)
  let p₀ : SSet.toTop.obj (SSet.stdSimplex.obj ⦋0⦌) := default
  let p : SSet.toTop.obj (SSet.stdSimplex.obj ⦋1⦌) :=
    SSet.toTop.map (SSet.stdSimplex.map d) p₀
  let v : K.obj (op ⦋0⦌) :=
    ⟨fun _ => 0, fun _ => ⟨univ, isOpen_univ, mem_univ _, {0}, by simp⟩⟩
  let edge (m : ℕ) : K.obj (op ⦋1⦌) :=
    ⟨fun z => if z = p then 0 else m, fun _ => ⟨univ, isOpen_univ, mem_univ _, {0, m},
      by intro z _; by_cases hz : z = p <;> simp [hz]⟩⟩
  have hv (m : ℕ) : K.map d.op (edge m) = v := by
    apply Subtype.ext
    funext z
    obtain rfl : z = p₀ :=
      Subsingleton.elim (α := ↥(SSet.toTop.{0}.obj (SSet.stdSimplex.obj ⦋0⦌))) z p₀
    change (if p = p then 0 else m) = 0
    rw [if_pos rfl]
  have hface (m : ℕ) :
      SSet.stdSimplex.map d ≫ SSet.yonedaEquiv.symm (edge m) = SSet.yonedaEquiv.symm v := by
    calc
      _ = SSet.yonedaEquiv.symm (SSet.stdSimplex.objEquiv.symm d) ≫
          SSet.yonedaEquiv.symm (edge m) := by rw [← SSet.yonedaEquiv_map d, Equiv.symm_apply_apply]
      _ = _ := by rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_app_objEquiv_symm, hv m]
  obtain ⟨t, ht, _⟩ := h K (𝟙 K)
  let P : SSet.toTop.obj K := SSet.toTop.map (SSet.yonedaEquiv.symm v) p₀
  obtain ⟨W, hW, hP, B, hB⟩ := t.property P
  obtain ⟨m, hm⟩ := Finset.exists_nat_subset_range B
  let g := SSet.toTop.map (SSet.yonedaEquiv.symm (edge m))
  have hp : g p = P := by
    change (SSet.toTop.map (SSet.stdSimplex.map d) ≫ g) p₀ = P
    rw [← SSet.toTop.map_comp, hface]
  have hpW : p ∈ g ⁻¹' W := by
    change g p ∈ W
    rw [hp]
    exact hP
  obtain ⟨z, hz, hzp⟩ := edge_near (hW.preimage g.hom.continuous) hpW
  have hval := congrArg (fun (r : K.obj (op ⦋1⦌)) => r.val z) (ht ⦋1⦌ (edge m))
  change t.val (g z) = (if z = p then 0 else m) at hval
  rw [if_neg hzp] at hval
  exact (Nat.lt_irrefl m) (Finset.mem_range.mp (hm (hval ▸ hB (g z) hz)))

end OMA.Mo22456

open OMA.Mo22456

theorem OMA.solution : type_of% @OMA.S_mo_22456.main := by
  intro h
  exact sections_fail_simplices (h sections sections_gluesCover)
