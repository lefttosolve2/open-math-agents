import OMAStatements.S_mo_455781

namespace OMA.P_mo_455781

open CategoryTheory OMA.S_mo_455781

private def edge (i j : Bool) : Vertex.lower i ⟶ Vertex.upper j :=
  homOfLE (show leVertex _ _ from trivial)

private theorem connected : IsConnected Vertex := by
  let _ : Nonempty Vertex := ⟨.lower false⟩
  refine IsConnected.of_constant_of_preserves_morphisms (fun labels h i j => ?_)
  have common (v : Vertex) : labels v = labels (.upper false) := by
    cases v with
    | lower b => exact h (edge b false)
    | upper b => exact (h (edge false b)).symm.trans (h (edge false false))
  exact (common i).trans (common j).symm

private theorem identity_endpoint {i j k : Vertex} (f : i ⟶ j) (g : j ⟶ k) :
    i = j ∨ j = k := by
  have hf : leVertex i j := leOfHom f
  have hg : leVertex j k := leOfHom g
  cases i <;> cases j <;> cases k <;> simp_all [leVertex]

private theorem distinct_constructors (i : Vertex) :
    ¬(i = .lower false ∧ i = .upper false) := by
  rintro ⟨rfl, h⟩
  cases h

private noncomputable def twisted (V : D) (a : V ≅ V) : Vertex ⥤ D where
  obj _ := V
  map {i j} _ := if i = .lower false ∧ j = .upper false then a.hom else 𝟙 V
  map_id i := if_neg (distinct_constructors i)
  map_comp {i j k} f g := by
    rcases identity_endpoint f g with rfl | rfl
    · rw [if_neg (distinct_constructors i), Category.id_comp]
    · rw [if_neg (distinct_constructors j), Category.comp_id]

private theorem twisted_not_constant {V : D} {a : V ≅ V}
    (ha : a.hom ≠ 𝟙 V) (X : D) :
    ¬ Nonempty (twisted V a ≅ (Functor.const Vertex).obj X) := by
  rintro ⟨e⟩
  have h00 := e.hom.naturality (edge false false)
  have h01 := e.hom.naturality (edge false true)
  have h10 := e.hom.naturality (edge true false)
  have h11 := e.hom.naturality (edge true true)
  simp [twisted] at h00 h01 h10 h11
  apply ha
  apply (cancel_mono (e.hom.app (.upper false))).mp
  exact (h00.trans (h01.symm.trans (h11.trans h10.symm))).trans (Category.id_comp _).symm

private abbrev rationalLine : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ

private def negIso : rationalLine ≅ rationalLine where
  hom := -(𝟙 rationalLine)
  inv := -(𝟙 rationalLine)
  hom_inv_id := by simp
  inv_hom_id := by simp

private theorem negIso_nontrivial : negIso.hom ≠ 𝟙 rationalLine := by
  intro h
  have h1 := congrArg (fun f : rationalLine ⟶ rationalLine => f (1 : ℚ)) h
  norm_num [negIso] at h1

end OMA.P_mo_455781

open CategoryTheory OMA.S_mo_455781 OMA.P_mo_455781

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_455781.main) := by
  intro h
  let E := DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0
  let a := E.mapIso negIso
  have ha : a.hom ≠ 𝟙 (E.obj rationalLine) := by
    intro h
    apply negIso_nontrivial
    apply E.map_injective
    exact h.trans (E.map_id _).symm
  have hall {i j : Vertex} (f : i ⟶ j) : IsIso ((twisted _ a).map f) := by
    change IsIso (if i = .lower false ∧ j = .upper false then a.hom else 𝟙 _)
    split <;> infer_instance
  obtain ⟨X, he⟩ := h connected (twisted _ a) hall
  exact twisted_not_constant ha X he
