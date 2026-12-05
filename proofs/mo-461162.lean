import OMAStatements.S_mo_461162
import Mathlib

open CategoryTheory Opposite TopologicalSpace TopCat

universe u v

/-- Sections of a sheaf of types over an open set equal to the empty open form a subsingleton. -/
theorem OMA.S_mo_461162.aux_subsingleton {X : TopCat.{u}} (F : X.Presheaf (Type v))
    (hF : F.IsSheaf) (W : Opens X) (hW : W = ⊥) : Subsingleton (F.obj (op W)) := by
  have hW' : W = iSup (fun i : PEmpty.{u + 1} => (PEmpty.elim i : Opens X)) := by
    rw [hW, iSup_of_empty]
  subst hW'
  constructor
  intro a b
  obtain ⟨s, -, hs⟩ := TopCat.Presheaf.IsSheaf.isSheafUniqueGluing_types hF
    (U := fun i : PEmpty.{u + 1} => (PEmpty.elim i : Opens X))
    (fun i => PEmpty.elim i) (fun i => PEmpty.elim i)
  rw [hs a (fun i => PEmpty.elim i), hs b (fun i => PEmpty.elim i)]

/-- The restriction map to a covering family of pairwise disjoint opens is bijective. -/
theorem OMA.S_mo_461162.aux_bij {X : TopCat.{u}} (F : X.Presheaf (Type v))
    (hF : F.IsSheaf) {ι : Type u} (V : ι → Opens X)
    (hdisj : ∀ i j, i ≠ j → V i ⊓ V j = ⊥)
    (W : Opens X) (hW : W = iSup V) (h : ∀ i, V i ≤ W) :
    Function.Bijective
      (fun (s : F.obj (op W)) (i : ι) => F.map (homOfLE (h i)).op s) := by
  subst hW
  have cpt : ∀ sf : ∀ i : ι, F.obj (op (V i)), TopCat.Presheaf.IsCompatible F V sf := by
    intro sf i j
    rcases eq_or_ne i j with rfl | hne
    · have e : Opens.infLELeft (V i) (V i) = Opens.infLERight (V i) (V i) :=
        Subsingleton.elim _ _
      rw [e]
    · have := OMA.S_mo_461162.aux_subsingleton F hF (V i ⊓ V j) (hdisj i j hne)
      exact Subsingleton.elim _ _
  have hom_eq : ∀ i, homOfLE (h i) = Opens.leSupr V i := fun i => Subsingleton.elim _ _
  constructor
  · intro s t hst
    obtain ⟨s0, -, huniq⟩ := TopCat.Presheaf.IsSheaf.isSheafUniqueGluing_types hF
      (fun i => F.map (Opens.leSupr V i).op s) (cpt _)
    have hs : s = s0 := huniq s (fun i => rfl)
    have ht : t = s0 := by
      refine huniq t (fun i => ?_)
      have := congrFun hst i
      simp only [hom_eq] at this
      exact this.symm
    rw [hs, ht]
  · intro sf
    obtain ⟨s, hs, -⟩ := TopCat.Presheaf.IsSheaf.isSheafUniqueGluing_types hF sf (cpt sf)
    refine ⟨s, funext fun i => ?_⟩
    simp only [hom_eq]
    exact hs i

theorem OMA.solution : type_of% @OMA.S_mo_461162.main := by
  refine ⟨?_, ?_⟩
  · intro X _ F hF U
    have hU : U = iSup (fun x : U => OMA.S_mo_461162.pointOpen (x : X)) := by
      ext y
      simp only [Opens.coe_iSup, Set.mem_iUnion, SetLike.mem_coe]
      constructor
      · intro hy
        exact ⟨⟨y, hy⟩, rfl⟩
      · rintro ⟨x, hx⟩
        have : y = (x : X) := hx
        rw [this]
        exact x.2
    have hdisj : ∀ i j : U, i ≠ j →
        OMA.S_mo_461162.pointOpen (i : X) ⊓ OMA.S_mo_461162.pointOpen (j : X) = ⊥ := by
      intro i j hne
      ext y
      simp only [Opens.coe_inf, Opens.coe_bot, Set.mem_inter_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro h1 h2
      have e1 : y = (i : X) := h1
      have e2 : y = (j : X) := h2
      exact hne (Subtype.ext (e1.symm.trans e2))
    exact OMA.S_mo_461162.aux_bij F hF (fun x : U => OMA.S_mo_461162.pointOpen (x : X)) hdisj U hU
      (fun x => Set.singleton_subset_iff.mpr x.2)
  · intro h
    have hd : DiscreteTopology (TopCat.of PUnit) := inferInstanceAs (DiscreteTopology PUnit)
    obtain ⟨e⟩ := @h (TopCat.of PUnit) hd ((Functor.const _).obj PUnit)
      (CategoryTheory.Presheaf.isSheaf_of_isTerminal _
        CategoryTheory.Limits.Types.isTerminalPUnit) ⊥
    have x := (e PUnit.unit).1
    exact x.2
