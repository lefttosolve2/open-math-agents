import OMAStatements.S_mo_461162
open OMA.S_mo_461162
universe u v
open CategoryTheory Opposite TopologicalSpace TopCat
namespace OMAAux_S_mo_461162
open CategoryTheory Opposite TopologicalSpace TopCat
theorem main_aux :
    (∀ (X : TopCat.{u}) [DiscreteTopology X] (F : X.Presheaf (Type v)),
      F.IsSheaf → ∀ U : Opens X, Function.Bijective (pointRestrictions F U)) ∧
    ¬ (∀ (X : TopCat.{u}) [DiscreteTopology X] (F : X.Presheaf (Type v)),
      F.IsSheaf → ∀ U : Opens X,
      Nonempty (F.obj (op U) ≃ Σ x : U, F.obj (op (pointOpen (x : X)))))  := by
  constructor
  · intro X _ F hF U
    have hS : Presieve.IsSheaf (Opens.grothendieckTopology X) F :=
      (isSheaf_iff_isSheaf_of_type _ _).1 hF
    have key : ∀ (V : Opens X) (ι : Type u) (W : ι → Opens X) (π : ∀ i, W i ⟶ V),
        (∀ y ∈ V, ∃ i, y ∈ W i) → (Presieve.ofArrows W π).IsSheafFor F := by
      intro V ι W π h
      rw [Presieve.isSheafFor_iff_generate]
      apply hS
      intro y hy
      obtain ⟨i, hi⟩ := h y hy
      exact ⟨W i, π i, ⟨_, 𝟙 _, π i, Presieve.ofArrows.mk i, Category.id_comp _⟩, hi⟩
    have hsub : ∀ V : Opens X, V ≤ ⊥ → ∀ s t : F.obj (op V), s = t := by
      intro V hV s t
      have h := key V PEmpty.{u + 1} (fun e => e.elim) (fun e => e.elim)
        (fun y hy => (hV hy).elim)
      rw [Presieve.isSheafFor_arrows_iff] at h
      exact (h (fun e => e.elim) (fun e => e.elim)).unique (fun e => e.elim) (fun e => e.elim)
    let iUV : ∀ x : U, OMA.S_mo_461162.pointOpen (x : X) ⟶ U :=
      fun x => homOfLE (Set.singleton_subset_iff.mpr x.2)
    have h := key U U (fun x : U => OMA.S_mo_461162.pointOpen (x : X)) iUV
      (fun y hy => ⟨⟨y, hy⟩, rfl⟩)
    rw [Presieve.isSheafFor_arrows_iff] at h
    have compat : ∀ f : (x : U) → F.obj (op (OMA.S_mo_461162.pointOpen (x : X))),
        Presieve.Arrows.Compatible F iUV f := by
      intro f x y Z gx gy _
      by_cases hxy : x = y
      · subst hxy
        rw [Subsingleton.elim gx gy]
      · refine hsub Z ?_ _ _
        intro z hz
        have h1 : z = (x : X) := Set.mem_singleton_iff.1 (leOfHom gx hz)
        have h2 : z = (y : X) := Set.mem_singleton_iff.1 (leOfHom gy hz)
        exact (hxy (Subtype.ext (h1.symm.trans h2))).elim
    constructor
    · intro s t hst
      exact (h _ (compat (OMA.S_mo_461162.pointRestrictions F U s))).unique
        (fun x => rfl) (fun x => (congrFun hst x).symm)
    · intro f
      obtain ⟨s, hs, -⟩ := h f (compat f)
      exact ⟨s, funext fun x => hs x⟩
  · intro h
    let X : TopCat.{u} := TopCat.of PUnit.{u + 1}
    have : DiscreteTopology X := inferInstanceAs (DiscreteTopology PUnit.{u + 1})
    let F : X.Presheaf (Type v) := (CategoryTheory.Functor.const _).obj PUnit.{v + 1}
    have hF : F.IsSheaf := CategoryTheory.Presheaf.isSheaf_of_isTerminal _ CategoryTheory.Limits.Types.isTerminalPUnit
    obtain ⟨e⟩ := h X F hF ⊥
    obtain ⟨⟨x, hx⟩, _⟩ := e PUnit.unit
    exact hx
end OMAAux_S_mo_461162

theorem OMA.solution : type_of% @OMA.S_mo_461162.main := by exact @OMAAux_S_mo_461162.main_aux
