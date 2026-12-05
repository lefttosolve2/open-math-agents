import OMAStatements.S_mo_378032
import Mathlib
open CategoryTheory TopologicalSpace Opposite OMA.S_mo_378032

theorem OMA.solution : type_of% @OMA.S_mo_378032.main := by
  intro X x h F d
  constructor
  · intro a b
    constructor
    · rintro ⟨W,hW,ha,hb,e⟩ n
      simpa only [TopCat.Presheaf.germ_res_apply] using
        congrArg (ConcreteCategory.hom ((P (F n)).germ W x hW)) (e n)
    · intro e
      choose W hW ha hb eq using fun n =>
        (P (F n)).germ_eq x a.hx b.hx (a.s n) (b.s n) (e n)
      obtain ⟨V,hV,hle⟩ := h W hW
      refine ⟨V,hV,?_,?_,?_⟩
      · exact (hle 0).trans (leOfHom (ha 0))
      · exact (hle 0).trans (leOfHom (hb 0))
      · intro n
        have ha' : homOfLE ((hle 0).trans (leOfHom (ha 0))) = homOfLE (hle n) ≫ ha n := Subsingleton.elim _ _
        have hb' : homOfLE ((hle 0).trans (leOfHom (hb 0))) = homOfLE (hle n) ≫ hb n := Subsingleton.elim _ _
        rw [ha', hb']
        simpa only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply] using
          congrArg (ConcreteCategory.hom ((P (F n)).map (homOfLE (hle n)).op)) (eq n)
  · intro g hg
    choose U hx s hs using fun n => (P (F n)).exists_germ_eq (g n)
    obtain ⟨V,hV,hle⟩ := h U hx
    let t (n : ℕ) : Sec (F n) V := ConcreteCategory.hom ((P (F n)).map (homOfLE (hle n)).op) (s n)
    have ht (n : ℕ) : ConcreteCategory.hom ((P (F n)).germ V x hV) (t n) = g n := by
      simpa [t, TopCat.Presheaf.germ_res_apply] using hs n
    have he (n : ℕ) : ConcreteCategory.hom ((P (F n)).germ V x hV)
        (ConcreteCategory.hom ((d n).hom.app (op V)) (t (n+1))) =
        ConcreteCategory.hom ((P (F n)).germ V x hV) (t n) := by
      rw [ht, ← hg n, ← ht (n+1)]
      exact (TopCat.Presheaf.stalkFunctor_map_germ_apply V x hV (d n).hom (t (n+1))).symm
    choose W hW ha hb eq using fun n =>
      (P (F n)).germ_eq x hV hV
        (ConcreteCategory.hom ((d n).hom.app (op V)) (t (n+1))) (t n) (he n)
    obtain ⟨Z,hZ,hZle⟩ := h W hW
    let u (n : ℕ) : Z ⟶ V := homOfLE (hZle n) ≫ ha n
    refine ⟨⟨Z,hZ,fun n => ConcreteCategory.hom ((P (F n)).map (u n).op) (t n),?_⟩,?_⟩
    · intro n
      have hu₁ : u (n+1) = homOfLE (hZle n) ≫ ha n := Subsingleton.elim _ _
      have hu₂ : u n = homOfLE (hZle n) ≫ hb n := Subsingleton.elim _ _
      simpa [hu₁, hu₂, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply] using
        congrArg (ConcreteCategory.hom ((P (F n)).map (homOfLE (hZle n)).op)) (eq n)
    · intro n
      simp [u, ht, TopCat.Presheaf.germ_res_apply]
