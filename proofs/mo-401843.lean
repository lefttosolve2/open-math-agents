import OMAStatements.S_mo_401843

open CategoryTheory CategoryTheory.Limits
universe u v u' v'
namespace D8SerreSection

lemma split_criterion
    {C : Type u} [Category.{v} C] [Abelian C]
    {D : Type u'} [Category.{v'} D] [Preadditive D]
    (P : ObjectProperty C) [P.IsSerreClass] (Q : C ⥤ D)
    [Q.IsLocalization P.isoModSerre] [Q.Additive]
    {Y Z : C} (g : Y ⟶ Z) :
    (∃ r : Q.obj Z ⟶ Q.obj Y,r ≫ Q.map g=𝟙 _) ↔
      ∃ (X' : C) (s : X' ⟶ Z) (f : X' ⟶ Y),
        P.isoModSerre s ∧ P (Abelian.image (f ≫ g-s)) := by
  constructor
  · rintro ⟨r,hr⟩
    obtain ⟨a,ha⟩ := Localization.exists_rightFraction Q P.isoModSerre r
    have hfac : Q.map a.s ≫ r=Q.map a.f := by
      rw [ha]
      exact a.map_s_comp_map Q (Localization.inverts Q P.isoModSerre)
    have hfg : Q.map a.f ≫ Q.map g=Q.map a.s := by
      calc
        Q.map a.f ≫ Q.map g=(Q.map a.s ≫ r) ≫ Q.map g :=
          congrArg (fun z : Q.obj a.X' ⟶ Q.obj Y => z ≫ Q.map g) hfac.symm
        _ = Q.map a.s := by simp [Category.assoc,hr]
    refine ⟨a.X',a.s,a.f,a.hs,?_⟩
    apply (ObjectProperty.SerreClassLocalization.map_eq_zero_iff Q P _).1
    simp only [Functor.map_sub,Functor.map_comp,hfg,sub_self]
  · rintro ⟨X',s,f,hs,himage⟩
    have hz := (ObjectProperty.SerreClassLocalization.map_eq_zero_iff Q P (f ≫ g-s)).2 himage
    have hfg : Q.map f ≫ Q.map g=Q.map s := by
      simpa only [Functor.map_sub,Functor.map_comp,sub_eq_zero] using hz
    letI : IsIso (Q.map s) := Localization.inverts Q P.isoModSerre s hs
    refine ⟨inv (Q.map s) ≫ Q.map f,?_⟩
    rw [Category.assoc,hfg]
    simp

lemma whole : ∀ (C : Type u) [Category.{v} C] [Abelian C]
    (D : Type u') [Category.{v'} D] [Preadditive D]
    (P : ObjectProperty C) [P.IsSerreClass] (Q : C ⥤ D)
    [Q.IsLocalization P.isoModSerre] [Q.Additive]
    (S : ShortComplex C), S.ShortExact →
    ((∃ r : Q.obj S.X₃ ⟶ Q.obj S.X₂,r ≫ Q.map S.g=𝟙 _) ↔
    ∃ (X' : C) (s : X' ⟶ S.X₃) (f : X' ⟶ S.X₂),
      P.isoModSerre s ∧ P (Abelian.image (f ≫ S.g-s))) := by
  intro C _ _ D _ _ P _ Q _ _ S hS
  exact split_criterion P Q S.g

end D8SerreSection

theorem OMA.solution : type_of% @OMA.S_mo_401843.main := D8SerreSection.whole
