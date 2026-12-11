import OMAStatements.S_mo_261454

open OMA.S_mo_261454

namespace OMA.P_mo_261454

lemma mon_ext {A B : CommAddMon} (f g : MonHom A B) (h : ∀ a, f.toFun a = g.toFun a) : f = g := by
  cases f
  cases g
  congr
  funext a
  exact h a

lemma gr_ext {R} {C : SymMonLinearCat R} {X Y : GrObj C} (f g : GrHom X Y)
    (h : ∀ a, f.gradeHom.toFun a = g.gradeHom.toFun a)
    (k : ∀ a, HEq (f.hom a) (g.hom a)) : f = g := by
  have e := mon_ext _ _ h
  cases f with
  | mk f fh =>
    cases g with
    | mk g gh =>
      change f = g at e
      subst g
      congr
      funext a
      exact eq_of_heq (k a)

lemma gr_component {R} {C : SymMonLinearCat R} {X Y : GrObj C} {f g : GrHom X Y}
    (e : f = g) (a : X.grade.Carrier) : HEq (f.hom a) (g.hom a) := by
  cases e
  rfl

lemma ndrec_heq {A : Type} {M : A → Type} {i j : A} (e : i = j) (x : M i) :
    HEq (Eq.ndrec (motive := M) x e) x := by
  cases e
  rfl

def fromAlg {R} {C : SymMonLinearCat R} {X : GrObj C}
    (a : GradedAlgebra X.grade X.obj) : GrMonoid X where
  mul := ⟨addMonHom X.grade, fun p => a.gamma p.1 p.2⟩
  unit := ⟨zeroMonHom X.grade, fun _ => a.eta⟩
  mul_grade := rfl
  unit_grade := rfl
  mul_assoc := by
    apply gr_ext
    · intro p; exact X.grade.add_assoc _ _ _
    · intro p
      exact (heq_of_eq (a.assoc p.1.1 p.1.2 p.2)).trans (ndrec_heq (M := fun x => C.Hom _ (X.obj x)) _ _)
  left_unit := by
    apply gr_ext
    · intro p; exact X.grade.zero_add _
    · intro p
      exact (heq_of_eq (a.left_unit p.2)).trans (ndrec_heq (M := fun x => C.Hom _ (X.obj x)) _ _)
  right_unit := by
    apply gr_ext
    · intro p; exact (X.grade.add_comm _ _).trans (X.grade.zero_add _)
    · intro p
      exact (heq_of_eq (a.right_unit p.1)).trans (ndrec_heq (M := fun x => C.Hom _ (X.obj x)) _ _)

def toAlg {R} {C : SymMonLinearCat R} {X : GrObj C}
    (m : GrMonoid X) : GradedAlgebra X.grade X.obj := by
  obtain ⟨⟨f, fh⟩, ⟨g, gh⟩, hf, hg, ha, hl, hr⟩ := m
  change f = addMonHom X.grade at hf
  change g = zeroMonHom X.grade at hg
  subst f
  subst g
  refine ⟨fun a b => fh (a,b), gh PUnit.unit, ?_, ?_, ?_⟩
  · intro a b c
    exact eq_of_heq ((gr_component ha ((a,b),c)).trans (ndrec_heq (M := fun x => C.Hom _ (X.obj x)) _ _).symm)
  · intro a
    exact eq_of_heq ((gr_component hl (PUnit.unit,a)).trans (ndrec_heq (M := fun x => C.Hom _ (X.obj x)) _ _).symm)
  · intro a
    exact eq_of_heq ((gr_component hr (a,PUnit.unit)).trans (ndrec_heq (M := fun x => C.Hom _ (X.obj x)) _ _).symm)

lemma from_to {R} {C : SymMonLinearCat R} {X : GrObj C} (m : GrMonoid X) :
    fromAlg (toAlg m) = m := by
  obtain ⟨⟨f, fh⟩, ⟨g, gh⟩, hf, hg, ha, hl, hr⟩ := m
  change f = addMonHom X.grade at hf
  change g = zeroMonHom X.grade at hg
  subst f
  subst g
  have e : (fun _ : unitMon.Carrier => gh PUnit.unit) = gh := by
    funext p
    cases p
    rfl
  simp only [toAlg, fromAlg]
  congr

lemma to_from {R} {C : SymMonLinearCat R} {X : GrObj C} (a : GradedAlgebra X.grade X.obj) :
    toAlg (fromAlg a) = a := by
  cases a
  rfl

lemma unit_idem (R : CommRingData) (r : R.Carrier) (u : IsUnitScalar R r)
    (h : r = R.mul r r) : r = R.one := by
  obtain ⟨s, hs⟩ := u
  calc
    r = R.mul R.one r := (R.one_mul _).symm
    _ = R.mul (R.mul s r) r := by rw [R.mul_comm s r, hs]
    _ = R.mul s (R.mul r r) := R.mul_assoc _ _ _
    _ = R.mul s r := congrArg (R.mul s) h.symm
    _ = R.one := (R.mul_comm _ _).trans hs

lemma transport_smul {R} (C : SymMonLinearCat R) {A : Type} (G : A → C.Obj)
    {i j : A} (e : i = j) {X : C.Obj} (f : C.Hom X (G i)) (r : R.Carrier) :
    Eq.ndrec (motive := fun k => C.Hom X (G k)) (C.smul r f) e =
      C.smul r (Eq.ndrec (motive := fun k => C.Hom X (G k)) f e) := by
  cases e
  rfl

lemma faithful_pair {R} (C : SymMonLinearCat R) {A : Type} (G : A → C.Obj)
    {i j : A} (e : j = i) {X Y : C.Obj}
    (u : C.Hom X (G i)) (v : C.Hom Y (G j)) (f : C.Hom X Y) (g : C.Hom Y X)
    (hfg : C.comp g f = C.id X) (r s : R.Carrier)
    (hu : u = C.smul r (Eq.ndrec (motive := fun k => C.Hom X (G k)) (C.comp v f) e))
    (hv : v = C.smul s (Eq.ndrec (motive := fun k => C.Hom Y (G k)) (C.comp u g) e.symm))
    (hf : IsScalarFaithful C u) : R.mul r s = R.one := by
  subst j
  simp only [Eq.ndrec] at hu hv
  apply hf
  rw [C.one_smul, C.mul_smul]
  calc
    C.smul r (C.smul s u) = C.smul r (C.smul s (C.comp (C.comp u g) f)) := by rw [C.comp_assoc, hfg, C.comp_id]
    _ = C.smul r (C.comp (C.smul s (C.comp u g)) f) := by rw [C.smul_comp]
    _ = u := by rw [← hv, ← hu]

end OMA.P_mo_261454

open OMA.P_mo_261454

theorem OMA.solution : type_of% @OMA.S_mo_261454.main := by
  intro R C
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro A Y f Z v h he
    cases v with
    | mk vg vh =>
      change MonHom.comp f h = vg at he
      subst vg
      let w : GrHom Z (pullbackGrObj Y f) := ⟨h, vh⟩
      refine ⟨w, rfl, ?_, ?_⟩
      · apply gr_ext
        · intro a; rfl
        · intro a; exact heq_of_eq (C.id_comp _)
      · intro w' hw' he'
        cases w' with
        | mk wg wh =>
          change wg = h at hw'
          subst wg
          apply gr_ext
          · intro a; rfl
          · intro a
            have hh := gr_component he' a
            change HEq (C.comp (C.id _) (wh a)) (vh a) at hh
            rw [C.id_comp] at hh
            exact hh
  · intro Y; cases Y; rfl
  · intros; rfl
  · intro W X Y Z
    apply gr_ext
    · intro p; rfl
    · intro p; exact heq_of_eq (C.pentagon _ _ _ _)
  · intro X Y
    apply gr_ext
    · intro p; rfl
    · intro p; exact heq_of_eq (C.triangle _ _)
  · intro X Y
    apply gr_ext
    · intro p; rfl
    · intro p; exact heq_of_eq (C.braid_inv _ _)
  · intro X Y Z
    apply gr_ext
    · intro p; rfl
    · intro p; exact heq_of_eq (C.hexagon1 _ _ _)
  · intro X; exact ⟨toAlg, fromAlg, from_to, to_from⟩
  · intro X Y Z r1 r2 s1 s2 u1 v1 w1 u2 v2 w2 h1 h2 h3 h4
    unfold ScalarTwoCell at *
    subst u1; subst u2; subst v1; subst v2
    simp only [C.smul_comp, C.comp_smul, C.mul_smul]
    refine ⟨True.intro, ?_, True.intro⟩
    rw [← C.mul_smul s1 r2, R.mul_comm s1 r2, C.mul_smul]
  · intro A G cf
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a
      exact ⟨unit_idem R _ (cf.isUnit a A.zero) (by simpa only [A.zero_add] using cf.add_right a A.zero A.zero),
        unit_idem R _ (cf.isUnit A.zero a) (by simpa only [A.zero_add] using cf.add_left A.zero A.zero a)⟩
    · intro a b c
      simp only [twistedBraid, cf.add_right, C.smul_comp, C.comp_smul, C.tensorHom_smul,
        C.smul_tensorHom, C.hexagon1, C.mul_smul]
      rw [← C.mul_smul, R.mul_comm, C.mul_smul]
    · intro a b c
      simp only [twistedBraid, cf.add_left, C.smul_comp, C.comp_smul, C.tensorHom_smul,
        C.smul_tensorHom, C.hexagon2, C.mul_smul]
    · intro a b
      simp only [twistedBraid, C.smul_comp, C.comp_smul, C.braid_inv, C.mul_smul]
    · intro alg
      constructor
      · unfold IsEpsCommutative ScalarTwoCell
        simp only [twistedBraid, C.comp_smul, transport_smul]
      · intro h a b hf
        exact faithful_pair C G (A.add_comm b a) (alg.gamma a b) (alg.gamma b a)
          (C.braid (G a) (G b)) (C.braid (G b) (G a)) (C.braid_inv _ _) _ _
          (h a b) (h b a) hf
