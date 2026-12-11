import OMAStatements.S_mo_261454

namespace OMA.P_mo_261454

open OMA.S_mo_261454

section Helpers

variable {R : CommRingData} {C : SymMonLinearCat R}

/-- Extensionality for monoid homomorphisms. -/
private theorem monHom_ext {A B : CommAddMon} {f g : MonHom A B}
    (h : ∀ a : A.Carrier, f.toFun a = g.toFun a) : f = g := by
  cases f with
  | mk tf zf af =>
    cases g with
    | mk tg zg ag =>
      have hfun : tf = tg := funext h
      subst hfun
      rfl

/-- Extensionality for morphisms in `Gr.C` when the base monoid homomorphisms
    are already equal. -/
private theorem grHom_ext_same {X Y : GrObj C} {f g : GrHom X Y}
    (hgrade : f.gradeHom = g.gradeHom)
    (hhom : ∀ a : X.grade.Carrier,
      f.hom a = Eq.ndrec (motive := fun b => C.Hom (X.obj a) (Y.obj b))
        (g.hom a) (congrArg (fun m => m.toFun a) hgrade.symm)) :
    f = g := by
  cases f with
  | mk fg fh =>
    cases g with
    | mk gg gh =>
      dsimp at hgrade
      subst hgrade
      have hfun : fh = gh := funext hhom
      subst hfun
      rfl

/-- Pointwise extraction from equality of `GrHom`s with possibly non-defeq
    (propositionally equal) `gradeHom`s. -/
private theorem grHom_congr_hom {X Y : GrObj C} {f g : GrHom X Y}
    (h : f = g) (a : X.grade.Carrier) :
    f.hom a = Eq.ndrec (motive := fun b => C.Hom (X.obj a) (Y.obj b))
      (g.hom a) (congrArg (fun (m : GrHom X Y) => m.gradeHom.toFun a) h.symm) := by
  subst h
  rfl

/-- Transport `Eq.ndrec` commutes with scalar multiplication `C.smul`. -/
private theorem smul_ndrec {α : Type} {F : α → C.Obj} {W : C.Obj}
    {x y : α} (h : x = y) (r : R.Carrier) (u : C.Hom W (F x)) :
    C.smul r (Eq.ndrec (motive := fun z => C.Hom W (F z)) u h) =
      Eq.ndrec (motive := fun z => C.Hom W (F z)) (C.smul r u) h := by
  subst h
  rfl

/-- Transport `Eq.ndrec` commutes with pre-composition `C.comp _ v`. -/
private theorem comp_ndrec {α : Type} {F : α → C.Obj} {W1 W2 : C.Obj}
    {x y : α} (h : x = y) (u : C.Hom W2 (F x)) (v : C.Hom W1 W2) :
    C.comp (Eq.ndrec (motive := fun z => C.Hom W2 (F z)) u h) v =
      Eq.ndrec (motive := fun z => C.Hom W1 (F z)) (C.comp u v) h := by
  subst h
  rfl

/-- Cancellation of double `Eq.ndrec` along symmetric equalities on hom-sets. -/
private theorem ndrec_ndrec_hom {α : Type} {F : α → C.Obj} {W : C.Obj}
    {x y : α} (h1 : x = y) (h2 : y = x) (u : C.Hom W (F x)) :
    Eq.ndrec (motive := fun z => C.Hom W (F z))
      (Eq.ndrec (motive := fun z => C.Hom W (F z)) u h1) h2 = u := by
  subst h1
  rfl

/-! ## Part 1: Strict Grothendieck fibration `Gr.C -> AbM` -/

private theorem pullback_isCartesian (A : CommAddMon) (Y : GrObj C) (f : MonHom A Y.grade) :
    IsCartesian (pullbackGrLift Y f) := by
  intro Z v h hfh
  let w : GrHom Z (pullbackGrObj Y f) := {
    gradeHom := h
    hom := fun c =>
      Eq.ndrec (motive := fun b => C.Hom (Z.obj c) (Y.obj b))
        (v.hom c) (congrArg (fun m => m.toFun c) hfh.symm)
  }
  refine ⟨w, rfl, ?_, ?_⟩
  · apply grHom_ext_same hfh
    intro c
    change C.comp (C.id (Y.obj (f.toFun (h.toFun c))))
      (Eq.ndrec (motive := fun b => C.Hom (Z.obj c) (Y.obj b))
        (v.hom c) (congrArg (fun m => m.toFun c) hfh.symm)) = _
    exact C.id_comp _
  · intro w' hw' hcomp
    apply grHom_ext_same hw'
    intro c
    have hpt := grHom_congr_hom hcomp c
    cases w' with
    | mk w'g w'h =>
      dsimp at hw'
      subst hw'
      exact (C.id_comp (w'h c)).symm.trans hpt

private theorem pullback_id (Y : GrObj C) :
    pullbackGrObj Y (MonHom.id Y.grade) = Y := by
  cases Y
  rfl

private theorem pullback_comp (A B : CommAddMon) (Y : GrObj C)
    (f : MonHom A B) (g : MonHom B Y.grade) :
    pullbackGrObj Y (MonHom.comp g f) = pullbackGrObj (pullbackGrObj Y g) f :=
  rfl

/-! ## Part 2: Symmetric monoidal coherence on `Gr.C` -/

private theorem gr_pentagon (W X Y Z : GrObj C) :
    GrHom.comp (grAssoc W X (grTensorObj Y Z)) (grAssoc (grTensorObj W X) Y Z) =
      GrHom.comp (grTensorHom (GrHom.id W) (grAssoc X Y Z))
        (GrHom.comp (grAssoc W (grTensorObj X Y) Z)
          (grTensorHom (grAssoc W X Y) (GrHom.id Z))) :=
  grHom_ext_same rfl fun p =>
    C.pentagon (W.obj p.1.1.1) (X.obj p.1.1.2) (Y.obj p.1.2) (Z.obj p.2)

private theorem gr_triangle (X Y : GrObj C) :
    GrHom.comp (grTensorHom (GrHom.id X) (grLeftUnitor Y))
      (grAssoc X (grUnitObj C) Y) =
      grTensorHom (grRightUnitor X) (GrHom.id Y) :=
  grHom_ext_same rfl fun p =>
    C.triangle (X.obj p.1.1) (Y.obj p.2)

private theorem gr_braid_inv (X Y : GrObj C) :
    GrHom.comp (grBraid Y X) (grBraid X Y) = GrHom.id (grTensorObj X Y) :=
  grHom_ext_same rfl fun p =>
    C.braid_inv (X.obj p.1) (Y.obj p.2)

private theorem gr_hexagon1 (X Y Z : GrObj C) :
    GrHom.comp (grAssoc Y Z X)
      (GrHom.comp (grBraid X (grTensorObj Y Z)) (grAssoc X Y Z)) =
      GrHom.comp (grTensorHom (GrHom.id Y) (grBraid X Z))
        (GrHom.comp (grAssoc Y X Z) (grTensorHom (grBraid X Y) (GrHom.id Z))) :=
  grHom_ext_same rfl fun p =>
    C.hexagon1 (X.obj p.1.1) (Y.obj p.1.2) (Z.obj p.2)

/-! ## Part 3: Bijection `GrMonoid X ≃ GradedAlgebra X.grade X.obj` -/

private def grMonoidToAlg {X : GrObj C} (m : GrMonoid X) : GradedAlgebra X.grade X.obj where
  gamma a b :=
    Eq.ndrec (motive := fun x => C.Hom (C.tensor (X.obj a) (X.obj b)) (X.obj x))
      (m.mul.hom (a, b))
      (congrArg (fun h => h.toFun (a, b)) m.mul_grade)
  eta :=
    Eq.ndrec (motive := fun x => C.Hom C.unit (X.obj x))
      (m.unit.hom PUnit.unit)
      (congrArg (fun h => h.toFun PUnit.unit) m.unit_grade)
  assoc a b c := by
    cases m with
    | mk mul unit hmg hug hass _ _ =>
      cases mul with
      | mk mulg mulh =>
        dsimp at hmg
        subst hmg
        have hpt := grHom_congr_hom hass ((a, b), c)
        exact hpt
  left_unit a := by
    cases m with
    | mk mul unit hmg hug _ hlu _ =>
      cases mul with
      | mk mulg mulh =>
        cases unit with
        | mk unitg unith =>
          dsimp at hmg hug
          subst hmg
          subst hug
          have hpt := grHom_congr_hom hlu (PUnit.unit, a)
          exact hpt
  right_unit a := by
    cases m with
    | mk mul unit hmg hug _ _ hru =>
      cases mul with
      | mk mulg mulh =>
        cases unit with
        | mk unitg unith =>
          dsimp at hmg hug
          subst hmg
          subst hug
          have hpt := grHom_congr_hom hru (a, PUnit.unit)
          exact hpt

private def algToGrMonoid {X : GrObj C} (alg : GradedAlgebra X.grade X.obj) : GrMonoid X where
  mul := {
    gradeHom := addMonHom X.grade
    hom := fun p => alg.gamma p.1 p.2
  }
  unit := {
    gradeHom := zeroMonHom X.grade
    hom := fun _ => alg.eta
  }
  mul_grade := rfl
  unit_grade := rfl
  mul_assoc := by
    have hgr :
        MonHom.comp (addMonHom X.grade) (prodMapMonHom (addMonHom X.grade) (MonHom.id X.grade)) =
        MonHom.comp (MonHom.comp (addMonHom X.grade)
          (prodMapMonHom (MonHom.id X.grade) (addMonHom X.grade)))
          (assocMonHom X.grade X.grade X.grade) := by
      apply monHom_ext
      intro p
      exact X.grade.add_assoc p.1.1 p.1.2 p.2
    apply grHom_ext_same hgr
    intro p
    exact alg.assoc p.1.1 p.1.2 p.2
  left_unit := by
    have hgr :
        MonHom.comp (addMonHom X.grade) (prodMapMonHom (zeroMonHom X.grade) (MonHom.id X.grade)) =
        leftUnitMonHom X.grade := by
      apply monHom_ext
      intro p
      exact X.grade.zero_add p.2
    apply grHom_ext_same hgr
    intro p
    exact alg.left_unit p.2
  right_unit := by
    have hgr :
        MonHom.comp (addMonHom X.grade) (prodMapMonHom (MonHom.id X.grade) (zeroMonHom X.grade)) =
        rightUnitMonHom X.grade := by
      apply monHom_ext
      intro p
      show X.grade.add p.1 X.grade.zero = p.1
      rw [X.grade.add_comm, X.grade.zero_add]
    apply grHom_ext_same hgr
    intro p
    exact alg.right_unit p.1

private theorem part3 (X : GrObj C) :
    ∃ (toAlg : GrMonoid X → GradedAlgebra X.grade X.obj)
      (ofAlg : GradedAlgebra X.grade X.obj → GrMonoid X),
      (∀ m, ofAlg (toAlg m) = m) ∧ (∀ a, toAlg (ofAlg a) = a) := by
  refine ⟨grMonoidToAlg, algToGrMonoid, ?_, ?_⟩
  · intro m
    cases m with
    | mk mul unit hmg hug hass hlu hru =>
      cases mul with
      | mk mulg mulh =>
        cases unit with
        | mk unitg unith =>
          dsimp at hmg hug
          subst hmg
          subst hug
          rfl
  · intro a
    cases a
    rfl

/-! ## Part 4: Scalar 2-cells and commutation factors -/

private theorem scalarTwoCell_interchange
    {X Y Z : C.Obj} {r1 r2 s1 s2 : R.Carrier}
    {u1 v1 w1 : C.Hom Y Z} {u2 v2 w2 : C.Hom X Y}
    (h1 : ScalarTwoCell C r1 u1 v1) (h2 : ScalarTwoCell C s1 v1 w1)
    (h3 : ScalarTwoCell C r2 u2 v2) (h4 : ScalarTwoCell C s2 v2 w2) :
    ScalarTwoCell C (R.mul r1 s1) u1 w1 ∧
    ScalarTwoCell C (R.mul (R.mul r1 r2) (R.mul s1 s2)) (C.comp u1 u2) (C.comp w1 w2) ∧
    ScalarTwoCell C (R.mul (R.mul r1 s1) (R.mul r2 s2)) (C.comp u1 u2) (C.comp w1 w2) := by
  have hv1 : ScalarTwoCell C (R.mul r1 s1) u1 w1 := by
    show u1 = C.smul (R.mul r1 s1) w1
    rw [h1, h2, ← C.mul_smul]
  have hv2 : ScalarTwoCell C (R.mul r2 s2) u2 w2 := by
    show u2 = C.smul (R.mul r2 s2) w2
    rw [h3, h4, ← C.mul_smul]
  have hcomp2 : ScalarTwoCell C (R.mul (R.mul r1 s1) (R.mul r2 s2))
      (C.comp u1 u2) (C.comp w1 w2) := by
    show C.comp u1 u2 = C.smul (R.mul (R.mul r1 s1) (R.mul r2 s2)) (C.comp w1 w2)
    rw [hv1, hv2, C.smul_comp, C.comp_smul, ← C.mul_smul]
  have hmul : R.mul (R.mul r1 r2) (R.mul s1 s2) = R.mul (R.mul r1 s1) (R.mul r2 s2) := by
    rw [R.mul_assoc, ← R.mul_assoc r2 s1 s2, R.mul_comm r2 s1,
        R.mul_assoc s1 r2 s2, ← R.mul_assoc]
  exact ⟨hv1, by rw [hmul]; exact hcomp2, hcomp2⟩

private theorem cf_eps_zero (A : CommAddMon) (cf : CommutationFactor R A) (a : A.Carrier) :
    cf.eps a A.zero = R.one ∧ cf.eps A.zero a = R.one := by
  constructor
  · rcases cf.isUnit a A.zero with ⟨rinv, hinv⟩
    have hidem : cf.eps a A.zero = R.mul (cf.eps a A.zero) (cf.eps a A.zero) := by
      conv => lhs; rw [← A.zero_add A.zero]
      exact cf.add_right a A.zero A.zero
    calc
      cf.eps a A.zero = R.mul R.one (cf.eps a A.zero) := (R.one_mul _).symm
      _ = R.mul (cf.eps a A.zero) R.one := R.mul_comm _ _
      _ = R.mul (cf.eps a A.zero) (R.mul (cf.eps a A.zero) rinv) := by rw [hinv]
      _ = R.mul (R.mul (cf.eps a A.zero) (cf.eps a A.zero)) rinv := (R.mul_assoc _ _ _).symm
      _ = R.mul (cf.eps a A.zero) rinv := by rw [← hidem]
      _ = R.one := hinv
  · rcases cf.isUnit A.zero a with ⟨rinv, hinv⟩
    have hidem : cf.eps A.zero a = R.mul (cf.eps A.zero a) (cf.eps A.zero a) := by
      conv => lhs; rw [← A.zero_add A.zero]
      exact cf.add_left A.zero A.zero a
    calc
      cf.eps A.zero a = R.mul R.one (cf.eps A.zero a) := (R.one_mul _).symm
      _ = R.mul (cf.eps A.zero a) R.one := R.mul_comm _ _
      _ = R.mul (cf.eps A.zero a) (R.mul (cf.eps A.zero a) rinv) := by rw [hinv]
      _ = R.mul (R.mul (cf.eps A.zero a) (cf.eps A.zero a)) rinv := (R.mul_assoc _ _ _).symm
      _ = R.mul (cf.eps A.zero a) rinv := by rw [← hidem]
      _ = R.one := hinv

private theorem twisted_hexagon1 (A : CommAddMon) (G : A.Carrier → C.Obj)
    (cf : CommutationFactor R A) (a b c : A.Carrier) :
    C.comp (C.assoc (G b) (G c) (G a))
      (C.comp (C.smul (cf.eps a (A.add b c)) (C.braid (G a) (C.tensor (G b) (G c))))
        (C.assoc (G a) (G b) (G c))) =
      C.comp (C.tensorHom (C.id (G b)) (twistedBraid C G cf a c))
        (C.comp (C.assoc (G b) (G a) (G c))
          (C.tensorHom (twistedBraid C G cf a b) (C.id (G c)))) := by
  dsimp [twistedBraid]
  rw [C.smul_comp, C.comp_smul, C.tensorHom_smul, C.smul_tensorHom,
      C.comp_smul, C.comp_smul, C.smul_comp, ← C.mul_smul,
      ← cf.add_right a b c, C.hexagon1]

private theorem twisted_hexagon2 (A : CommAddMon) (G : A.Carrier → C.Obj)
    (cf : CommutationFactor R A) (a b c : A.Carrier) :
    C.comp (C.assoc_inv (G c) (G a) (G b))
      (C.comp (C.smul (cf.eps (A.add a b) c) (C.braid (C.tensor (G a) (G b)) (G c)))
        (C.assoc_inv (G a) (G b) (G c))) =
      C.comp (C.tensorHom (twistedBraid C G cf a c) (C.id (G b)))
        (C.comp (C.assoc_inv (G a) (G c) (G b))
          (C.tensorHom (C.id (G a)) (twistedBraid C G cf b c))) := by
  dsimp [twistedBraid]
  rw [C.smul_comp, C.comp_smul, C.smul_tensorHom, C.tensorHom_smul,
      C.comp_smul, C.comp_smul, C.smul_comp, ← C.mul_smul,
      R.mul_comm (cf.eps b c) (cf.eps a c), ← cf.add_left a b c, C.hexagon2]

private theorem twisted_braid_sq (A : CommAddMon) (G : A.Carrier → C.Obj)
    (cf : CommutationFactor R A) (a b : A.Carrier) :
    C.comp (twistedBraid C G cf b a) (twistedBraid C G cf a b) =
      C.smul (R.mul (cf.eps b a) (cf.eps a b)) (C.id (C.tensor (G a) (G b))) := by
  dsimp [twistedBraid]
  rw [C.smul_comp, C.comp_smul, ← C.mul_smul, C.braid_inv]

private theorem eps_comm_iff_and_symm (A : CommAddMon) (G : A.Carrier → C.Obj)
    (cf : CommutationFactor R A) (alg : GradedAlgebra A G) :
    (IsEpsCommutative alg cf ↔
      ∀ a b : A.Carrier,
        alg.gamma a b =
          Eq.ndrec (motive := fun x => C.Hom (C.tensor (G a) (G b)) (G x))
            (C.comp (alg.gamma b a) (twistedBraid C G cf a b))
            (A.add_comm b a)) ∧
    (IsEpsCommutative alg cf →
      ∀ a b : A.Carrier, IsScalarFaithful C (alg.gamma a b) →
        R.mul (cf.eps a b) (cf.eps b a) = R.one) := by
  have hiff : IsEpsCommutative alg cf ↔
      ∀ a b : A.Carrier,
        alg.gamma a b =
          Eq.ndrec (motive := fun x => C.Hom (C.tensor (G a) (G b)) (G x))
            (C.comp (alg.gamma b a) (twistedBraid C G cf a b))
            (A.add_comm b a) := by
    constructor <;> intro h a b
    · have hab := h a b
      show alg.gamma a b = _
      rw [hab, smul_ndrec, twistedBraid, C.comp_smul]
    · have hab := h a b
      show alg.gamma a b = _
      rw [smul_ndrec, ← C.comp_smul]
      exact hab
  refine ⟨hiff, ?_⟩
  intro hcomm a b hfaith
  have h1 := hcomm a b
  have h2 := hcomm b a
  dsimp [ScalarTwoCell] at h1 h2
  have hstep : alg.gamma a b = C.smul (R.mul (cf.eps a b) (cf.eps b a)) (alg.gamma a b) := by
    calc
      alg.gamma a b
          = C.smul (cf.eps a b)
              (Eq.ndrec (motive := fun x => C.Hom (C.tensor (G a) (G b)) (G x))
                (C.comp (alg.gamma b a) (C.braid (G a) (G b))) (A.add_comm b a)) := h1
      _ = C.smul (cf.eps a b)
              (Eq.ndrec (motive := fun x => C.Hom (C.tensor (G a) (G b)) (G x))
                (C.comp (C.smul (cf.eps b a)
                  (Eq.ndrec (motive := fun x => C.Hom (C.tensor (G b) (G a)) (G x))
                    (C.comp (alg.gamma a b) (C.braid (G b) (G a))) (A.add_comm a b)))
                  (C.braid (G a) (G b))) (A.add_comm b a)) := by rw [h2]
      _ = C.smul (cf.eps a b) (C.smul (cf.eps b a)
              (Eq.ndrec (motive := fun x => C.Hom (C.tensor (G a) (G b)) (G x))
                (Eq.ndrec (motive := fun x => C.Hom (C.tensor (G a) (G b)) (G x))
                  (C.comp (C.comp (alg.gamma a b) (C.braid (G b) (G a))) (C.braid (G a) (G b)))
                  (A.add_comm a b))
                (A.add_comm b a))) := by
            rw [C.smul_comp, comp_ndrec, ← smul_ndrec]
      _ = C.smul (R.mul (cf.eps a b) (cf.eps b a)) (alg.gamma a b) := by
            rw [ndrec_ndrec_hom, C.comp_assoc, C.braid_inv, C.comp_id, ← C.mul_smul]
  apply hfaith (R.mul (cf.eps a b) (cf.eps b a)) R.one
  rw [C.one_smul]
  exact hstep.symm

end Helpers

private theorem main_proof : type_of% @OMA.S_mo_261454.main := by
  intro R C
  refine ⟨⟨pullback_isCartesian, pullback_id, pullback_comp⟩,
          ⟨gr_pentagon, gr_triangle, gr_braid_inv, gr_hexagon1⟩,
          part3,
          ⟨scalarTwoCell_interchange, ?_⟩⟩
  intro A G cf
  exact ⟨cf_eps_zero A cf, twisted_hexagon1 A G cf, twisted_hexagon2 A G cf,
         twisted_braid_sq A G cf, eps_comm_iff_and_symm A G cf⟩

end OMA.P_mo_261454

theorem OMA.solution : type_of% @OMA.S_mo_261454.main :=
  OMA.P_mo_261454.main_proof
