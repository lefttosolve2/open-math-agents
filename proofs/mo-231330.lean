import OMAStatements.S_mo_231330
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Crux: ∀ {K : Type} (F : FieldData K), Nonempty (GL2GroupData F).
-- The group multiplies the given matrices and uses the determinant-scaled adjugate for inversion.

open OMA.S_mo_231330

private def rationalField : FieldData ℚ where
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  inv := Inv.inv
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg := add_neg_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := mul_add
  mul_inv := fun _ => mul_inv_cancel₀
  one_ne_zero := one_ne_zero
  two_ne_zero := by norm_num
  eq_or_ne := eq_or_ne

private abbrev fieldRing {K : Type} (F : FieldData K) : CommRing K :=
  letI : Add K := ⟨F.add⟩
  letI : Mul K := ⟨F.mul⟩
  letI : Neg K := ⟨F.neg⟩
  letI : Zero K := ⟨F.zero⟩
  letI : One K := ⟨F.one⟩
  CommRing.ofMinimalAxioms F.add_assoc F.zero_add
    (fun x => (F.add_comm _ _).trans (F.add_neg x))
    F.mul_assoc F.mul_comm F.one_mul F.left_distrib

private theorem field_add {K : Type} (F : FieldData K) :
    letI := fieldRing F
    F.add = (· + ·) := rfl

private theorem field_mul {K : Type} (F : FieldData K) :
    letI := fieldRing F
    F.mul = (· * ·) := rfl

private theorem field_neg {K : Type} (F : FieldData K) :
    letI := fieldRing F
    F.neg = Neg.neg := rfl

private theorem field_sub {K : Type} (F : FieldData K) :
    letI := fieldRing F
    F.sub = (· - ·) := rfl

private theorem field_zero {K : Type} (F : FieldData K) :
    letI := fieldRing F
    F.zero = (0 : K) := rfl

private theorem field_one {K : Type} (F : FieldData K) :
    letI := fieldRing F
    F.one = (1 : K) := rfl

private theorem field_mul_ne_zero {K : Type} (F : FieldData K) {a b : K}
    (ha : a ≠ F.zero) (hb : b ≠ F.zero) : F.mul a b ≠ F.zero := by
  letI := fieldRing F
  intro h
  apply hb
  have hinv : a * F.inv a = 1 := F.mul_inv a ha
  change a * b = 0 at h
  change b = 0
  calc
    b = (a * F.inv a) * b := by rw [hinv, one_mul]
    _ = F.inv a * (a * b) := by ring
    _ = 0 := by rw [h, mul_zero]

private theorem matrix_ext {K : Type} {F : FieldData K} {M N : GL2Elem F}
    (ha : M.a = N.a) (hb : M.b = N.b) (hc : M.c = N.c) (hd : M.d = N.d) : M = N := by
  cases M
  cases N
  cases ha
  cases hb
  cases hc
  cases hd
  rfl

private def matrixDet {K : Type} {F : FieldData K} (M : GL2Elem F) : K :=
  F.sub (F.mul M.a M.d) (F.mul M.b M.c)

private def matrixOne {K : Type} (F : FieldData K) : GL2Elem F :=
  ⟨F.one, F.zero, F.zero, F.one, by
    letI := fieldRing F
    simpa only [field_sub, field_mul, field_one, field_zero, mul_one, mul_zero, sub_zero]
      using F.one_ne_zero⟩

private def matrixProduct {K : Type} (F : FieldData K) (M N : GL2Elem F) : GL2Elem F :=
  let p := gl2Mul F M N
  ⟨p.1, p.2.1, p.2.2.1, p.2.2.2, by
    letI := fieldRing F
    have h : F.sub (F.mul p.1 p.2.2.2) (F.mul p.2.1 p.2.2.1) =
        F.mul (matrixDet M) (matrixDet N) := by
      simp only [p, gl2Mul, matrixDet, field_sub, field_mul, field_add]
      ring
    rw [h]
    exact field_mul_ne_zero F M.det_ne_zero N.det_ne_zero⟩

private def matrixInverse {K : Type} (F : FieldData K) (M : GL2Elem F) : GL2Elem F :=
  let q := F.inv (matrixDet M)
  ⟨F.mul q M.d, F.neg (F.mul q M.b), F.neg (F.mul q M.c), F.mul q M.a, by
    letI := fieldRing F
    have hq : F.mul (matrixDet M) q = F.one := F.mul_inv _ M.det_ne_zero
    have hqne : q ≠ F.zero := by
      intro h
      apply F.one_ne_zero
      simp only [h, field_mul, field_zero, mul_zero] at hq
      exact hq.symm
    have h :
        F.sub (F.mul (F.mul q M.d) (F.mul q M.a))
          (F.mul (F.neg (F.mul q M.b)) (F.neg (F.mul q M.c))) =
          F.mul (F.mul q q) (matrixDet M) := by
      simp only [matrixDet, field_sub, field_mul, field_neg]
      ring
    rw [h]
    exact field_mul_ne_zero F (field_mul_ne_zero F hqne hqne) M.det_ne_zero⟩

private def matrixGroup {K : Type} (F : FieldData K) : GL2GroupData F where
  grp :=
    { e := matrixOne F
      op := matrixProduct F
      inv := matrixInverse F
      op_assoc := by
        letI := fieldRing F
        intro M N P
        apply matrix_ext <;>
          simp only [matrixProduct, gl2Mul, field_mul, field_add] <;> ring
      e_op := by
        letI := fieldRing F
        intro M
        apply matrix_ext <;>
          simp only [matrixProduct, matrixOne, gl2Mul, field_mul, field_add,
            field_one, field_zero, one_mul, zero_mul, zero_add, add_zero]
      op_e := by
        letI := fieldRing F
        intro M
        apply matrix_ext <;>
          simp only [matrixProduct, matrixOne, gl2Mul, field_mul, field_add,
            field_one, field_zero, mul_one, mul_zero, zero_add, add_zero]
      inv_op := by
        letI := fieldRing F
        intro M
        have h : (M.a * M.d - M.b * M.c) * F.inv (matrixDet M) = 1 :=
          F.mul_inv _ M.det_ne_zero
        apply matrix_ext <;>
          simp only [matrixProduct, matrixInverse, matrixOne, gl2Mul, field_mul,
            field_add, field_neg, field_one, field_zero] <;>
          try ring
        all_goals linear_combination h
      op_inv := by
        letI := fieldRing F
        intro M
        have h : (M.a * M.d - M.b * M.c) * F.inv (matrixDet M) = 1 :=
          F.mul_inv _ M.det_ne_zero
        apply matrix_ext <;>
          simp only [matrixProduct, matrixInverse, matrixOne, gl2Mul, field_mul,
            field_add, field_neg, field_one, field_zero] <;>
          try ring
        all_goals linear_combination h }
  e_eq := rfl
  op_eq _ _ := ⟨rfl, rfl, rfl, rfl⟩

private theorem actionHom_ext {G X : Type} {grp : GroupData G} {A : GroupAction grp X}
    {x y : X} {f g : ActionHom A x y} (h : f.g = g.g) : f = g := by
  cases f
  cases g
  cases h
  rfl

private theorem gm_ext {K : Type} {F : FieldData K} {u v : GmElem F}
    (h : u.val = v.val) : u = v := by
  cases u
  cases v
  cases h
  rfl

private theorem iso_symm {X : Type} {C : GroupoidData X} {x y : X}
    (h : ObjIso C x y) : ObjIso C y x :=
  ⟨C.inv h.some⟩

private theorem iso_trans {X : Type} {C : GroupoidData X} {x y z : X}
    (h : ObjIso C x y) (k : ObjIso C y z) : ObjIso C x z :=
  ⟨C.comp h.some k.some⟩

private theorem equiv_iso {X Y : Type} {C : GroupoidData X} {D : GroupoidData Y}
    (E : GroupoidEquiv C D) (x y : X) :
    ObjIso C x y ↔ ObjIso D (E.functor.obj x) (E.functor.obj y) := by
  constructor
  · rintro ⟨f⟩
    exact ⟨E.functor.map f⟩
  · rintro ⟨g⟩
    obtain ⟨f, _⟩ := E.full g
    exact ⟨f⟩

private theorem equiv_two_objs {X Y : Type} {C : GroupoidData X} {D : GroupoidData Y}
    (E : GroupoidEquiv C D) : HasExactlyTwoObjs C ↔ HasExactlyTwoObjs D := by
  constructor
  · rintro ⟨x₀, x₁, hne, hcover⟩
    refine ⟨E.functor.obj x₀, E.functor.obj x₁, fun h => hne ((equiv_iso E _ _).mpr h), ?_⟩
    intro y
    obtain ⟨x, hx⟩ := E.essSurj y
    rcases hcover x with h | h
    · exact Or.inl (iso_trans (iso_symm hx) ((equiv_iso E _ _).mp h))
    · exact Or.inr (iso_trans (iso_symm hx) ((equiv_iso E _ _).mp h))
  · rintro ⟨y₀, y₁, hne, hcover⟩
    obtain ⟨x₀, hx₀⟩ := E.essSurj y₀
    obtain ⟨x₁, hx₁⟩ := E.essSurj y₁
    refine ⟨x₀, x₁, ?_, ?_⟩
    · intro h
      exact hne (iso_trans (iso_symm hx₀) (iso_trans ((equiv_iso E _ _).mp h) hx₁))
    · intro x
      rcases hcover (E.functor.obj x) with h | h
      · exact Or.inl ((equiv_iso E _ _).mpr (iso_trans h (iso_symm hx₀)))
      · exact Or.inr ((equiv_iso E _ _).mpr (iso_trans h (iso_symm hx₁)))

private theorem equiv_aut {X Y : Type} {C : GroupoidData X} {D : GroupoidData Y}
    (E : GroupoidEquiv C D) (x : X) :
    (HasTrivialAut C x ↔ HasTrivialAut D (E.functor.obj x)) ∧
    (HasAbelianAut C x ↔ HasAbelianAut D (E.functor.obj x)) ∧
    (HasOrderTwoAut C x ↔ HasOrderTwoAut D (E.functor.obj x)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h g
    obtain ⟨f, rfl⟩ := E.full g
    rw [h f, E.functor.map_id]
  · intro h f
    apply E.faithful
    rw [E.functor.map_id]
    exact h _
  · intro h f g
    obtain ⟨f', rfl⟩ := E.full f
    obtain ⟨g', rfl⟩ := E.full g
    rw [← E.functor.map_comp, ← E.functor.map_comp, h f' g']
  · intro h f g
    apply E.faithful
    rw [E.functor.map_comp, E.functor.map_comp]
    exact h _ _
  · rintro ⟨f, hne, hsquare⟩
    refine ⟨E.functor.map f, ?_, ?_⟩
    · intro h
      exact hne (E.faithful f (C.id x) (h.trans (E.functor.map_id x).symm))
    · rw [← E.functor.map_comp, hsquare, E.functor.map_id]
  · rintro ⟨g, hne, hsquare⟩
    obtain ⟨f, hf⟩ := E.full g
    refine ⟨f, ?_, ?_⟩
    · intro h
      exact hne (hf.symm.trans ((congrArg E.functor.map h).trans (E.functor.map_id x)))
    · apply E.faithful
      rw [E.functor.map_comp, hf, E.functor.map_id]
      exact hsquare

private theorem trivial_of_iso {X : Type} {C : GroupoidData X} {x y : X}
    (h : ObjIso C x y) (hx : HasTrivialAut C x) : HasTrivialAut C y := by
  obtain ⟨f⟩ := h
  intro g
  have hg : C.comp f g = f := calc
    C.comp f g = C.comp (C.comp (C.comp f g) (C.inv f)) f := by
      rw [C.comp_assoc (C.comp f g), C.inv_comp, C.comp_id]
    _ = f := by rw [hx (C.comp (C.comp f g) (C.inv f)), C.id_comp]
  calc
    g = C.comp (C.inv f) (C.comp f g) := by rw [← C.comp_assoc, C.inv_comp, C.id_comp]
    _ = C.id y := by rw [hg, C.inv_comp]

private theorem trivial_is_abelian {X : Type} {C : GroupoidData X} {x : X}
    (h : HasTrivialAut C x) : HasAbelianAut C x := by
  intro f g
  rw [h f, h g]

private theorem bg_one {G : Type} (grp : GroupData G) : HasExactlyOneObj (BG grp) :=
  ⟨(), fun x => ⟨(BG grp).id x⟩⟩

private theorem bg_disjoint_two {G H : Type} (grp : GroupData G) (grp' : GroupData H) :
    HasExactlyTwoObjs (BG_disjoint grp grp') := by
  refine ⟨false, true, ?_, ?_⟩
  · rintro ⟨f⟩
    exact Empty.elim f
  · intro x
    cases x
    · exact Or.inl ⟨grp.e⟩
    · exact Or.inr ⟨grp'.e⟩

private theorem a1_two {K : Type} (F : FieldData K) : HasExactlyTwoObjs (Stack_A1_Gm F) := by
  letI := fieldRing F
  refine ⟨F.zero, F.one, ?_, ?_⟩
  · rintro ⟨f⟩
    have h : f.g.val * 0 = 1 := f.eq
    rw [mul_zero] at h
    exact F.one_ne_zero h.symm
  · intro x
    by_cases hx : x = F.zero
    · subst x
      exact Or.inl ⟨(Stack_A1_Gm F).id F.zero⟩
    · apply Or.inr
      apply iso_symm (C := Stack_A1_Gm F)
      exact ⟨⟨⟨x, hx⟩, mul_one x⟩⟩

private theorem a1_trivial {K : Type} (F : FieldData K) :
    HasTrivialAut (Stack_A1_Gm F) F.one := by
  letI := fieldRing F
  intro f
  apply actionHom_ext
  apply gm_ext
  have h : f.g.val * 1 = 1 := f.eq
  change f.g.val = (1 : K)
  simpa only [mul_one] using h

private theorem a1_abelian {K : Type} (F : FieldData K) :
    HasAbelianAut (Stack_A1_Gm F) F.zero := by
  intro f g
  apply actionHom_ext
  apply gm_ext
  exact F.mul_comm _ _

private theorem a1_order_two {K : Type} (F : FieldData K) :
    HasOrderTwoAut (Stack_A1_Gm F) F.zero := by
  letI := fieldRing F
  have hne : -(1 : K) ≠ 0 := neg_ne_zero.mpr F.one_ne_zero
  let f : (Stack_A1_Gm F).Hom F.zero F.zero := ⟨⟨F.neg F.one, hne⟩, mul_zero _⟩
  refine ⟨f, ?_, ?_⟩
  · intro h
    have h' : -(1 : K) = 1 :=
      congrArg (fun g : (Stack_A1_Gm F).Hom F.zero F.zero => g.g.val) h
    apply F.two_ne_zero
    change (1 : K) + 1 = 0
    calc
      1 + 1 = 1 + (-1) := congrArg (fun t : K => 1 + t) h'.symm
      _ = 0 := add_neg_cancel _
  · apply actionHom_ext
    apply gm_ext
    change (-(1 : K)) * (-1) = 1
    ring

private theorem p1_two {K : Type} (F : FieldData K) : HasExactlyTwoObjs (Stack_P1_Ga F) := by
  refine ⟨P1.affine F.zero, P1.infty, ?_, ?_⟩
  · rintro ⟨f⟩
    have h : P1.affine (F.add f.g F.zero) = P1.infty := f.eq
    cases h
  · intro x
    cases x with
    | affine x =>
      exact Or.inl ⟨⟨F.neg x, congrArg P1.affine ((F.add_comm _ _).trans (F.add_neg x))⟩⟩
    | infty => exact Or.inr ⟨(Stack_P1_Ga F).id P1.infty⟩

private theorem p1_trivial {K : Type} (F : FieldData K) :
    HasTrivialAut (Stack_P1_Ga F) (P1.affine F.zero) := by
  letI := fieldRing F
  intro f
  apply actionHom_ext
  have h : f.g + 0 = 0 := P1.affine.inj f.eq
  change f.g = (0 : K)
  simpa only [add_zero] using h

private theorem p1_abelian {K : Type} (F : FieldData K) :
    HasAbelianAut (Stack_P1_Ga F) P1.infty := by
  intro f g
  apply actionHom_ext
  exact F.add_comm _ _

private theorem p1_no_order_two {K : Type} (F : FieldData K) (x : P1 K) :
    ¬ HasOrderTwoAut (Stack_P1_Ga F) x := by
  letI := fieldRing F
  rintro ⟨f, hne, hsquare⟩
  have h : f.g + f.g = 0 := congrArg (fun g : (Stack_P1_Ga F).Hom x x => g.g) hsquare
  have hprod : (1 + 1) * f.g = 0 := by rw [add_mul, one_mul, h]
  apply hne
  apply actionHom_ext
  change f.g = F.zero
  by_contra hnonzero
  exact field_mul_ne_zero F F.two_ne_zero hnonzero hprod

private theorem gerbe_two {K : Type} (F : FieldData K) :
    HasExactlyTwoObjs (Stack_Gerbe_A1_Gm_Z2 F) := by
  obtain ⟨x₀, x₁, hne, hcover⟩ := a1_two F
  have lift (x y : K) (h : ObjIso (Stack_A1_Gm F) x y) :
      ObjIso (Stack_Gerbe_A1_Gm_Z2 F) x y := by
    obtain ⟨f⟩ := h
    exact ⟨⟨(f.g, false), f.eq⟩⟩
  refine ⟨x₀, x₁, ?_, fun x => (hcover x).imp (lift x x₀) (lift x x₁)⟩
  rintro ⟨f⟩
  exact hne ⟨(rigidificationFunctor F).map f⟩

private theorem gerbe_no_trivial {K : Type} (F : FieldData K) (x : K) :
    ¬ HasTrivialAut (Stack_Gerbe_A1_Gm_Z2 F) x := by
  intro h
  let f : (Stack_Gerbe_A1_Gm_Z2 F).Hom x x := ⟨((GmGroup F).e, true), F.one_mul x⟩
  have h' : true = false :=
    congrArg (fun g : (Stack_Gerbe_A1_Gm_Z2 F).Hom x x => g.g.2) (h f)
  cases h'

private theorem gerbe_abelian {K : Type} (F : FieldData K) (x : K) :
    HasAbelianAut (Stack_Gerbe_A1_Gm_Z2 F) x := by
  intro f g
  apply actionHom_ext
  apply Prod.ext
  · apply gm_ext
    exact F.mul_comm _ _
  · exact Bool.xor_comm _ _

private theorem rigidification_kernel {K : Type} (F : FieldData K) (x : K)
    (f : (Stack_Gerbe_A1_Gm_Z2 F).Hom x x) :
    (rigidificationFunctor F).map f = (Stack_A1_Gm F).id x ↔ f.g.1 = (GmGroup F).e := by
  constructor
  · exact congrArg (fun g : (Stack_A1_Gm F).Hom x x => g.g)
  · intro h
    apply actionHom_ext
    exact h

private theorem gl_action_zero {K : Type} (F : FieldData K) (G : GL2GroupData F)
    (M : GL2Elem F) : (A2_GL2_Action F G).act M (F.zero, F.zero) = (F.zero, F.zero) := by
  letI := fieldRing F
  change (M.a * 0 + M.b * 0, M.c * 0 + M.d * 0) = ((0 : K), 0)
  simp only [mul_zero, add_zero]

private theorem gl_action_basis {K : Type} (F : FieldData K) (G : GL2GroupData F)
    (M : GL2Elem F) : (A2_GL2_Action F G).act M (F.one, F.zero) = (M.a, M.c) := by
  letI := fieldRing F
  change (M.a * 1 + M.b * 0, M.c * 1 + M.d * 0) = (M.a, M.c)
  simp only [mul_one, mul_zero, add_zero]

private theorem gl_orbits {K : Type} (F : FieldData K) (G : GL2GroupData F) (v : K × K) :
    ObjIso (Stack_A2_GL2 F G) v (F.zero, F.zero) ∨
      ObjIso (Stack_A2_GL2 F G) v (F.one, F.zero) := by
  letI := fieldRing F
  obtain ⟨x, y⟩ := v
  by_cases hx : x = F.zero
  · subst x
    by_cases hy : y = F.zero
    · subst y
      exact Or.inl ⟨(Stack_A2_GL2 F G).id (F.zero, F.zero)⟩
    · let M : GL2Elem F := ⟨F.zero, F.one, y, F.zero, by
        change (0 : K) * 0 - 1 * y ≠ 0
        rw [zero_mul, one_mul, zero_sub]
        exact neg_ne_zero.mpr hy⟩
      exact Or.inr (iso_symm (C := Stack_A2_GL2 F G) ⟨⟨M, gl_action_basis F G M⟩⟩)
  · let M : GL2Elem F := ⟨x, F.zero, y, F.one, by
      change x * 1 - 0 * y ≠ 0
      rw [mul_one, zero_mul, sub_zero]
      exact hx⟩
    exact Or.inr (iso_symm (C := Stack_A2_GL2 F G) ⟨⟨M, gl_action_basis F G M⟩⟩)

private theorem gl_two {K : Type} (F : FieldData K) (G : GL2GroupData F) :
    HasExactlyTwoObjs (Stack_A2_GL2 F G) := by
  refine ⟨(F.zero, F.zero), (F.one, F.zero), ?_, gl_orbits F G⟩
  rintro ⟨f⟩
  have h : (F.zero, F.zero) = (F.one, F.zero) := (gl_action_zero F G f.g).symm.trans f.eq
  exact F.one_ne_zero (congrArg Prod.fst h.symm)

private def gl_shear {K : Type} (F : FieldData K) : GL2Elem F :=
  ⟨F.one, F.one, F.zero, F.one, by
    letI := fieldRing F
    change (1 : K) * 1 - 1 * 0 ≠ 0
    rw [mul_zero, mul_one, sub_zero]
    exact F.one_ne_zero⟩

private def gl_swap {K : Type} (F : FieldData K) : GL2Elem F :=
  ⟨F.zero, F.one, F.one, F.zero, by
    letI := fieldRing F
    change (0 : K) * 0 - 1 * 1 ≠ 0
    rw [zero_mul, mul_one, zero_sub]
    exact neg_ne_zero.mpr F.one_ne_zero⟩

private theorem gl_basis_nontrivial {K : Type} (F : FieldData K) (G : GL2GroupData F) :
    ¬ HasTrivialAut (Stack_A2_GL2 F G) (F.one, F.zero) := by
  intro h
  let f : (Stack_A2_GL2 F G).Hom (F.one, F.zero) (F.one, F.zero) :=
    ⟨gl_shear F, gl_action_basis F G (gl_shear F)⟩
  have heq : F.one = G.grp.e.b := congrArg
    (fun g : (Stack_A2_GL2 F G).Hom (F.one, F.zero) (F.one, F.zero) => g.g.b) (h f)
  rw [G.e_eq] at heq
  exact F.one_ne_zero heq

private theorem gl_zero_nonabelian {K : Type} (F : FieldData K) (G : GL2GroupData F) :
    ¬ HasAbelianAut (Stack_A2_GL2 F G) (F.zero, F.zero) := by
  letI := fieldRing F
  intro h
  let U := gl_shear F
  let W := gl_swap F
  let f : (Stack_A2_GL2 F G).Hom (F.zero, F.zero) (F.zero, F.zero) :=
    ⟨W, gl_action_zero F G W⟩
  let g : (Stack_A2_GL2 F G).Hom (F.zero, F.zero) (F.zero, F.zero) :=
    ⟨U, gl_action_zero F G U⟩
  have heq : (G.grp.op U W).a = (G.grp.op W U).a := congrArg
    (fun k : (Stack_A2_GL2 F G).Hom (F.zero, F.zero) (F.zero, F.zero) => k.g.a) (h f g)
  rw [(G.op_eq U W).1, (G.op_eq W U).1] at heq
  change (1 : K) * 0 + 1 * 1 = 0 * 1 + 1 * 0 at heq
  apply F.one_ne_zero
  change (1 : K) = 0
  simpa only [one_mul, zero_mul, zero_add, add_zero] using heq

private theorem gl_no_trivial {K : Type} (F : FieldData K) (G : GL2GroupData F)
    (x : K × K) : ¬ HasTrivialAut (Stack_A2_GL2 F G) x := by
  intro h
  rcases gl_orbits F G x with hz | hb
  · exact gl_zero_nonabelian F G (trivial_is_abelian (trivial_of_iso hz h))
  · exact gl_basis_nontrivial F G (trivial_of_iso hb h)

private theorem no_equiv_of_trivial {X Y : Type} {C : GroupoidData X} {D : GroupoidData Y} {x : X}
    (hx : HasTrivialAut C x) (hy : ∀ y, ¬ HasTrivialAut D y) :
    ¬ Nonempty (GroupoidEquiv C D) := by
  rintro ⟨E⟩
  exact hy _ ((equiv_aut E x).1.mp hx)

theorem OMA.solution : type_of% @OMA.S_mo_231330.main := by
  refine ⟨⟨ℚ, ⟨rationalField⟩⟩, ?_, ?_, ?_, ?_⟩
  · intro X Y C D E
    exact ⟨equiv_two_objs E, equiv_aut E⟩
  · intro G grp
    exact bg_one grp
  · intro G H grp grp'
    exact bg_disjoint_two grp grp'
  · intro K F
    let G := matrixGroup F
    refine ⟨G, a1_two F, p1_two F, gl_two F G, gerbe_two F,
      ⟨a1_trivial F, a1_abelian F, a1_order_two F⟩,
      ⟨p1_trivial F, p1_abelian F, p1_no_order_two F P1.infty⟩,
      ⟨gl_basis_nontrivial F G, gl_zero_nonabelian F G⟩,
      ⟨gerbe_no_trivial F F.one, gerbe_abelian F F.one, gerbe_abelian F F.zero⟩,
      rigidification_kernel F, ?_,
      no_equiv_of_trivial (a1_trivial F) (gl_no_trivial F G),
      no_equiv_of_trivial (a1_trivial F) (gerbe_no_trivial F),
      no_equiv_of_trivial (p1_trivial F) (gl_no_trivial F G),
      no_equiv_of_trivial (p1_trivial F) (gerbe_no_trivial F), ?_⟩
    · rintro ⟨E⟩
      exact p1_no_order_two F _ ((equiv_aut E F.zero).2.2.mp (a1_order_two F))
    · rintro ⟨E⟩
      exact gl_zero_nonabelian F G
        ((equiv_aut E (F.zero, F.zero)).2.1.mpr (gerbe_abelian F _))
