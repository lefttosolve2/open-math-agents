import OMAStatements.S_mo_231330

/-!
# Proof of MO 231330 (Smooth algebraic stacks with precisely two C-objects)

Ultra-pure constructive proof (zero extra imports beyond `OMAStatements.S_mo_231330`,
zero `Classical.choice`, zero `Quot.sound`) of all parts of `OMA.S_mo_231330.main`:
- Concrete field witness `F_3` of characteristic not 2;
- Groupoid equivalence invariance of `HasExactlyTwoObjs`, `HasTrivialAut`,
  `HasAbelianAut`, and `HasOrderTwoAut`;
- Baseline 1-object (`BG`) and disconnected 2-object (`BG1 u BG2`) stacks;
- Concrete group construction `GL_2(K)` over any field `K` of characteristic not 2;
- Exact 2-orbit proofs, stabilizer profiles, rigidification kernel, and all 6 pairwise
  non-equivalences among `[A^1 / G_m]`, `[P^1 / G_a]`, `[A^2 / GL_2]`, and
  `[A^1 / (G_m x Z/2Z)]`.
-/

namespace OMA.P_mo_231330

open OMA.S_mo_231330

/-! ### Part 0: Concrete field `F_3` witnessing non-vacuity -/

private inductive F3 where
  | z0
  | z1
  | z2

private def f3Add : F3 → F3 → F3
  | .z0, y => y
  | x, .z0 => x
  | .z1, .z1 => .z2
  | .z1, .z2 => .z0
  | .z2, .z1 => .z0
  | .z2, .z2 => .z1

private def f3Neg : F3 → F3
  | .z0 => .z0
  | .z1 => .z2
  | .z2 => .z1

private def f3Mul : F3 → F3 → F3
  | .z0, _ => .z0
  | _, .z0 => .z0
  | .z1, y => y
  | x, .z1 => x
  | .z2, .z2 => .z1

private def fieldF3 : FieldData F3 where
  zero := .z0
  one := .z1
  add := f3Add
  neg := f3Neg
  mul := f3Mul
  inv x := x
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  zero_add a := by cases a <;> rfl
  add_neg a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  one_mul a := by cases a <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  mul_inv a ha := by cases a with | z0 => exact absurd rfl ha | z1 => rfl | z2 => rfl
  one_ne_zero := by intro h; cases h
  two_ne_zero := by intro h; cases h
  eq_or_ne a b := by cases a <;> cases b <;> first | exact Or.inl rfl | exact Or.inr (by intro h; cases h)

/-! ### Part 1: Groupoid invariance under equivalences and isomorphisms -/

private theorem objIso_refl {Obj : Type} (C : GroupoidData Obj) (x : Obj) : ObjIso C x x :=
  ⟨C.id x⟩

private theorem objIso_symm {Obj : Type} {C : GroupoidData Obj} {x y : Obj}
    (h : ObjIso C x y) : ObjIso C y x :=
  let ⟨f⟩ := h
  ⟨C.inv f⟩

private theorem objIso_trans {Obj : Type} {C : GroupoidData Obj} {x y z : Obj}
    (h1 : ObjIso C x y) (h2 : ObjIso C y z) : ObjIso C x z :=
  let ⟨f⟩ := h1
  let ⟨g⟩ := h2
  ⟨C.comp f g⟩

private theorem objIso_iff_map {Obj1 Obj2 : Type}
    {C1 : GroupoidData Obj1} {C2 : GroupoidData Obj2}
    (E : GroupoidEquiv C1 C2) (x y : Obj1) :
    ObjIso C1 x y ↔ ObjIso C2 (E.functor.obj x) (E.functor.obj y) := by
  constructor
  · rintro ⟨f⟩
    exact ⟨E.functor.map f⟩
  · rintro ⟨g⟩
    rcases E.full g with ⟨f, _⟩
    exact ⟨f⟩

private theorem aut_trivial_of_iso {Obj : Type} {C : GroupoidData Obj} {x y : Obj}
    (hxy : ObjIso C x y) (hx : HasTrivialAut C x) : HasTrivialAut C y := by
  rcases hxy with ⟨p⟩
  intro g
  have hc : C.comp (C.comp p g) (C.inv p) = C.id x := hx _
  have h1 : C.comp (C.inv p) (C.comp (C.comp p g) (C.inv p)) = C.comp (C.inv p) (C.id x) :=
    congrArg (C.comp (C.inv p)) hc
  rw [← C.comp_assoc, ← C.comp_assoc, C.inv_comp, C.id_comp, C.comp_id] at h1
  have h2 := congrArg (fun k => C.comp k p) h1
  rw [C.comp_assoc, C.inv_comp, C.comp_id] at h2
  exact h2

private theorem aut_abelian_of_iso {Obj : Type} {C : GroupoidData Obj} {x y : Obj}
    (hxy : ObjIso C x y) (hx : HasAbelianAut C x) : HasAbelianAut C y := by
  rcases hxy with ⟨p⟩
  intro f g
  let cf := C.comp (C.comp p f) (C.inv p)
  let cg := C.comp (C.comp p g) (C.inv p)
  have hcomm : C.comp cf cg = C.comp cg cf := hx cf cg
  have hlhs : C.comp cf cg = C.comp (C.comp p (C.comp f g)) (C.inv p) := by
    simp only [cf, cg, C.comp_assoc]
    rw [← C.comp_assoc (C.inv p) p _, C.inv_comp, C.id_comp]
  have hrhs : C.comp cg cf = C.comp (C.comp p (C.comp g f)) (C.inv p) := by
    simp only [cf, cg, C.comp_assoc]
    rw [← C.comp_assoc (C.inv p) p _, C.inv_comp, C.id_comp]
  rw [hlhs, hrhs] at hcomm
  have h1 := congrArg (fun k => C.comp (C.inv p) (C.comp k p)) hcomm
  simp only [C.comp_assoc, C.inv_comp, C.comp_id] at h1
  rw [← C.comp_assoc (C.inv p) p _, C.inv_comp, C.id_comp] at h1
  rw [← C.comp_assoc (C.inv p) p _, C.inv_comp, C.id_comp] at h1
  exact h1

private theorem aut_orderTwo_of_iso {Obj : Type} {C : GroupoidData Obj} {x y : Obj}
    (hxy : ObjIso C x y) (hx : HasOrderTwoAut C x) : HasOrderTwoAut C y := by
  rcases hxy with ⟨p⟩
  rcases hx with ⟨f, hne, hsq⟩
  refine ⟨C.comp (C.comp (C.inv p) f) p, ?_, ?_⟩
  · intro heq
    have h1 := congrArg (fun k => C.comp p (C.comp k (C.inv p))) heq
    simp only [C.comp_assoc, C.comp_inv, C.comp_id, C.id_comp] at h1
    rw [← C.comp_assoc p (C.inv p) _, C.comp_inv, C.id_comp] at h1
    exact hne h1
  · simp only [C.comp_assoc]
    rw [← C.comp_assoc p (C.inv p) _, C.comp_inv, C.id_comp,
        ← C.comp_assoc f f p, hsq, C.id_comp, C.inv_comp]

private theorem groupoid_equiv_invariance {Obj1 Obj2 : Type}
    (C1 : GroupoidData Obj1) (C2 : GroupoidData Obj2) (E : GroupoidEquiv C1 C2) :
    (HasExactlyTwoObjs C1 ↔ HasExactlyTwoObjs C2) ∧
    (∀ x : Obj1,
      (HasTrivialAut C1 x ↔ HasTrivialAut C2 (E.functor.obj x)) ∧
      (HasAbelianAut C1 x ↔ HasAbelianAut C2 (E.functor.obj x)) ∧
      (HasOrderTwoAut C1 x ↔ HasOrderTwoAut C2 (E.functor.obj x))) := by
  constructor
  · constructor
    · rintro ⟨x0, x1, hne, hcov⟩
      refine ⟨E.functor.obj x0, E.functor.obj x1, ?_, ?_⟩
      · intro hiso
        exact hne ((objIso_iff_map E x0 x1).mpr hiso)
      · intro y
        rcases E.essSurj y with ⟨x, hxy⟩
        rcases hcov x with hx0 | hx1
        · exact Or.inl (objIso_trans (objIso_symm hxy) ((objIso_iff_map E x x0).mp hx0))
        · exact Or.inr (objIso_trans (objIso_symm hxy) ((objIso_iff_map E x x1).mp hx1))
    · rintro ⟨y0, y1, hne, hcov⟩
      rcases E.essSurj y0 with ⟨x0, hx0⟩
      rcases E.essSurj y1 with ⟨x1, hx1⟩
      refine ⟨x0, x1, ?_, ?_⟩
      · intro hiso
        have hmap := (objIso_iff_map E x0 x1).mp hiso
        exact hne (objIso_trans (objIso_symm hx0) (objIso_trans hmap hx1))
      · intro x
        rcases hcov (E.functor.obj x) with h0 | h1
        · exact Or.inl ((objIso_iff_map E x x0).mpr (objIso_trans h0 (objIso_symm hx0)))
        · exact Or.inr ((objIso_iff_map E x x1).mpr (objIso_trans h1 (objIso_symm hx1)))
  · intro x
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro ht g
        rcases E.full g with ⟨f, rfl⟩
        rw [ht f, E.functor.map_id]
      · intro ht f
        apply E.faithful
        rw [E.functor.map_id]
        exact ht (E.functor.map f)
    · constructor
      · intro hab g1 g2
        rcases E.full g1 with ⟨f1, rfl⟩
        rcases E.full g2 with ⟨f2, rfl⟩
        rw [← E.functor.map_comp, hab f1 f2, E.functor.map_comp]
      · intro hab f1 f2
        apply E.faithful
        rw [E.functor.map_comp, E.functor.map_comp]
        exact hab (E.functor.map f1) (E.functor.map f2)
    · constructor
      · rintro ⟨f, hne, hsq⟩
        refine ⟨E.functor.map f, ?_, ?_⟩
        · intro heq
          rw [← E.functor.map_id] at heq
          exact hne (E.faithful f (C1.id x) heq)
        · rw [← E.functor.map_comp, hsq, E.functor.map_id]
      · rintro ⟨g, hne, hsq⟩
        rcases E.full g with ⟨f, rfl⟩
        refine ⟨f, ?_, ?_⟩
        · intro heq
          rw [heq, E.functor.map_id] at hne
          exact hne rfl
        · apply E.faithful
          rw [E.functor.map_comp, E.functor.map_id]
          exact hsq

/-! ### Part 2: Baseline `BG` and `BG1 u BG2` -/

private theorem bg_one_obj {G : Type} (grp : GroupData G) : HasExactlyOneObj (BG grp) :=
  ⟨(), fun x => by cases x; exact ⟨grp.e⟩⟩

private theorem bg_disjoint_two_objs {G1 G2 : Type}
    (grp1 : GroupData G1) (grp2 : GroupData G2) :
    HasExactlyTwoObjs (BG_disjoint grp1 grp2) := by
  refine ⟨false, true, ?_, ?_⟩
  · rintro ⟨e⟩
    exact Empty.elim e
  · intro b
    cases b
    · exact Or.inl ⟨grp1.e⟩
    · exact Or.inr ⟨grp2.e⟩

/-! ### Part 3: Field algebra helpers (100% constructive) -/

private theorem add_zero {K : Type} (F : FieldData K) (x : K) : F.add x F.zero = x := by
  rw [F.add_comm, F.zero_add]

private theorem neg_add {K : Type} (F : FieldData K) (x : K) : F.add (F.neg x) x = F.zero := by
  rw [F.add_comm, F.add_neg]

private theorem mul_one {K : Type} (F : FieldData K) (x : K) : F.mul x F.one = x := by
  rw [F.mul_comm, F.one_mul]

private theorem right_distrib {K : Type} (F : FieldData K) (x y z : K) :
    F.mul (F.add x y) z = F.add (F.mul x z) (F.mul y z) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm z x, F.mul_comm z y]

private theorem mul_zero {K : Type} (F : FieldData K) (x : K) : F.mul x F.zero = F.zero := by
  have h0 : F.add (F.mul x F.zero) (F.mul x F.zero) = F.mul x F.zero := by
    rw [← F.left_distrib, F.zero_add]
  have h1 := congrArg (fun t => F.add t (F.neg (F.mul x F.zero))) h0
  rw [F.add_assoc, F.add_neg, add_zero F] at h1
  exact h1

private theorem zero_mul {K : Type} (F : FieldData K) (x : K) : F.mul F.zero x = F.zero := by
  rw [F.mul_comm, mul_zero F]

private theorem neg_unique {K : Type} (F : FieldData K) {x y : K} (h : F.add x y = F.zero) :
    y = F.neg x := by
  have h1 := congrArg (F.add (F.neg x)) h
  rw [← F.add_assoc, neg_add F, F.zero_add, add_zero F] at h1
  exact h1

private theorem neg_zero {K : Type} (F : FieldData K) : F.neg F.zero = F.zero :=
  (neg_unique F (F.zero_add F.zero)).symm

private theorem neg_neg {K : Type} (F : FieldData K) (x : K) : F.neg (F.neg x) = x :=
  (neg_unique F (neg_add F x)).symm

private theorem neg_add_distrib {K : Type} (F : FieldData K) (x y : K) :
    F.neg (F.add x y) = F.add (F.neg x) (F.neg y) := by
  symm
  apply neg_unique F
  rw [F.add_assoc, ← F.add_assoc y (F.neg x) (F.neg y), F.add_comm y (F.neg x),
      F.add_assoc (F.neg x) y (F.neg y), F.add_neg, add_zero F, F.add_neg]

private theorem mul_neg {K : Type} (F : FieldData K) (x y : K) :
    F.mul x (F.neg y) = F.neg (F.mul x y) := by
  apply neg_unique F
  rw [← F.left_distrib, F.add_neg, mul_zero F]

private theorem neg_mul {K : Type} (F : FieldData K) (x y : K) :
    F.mul (F.neg x) y = F.neg (F.mul x y) := by
  rw [F.mul_comm, mul_neg F, F.mul_comm]

private theorem inv_mul {K : Type} (F : FieldData K) (x : K) (hx : x ≠ F.zero) :
    F.mul (F.inv x) x = F.one := by
  rw [F.mul_comm, F.mul_inv x hx]

private theorem mul_ne_zero {K : Type} (F : FieldData K) {x y : K}
    (hx : x ≠ F.zero) (hy : y ≠ F.zero) : F.mul x y ≠ F.zero := by
  intro h
  have h1 := congrArg (F.mul (F.inv x)) h
  rw [← F.mul_assoc, inv_mul F x hx, F.one_mul, mul_zero F] at h1
  exact hy h1

private theorem inv_ne_zero {K : Type} (F : FieldData K) {x : K} (hx : x ≠ F.zero) :
    F.inv x ≠ F.zero := by
  intro h
  have h1 := F.mul_inv x hx
  rw [h, mul_zero F] at h1
  exact F.one_ne_zero h1.symm

private theorem add_four_swap {K : Type} (F : FieldData K) (p q r s : K) :
    F.add (F.add p q) (F.add r s) = F.add (F.add p r) (F.add q s) := by
  rw [F.add_assoc, ← F.add_assoc q r s, F.add_comm q r, F.add_assoc r q s, ← F.add_assoc]

private theorem add_cancel_left {K : Type} (F : FieldData K) {a b c : K}
    (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, neg_add F, F.zero_add, F.zero_add] at h1
  exact h1

private theorem sub_add_cancel {K : Type} (F : FieldData K) (a b : K) :
    F.add (F.sub a b) b = a := by
  rw [FieldData.sub, F.add_assoc, neg_add F, add_zero F]

private theorem sub_self {K : Type} (F : FieldData K) (a : K) : F.sub a a = F.zero :=
  F.add_neg a

private theorem neg_one_ne_one {K : Type} (F : FieldData K) : F.neg F.one ≠ F.one := by
  intro h
  have h1 : F.add F.one F.one = F.zero := by
    have h2 := congrArg (F.add F.one) h.symm
    exact h2.trans (F.add_neg F.one)
  exact F.two_ne_zero h1

private theorem add_self_eq_zero {K : Type} (F : FieldData K) {t : K}
    (h : F.add t t = F.zero) : t = F.zero := by
  have h1 : F.mul (F.add F.one F.one) t = F.zero := by
    rw [right_distrib F, F.one_mul]
    exact h
  have h2 := congrArg (F.mul (F.inv (F.add F.one F.one))) h1
  rw [← F.mul_assoc, inv_mul F _ F.two_ne_zero, F.one_mul, mul_zero F] at h2
  exact h2

/-! ### Part 4: Concrete construction of `GL_2(K)` -/

private theorem gl2_ext {K : Type} {F : FieldData K} {M N : GL2Elem F}
    (ha : M.a = N.a) (hb : M.b = N.b) (hc : M.c = N.c) (hd : M.d = N.d) : M = N := by
  cases M; cases N; cases ha; cases hb; cases hc; cases hd; rfl

private theorem gl2_det_mul {K : Type} (F : FieldData K) (a b c d x y z w : K) :
    F.sub (F.mul (F.add (F.mul a x) (F.mul b z)) (F.add (F.mul c y) (F.mul d w)))
          (F.mul (F.add (F.mul a y) (F.mul b w)) (F.add (F.mul c x) (F.mul d z)))
    = F.mul (F.sub (F.mul a d) (F.mul b c)) (F.sub (F.mul x w) (F.mul y z)) := by
  have h1 : F.mul (F.add (F.mul a x) (F.mul b z)) (F.add (F.mul c y) (F.mul d w))
      = F.add (F.add (F.mul (F.mul a c) (F.mul x y)) (F.mul (F.mul b d) (F.mul z w)))
              (F.add (F.mul (F.mul a d) (F.mul x w)) (F.mul (F.mul b c) (F.mul y z))) := by
    rw [right_distrib F, F.left_distrib, F.left_distrib]
    have t1 : F.mul (F.mul a x) (F.mul c y) = F.mul (F.mul a c) (F.mul x y) := by
      rw [F.mul_assoc, ← F.mul_assoc x c y, F.mul_comm x c, F.mul_assoc c x y, ← F.mul_assoc]
    have t2 : F.mul (F.mul a x) (F.mul d w) = F.mul (F.mul a d) (F.mul x w) := by
      rw [F.mul_assoc, ← F.mul_assoc x d w, F.mul_comm x d, F.mul_assoc d x w, ← F.mul_assoc]
    have t3 : F.mul (F.mul b z) (F.mul c y) = F.mul (F.mul b c) (F.mul y z) := by
      rw [F.mul_assoc, ← F.mul_assoc z c y, F.mul_comm z c, F.mul_assoc c z y,
          F.mul_comm z y, ← F.mul_assoc]
    have t4 : F.mul (F.mul b z) (F.mul d w) = F.mul (F.mul b d) (F.mul z w) := by
      rw [F.mul_assoc, ← F.mul_assoc z d w, F.mul_comm z d, F.mul_assoc d z w, ← F.mul_assoc]
    rw [t1, t2, t3, t4, add_four_swap F, add_four_swap F,
        F.add_comm (F.mul (F.mul b c) (F.mul y z)) (F.mul (F.mul b d) (F.mul z w)),
        add_four_swap F]
  have h2 : F.mul (F.add (F.mul a y) (F.mul b w)) (F.add (F.mul c x) (F.mul d z))
      = F.add (F.add (F.mul (F.mul a c) (F.mul x y)) (F.mul (F.mul b d) (F.mul z w)))
              (F.add (F.mul (F.mul a d) (F.mul y z)) (F.mul (F.mul b c) (F.mul x w))) := by
    rw [right_distrib F, F.left_distrib, F.left_distrib]
    have t1 : F.mul (F.mul a y) (F.mul c x) = F.mul (F.mul a c) (F.mul x y) := by
      rw [F.mul_assoc, ← F.mul_assoc y c x, F.mul_comm y c, F.mul_assoc c y x,
          F.mul_comm y x, ← F.mul_assoc]
    have t2 : F.mul (F.mul a y) (F.mul d z) = F.mul (F.mul a d) (F.mul y z) := by
      rw [F.mul_assoc, ← F.mul_assoc y d z, F.mul_comm y d, F.mul_assoc d y z, ← F.mul_assoc]
    have t3 : F.mul (F.mul b w) (F.mul c x) = F.mul (F.mul b c) (F.mul x w) := by
      rw [F.mul_assoc, ← F.mul_assoc w c x, F.mul_comm w c, F.mul_assoc c w x,
          F.mul_comm w x, ← F.mul_assoc]
    have t4 : F.mul (F.mul b w) (F.mul d z) = F.mul (F.mul b d) (F.mul z w) := by
      rw [F.mul_assoc, ← F.mul_assoc w d z, F.mul_comm w d, F.mul_assoc d w z,
          F.mul_comm w z, ← F.mul_assoc]
    rw [t1, t2, t3, t4, add_four_swap F, add_four_swap F,
        F.add_comm (F.mul (F.mul b c) (F.mul x w)) (F.mul (F.mul b d) (F.mul z w)),
        add_four_swap F]
  have hsub_cancel : ∀ u p q : K, F.sub (F.add u p) (F.add u q) = F.sub p q := fun u p q => by
    rw [FieldData.sub, FieldData.sub, neg_add_distrib F, add_four_swap F, F.add_neg, F.zero_add]
  rw [h1, h2, hsub_cancel]
  rw [FieldData.sub, FieldData.sub, FieldData.sub, neg_add_distrib F,
      right_distrib F, F.left_distrib, F.left_distrib,
      mul_neg F, neg_mul F, mul_neg F, neg_mul F, neg_neg F]
  rw [add_four_swap F, F.add_comm (F.mul (F.mul b c) (F.mul y z)) _]

private def gl2Id {K : Type} (F : FieldData K) : GL2Elem F :=
  ⟨F.one, F.zero, F.zero, F.one, fun h => by
    simp only [FieldData.sub, F.one_mul, mul_zero F, neg_zero F, add_zero F] at h
    exact F.one_ne_zero h⟩

private def gl2Op {K : Type} (F : FieldData K) (M N : GL2Elem F) : GL2Elem F :=
  ⟨F.add (F.mul M.a N.a) (F.mul M.b N.c),
   F.add (F.mul M.a N.b) (F.mul M.b N.d),
   F.add (F.mul M.c N.a) (F.mul M.d N.c),
   F.add (F.mul M.c N.b) (F.mul M.d N.d),
   by
     rw [gl2_det_mul F]
     exact mul_ne_zero F M.det_ne_zero N.det_ne_zero⟩

private def gl2Inv {K : Type} (F : FieldData K) (M : GL2Elem F) : GL2Elem F :=
  let Δ := F.sub (F.mul M.a M.d) (F.mul M.b M.c)
  let iΔ := F.inv Δ
  ⟨F.mul M.d iΔ, F.mul (F.neg M.b) iΔ, F.mul (F.neg M.c) iΔ, F.mul M.a iΔ, by
    have hdet : F.sub (F.mul (F.mul M.d iΔ) (F.mul M.a iΔ))
                      (F.mul (F.mul (F.neg M.b) iΔ) (F.mul (F.neg M.c) iΔ))
        = iΔ := by
      have t1 : F.mul (F.mul M.d iΔ) (F.mul M.a iΔ) = F.mul (F.mul M.a M.d) (F.mul iΔ iΔ) := by
        rw [F.mul_assoc, ← F.mul_assoc iΔ M.a iΔ, F.mul_comm iΔ M.a,
            F.mul_assoc M.a iΔ iΔ, ← F.mul_assoc, F.mul_comm M.d M.a]
      have t2 : F.mul (F.mul (F.neg M.b) iΔ) (F.mul (F.neg M.c) iΔ)
          = F.mul (F.mul M.b M.c) (F.mul iΔ iΔ) := by
        rw [neg_mul F M.b iΔ, neg_mul F M.c iΔ, neg_mul F, mul_neg F, neg_neg F,
            F.mul_assoc, ← F.mul_assoc iΔ M.c iΔ, F.mul_comm iΔ M.c,
            F.mul_assoc M.c iΔ iΔ, ← F.mul_assoc]
      rw [FieldData.sub, t1, t2, ← neg_mul F, ← right_distrib F, ← FieldData.sub]
      change F.mul Δ (F.mul iΔ iΔ) = iΔ
      rw [← F.mul_assoc, F.mul_inv Δ M.det_ne_zero, F.one_mul]
    rw [hdet]
    exact inv_ne_zero F M.det_ne_zero⟩

private def buildGL2GroupData {K : Type} (F : FieldData K) : GL2GroupData F where
  grp := {
    e := gl2Id F
    op := gl2Op F
    inv := gl2Inv F
    op_assoc := fun M N P => by
      apply gl2_ext <;>
        (simp only [gl2Op, right_distrib F, F.left_distrib, F.mul_assoc]
         exact add_four_swap F _ _ _ _)
    e_op := fun M => by
      apply gl2_ext <;>
        simp only [gl2Op, gl2Id, F.one_mul, zero_mul F, add_zero F, F.zero_add]
    op_e := fun M => by
      apply gl2_ext <;>
        simp only [gl2Op, gl2Id, mul_one F, mul_zero F, add_zero F, F.zero_add]
    inv_op := fun M => by
      let Δ := F.sub (F.mul M.a M.d) (F.mul M.b M.c)
      let iΔ := F.inv Δ
      apply gl2_ext
      · simp only [gl2Op, gl2Inv, gl2Id]
        have h1 : F.mul (F.mul M.d iΔ) M.a = F.mul (F.mul M.a M.d) iΔ := by
          rw [F.mul_comm (F.mul M.d iΔ) M.a, ← F.mul_assoc]
        have h2 : F.mul (F.mul (F.neg M.b) iΔ) M.c = F.neg (F.mul (F.mul M.b M.c) iΔ) := by
          rw [neg_mul F, neg_mul F, F.mul_assoc, F.mul_comm iΔ M.c, ← F.mul_assoc]
        rw [h1, h2, ← neg_mul F, ← right_distrib F, ← FieldData.sub]
        exact F.mul_inv Δ M.det_ne_zero
      · simp only [gl2Op, gl2Inv, gl2Id]
        have h1 : F.mul (F.mul M.d iΔ) M.b = F.mul (F.mul M.b M.d) iΔ := by
          rw [F.mul_comm (F.mul M.d iΔ) M.b, ← F.mul_assoc]
        have h2 : F.mul (F.mul (F.neg M.b) iΔ) M.d = F.neg (F.mul (F.mul M.b M.d) iΔ) := by
          rw [neg_mul F, neg_mul F, F.mul_assoc, F.mul_comm iΔ M.d, ← F.mul_assoc]
        rw [h1, h2, F.add_neg]
      · simp only [gl2Op, gl2Inv, gl2Id]
        have h1 : F.mul (F.mul (F.neg M.c) iΔ) M.a = F.neg (F.mul (F.mul M.a M.c) iΔ) := by
          rw [neg_mul F, neg_mul F, F.mul_assoc, F.mul_comm iΔ M.a, ← F.mul_assoc, F.mul_comm M.c M.a]
        have h2 : F.mul (F.mul M.a iΔ) M.c = F.mul (F.mul M.a M.c) iΔ := by
          rw [F.mul_assoc, F.mul_comm iΔ M.c, ← F.mul_assoc]
        rw [h1, h2, neg_add F]
      · simp only [gl2Op, gl2Inv, gl2Id]
        have h1 : F.mul (F.mul (F.neg M.c) iΔ) M.b = F.neg (F.mul (F.mul M.b M.c) iΔ) := by
          rw [neg_mul F, neg_mul F, F.mul_assoc, F.mul_comm iΔ M.b, ← F.mul_assoc, F.mul_comm M.c M.b]
        have h2 : F.mul (F.mul M.a iΔ) M.d = F.mul (F.mul M.a M.d) iΔ := by
          rw [F.mul_assoc, F.mul_comm iΔ M.d, ← F.mul_assoc]
        rw [h1, h2, F.add_comm, ← neg_mul F, ← right_distrib F, ← FieldData.sub]
        exact F.mul_inv Δ M.det_ne_zero
    op_inv := fun M => by
      let Δ := F.sub (F.mul M.a M.d) (F.mul M.b M.c)
      let iΔ := F.inv Δ
      apply gl2_ext
      · simp only [gl2Op, gl2Inv, gl2Id]
        have h1 : F.mul M.a (F.mul M.d iΔ) = F.mul (F.mul M.a M.d) iΔ := (F.mul_assoc _ _ _).symm
        have h2 : F.mul M.b (F.mul (F.neg M.c) iΔ) = F.neg (F.mul (F.mul M.b M.c) iΔ) := by
          rw [neg_mul F, mul_neg F, ← F.mul_assoc]
        rw [h1, h2, ← neg_mul F, ← right_distrib F, ← FieldData.sub]
        exact F.mul_inv Δ M.det_ne_zero
      · simp only [gl2Op, gl2Inv, gl2Id]
        have h1 : F.mul M.a (F.mul (F.neg M.b) iΔ) = F.neg (F.mul (F.mul M.a M.b) iΔ) := by
          rw [neg_mul F, mul_neg F, ← F.mul_assoc]
        have h2 : F.mul M.b (F.mul M.a iΔ) = F.mul (F.mul M.a M.b) iΔ := by
          rw [← F.mul_assoc, F.mul_comm M.b M.a]
        rw [h1, h2, neg_add F]
      · simp only [gl2Op, gl2Inv, gl2Id]
        have h1 : F.mul M.c (F.mul M.d iΔ) = F.mul (F.mul M.c M.d) iΔ := (F.mul_assoc _ _ _).symm
        have h2 : F.mul M.d (F.mul (F.neg M.c) iΔ) = F.neg (F.mul (F.mul M.c M.d) iΔ) := by
          rw [neg_mul F, mul_neg F, ← F.mul_assoc, F.mul_comm M.d M.c]
        rw [h1, h2, F.add_neg]
      · simp only [gl2Op, gl2Inv, gl2Id]
        have h1 : F.mul M.c (F.mul (F.neg M.b) iΔ) = F.neg (F.mul (F.mul M.b M.c) iΔ) := by
          rw [neg_mul F, mul_neg F, ← F.mul_assoc, F.mul_comm M.c M.b]
        have h2 : F.mul M.d (F.mul M.a iΔ) = F.mul (F.mul M.a M.d) iΔ := by
          rw [← F.mul_assoc, F.mul_comm M.d M.a]
        rw [h1, h2, F.add_comm, ← neg_mul F, ← right_distrib F, ← FieldData.sub]
        exact F.mul_inv Δ M.det_ne_zero
  }
  e_eq := rfl
  op_eq _ _ := ⟨rfl, rfl, rfl, rfl⟩

/-! ### Part 5: Two-object proofs, stabilizer profiles, rigidification, and 6 non-equivalences -/

private theorem a1_gm_two_objs {K : Type} (F : FieldData K) :
    HasExactlyTwoObjs (Stack_A1_Gm F) := by
  refine ⟨F.zero, F.one, ?_, ?_⟩
  · rintro ⟨f⟩
    have h := f.eq
    simp only [A1_Gm_Action, mul_zero F] at h
    exact F.one_ne_zero h.symm
  · intro x
    rcases F.eq_or_ne x F.zero with rfl | hx
    · exact Or.inl (objIso_refl _ _)
    · exact Or.inr ⟨⟨⟨F.inv x, inv_ne_zero F hx⟩, inv_mul F x hx⟩⟩

private theorem a1_gm_profile {K : Type} (F : FieldData K) :
    HasTrivialAut (Stack_A1_Gm F) F.one ∧
    HasAbelianAut (Stack_A1_Gm F) F.zero ∧
    HasOrderTwoAut (Stack_A1_Gm F) F.zero := by
  refine ⟨?_, ?_, ?_⟩
  · intro f
    cases f with
    | mk g h =>
      cases g with
      | mk v hv =>
        simp only [A1_Gm_Action, mul_one F] at h
        subst h
        rfl
  · intro f g
    cases f with | mk gf hf =>
    cases g with | mk gg hg =>
    cases gf with | mk vf hvf =>
    cases gg with | mk vg hvg =>
    simp only [Stack_A1_Gm, QuotientStack, GmGroup, F.mul_comm]
  · have hneg1 : F.neg F.one ≠ F.zero := by
      intro h
      have h1 := congrArg F.neg h
      rw [neg_neg F, neg_zero F] at h1
      exact F.one_ne_zero h1
    refine ⟨⟨⟨F.neg F.one, hneg1⟩, mul_zero F _⟩, ?_, ?_⟩
    · intro heq
      have hv := congrArg (fun k : ActionHom (A1_Gm_Action F) F.zero F.zero => k.g.val) heq
      exact neg_one_ne_one F hv
    · have hsq : F.mul (F.neg F.one) (F.neg F.one) = F.one := by
        rw [neg_mul F, mul_neg F, neg_neg F, F.one_mul]
      simp only [Stack_A1_Gm, QuotientStack, GmGroup, hsq]

private theorem p1_ga_two_objs {K : Type} (F : FieldData K) :
    HasExactlyTwoObjs (Stack_P1_Ga F) := by
  refine ⟨P1.infty, P1.affine F.zero, ?_, ?_⟩
  · rintro ⟨f⟩
    have h := f.eq
    cases h
  · intro p
    cases p with
    | infty => exact Or.inl (objIso_refl _ _)
    | affine x =>
      exact Or.inr ⟨⟨F.neg x, congrArg P1.affine (neg_add F x)⟩⟩

private theorem p1_ga_profile {K : Type} (F : FieldData K) :
    HasTrivialAut (Stack_P1_Ga F) (P1.affine F.zero) ∧
    HasAbelianAut (Stack_P1_Ga F) P1.infty ∧
    ¬ HasOrderTwoAut (Stack_P1_Ga F) P1.infty := by
  refine ⟨?_, ?_, ?_⟩
  · intro f
    cases f with
    | mk t ht =>
      have h : F.add t F.zero = F.zero := P1.affine.inj ht
      rw [add_zero F] at h
      subst h
      rfl
  · intro f g
    cases f with | mk tf htf =>
    cases g with | mk tg htg =>
    simp only [Stack_P1_Ga, QuotientStack, GaGroup, F.add_comm]
  · rintro ⟨f, hne, hsq⟩
    cases f with
    | mk t ht =>
      have h2 : F.add t t = F.zero :=
        congrArg (fun k : ActionHom (P1_Ga_Action F) P1.infty P1.infty => k.g) hsq
      have ht0 : t = F.zero := add_self_eq_zero F h2
      subst ht0
      exact hne rfl

private theorem a2_gl2_two_objs {K : Type} (F : FieldData K) (G : GL2GroupData F) :
    HasExactlyTwoObjs (Stack_A2_GL2 F G) := by
  refine ⟨(F.zero, F.zero), (F.one, F.zero), ?_, ?_⟩
  · rintro ⟨f⟩
    have h := congrArg Prod.fst f.eq
    simp only [A2_GL2_Action, mul_zero F, F.zero_add] at h
    exact F.one_ne_zero h.symm
  · rintro ⟨x, y⟩
    rcases F.eq_or_ne x F.zero with rfl | hx
    · rcases F.eq_or_ne y F.zero with rfl | hy
      · exact Or.inl (objIso_refl _ _)
      · have hdet : F.sub (F.mul F.zero F.zero) (F.mul (F.neg F.one) y) ≠ F.zero := by
          rw [FieldData.sub, mul_zero F, neg_mul F, F.one_mul, neg_neg F, F.zero_add]
          exact hy
        let M : GL2Elem F := ⟨F.zero, F.neg F.one, y, F.zero, hdet⟩
        have hact : (A2_GL2_Action F G).act M (F.one, F.zero) = (F.zero, y) := by
          simp only [A2_GL2_Action, M, zero_mul F, mul_zero F, mul_one F, add_zero F]
        exact Or.inr (objIso_symm ⟨⟨M, hact⟩⟩)
    · have hdet : F.sub (F.mul x F.one) (F.mul F.zero y) ≠ F.zero := by
        rw [FieldData.sub, mul_one F, zero_mul F, neg_zero F, add_zero F]
        exact hx
      let M : GL2Elem F := ⟨x, F.zero, y, F.one, hdet⟩
      have hact : (A2_GL2_Action F G).act M (F.one, F.zero) = (x, y) := by
        simp only [A2_GL2_Action, M, mul_one F, mul_zero F, add_zero F]
      exact Or.inr (objIso_symm ⟨⟨M, hact⟩⟩)

private theorem a2_gl2_profile {K : Type} (F : FieldData K) (G : GL2GroupData F) :
    ¬ HasTrivialAut (Stack_A2_GL2 F G) (F.one, F.zero) ∧
    ¬ HasAbelianAut (Stack_A2_GL2 F G) (F.zero, F.zero) := by
  have hdetU : F.sub (F.mul F.one F.one) (F.mul F.one F.zero) ≠ F.zero := by
    rw [FieldData.sub, F.one_mul, mul_zero F, neg_zero F, add_zero F]
    exact F.one_ne_zero
  let U : GL2Elem F := ⟨F.one, F.one, F.zero, F.one, hdetU⟩
  have hdetL : F.sub (F.mul F.one F.one) (F.mul F.zero F.one) ≠ F.zero := by
    rw [FieldData.sub, F.one_mul, zero_mul F, neg_zero F, add_zero F]
    exact F.one_ne_zero
  let L : GL2Elem F := ⟨F.one, F.zero, F.one, F.one, hdetL⟩
  constructor
  · intro ht
    have hact : (A2_GL2_Action F G).act U (F.one, F.zero) = (F.one, F.zero) := by
      simp only [A2_GL2_Action, U, F.one_mul, zero_mul F, add_zero F]
    have heq := ht ⟨U, hact⟩
    have hb := congrArg (fun k : ActionHom (A2_GL2_Action F G) (F.one, F.zero) (F.one, F.zero) => k.g.b) heq
    simp only [Stack_A2_GL2, QuotientStack, G.e_eq, U] at hb
    exact F.one_ne_zero hb
  · intro hab
    have hactU : (A2_GL2_Action F G).act U (F.zero, F.zero) = (F.zero, F.zero) := by
      simp only [A2_GL2_Action, mul_zero F, F.zero_add]
    have hactL : (A2_GL2_Action F G).act L (F.zero, F.zero) = (F.zero, F.zero) := by
      simp only [A2_GL2_Action, mul_zero F, F.zero_add]
    have hcomm := hab ⟨U, hactU⟩ ⟨L, hactL⟩
    have ha := congrArg (fun k : ActionHom (A2_GL2_Action F G) (F.zero, F.zero) (F.zero, F.zero) => k.g.a) hcomm
    simp only [Stack_A2_GL2, QuotientStack] at ha
    have hLU := (G.op_eq L U).1
    have hUL := (G.op_eq U L).1
    rw [hLU, hUL] at ha
    simp only [gl2Mul, U, L, F.one_mul, mul_zero F, zero_mul F, add_zero F] at ha
    have h0 : F.zero = F.one := add_cancel_left F (by rw [add_zero F]; exact ha)
    exact F.one_ne_zero h0.symm

private theorem gerbe_two_objs {K : Type} (F : FieldData K) :
    HasExactlyTwoObjs (Stack_Gerbe_A1_Gm_Z2 F) := by
  refine ⟨F.zero, F.one, ?_, ?_⟩
  · rintro ⟨f⟩
    have h := f.eq
    simp only [Gerbe_A1_Action, mul_zero F] at h
    exact F.one_ne_zero h.symm
  · intro x
    rcases F.eq_or_ne x F.zero with rfl | hx
    · exact Or.inl (objIso_refl _ _)
    · exact Or.inr ⟨⟨(⟨F.inv x, inv_ne_zero F hx⟩, false), inv_mul F x hx⟩⟩

private theorem gerbe_profile {K : Type} (F : FieldData K) :
    ¬ HasTrivialAut (Stack_Gerbe_A1_Gm_Z2 F) F.one ∧
    HasAbelianAut (Stack_Gerbe_A1_Gm_Z2 F) F.one ∧
    HasAbelianAut (Stack_Gerbe_A1_Gm_Z2 F) F.zero := by
  have hab_any : ∀ x : K, HasAbelianAut (Stack_Gerbe_A1_Gm_Z2 F) x := by
    intro x f g
    cases f with | mk pf hpf =>
    cases g with | mk pg hpg =>
    cases pf with | mk uf bf =>
    cases pg with | mk ug bg =>
    cases uf with | mk vf hvf =>
    cases ug with | mk vg hvg =>
    have hxor : xor bg bf = xor bf bg := by cases bf <;> cases bg <;> rfl
    simp only [Stack_Gerbe_A1_Gm_Z2, QuotientStack, ProdGroup, GmGroup, Z2Group, F.mul_comm, hxor]
  refine ⟨?_, hab_any F.one, hab_any F.zero⟩
  intro ht
  have heq := ht ⟨((GmGroup F).e, true), F.one_mul F.one⟩
  have hb := congrArg (fun k : ActionHom (Gerbe_A1_Action F) F.one F.one => k.g.2) heq
  cases hb

private theorem gerbe_zero_nontrivial {K : Type} (F : FieldData K) :
    ¬ HasTrivialAut (Stack_Gerbe_A1_Gm_Z2 F) F.zero := by
  intro ht
  have heq := ht ⟨((GmGroup F).e, true), F.one_mul F.zero⟩
  have hb := congrArg (fun k : ActionHom (Gerbe_A1_Action F) F.zero F.zero => k.g.2) heq
  cases hb

private theorem a2_zero_nontrivial {K : Type} (F : FieldData K) (G : GL2GroupData F) :
    ¬ HasTrivialAut (Stack_A2_GL2 F G) (F.zero, F.zero) := by
  intro ht
  have hdetU : F.sub (F.mul F.one F.one) (F.mul F.one F.zero) ≠ F.zero := by
    rw [FieldData.sub, F.one_mul, mul_zero F, neg_zero F, add_zero F]
    exact F.one_ne_zero
  let U : GL2Elem F := ⟨F.one, F.one, F.zero, F.one, hdetU⟩
  have hactU : (A2_GL2_Action F G).act U (F.zero, F.zero) = (F.zero, F.zero) := by
    simp only [A2_GL2_Action, mul_zero F, F.zero_add]
  have heq := ht ⟨U, hactU⟩
  have hb := congrArg (fun k : ActionHom (A2_GL2_Action F G) (F.zero, F.zero) (F.zero, F.zero) => k.g.b) heq
  simp only [Stack_A2_GL2, QuotientStack, G.e_eq, U] at hb
  exact F.one_ne_zero hb

private theorem rigidification_kernel {K : Type} (F : FieldData K) :
    ∀ x : K, ∀ f : (Stack_Gerbe_A1_Gm_Z2 F).Hom x x,
      (rigidificationFunctor F).map f = (Stack_A1_Gm F).id x ↔ f.g.1 = (GmGroup F).e := by
  intro x f
  cases f with
  | mk p hp =>
    cases p with
    | mk u b =>
      constructor
      · intro h
        exact congrArg (fun k : ActionHom (A1_Gm_Action F) x x => k.g) h
      · intro h
        simp only [rigidificationFunctor, Stack_A1_Gm, QuotientStack]
        cases h
        rfl

private theorem all_six_non_equivalences {K : Type} (F : FieldData K) (G : GL2GroupData F) :
    ¬ Nonempty (GroupoidEquiv (Stack_A1_Gm F) (Stack_P1_Ga F)) ∧
    ¬ Nonempty (GroupoidEquiv (Stack_A1_Gm F) (Stack_A2_GL2 F G)) ∧
    ¬ Nonempty (GroupoidEquiv (Stack_A1_Gm F) (Stack_Gerbe_A1_Gm_Z2 F)) ∧
    ¬ Nonempty (GroupoidEquiv (Stack_P1_Ga F) (Stack_A2_GL2 F G)) ∧
    ¬ Nonempty (GroupoidEquiv (Stack_P1_Ga F) (Stack_Gerbe_A1_Gm_Z2 F)) ∧
    ¬ Nonempty (GroupoidEquiv (Stack_A2_GL2 F G) (Stack_Gerbe_A1_Gm_Z2 F)) := by
  have ha1 := a1_gm_profile F
  have hp1 := p1_ga_profile F
  have ha2 := a2_gl2_profile F G
  have hgb := gerbe_profile F
  have hp1_two := p1_ga_two_objs F
  have ha2_two := a2_gl2_two_objs F G
  have hgb_two := gerbe_two_objs F
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. `[A^1 / G_m] != [P^1 / G_a]`: order-2 automorphism at `0`
    rintro ⟨E⟩
    have hord : HasOrderTwoAut (Stack_P1_Ga F) (E.functor.obj F.zero) :=
      ((groupoid_equiv_invariance _ _ E).2 F.zero).2.2.mp ha1.2.2
    rcases hp1_two with ⟨y0, y1, _, hcov⟩
    -- Directly use the explicit two-orbit cover of `P1`
    cases hobj : E.functor.obj F.zero with
    | infty =>
      rw [hobj] at hord
      exact hp1.2.2 hord
    | affine x =>
      rw [hobj] at hord
      have hiso : ObjIso (Stack_P1_Ga F) (P1.affine x) (P1.affine F.zero) :=
        ⟨⟨F.neg x, congrArg P1.affine (neg_add F x)⟩⟩
      have hord0 := aut_orderTwo_of_iso hiso hord
      rcases hord0 with ⟨f, hne, _⟩
      exact hne (hp1.1 f)
  · -- 2. `[A^1 / G_m] != [A^2 / GL_2]`: trivial stabilizer at `1`
    rintro ⟨E⟩
    have htriv : HasTrivialAut (Stack_A2_GL2 F G) (E.functor.obj F.one) :=
      ((groupoid_equiv_invariance _ _ E).2 F.one).1.mp ha1.1
    rcases ha2_two with ⟨_, _, _, _⟩
    -- Use explicit two-orbit cover `(0,0)` and `(1,0)`
    have hcov : ObjIso (Stack_A2_GL2 F G) (E.functor.obj F.one) (F.zero, F.zero) ∨
                ObjIso (Stack_A2_GL2 F G) (E.functor.obj F.one) (F.one, F.zero) := by
      rcases E.functor.obj F.one with ⟨x, y⟩
      rcases F.eq_or_ne x F.zero with rfl | hx
      · rcases F.eq_or_ne y F.zero with rfl | hy
        · exact Or.inl (objIso_refl _ _)
        · have hdet : F.sub (F.mul F.zero F.zero) (F.mul (F.neg F.one) y) ≠ F.zero := by
            rw [FieldData.sub, mul_zero F, neg_mul F, F.one_mul, neg_neg F, F.zero_add]; exact hy
          let M : GL2Elem F := ⟨F.zero, F.neg F.one, y, F.zero, hdet⟩
          exact Or.inr (objIso_symm ⟨⟨M, by simp only [A2_GL2_Action, M, zero_mul F, mul_zero F, mul_one F, add_zero F]⟩⟩)
      · have hdet : F.sub (F.mul x F.one) (F.mul F.zero y) ≠ F.zero := by
          rw [FieldData.sub, mul_one F, zero_mul F, neg_zero F, add_zero F]; exact hx
        let M : GL2Elem F := ⟨x, F.zero, y, F.one, hdet⟩
        exact Or.inr (objIso_symm ⟨⟨M, by simp only [A2_GL2_Action, M, mul_one F, mul_zero F, add_zero F]⟩⟩)
    rcases hcov with h0 | h1
    · exact a2_zero_nontrivial F G (aut_trivial_of_iso h0 htriv)
    · exact ha2.1 (aut_trivial_of_iso h1 htriv)
  · -- 3. `[A^1 / G_m] != [A^1 / (G_m x Z/2Z)]`: trivial stabilizer at `1`
    rintro ⟨E⟩
    have htriv : HasTrivialAut (Stack_Gerbe_A1_Gm_Z2 F) (E.functor.obj F.one) :=
      ((groupoid_equiv_invariance _ _ E).2 F.one).1.mp ha1.1
    rcases F.eq_or_ne (E.functor.obj F.one) F.zero with h0 | hnz
    · rw [h0] at htriv
      exact gerbe_zero_nontrivial F htriv
    · have hiso : ObjIso (Stack_Gerbe_A1_Gm_Z2 F) (E.functor.obj F.one) F.one :=
        ⟨⟨(⟨F.inv (E.functor.obj F.one), inv_ne_zero F hnz⟩, false), inv_mul F _ hnz⟩⟩
      exact hgb.1 (aut_trivial_of_iso hiso htriv)
  · -- 4. `[P^1 / G_a] != [A^2 / GL_2]`: trivial stabilizer at `affine 0`
    rintro ⟨E⟩
    have htriv : HasTrivialAut (Stack_A2_GL2 F G) (E.functor.obj (P1.affine F.zero)) :=
      ((groupoid_equiv_invariance _ _ E).2 (P1.affine F.zero)).1.mp hp1.1
    have hcov : ObjIso (Stack_A2_GL2 F G) (E.functor.obj (P1.affine F.zero)) (F.zero, F.zero) ∨
                ObjIso (Stack_A2_GL2 F G) (E.functor.obj (P1.affine F.zero)) (F.one, F.zero) := by
      rcases E.functor.obj (P1.affine F.zero) with ⟨x, y⟩
      rcases F.eq_or_ne x F.zero with rfl | hx
      · rcases F.eq_or_ne y F.zero with rfl | hy
        · exact Or.inl (objIso_refl _ _)
        · have hdet : F.sub (F.mul F.zero F.zero) (F.mul (F.neg F.one) y) ≠ F.zero := by
            rw [FieldData.sub, mul_zero F, neg_mul F, F.one_mul, neg_neg F, F.zero_add]; exact hy
          let M : GL2Elem F := ⟨F.zero, F.neg F.one, y, F.zero, hdet⟩
          exact Or.inr (objIso_symm ⟨⟨M, by simp only [A2_GL2_Action, M, zero_mul F, mul_zero F, mul_one F, add_zero F]⟩⟩)
      · have hdet : F.sub (F.mul x F.one) (F.mul F.zero y) ≠ F.zero := by
          rw [FieldData.sub, mul_one F, zero_mul F, neg_zero F, add_zero F]; exact hx
        let M : GL2Elem F := ⟨x, F.zero, y, F.one, hdet⟩
        exact Or.inr (objIso_symm ⟨⟨M, by simp only [A2_GL2_Action, M, mul_one F, mul_zero F, add_zero F]⟩⟩)
    rcases hcov with h0 | h1
    · exact a2_zero_nontrivial F G (aut_trivial_of_iso h0 htriv)
    · exact ha2.1 (aut_trivial_of_iso h1 htriv)
  · -- 5. `[P^1 / G_a] != [A^1 / (G_m x Z/2Z)]`: trivial stabilizer at `affine 0`
    rintro ⟨E⟩
    have htriv : HasTrivialAut (Stack_Gerbe_A1_Gm_Z2 F) (E.functor.obj (P1.affine F.zero)) :=
      ((groupoid_equiv_invariance _ _ E).2 (P1.affine F.zero)).1.mp hp1.1
    rcases F.eq_or_ne (E.functor.obj (P1.affine F.zero)) F.zero with h0 | hnz
    · rw [h0] at htriv
      exact gerbe_zero_nontrivial F htriv
    · have hiso : ObjIso (Stack_Gerbe_A1_Gm_Z2 F) (E.functor.obj (P1.affine F.zero)) F.one :=
        ⟨⟨(⟨F.inv (E.functor.obj (P1.affine F.zero)), inv_ne_zero F hnz⟩, false), inv_mul F _ hnz⟩⟩
      exact hgb.1 (aut_trivial_of_iso hiso htriv)
  · -- 6. `[A^2 / GL_2] != [A^1 / (G_m x Z/2Z)]`: non-abelian stabilizer `GL_2(K)` at `(0, 0)`
    rintro ⟨E⟩
    have hab : HasAbelianAut (Stack_Gerbe_A1_Gm_Z2 F) (E.functor.obj (F.zero, F.zero)) := by
      rcases F.eq_or_ne (E.functor.obj (F.zero, F.zero)) F.zero with h0 | hnz
      · rw [h0]
        exact hgb.2.2
      · have hiso : ObjIso (Stack_Gerbe_A1_Gm_Z2 F) F.one (E.functor.obj (F.zero, F.zero)) :=
          objIso_symm ⟨⟨(⟨F.inv (E.functor.obj (F.zero, F.zero)), inv_ne_zero F hnz⟩, false),
            inv_mul F _ hnz⟩⟩
        exact aut_abelian_of_iso hiso hgb.2.1
    exact ha2.2 (((groupoid_equiv_invariance _ _ E).2 (F.zero, F.zero)).2.1.mpr hab)

end OMA.P_mo_231330

theorem OMA.solution : type_of% @OMA.S_mo_231330.main := by
  refine ⟨⟨OMA.P_mo_231330.F3, ⟨OMA.P_mo_231330.fieldF3⟩⟩, ?_, ?_, ?_, ?_⟩
  · intro _ _ C1 C2 E
    exact OMA.P_mo_231330.groupoid_equiv_invariance C1 C2 E
  · intro _ grp
    exact OMA.P_mo_231330.bg_one_obj grp
  · intro _ _ grp1 grp2
    exact OMA.P_mo_231330.bg_disjoint_two_objs grp1 grp2
  · intro _ F
    let G := OMA.P_mo_231330.buildGL2GroupData F
    have h6 := OMA.P_mo_231330.all_six_non_equivalences F G
    exact ⟨G,
      OMA.P_mo_231330.a1_gm_two_objs F,
      OMA.P_mo_231330.p1_ga_two_objs F,
      OMA.P_mo_231330.a2_gl2_two_objs F G,
      OMA.P_mo_231330.gerbe_two_objs F,
      OMA.P_mo_231330.a1_gm_profile F,
      OMA.P_mo_231330.p1_ga_profile F,
      OMA.P_mo_231330.a2_gl2_profile F G,
      OMA.P_mo_231330.gerbe_profile F,
      OMA.P_mo_231330.rigidification_kernel F,
      h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.1, h6.2.2.2.2.2⟩
