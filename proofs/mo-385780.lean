import OMAStatements.S_mo_385780

namespace OMA.P_mo_385780

structure F2 where
  val : Fin 2
  deriving DecidableEq

lemma F2.ext {x y : F2} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp at h; subst h; rfl

lemma forall_f2 (P : F2 → Prop) : (∀ x : F2, P x) ↔ ∀ v : Fin 2, P ⟨v⟩ :=
  ⟨fun h v => h ⟨v⟩, fun h ⟨v⟩ => h v⟩

def f2Zero : F2 := ⟨0⟩
def f2One : F2 := ⟨1⟩
def f2Add (x y : F2) : F2 := ⟨x.val + y.val⟩
def f2Neg (x : F2) : F2 := ⟨-x.val⟩
def f2Mul (x y : F2) : F2 := ⟨x.val * y.val⟩

instance : Zero F2 := ⟨f2Zero⟩
instance : One F2 := ⟨f2One⟩
instance : Add F2 := ⟨f2Add⟩
instance : Neg F2 := ⟨f2Neg⟩
instance : Mul F2 := ⟨f2Mul⟩

instance : CommRing F2 where
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec
  add_assoc a b c := by revert a b c; simp only [forall_f2]; decide
  zero_add a := by revert a; simp only [forall_f2]; decide
  add_zero a := by revert a; simp only [forall_f2]; decide
  neg_add_cancel a := by revert a; simp only [forall_f2]; decide
  add_comm a b := by revert a b; simp only [forall_f2]; decide
  left_distrib a b c := by revert a b c; simp only [forall_f2]; decide
  right_distrib a b c := by revert a b c; simp only [forall_f2]; decide
  zero_mul a := by revert a; simp only [forall_f2]; decide
  mul_zero a := by revert a; simp only [forall_f2]; decide
  mul_assoc a b c := by revert a b c; simp only [forall_f2]; decide
  one_mul a := by revert a; simp only [forall_f2]; decide
  mul_one a := by revert a; simp only [forall_f2]; decide
  mul_comm a b := by revert a b; simp only [forall_f2]; decide

structure F16 where
  c0 : F2
  c1 : F2
  c2 : F2
  c3 : F2
  deriving DecidableEq

lemma F16.ext {x y : F16} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) (h3 : x.c3 = y.c3) :
    x = y := by
  cases x; cases y; subst h0 h1 h2 h3; rfl

lemma forall_f16 (P : F16 → Prop) :
    (∀ x : F16, P x) ↔ ∀ a b c d : Fin 2, P ⟨⟨a⟩, ⟨b⟩, ⟨c⟩, ⟨d⟩⟩ :=
  ⟨fun h a b c d => h ⟨⟨a⟩, ⟨b⟩, ⟨c⟩, ⟨d⟩⟩, fun h ⟨⟨a⟩, ⟨b⟩, ⟨c⟩, ⟨d⟩⟩ => h a b c d⟩

def f16Zero : F16 := ⟨0, 0, 0, 0⟩
def f16One : F16 := ⟨1, 0, 0, 0⟩
def f16Add (x y : F16) : F16 := ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩
def f16Neg (x : F16) : F16 := ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩
def f16Mul (x y : F16) : F16 :=
  let s4 := x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1
  let s5 := x.c2 * y.c3 + x.c3 * y.c2
  let s6 := x.c3 * y.c3
  ⟨x.c0 * y.c0 + s4,
   x.c0 * y.c1 + x.c1 * y.c0 + s4 + s5,
   x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 + s5 + s6,
   x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0 + s6⟩

instance : Zero F16 := ⟨f16Zero⟩
instance : One F16 := ⟨f16One⟩
instance : Add F16 := ⟨f16Add⟩
instance : Neg F16 := ⟨f16Neg⟩
instance : Mul F16 := ⟨f16Mul⟩

lemma f16_add_def (x y : F16) : x + y = f16Add x y := rfl
lemma f16_neg_def (x : F16) : -x = f16Neg x := rfl
lemma f16_mul_def (x y : F16) : x * y = f16Mul x y := rfl
lemma f16_zero_def : (0 : F16) = f16Zero := rfl
lemma f16_one_def : (1 : F16) = f16One := rfl

instance : CommRing F16 where
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec
  add_assoc a b c := by
    simp only [f16_add_def]
    apply F16.ext <;> simp [f16Add] <;> ring
  zero_add a := by
    simp only [f16_add_def, f16_zero_def]
    apply F16.ext <;> simp [f16Add, f16Zero]
  add_zero a := by
    simp only [f16_add_def, f16_zero_def]
    apply F16.ext <;> simp [f16Add, f16Zero]
  neg_add_cancel a := by
    simp only [f16_add_def, f16_neg_def, f16_zero_def]
    apply F16.ext <;> simp [f16Add, f16Neg, f16Zero]
  add_comm a b := by
    simp only [f16_add_def]
    apply F16.ext <;> simp [f16Add] <;> ring
  left_distrib a b c := by
    simp only [f16_add_def, f16_mul_def]
    apply F16.ext <;> simp [f16Add, f16Mul] <;> ring
  right_distrib a b c := by
    simp only [f16_add_def, f16_mul_def]
    apply F16.ext <;> simp [f16Add, f16Mul] <;> ring
  zero_mul a := by
    simp only [f16_mul_def, f16_zero_def]
    apply F16.ext <;> simp [f16Mul, f16Zero]
  mul_zero a := by
    simp only [f16_mul_def, f16_zero_def]
    apply F16.ext <;> simp [f16Mul, f16Zero]
  mul_assoc a b c := by
    simp only [f16_mul_def]
    apply F16.ext <;> simp [f16Mul] <;> ring
  one_mul a := by
    simp only [f16_mul_def, f16_one_def]
    apply F16.ext <;> simp [f16Mul, f16One]
  mul_one a := by
    simp only [f16_mul_def, f16_one_def]
    apply F16.ext <;> simp [f16Mul, f16One]
  mul_comm a b := by
    simp only [f16_mul_def]
    apply F16.ext <;> simp [f16Mul] <;> ring

def frob (x : F16) : F16 := x * x
def frob2 (x : F16) : F16 := frob (frob x)
def frob3 (x : F16) : F16 := frob (frob2 x)
def lam : F16 := ⟨0, 1, 0, 0⟩
def lam3 : F16 := lam ^ 3

lemma f16_two_eq_zero : (2 : F16) = 0 := by
  rw [← one_add_one_eq_two]
  decide
lemma frob_zero : frob 0 = 0 := by decide
lemma frob_one : frob 1 = 1 := by decide
lemma frob_eq_pow2 (a : F16) : frob a = a ^ 2 := by
  unfold frob; ring
lemma frob_add (a b : F16) : frob (a + b) = frob a + frob b := by
  calc frob (a + b) = (a + b) * (a + b) := rfl
    _ = a * a + (2 : F16) * (a * b) + b * b := by ring
    _ = a * a + 0 * (a * b) + b * b := by rw [f16_two_eq_zero]
    _ = frob a + frob b := by unfold frob; ring
lemma frob_mul (a b : F16) : frob (a * b) = frob a * frob b := by
  unfold frob; ring

lemma frob2_zero : frob2 0 = 0 := by decide
lemma frob2_one : frob2 1 = 1 := by decide
lemma frob2_add (a b : F16) : frob2 (a + b) = frob2 a + frob2 b := by
  simp only [frob2, frob_add]
lemma frob2_mul (a b : F16) : frob2 (a * b) = frob2 a * frob2 b := by
  simp only [frob2, frob_mul]

lemma frob3_zero : frob3 0 = 0 := by decide
lemma frob3_one : frob3 1 = 1 := by decide
lemma frob3_add (a b : F16) : frob3 (a + b) = frob3 a + frob3 b := by
  simp only [frob3, frob_add, frob2_add]
lemma frob3_mul (a b : F16) : frob3 (a * b) = frob3 a * frob3 b := by
  simp only [frob3, frob_mul, frob2_mul]

lemma frob_frob (a : F16) : frob (frob a) = frob2 a := rfl
lemma frob_frob2 (a : F16) : frob (frob2 a) = frob3 a := rfl
lemma frob_frob3 (a : F16) : frob (frob3 a) = a := by
  revert a; rw [forall_f16]; decide
lemma frob3_frob (a : F16) : frob3 (frob a) = a := by
  revert a; rw [forall_f16]; decide
lemma frob2_frob2 (a : F16) : frob2 (frob2 a) = a := by
  revert a; rw [forall_f16]; decide
lemma frob2_frob (a : F16) : frob2 (frob a) = frob3 a := by
  revert a; rw [forall_f16]; decide
lemma frob2_frob3 (a : F16) : frob2 (frob3 a) = frob a := by
  revert a; rw [forall_f16]; decide
lemma frob3_frob2 (a : F16) : frob3 (frob2 a) = frob a := by
  rw [← frob_frob, frob3_frob]
lemma frob3_frob3 (a : F16) : frob3 (frob3 a) = frob2 a := by
  revert a; rw [forall_f16]; decide

lemma frob2_eq_pow4 (a : F16) : frob2 a = a ^ 4 := by
  simp only [frob2, frob_eq_pow2]; ring
lemma frob3_eq_pow8 (a : F16) : frob3 a = a ^ 8 := by
  simp only [frob3, frob2_eq_pow4, frob_eq_pow2]; ring
lemma pow64_eq4 (s : F16) : frob3 (s ^ 8) = s ^ 4 := by
  rw [← frob3_eq_pow8, frob3_frob3, frob2_eq_pow4]

lemma lam_poly : lam ^ 4 + lam + 1 = 0 := by decide
lemma cube_zero (a : F16) : a ^ 3 = 0 → a = 0 := by
  revert a; rw [forall_f16]; decide
lemma f16_inv (a : F16) : a ≠ 0 → ∃ w0 w1 w2 w3 : Fin 2, a * ⟨⟨w0⟩, ⟨w1⟩, ⟨w2⟩, ⟨w3⟩⟩ = 1 := by
  revert a; rw [forall_f16]; decide
lemma lam_sub_inv (r : F16) :
    r ^ 4 + r + 1 = 0 → ∃ w0 w1 w2 w3 : Fin 2, (r - r ^ 4) * ⟨⟨w0⟩, ⟨w1⟩, ⟨w2⟩, ⟨w3⟩⟩ = 1 := by
  revert r; rw [forall_f16]; decide
lemma lam_cancel (r u : F16) (hr : r ^ 4 + r + 1 = 0) (hu : u * r = u * r ^ 4) : u = 0 := by
  rcases lam_sub_inv r hr with ⟨w0, w1, w2, w3, hw⟩
  let w : F16 := ⟨⟨w0⟩, ⟨w1⟩, ⟨w2⟩, ⟨w3⟩⟩
  have h0 : u * (r - r ^ 4) = 0 := by
    calc u * (r - r ^ 4) = u * r - u * r ^ 4 := by ring
      _ = 0 := sub_eq_zero.mpr hu
  calc u = u * ((r - r ^ 4) * w) := by rw [hw, mul_one]
    _ = (u * (r - r ^ 4)) * w := by ring
    _ = 0 := by rw [h0, zero_mul]

lemma lam_roots_inv (r : F16) :
    r ^ 4 + r + 1 = 0 →
    (r = lam ∨ r = lam ^ 4) ∨ (r = lam ^ 2 ∧ (lam ^ 2) ^ 2 ≠ lam) ∨ (r = lam ^ 8 ∧ (lam ^ 8) ^ 8 ≠ lam) := by
  revert r; rw [forall_f16]; decide
lemma not_cube5 (x : F16) : x ^ 3 ≠ lam * lam ^ 4 := by
  revert x; rw [forall_f16]; decide
lemma not_cube2 (x : F16) : x ^ 3 ≠ lam * (lam ^ 4) ^ 4 := by
  revert x; rw [forall_f16]; decide

lemma lam_not_cube5 (u v : F16) (hu : u ≠ 0) (h : v ^ 3 = lam * (u * frob3 u) * lam ^ 4) : False := by
  rcases f16_inv u hu with ⟨w0, w1, w2, w3, hw⟩
  let w : F16 := ⟨⟨w0⟩, ⟨w1⟩, ⟨w2⟩, ⟨w3⟩⟩
  have h9 : u * frob3 u = (u ^ 3) ^ 3 := by
    rw [frob3_eq_pow8]; ring
  rw [h9] at h
  have hcube : (v * w ^ 3) ^ 3 = lam * lam ^ 4 := by
    calc (v * w ^ 3) ^ 3 = v ^ 3 * (w ^ 3) ^ 3 := by ring
      _ = (lam * (u ^ 3) ^ 3 * lam ^ 4) * (w ^ 3) ^ 3 := by rw [h]
      _ = (lam * lam ^ 4) * ((u * w) ^ 3) ^ 3 := by ring
      _ = lam * lam ^ 4 := by rw [hw, one_pow, one_pow, mul_one]
  exact not_cube5 (v * w ^ 3) hcube

lemma lam_not_cube2 (u v : F16) (hu : u ≠ 0) (h : v ^ 3 = lam * (u * frob3 u) * (lam ^ 4) ^ 4) : False := by
  rcases f16_inv u hu with ⟨w0, w1, w2, w3, hw⟩
  let w : F16 := ⟨⟨w0⟩, ⟨w1⟩, ⟨w2⟩, ⟨w3⟩⟩
  have h9 : u * frob3 u = (u ^ 3) ^ 3 := by
    rw [frob3_eq_pow8]; ring
  rw [h9] at h
  have hcube : (v * w ^ 3) ^ 3 = lam * (lam ^ 4) ^ 4 := by
    calc (v * w ^ 3) ^ 3 = v ^ 3 * (w ^ 3) ^ 3 := by ring
      _ = (lam * (u ^ 3) ^ 3 * (lam ^ 4) ^ 4) * (w ^ 3) ^ 3 := by rw [h]
      _ = (lam * (lam ^ 4) ^ 4) * ((u * w) ^ 3) ^ 3 := by ring
      _ = lam * (lam ^ 4) ^ 4 := by rw [hw, one_pow, one_pow, mul_one]
  exact not_cube2 (v * w ^ 3) hcube

structure R where
  a : F16
  b : F16
  c : F16
  d : F16
  deriving DecidableEq

lemma R.ext {x y : R} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) (hd : x.d = y.d) :
    x = y := by
  cases x; cases y; subst ha hb hc hd; rfl

def rZero : R := ⟨0, 0, 0, 0⟩
def rOne : R := ⟨1, 0, 0, 0⟩
def rAdd (x y : R) : R := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
def rNeg (x : R) : R := ⟨-x.a, -x.b, -x.c, -x.d⟩
def rMul (x y : R) : R :=
  ⟨x.a * y.a,
   x.a * y.b + x.b * frob y.a,
   x.a * y.c + x.c * frob3 y.a,
   x.a * y.d + x.d * frob2 y.a + x.b * frob y.b + lam * x.c * frob3 y.c⟩

instance : Zero R := ⟨rZero⟩
instance : One R := ⟨rOne⟩
instance : Add R := ⟨rAdd⟩
instance : Neg R := ⟨rNeg⟩
instance : Mul R := ⟨rMul⟩

lemma r_mul_def (x y : R) : x * y = rMul x y := rfl
lemma r_add_def (x y : R) : x + y = rAdd x y := rfl
lemma r_neg_def (x : R) : -x = rNeg x := rfl
lemma r_zero_def : (0 : R) = rZero := rfl
lemma r_one_def : (1 : R) = rOne := rfl

instance : Ring R where
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec
  add_assoc x y z := by
    simp only [r_add_def]
    apply R.ext <;> simp [rAdd] <;> ring
  zero_add x := by
    simp only [r_add_def, r_zero_def]
    apply R.ext <;> simp [rAdd, rZero]
  add_zero x := by
    simp only [r_add_def, r_zero_def]
    apply R.ext <;> simp [rAdd, rZero]
  neg_add_cancel x := by
    simp only [r_add_def, r_neg_def, r_zero_def]
    apply R.ext <;> simp [rAdd, rNeg, rZero]
  add_comm x y := by
    simp only [r_add_def]
    apply R.ext <;> simp [rAdd] <;> ring
  left_distrib x y z := by
    simp only [r_add_def, r_mul_def]
    apply R.ext <;> simp [rAdd, rMul, frob_add, frob2_add, frob3_add] <;> ring
  right_distrib x y z := by
    simp only [r_add_def, r_mul_def]
    apply R.ext <;> simp [rAdd, rMul, frob_add, frob2_add, frob3_add] <;> ring
  zero_mul x := by
    simp only [r_mul_def, r_zero_def]
    apply R.ext <;> simp [rMul, rZero]
  mul_zero x := by
    simp only [r_mul_def, r_zero_def]
    apply R.ext <;> simp [rMul, rZero, frob_zero, frob2_zero, frob3_zero]
  mul_assoc x y z := by
    simp only [r_mul_def]
    apply R.ext <;> simp [rMul, frob_add, frob_mul, frob2_add, frob2_mul, frob3_add, frob3_mul,
      frob_frob, frob_frob2, frob_frob3, frob2_frob, frob2_frob2, frob3_frob, frob3_frob3] <;>
      ring
  one_mul x := by
    simp only [r_mul_def, r_one_def]
    apply R.ext <;> simp [rMul, rOne]
  mul_one x := by
    simp only [r_mul_def, r_one_def]
    apply R.ext <;> simp [rMul, rOne, frob_zero, frob2_zero, frob3_zero, frob_one, frob2_one, frob3_one]

def antiFun (x : R) : R := ⟨frob x.a, lam3 * frob2 x.c, x.b, lam * frob3 x.d⟩

lemma lam_pow3_val : lam3 = ⟨0, 0, 0, 1⟩ := by
  unfold lam3 lam; decide
lemma lam_pow12_val : lam ^ 12 = ⟨1, 1, 1, 1⟩ := by
  unfold lam; decide
lemma lam_pow14_val : lam ^ 14 = ⟨1, 0, 0, 1⟩ := by
  unfold lam; decide
lemma anti_lam : lam * frob3 lam = lam3 * frob lam3 := by
  rw [lam_pow3_val, frob3_eq_pow8, frob_eq_pow2]; unfold lam; decide
lemma hc1_inv : frob2 (lam ^ 12) * frob2 lam3 = 1 := by
  rw [lam_pow12_val, lam_pow3_val, frob2_eq_pow4]; decide
lemma hd1_inv : frob (lam ^ 14) * frob lam = 1 := by
  rw [lam_pow14_val, frob_eq_pow2]; unfold lam; decide
lemma hc2_rinv : lam3 * lam ^ 12 = 1 := by
  rw [lam_pow3_val, lam_pow12_val]; decide
lemma hd2_rinv : lam * lam ^ 14 = 1 := by
  rw [lam_pow14_val]; unfold lam; decide

def antiEquiv : R ≃+* Rᵐᵒᵖ where
  toFun x := MulOpposite.op (antiFun x)
  invFun y :=
    let z := MulOpposite.unop y
    ⟨frob3 z.a, z.c, frob2 (lam ^ 12 * z.b), frob (lam ^ 14 * z.d)⟩
  left_inv x := by
    apply R.ext <;>
      simp only [antiFun, MulOpposite.unop_op, frob_mul, frob2_mul, frob3_mul,
        frob3_frob, frob_frob3, frob2_frob2]
    · rw [← mul_assoc, hc1_inv, one_mul]
    · rw [← mul_assoc, hd1_inv, one_mul]
  right_inv y := by
    apply MulOpposite.unop_injective
    apply R.ext <;>
      simp only [antiFun, MulOpposite.unop_op, frob_mul, frob2_mul, frob3_mul,
        frob3_frob, frob_frob3, frob2_frob2]
    · rw [← mul_assoc, hc2_rinv, one_mul]
    · rw [← mul_assoc, hd2_rinv, one_mul]
  map_mul' x y := by
    apply MulOpposite.unop_injective
    simp only [MulOpposite.unop_op, MulOpposite.unop_mul]
    change antiFun (rMul x y) = rMul (antiFun y) (antiFun x)
    apply R.ext <;> simp only [antiFun, rMul, frob_add, frob_mul, frob2_add, frob2_mul,
      frob3_add, frob3_mul, frob_frob, frob_frob2, frob_frob3, frob2_frob, frob2_frob2,
      frob2_frob3, frob3_frob, frob3_frob2, frob3_frob3]
    · ring
    · ring
    · ring
    · simp only [mul_add]
      rw [mul_assoc (frob3 lam), ← mul_assoc lam (frob3 lam), anti_lam]
      ring
  map_add' x y := by
    apply MulOpposite.unop_injective
    simp only [MulOpposite.unop_op, MulOpposite.unop_add]
    change antiFun (rAdd x y) = rAdd (antiFun x) (antiFun y)
    apply R.ext <;> simp [antiFun, rAdd, frob_add, frob2_add, frob3_add, mul_add]

lemma r_pow3_eq_zero_iff (r : R) : r ^ 3 = 0 ↔ r.a = 0 := by
  have ha : (r ^ 3).a = r.a ^ 3 := by
    simp [pow_succ, pow_zero, r_mul_def, r_one_def, rMul, rOne]
  constructor
  · intro h
    rw [h] at ha
    exact cube_zero r.a ha.symm
  · intro h
    have h0 : r = ⟨0, r.b, r.c, r.d⟩ := by apply R.ext <;> simp [h]
    rw [h0]
    apply R.ext <;> simp [pow_succ, pow_zero, r_mul_def, r_one_def, r_zero_def, rMul, rOne, rZero,
      frob_zero, frob2_zero, frob3_zero]

lemma no_involution :
    ¬ ∃ f : R ≃+* Rᵐᵒᵖ, Function.Involutive (fun x : R => MulOpposite.unop (f x)) := by
  rintro ⟨f, hf⟩
  let g : R → R := fun x => MulOpposite.unop (f x)
  have hg_mul : ∀ x y : R, g (x * y) = g y * g x := by
    intro x y; simp [g]
  have hg_add : ∀ x y : R, g (x + y) = g x + g y := by
    intro x y; simp [g]
  have hg_zero : g 0 = 0 := by simp [g]
  have hg_one : g 1 = 1 := by simp [g]
  have hg_inv : ∀ x : R, g (g x) = x := hf
  have hg_a_zero : ∀ x : R, x.a = 0 → (g x).a = 0 := by
    intro x hx
    have h3 : x ^ 3 = 0 := (r_pow3_eq_zero_iff x).mpr hx
    have hg3 : (g x) ^ 3 = 0 := by
      calc (g x) ^ 3 = g x * g x * g x := by simp [pow_succ, pow_zero]
        _ = g (x * (x * x)) := by rw [← hg_mul, ← hg_mul]
        _ = g (x ^ 3) := by simp [pow_succ, pow_zero, mul_assoc]
        _ = g 0 := by rw [h3]
        _ = 0 := hg_zero
    exact (r_pow3_eq_zero_iff (g x)).mp hg3
  let α : F16 →+* F16 :=
    { toFun := fun a => (g ⟨a, 0, 0, 0⟩).a
      map_one' := by
        change (g rOne).a = 1
        rw [← r_one_def, hg_one]; rfl
      map_mul' := fun x y => by
        have hm : (⟨x * y, 0, 0, 0⟩ : R) = ⟨x, 0, 0, 0⟩ * ⟨y, 0, 0, 0⟩ := by
          apply R.ext <;> simp [r_mul_def, rMul, frob_zero, frob3_zero]
        rw [hm, hg_mul]
        change (g ⟨y, 0, 0, 0⟩).a * (g ⟨x, 0, 0, 0⟩).a =
          (g ⟨x, 0, 0, 0⟩).a * (g ⟨y, 0, 0, 0⟩).a
        exact mul_comm _ _
      map_zero' := by
        change (g rZero).a = 0
        rw [← r_zero_def, hg_zero]; rfl
      map_add' := fun x y => by
        have ha : (⟨x + y, 0, 0, 0⟩ : R) = ⟨x, 0, 0, 0⟩ + ⟨y, 0, 0, 0⟩ := by
          apply R.ext <;> simp [r_add_def, rAdd]
        rw [ha, hg_add]
        rfl }
  have hroot : α lam ^ 4 + α lam + 1 = 0 := by
    rw [← map_pow, ← map_one α, ← map_add, ← map_add, lam_poly, map_zero]
  have hα_inv : α (α lam) = lam := by
    let j : R := ⟨0, (g ⟨lam, 0, 0, 0⟩).b, (g ⟨lam, 0, 0, 0⟩).c, (g ⟨lam, 0, 0, 0⟩).d⟩
    have hj : g ⟨lam, 0, 0, 0⟩ = ⟨α lam, 0, 0, 0⟩ + j := by
      apply R.ext <;> simp [α, j, r_add_def, rAdd]
    have hj0 : (g j).a = 0 := hg_a_zero j rfl
    have hinv := congrArg R.a (hg_inv ⟨lam, 0, 0, 0⟩)
    rw [hj, hg_add] at hinv
    change α (α lam) + (g j).a = lam at hinv
    rw [hj0, add_zero] at hinv
    exact hinv
  let rx : R := ⟨0, 1, 0, 0⟩
  let ry : R := ⟨0, 0, 1, 0⟩
  let rz : R := ⟨0, 0, 0, 1⟩
  have hrx_a : (g rx).a = 0 := hg_a_zero rx rfl
  have hry_a : (g ry).a = 0 := hg_a_zero ry rfl
  let u1 : F16 := (g rx).b
  let u2 : F16 := (g rx).c
  let v1 : F16 := (g ry).b
  let v2 : F16 := (g ry).c
  have hux : rx * ⟨lam, 0, 0, 0⟩ = ⟨frob lam, 0, 0, 0⟩ * rx := by
    apply R.ext <;> simp [rx, r_mul_def, rMul, frob_zero, frob2_zero, frob3_zero]
  have hgx := congrArg (fun q : R => q.b) (congrArg g hux)
  rw [hg_mul, hg_mul] at hgx
  have hgx' : α lam * u1 = u1 * frob (α (frob lam)) := by
    simpa [r_mul_def, rMul, hrx_a, frob_zero, α, u1] using hgx
  have hu1_eq : u1 * α lam = u1 * α lam ^ 4 := by
    have h1 : α (frob lam) = α lam ^ 2 := by
      rw [frob_eq_pow2, map_pow]
    have h2 : frob (α lam ^ 2) = α lam ^ 4 := by
      rw [frob_eq_pow2]; ring
    rw [h1, h2] at hgx'
    rw [mul_comm] at hgx'
    exact hgx'
  have hu1 : u1 = 0 := lam_cancel (α lam) u1 hroot hu1_eq
  have huy : ry * ⟨lam, 0, 0, 0⟩ = ⟨frob3 lam, 0, 0, 0⟩ * ry := by
    apply R.ext <;> simp [ry, r_mul_def, rMul, frob_zero, frob2_zero, frob3_zero]
  have hgy := congrArg (fun q : R => q.c) (congrArg g huy)
  rw [hg_mul, hg_mul] at hgy
  have hgy' : α lam * v2 = v2 * frob3 (α (frob3 lam)) := by
    simpa [r_mul_def, rMul, hry_a, frob3_zero, α, v2] using hgy
  have hv2_eq : v2 * α lam = v2 * α lam ^ 4 := by
    have h1 : α (frob3 lam) = α lam ^ 8 := by
      rw [frob3_eq_pow8, map_pow]
    have h2 : frob3 (α lam ^ 8) = α lam ^ 4 := pow64_eq4 (α lam)
    rw [h1, h2] at hgy'
    rw [mul_comm] at hgy'
    exact hgy'
  have hv2 : v2 = 0 := lam_cancel (α lam) v2 hroot hv2_eq
  have hrz_eq : rz = rx * rx := by
    apply R.ext <;> simp [rx, rz, r_mul_def, rMul, frob_zero, frob2_zero, frob3_zero, frob_one]
  have hgz : g rz = ⟨0, 0, 0, lam * (u2 * frob3 u2)⟩ := by
    rw [hrz_eq, hg_mul]
    apply R.ext <;> simp [r_mul_def, rMul, hrx_a, show (g rx).b = 0 from hu1, u2,
      frob_zero, frob2_zero, frob3_zero]
    ring
  have hu2 : u2 ≠ 0 := by
    intro hu0
    have hgz0 : g rz = 0 := by
      rw [hgz, hu0, frob3_zero]
      apply R.ext <;> simp [r_zero_def, rZero]
    have hinvz := hg_inv rz
    rw [hgz0, hg_zero] at hinvz
    have : (1 : F16) = 0 := congrArg R.d hinvz.symm
    exact absurd this (by decide)
  have hyy : ry * ry = ⟨lam, 0, 0, 0⟩ * rz := by
    apply R.ext <;> simp [ry, rz, r_mul_def, rMul, frob_zero, frob2_zero, frob3_zero, frob3_one]
  have hgyy := congrArg (fun q : R => q.d) (congrArg g hyy)
  rw [hg_mul, hg_mul, hgz] at hgyy
  have hd_eq : v1 * frob v1 = lam * (u2 * frob3 u2) * frob2 (α lam) := by
    simpa [r_mul_def, rMul, hry_a, show (g ry).c = 0 from hv2, v1, α,
      frob_zero, frob2_zero, frob3_zero] using hgyy
  have hd_pow : v1 ^ 3 = lam * (u2 * frob3 u2) * α lam ^ 4 := by
    have hv : v1 * frob v1 = v1 ^ 3 := by rw [frob_eq_pow2]; ring
    rw [← hv, ← frob2_eq_pow4, hd_eq]
  rcases lam_roots_inv (α lam) hroot with (h | h) | ⟨h, hne⟩ | ⟨h, hne⟩
  · rw [h] at hd_pow
    exact lam_not_cube5 u2 v1 hu2 hd_pow
  · rw [h] at hd_pow
    exact lam_not_cube2 u2 v1 hu2 hd_pow
  · have h2 : α (α lam) = (lam ^ 2) ^ 2 := by
      rw [h, map_pow, h]
    rw [hα_inv] at h2
    exact hne h2.symm
  · have h8 : α (α lam) = (lam ^ 8) ^ 8 := by
      rw [h, map_pow, h]
    rw [hα_inv] at h8
    exact hne h8.symm

theorem solution_body :
    ∃ (R0 : Type) (s : Ring R0),
      letI := s
      Nonempty (R0 ≃+* R0ᵐᵒᵖ) ∧
        ¬ ∃ f : R0 ≃+* R0ᵐᵒᵖ,
          Function.Involutive (fun x : R0 => MulOpposite.unop (f x)) :=
  ⟨R, inferInstance, ⟨antiEquiv⟩, no_involution⟩

end OMA.P_mo_385780

theorem OMA.solution : type_of% @OMA.S_mo_385780.main :=
  OMA.P_mo_385780.solution_body
