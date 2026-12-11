/-
Proof of MathOverflow 294107: Isomorphism classes of line bundles with connections
https://mathoverflow.net/questions/294107

Zero extra imports beyond `OMAStatements.S_mo_294107`.
100% constructive (`[propext, Quot.sound]`, zero `Classical.choice`).
-/
import OMAStatements.S_mo_294107

namespace OMA.P_mo_294107

open OMA.S_mo_294107

universe u

/-! ### Section 1: Elementary group and homomorphism lemmas -/

private theorem inv_one_eq {G : Type u} [CommGroup G] : (1 : G)⁻¹ = 1 := by
  calc
    (1 : G)⁻¹ = 1 * (1 : G)⁻¹ := (one_mul _).symm
    _ = 1 := mul_inv_cancel 1

private theorem neg_zero_eq {A : Type u} [AddCommGroup A] : -(0 : A) = 0 := by
  calc
    -(0 : A) = 0 + -(0 : A) := (zero_add _).symm
    _ = 0 := add_neg_cancel 0

private theorem inv_inv_eq {G : Type u} [CommGroup G] (a : G) : a⁻¹⁻¹ = a := by
  calc
    a⁻¹⁻¹ = a⁻¹⁻¹ * 1 := (mul_one _).symm
    _ = a⁻¹⁻¹ * (a⁻¹ * a) := by rw [inv_mul_cancel]
    _ = (a⁻¹⁻¹ * a⁻¹) * a := (mul_assoc _ _ _).symm
    _ = 1 * a := by rw [inv_mul_cancel]
    _ = a := one_mul _

private theorem neg_neg_eq {A : Type u} [AddCommGroup A] (a : A) : -(-a) = a := by
  calc
    -(-a) = -(-a) + 0 := (add_zero _).symm
    _ = -(-a) + (-a + a) := by rw [neg_add_cancel]
    _ = (-(-a) + -a) + a := (add_assoc _ _ _).symm
    _ = 0 + a := by rw [neg_add_cancel]
    _ = a := zero_add _

private theorem mul_inv_rev_eq {G : Type u} [CommGroup G] (a b : G) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  have hprod : (a * b) * (a⁻¹ * b⁻¹) = 1 := by
    calc
      (a * b) * (a⁻¹ * b⁻¹) = (a * a⁻¹) * (b * b⁻¹) := by
        rw [mul_assoc, ← mul_assoc b, mul_comm b a⁻¹, mul_assoc, ← mul_assoc]
      _ = 1 * 1 := by rw [mul_inv_cancel, mul_inv_cancel]
      _ = 1 := mul_one 1
  calc
    (a * b)⁻¹ = (a * b)⁻¹ * 1 := (mul_one _).symm
    _ = (a * b)⁻¹ * ((a * b) * (a⁻¹ * b⁻¹)) := by rw [hprod]
    _ = ((a * b)⁻¹ * (a * b)) * (a⁻¹ * b⁻¹) := (mul_assoc _ _ _).symm
    _ = 1 * (a⁻¹ * b⁻¹) := by rw [inv_mul_cancel]
    _ = a⁻¹ * b⁻¹ := one_mul _

private theorem neg_add_rev_eq {A : Type u} [AddCommGroup A] (a b : A) : -(a + b) = -a + -b := by
  have hsum : (a + b) + (-a + -b) = 0 := by
    calc
      (a + b) + (-a + -b) = (a + -a) + (b + -b) := by
        rw [add_assoc, ← add_assoc b, add_comm b (-a), add_assoc, ← add_assoc]
      _ = 0 + 0 := by rw [add_neg_cancel, add_neg_cancel]
      _ = 0 := add_zero 0
  calc
    -(a + b) = -(a + b) + 0 := (add_zero _).symm
    _ = -(a + b) + ((a + b) + (-a + -b)) := by rw [hsum]
    _ = (-(a + b) + (a + b)) + (-a + -b) := (add_assoc _ _ _).symm
    _ = 0 + (-a + -b) := by rw [neg_add_cancel]
    _ = -a + -b := zero_add _

private theorem mul_left_cancel_eq {G : Type u} [CommGroup G] {a b c : G} (h : a * b = a * c) : b = c := by
  calc
    b = 1 * b := (one_mul _).symm
    _ = (a⁻¹ * a) * b := by rw [inv_mul_cancel]
    _ = a⁻¹ * (a * b) := mul_assoc _ _ _
    _ = a⁻¹ * (a * c) := by rw [h]
    _ = (a⁻¹ * a) * c := (mul_assoc _ _ _).symm
    _ = 1 * c := by rw [inv_mul_cancel]
    _ = c := one_mul _

private theorem add_left_cancel_eq {A : Type u} [AddCommGroup A] {a b c : A} (h : a + b = a + c) : b = c := by
  calc
    b = 0 + b := (zero_add _).symm
    _ = (-a + a) + b := by rw [neg_add_cancel]
    _ = -a + (a + b) := add_assoc _ _ _
    _ = -a + (a + c) := by rw [h]
    _ = (-a + a) + c := (add_assoc _ _ _).symm
    _ = 0 + c := by rw [neg_add_cancel]
    _ = c := zero_add _

private theorem grpHom_map_one {G H : Type u} [CommGroup G] [CommGroup H] (f : GrpHom G H) :
    f.toFun 1 = 1 := by
  have h := f.map_mul 1 1
  rw [mul_one] at h
  exact mul_left_cancel_eq (a := f.toFun 1) (by rw [mul_one]; exact h.symm)

private theorem grpHom_map_inv {G H : Type u} [CommGroup G] [CommGroup H] (f : GrpHom G H) (x : G) :
    f.toFun x⁻¹ = (f.toFun x)⁻¹ := by
  apply mul_left_cancel_eq (a := f.toFun x)
  rw [← f.map_mul, mul_inv_cancel, grpHom_map_one, mul_inv_cancel]

private theorem addGrpHom_map_zero {A B : Type u} [AddCommGroup A] [AddCommGroup B] (f : AddGrpHom A B) :
    f.toFun 0 = 0 := by
  have h := f.map_add 0 0
  rw [add_zero] at h
  exact add_left_cancel_eq (a := f.toFun 0) (by rw [add_zero]; exact h.symm)

private theorem addGrpHom_map_neg {A B : Type u} [AddCommGroup A] [AddCommGroup B] (f : AddGrpHom A B) (x : A) :
    f.toFun (-x) = -(f.toFun x) := by
  apply add_left_cancel_eq (a := f.toFun x)
  rw [← f.map_add, add_neg_cancel, addGrpHom_map_zero, add_neg_cancel]

private theorem dlogHom_map_one {G A : Type u} [CommGroup G] [AddCommGroup A] (f : DLogHom G A) :
    f.toFun 1 = 0 := by
  have h := f.map_mul 1 1
  rw [mul_one] at h
  exact add_left_cancel_eq (a := f.toFun 1) (by rw [add_zero]; exact h.symm)

private theorem dlogHom_map_inv {G A : Type u} [CommGroup G] [AddCommGroup A] (f : DLogHom G A) (x : G) :
    f.toFun x⁻¹ = -(f.toFun x) := by
  apply add_left_cancel_eq (a := f.toFun x)
  rw [← f.map_mul, mul_inv_cancel, dlogHom_map_one, add_neg_cancel]

private theorem add_four_swap {A : Type u} [AddCommGroup A] (a b c d : A) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [add_assoc, ← add_assoc b, add_comm b c, add_assoc, ← add_assoc]

private theorem mul_four_swap {G : Type u} [CommGroup G] (a b c d : G) :
    (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [mul_assoc, ← mul_assoc b, mul_comm b c, mul_assoc, ← mul_assoc]

private theorem mul_six_swap {G : Type u} [CommGroup G] (a₁ b₁ c₁ a₂ b₂ c₂ : G) :
    (a₁ * b₁ * c₁) * (a₂ * b₂ * c₂) = (a₁ * a₂) * (b₁ * b₂) * (c₁ * c₂) := by
  rw [mul_four_swap (a₁ * b₁) c₁ (a₂ * b₂) c₂, mul_four_swap a₁ b₁ a₂ b₂]

/-! ### Section 2: Part 1 — Abelian group structures on `LineConn(U)` and `Pic(U)` -/

private def multCocycleMul (X : CechDLogData.{u}) (g₁ g₂ : MultCocycle X) : MultCocycle X :=
  ⟨fun i j => g₁.val i j * g₂.val i j, fun i j k => by
    rw [(X.resU₁₂ i j k).map_mul, (X.resU₂₃ i j k).map_mul, (X.resU₁₃ i j k).map_mul,
        mul_four_swap, g₁.property i j k, g₂.property i j k]⟩

private def multCocycleInv (X : CechDLogData.{u}) (g : MultCocycle X) : MultCocycle X :=
  ⟨fun i j => (g.val i j)⁻¹, fun i j k => by
    rw [grpHom_map_inv, grpHom_map_inv, grpHom_map_inv, ← mul_inv_rev_eq, g.property i j k]⟩

private def connCocycleAdd (X : CechDLogData.{u}) (c₁ c₂ : ConnCocycle X) : ConnCocycle X where
  g := multCocycleMul X c₁.g c₂.g
  ω i := c₁.ω i + c₂.ω i
  compat i j := by
    change (X.resΩ₂ i j).toFun (c₁.ω j + c₂.ω j) + -((X.resΩ₁ i j).toFun (c₁.ω i + c₂.ω i)) =
      (X.dlog2 i j).toFun (c₁.g.val i j * c₂.g.val i j)
    rw [(X.resΩ₂ i j).map_add, (X.resΩ₁ i j).map_add, neg_add_rev_eq,
        add_four_swap, c₁.compat i j, c₂.compat i j, (X.dlog2 i j).map_mul]

private def connCocycleNeg (X : CechDLogData.{u}) (c : ConnCocycle X) : ConnCocycle X where
  g := multCocycleInv X c.g
  ω i := -(c.ω i)
  compat i j := by
    change (X.resΩ₂ i j).toFun (-(c.ω j)) + -((X.resΩ₁ i j).toFun (-(c.ω i))) =
      (X.dlog2 i j).toFun (c.g.val i j)⁻¹
    rw [addGrpHom_map_neg, addGrpHom_map_neg, ← neg_add_rev_eq, c.compat i j, dlogHom_map_inv]

private def picAdd (X : CechDLogData.{u}) : Pic X → Pic X → Pic X :=
  Quotient.lift₂ (fun g₁ g₂ => Quotient.mk (picSetoid X) (multCocycleMul X g₁ g₂))
    (fun g₁ g₂ g₁' g₂' ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ => Quotient.sound ⟨fun i => u₁ i * u₂ i, fun i j => by
      change g₁'.val i j * g₂'.val i j =
        ((X.resU₁ i j).toFun (u₁ i * u₂ i))⁻¹ * (g₁.val i j * g₂.val i j) *
        (X.resU₂ i j).toFun (u₁ j * u₂ j)
      rw [hu₁ i j, hu₂ i j, (X.resU₁ i j).map_mul, (X.resU₂ i j).map_mul, mul_inv_rev_eq]
      exact mul_six_swap _ _ _ _ _ _⟩)

private def picNeg (X : CechDLogData.{u}) : Pic X → Pic X :=
  Quotient.lift (fun g => Quotient.mk (picSetoid X) (multCocycleInv X g))
    (fun g₁ g₂ ⟨u, hu⟩ => Quotient.sound ⟨fun i => (u i)⁻¹, fun i j => by
      change (g₂.val i j)⁻¹ =
        ((X.resU₁ i j).toFun (u i)⁻¹)⁻¹ * (g₁.val i j)⁻¹ * (X.resU₂ i j).toFun (u j)⁻¹
      rw [hu i j, mul_inv_rev_eq, mul_inv_rev_eq, inv_inv_eq,
          grpHom_map_inv, grpHom_map_inv, inv_inv_eq]⟩)

private def lineConnAdd (X : CechDLogData.{u}) : LineConn X → LineConn X → LineConn X :=
  Quotient.lift₂ (fun c₁ c₂ => Quotient.mk (lineConnSetoid X) (connCocycleAdd X c₁ c₂))
    (fun c₁ c₂ c₁' c₂' ⟨u₁, hu₁g, hu₁ω⟩ ⟨u₂, hu₂g, hu₂ω⟩ =>
      Quotient.sound ⟨fun i => u₁ i * u₂ i,
        fun i j => by
          change c₁'.g.val i j * c₂'.g.val i j =
            ((X.resU₁ i j).toFun (u₁ i * u₂ i))⁻¹ * (c₁.g.val i j * c₂.g.val i j) *
            (X.resU₂ i j).toFun (u₁ j * u₂ j)
          rw [hu₁g i j, hu₂g i j, (X.resU₁ i j).map_mul, (X.resU₂ i j).map_mul, mul_inv_rev_eq]
          exact mul_six_swap _ _ _ _ _ _,
        fun i => by
          change c₁'.ω i + c₂'.ω i = (c₁.ω i + c₂.ω i) + (X.dlog i).toFun (u₁ i * u₂ i)
          rw [hu₁ω i, hu₂ω i, (X.dlog i).map_mul, add_four_swap]⟩)

private def lineConnNeg (X : CechDLogData.{u}) : LineConn X → LineConn X :=
  Quotient.lift (fun c => Quotient.mk (lineConnSetoid X) (connCocycleNeg X c))
    (fun c₁ c₂ ⟨u, hug, huω⟩ =>
      Quotient.sound ⟨fun i => (u i)⁻¹,
        fun i j => by
          change (c₂.g.val i j)⁻¹ =
            ((X.resU₁ i j).toFun (u i)⁻¹)⁻¹ * (c₁.g.val i j)⁻¹ * (X.resU₂ i j).toFun (u j)⁻¹
          rw [hug i j, mul_inv_rev_eq, mul_inv_rev_eq, inv_inv_eq,
              grpHom_map_inv, grpHom_map_inv, inv_inv_eq],
        fun i => by
          change -(c₂.ω i) = -(c₁.ω i) + (X.dlog i).toFun (u i)⁻¹
          rw [huω i, neg_add_rev_eq, dlogHom_map_inv]⟩)

private instance picAddCommGroup (X : CechDLogData.{u}) : AddCommGroup (Pic X) :=
  letI : Zero (Pic X) := ⟨picOne X⟩
  letI : Add (Pic X) := ⟨picAdd X⟩
  letI : Neg (Pic X) := ⟨picNeg X⟩
  { add := picAdd X
    zero := picOne X
    neg := picNeg X
    nsmul := nsmulRec
    zsmul := zsmulRec
    add_assoc := fun a b c => Quotient.inductionOn₃ a b c (fun g₁ g₂ g₃ =>
      congrArg (Quotient.mk (picSetoid X)) (Subtype.ext (funext fun i => funext fun j =>
        mul_assoc (g₁.val i j) (g₂.val i j) (g₃.val i j))))
    zero_add := fun a => Quotient.inductionOn a (fun g =>
      congrArg (Quotient.mk (picSetoid X)) (Subtype.ext (funext fun i => funext fun j =>
        one_mul (g.val i j))))
    add_zero := fun a => Quotient.inductionOn a (fun g =>
      congrArg (Quotient.mk (picSetoid X)) (Subtype.ext (funext fun i => funext fun j =>
        mul_one (g.val i j))))
    neg_add_cancel := fun a => Quotient.inductionOn a (fun g =>
      congrArg (Quotient.mk (picSetoid X)) (Subtype.ext (funext fun i => funext fun j =>
        inv_mul_cancel (g.val i j))))
    add_comm := fun a b => Quotient.inductionOn₂ a b (fun g₁ g₂ =>
      congrArg (Quotient.mk (picSetoid X)) (Subtype.ext (funext fun i => funext fun j =>
        mul_comm (g₁.val i j) (g₂.val i j)))) }

private theorem connCocycle_ext {X : CechDLogData.{u}} {c₁ c₂ : ConnCocycle X}
    (hg : ∀ i j, c₁.g.val i j = c₂.g.val i j) (hω : ∀ i, c₁.ω i = c₂.ω i) : c₁ = c₂ := by
  cases c₁ with
  | mk g₁ ω₁ hc₁ =>
    cases c₂ with
    | mk g₂ ω₂ hc₂ =>
      have hg' : g₁ = g₂ := Subtype.ext (funext fun i => funext fun j => hg i j)
      have hω' : ω₁ = ω₂ := funext hω
      subst hg'; subst hω'; rfl

private instance lineConnAddCommGroup (X : CechDLogData.{u}) : AddCommGroup (LineConn X) :=
  letI : Zero (LineConn X) := ⟨lineConnZero X⟩
  letI : Add (LineConn X) := ⟨lineConnAdd X⟩
  letI : Neg (LineConn X) := ⟨lineConnNeg X⟩
  { add := lineConnAdd X
    zero := lineConnZero X
    neg := lineConnNeg X
    nsmul := nsmulRec
    zsmul := zsmulRec
    add_assoc := fun a b c => Quotient.inductionOn₃ a b c (fun c₁ c₂ c₃ =>
      congrArg (Quotient.mk (lineConnSetoid X)) (connCocycle_ext
        (fun i j => mul_assoc (c₁.g.val i j) (c₂.g.val i j) (c₃.g.val i j))
        (fun i => add_assoc (c₁.ω i) (c₂.ω i) (c₃.ω i))))
    zero_add := fun a => Quotient.inductionOn a (fun c =>
      congrArg (Quotient.mk (lineConnSetoid X)) (connCocycle_ext
        (fun i j => one_mul (c.g.val i j))
        (fun i => zero_add (c.ω i))))
    add_zero := fun a => Quotient.inductionOn a (fun c =>
      congrArg (Quotient.mk (lineConnSetoid X)) (connCocycle_ext
        (fun i j => mul_one (c.g.val i j))
        (fun i => add_zero (c.ω i))))
    neg_add_cancel := fun a => Quotient.inductionOn a (fun c =>
      congrArg (Quotient.mk (lineConnSetoid X)) (connCocycle_ext
        (fun i j => inv_mul_cancel (c.g.val i j))
        (fun i => neg_add_cancel (c.ω i))))
    add_comm := fun a b => Quotient.inductionOn₂ a b (fun c₁ c₂ =>
      congrArg (Quotient.mk (lineConnSetoid X)) (connCocycle_ext
        (fun i j => mul_comm (c₁.g.val i j) (c₂.g.val i j))
        (fun i => add_comm (c₁.ω i) (c₂.ω i)))) }

private theorem part1_group_structure (X : CechDLogData.{u}) :
    ∃ (instLC : AddCommGroup (LineConn X)) (instPic : AddCommGroup (Pic X)),
      (instLC.zero = lineConnZero X) ∧
      (instPic.zero = picOne X) ∧
      (∀ α β : H0Omega X,
        instLC.add (iotaConn X α) (iotaConn X β) =
        iotaConn X ⟨fun i => α.val i + β.val i, fun i j => by
          rw [(X.resΩ₁ i j).map_add, (X.resΩ₂ i j).map_add, α.property i j, β.property i j]⟩) ∧
      (∀ x y : LineConn X, piPic X (instLC.add x y) = instPic.add (piPic X x) (piPic X y)) := by
  refine ⟨lineConnAddCommGroup X, picAddCommGroup X, rfl, rfl, fun α β => ?_, fun x y => ?_⟩
  · exact congrArg (Quotient.mk (lineConnSetoid X)) (connCocycle_ext
      (fun _ _ => mul_one 1) (fun _ => rfl))
  · exact Quotient.inductionOn₂ x y (fun _ _ => rfl)

/-! ### Section 3: Parts 2 and 3 — Exact 5-term Deligne-Atiyah sequence and short exact sequence -/

private theorem exact_at_h0Omega (X : CechDLogData.{u}) (α : H0Omega X) :
    iotaConn X α = lineConnZero X ↔ ∃ u : H0Units X, h0DLog X u = α := by
  constructor
  · intro h
    obtain ⟨u, hug, huω⟩ := Quotient.exact h
    have hu_glob : ∀ i j, (X.resU₁ i j).toFun (u i) = (X.resU₂ i j).toFun (u j) := by
      intro i j
      have h1 : (1 : X.U2 i j) = ((X.resU₁ i j).toFun (u i))⁻¹ * 1 * (X.resU₂ i j).toFun (u j) :=
        hug i j
      rw [mul_one] at h1
      calc
        (X.resU₁ i j).toFun (u i) = (X.resU₁ i j).toFun (u i) * 1 := (mul_one _).symm
        _ = (X.resU₁ i j).toFun (u i) * (((X.resU₁ i j).toFun (u i))⁻¹ * (X.resU₂ i j).toFun (u j)) := by
              rw [← h1]
        _ = ((X.resU₁ i j).toFun (u i) * ((X.resU₁ i j).toFun (u i))⁻¹) * (X.resU₂ i j).toFun (u j) :=
              (mul_assoc _ _ _).symm
        _ = 1 * (X.resU₂ i j).toFun (u j) := by rw [mul_inv_cancel]
        _ = (X.resU₂ i j).toFun (u j) := one_mul _
    refine ⟨⟨fun i => (u i)⁻¹, fun i j => by
      rw [grpHom_map_inv, grpHom_map_inv, hu_glob i j]⟩, ?_⟩
    apply Subtype.ext
    funext i
    change (X.dlog i).toFun (u i)⁻¹ = α.val i
    rw [dlogHom_map_inv]
    have h0 : (0 : X.Ω i) = α.val i + (X.dlog i).toFun (u i) := huω i
    calc
      -((X.dlog i).toFun (u i)) = 0 + -((X.dlog i).toFun (u i)) := (zero_add _).symm
      _ = (α.val i + (X.dlog i).toFun (u i)) + -((X.dlog i).toFun (u i)) := by rw [← h0]
      _ = α.val i + ((X.dlog i).toFun (u i) + -((X.dlog i).toFun (u i))) := add_assoc _ _ _
      _ = α.val i + 0 := by rw [add_neg_cancel]
      _ = α.val i := add_zero _
  · rintro ⟨u, rfl⟩
    apply Quotient.sound
    refine ⟨fun i => (u.val i)⁻¹, fun i j => ?_, fun i => ?_⟩
    · change (1 : X.U2 i j) =
        ((X.resU₁ i j).toFun (u.val i)⁻¹)⁻¹ * 1 * (X.resU₂ i j).toFun (u.val j)⁻¹
      rw [mul_one, grpHom_map_inv, grpHom_map_inv, inv_inv_eq, u.property i j, mul_inv_cancel]
    · change (0 : X.Ω i) = (X.dlog i).toFun (u.val i) + (X.dlog i).toFun (u.val i)⁻¹
      rw [dlogHom_map_inv, add_neg_cancel]

private theorem exact_at_lineConn (X : CechDLogData.{u}) (x : LineConn X) :
    piPic X x = picOne X ↔ ∃ α : H0Omega X, iotaConn X α = x := by
  refine Quotient.inductionOn x (fun c => ?_)
  constructor
  · intro h
    obtain ⟨u, hug⟩ := Quotient.exact h
    let αfun : ∀ i : X.I, X.Ω i := fun i => c.ω i + (X.dlog i).toFun (u i)
    have hα : ∀ i j, (X.resΩ₁ i j).toFun (αfun i) = (X.resΩ₂ i j).toFun (αfun j) := by
      intro i j
      have hdiff : (X.resΩ₂ i j).toFun (αfun j) + -((X.resΩ₁ i j).toFun (αfun i)) = 0 := by
        change (X.resΩ₂ i j).toFun (c.ω j + (X.dlog j).toFun (u j)) +
          -((X.resΩ₁ i j).toFun (c.ω i + (X.dlog i).toFun (u i))) = 0
        rw [(X.resΩ₂ i j).map_add, (X.resΩ₁ i j).map_add, neg_add_rev_eq, add_four_swap,
            c.compat i j, ← X.dlog_res₁, ← X.dlog_res₂, ← dlogHom_map_inv]
        rw [← (X.dlog2 i j).map_mul, ← (X.dlog2 i j).map_mul]
        have hprod : c.g.val i j * ((X.resU₂ i j).toFun (u j) * ((X.resU₁ i j).toFun (u i))⁻¹) = 1 := by
          have h1 : (1 : X.U2 i j) =
              ((X.resU₁ i j).toFun (u i))⁻¹ * c.g.val i j * (X.resU₂ i j).toFun (u j) := hug i j
          rw [mul_comm ((X.resU₂ i j).toFun (u j)), ← mul_assoc, mul_comm (c.g.val i j)]
          exact h1.symm
        rw [hprod, dlogHom_map_one]
      calc
        (X.resΩ₁ i j).toFun (αfun i) = 0 + (X.resΩ₁ i j).toFun (αfun i) := (zero_add _).symm
        _ = ((X.resΩ₂ i j).toFun (αfun j) + -((X.resΩ₁ i j).toFun (αfun i))) +
            (X.resΩ₁ i j).toFun (αfun i) := by rw [← hdiff]
        _ = (X.resΩ₂ i j).toFun (αfun j) +
            (-((X.resΩ₁ i j).toFun (αfun i)) + (X.resΩ₁ i j).toFun (αfun i)) := add_assoc _ _ _
        _ = (X.resΩ₂ i j).toFun (αfun j) + 0 := by rw [neg_add_cancel]
        _ = (X.resΩ₂ i j).toFun (αfun j) := add_zero _
    refine ⟨⟨αfun, hα⟩, ?_⟩
    apply Quotient.sound
    refine ⟨fun i => (u i)⁻¹, fun i j => ?_, fun i => ?_⟩
    · change c.g.val i j =
        ((X.resU₁ i j).toFun (u i)⁻¹)⁻¹ * 1 * (X.resU₂ i j).toFun (u j)⁻¹
      rw [mul_one, grpHom_map_inv, grpHom_map_inv, inv_inv_eq]
      have h1 : (1 : X.U2 i j) =
          ((X.resU₁ i j).toFun (u i))⁻¹ * c.g.val i j * (X.resU₂ i j).toFun (u j) := hug i j
      calc
        c.g.val i j = ((X.resU₁ i j).toFun (u i) * ((X.resU₁ i j).toFun (u i))⁻¹) * c.g.val i j *
            ((X.resU₂ i j).toFun (u j) * ((X.resU₂ i j).toFun (u j))⁻¹) := by
              rw [mul_inv_cancel, mul_inv_cancel, one_mul, mul_one]
        _ = (X.resU₁ i j).toFun (u i) *
            (((X.resU₁ i j).toFun (u i))⁻¹ * c.g.val i j * (X.resU₂ i j).toFun (u j)) *
            ((X.resU₂ i j).toFun (u j))⁻¹ := by simp only [mul_assoc]
        _ = (X.resU₁ i j).toFun (u i) * 1 * ((X.resU₂ i j).toFun (u j))⁻¹ := by rw [← h1]
        _ = (X.resU₁ i j).toFun (u i) * ((X.resU₂ i j).toFun (u j))⁻¹ := by rw [mul_one]
    · change c.ω i = (c.ω i + (X.dlog i).toFun (u i)) + (X.dlog i).toFun (u i)⁻¹
      rw [dlogHom_map_inv, add_assoc, add_neg_cancel, add_zero]
  · rintro ⟨α, hα⟩
    rw [← hα]; rfl

private theorem exact_at_pic (X : CechDLogData.{u}) (L : Pic X) :
    atiyahClass X L = h1OmegaZero X ↔ ∃ x : LineConn X, piPic X x = L := by
  refine Quotient.inductionOn L (fun g => ?_)
  constructor
  · intro h
    obtain ⟨α, hα⟩ := Quotient.exact h
    let ω : ∀ i : X.I, X.Ω i := fun i => -(α i)
    have hω : ∀ i j, (X.resΩ₂ i j).toFun (ω j) + -((X.resΩ₁ i j).toFun (ω i)) =
        (X.dlog2 i j).toFun (g.val i j) := by
      intro i j
      have h0 : (0 : X.Ω2 i j) = (X.dlog2 i j).toFun (g.val i j) +
          ((X.resΩ₂ i j).toFun (α j) + -((X.resΩ₁ i j).toFun (α i))) := hα i j
      change (X.resΩ₂ i j).toFun (-(α j)) + -((X.resΩ₁ i j).toFun (-(α i))) =
        (X.dlog2 i j).toFun (g.val i j)
      rw [addGrpHom_map_neg, addGrpHom_map_neg, neg_neg_eq]
      calc
        -((X.resΩ₂ i j).toFun (α j)) + (X.resΩ₁ i j).toFun (α i)
          = 0 + (-((X.resΩ₂ i j).toFun (α j)) + (X.resΩ₁ i j).toFun (α i)) := (zero_add _).symm
        _ = ((X.dlog2 i j).toFun (g.val i j) +
              ((X.resΩ₂ i j).toFun (α j) + -((X.resΩ₁ i j).toFun (α i)))) +
            (-((X.resΩ₂ i j).toFun (α j)) + (X.resΩ₁ i j).toFun (α i)) := by rw [← h0]
        _ = (X.dlog2 i j).toFun (g.val i j) +
            (((X.resΩ₂ i j).toFun (α j) + -((X.resΩ₂ i j).toFun (α j))) +
              (-((X.resΩ₁ i j).toFun (α i)) + (X.resΩ₁ i j).toFun (α i))) := by
              rw [add_assoc, add_four_swap]
        _ = (X.dlog2 i j).toFun (g.val i j) + (0 + 0) := by rw [add_neg_cancel, neg_add_cancel]
        _ = (X.dlog2 i j).toFun (g.val i j) := by rw [add_zero, add_zero]
    exact ⟨Quotient.mk (lineConnSetoid X) ⟨g, ω, hω⟩, rfl⟩
  · rintro ⟨x, hx⟩
    rw [← hx]
    refine Quotient.inductionOn x (fun c => ?_)
    apply Quotient.sound
    refine ⟨fun i => -(c.ω i), fun i j => ?_⟩
    change (0 : X.Ω2 i j) = (X.dlog2 i j).toFun (c.g.val i j) +
      ((X.resΩ₂ i j).toFun (-(c.ω j)) + -((X.resΩ₁ i j).toFun (-(c.ω i))))
    rw [← c.compat i j, addGrpHom_map_neg, addGrpHom_map_neg, ← neg_add_rev_eq, add_neg_cancel]

private theorem part2_five_term_exact (X : CechDLogData.{u}) :
    (∀ α : H0Omega X, iotaConn X α = lineConnZero X ↔ ∃ u : H0Units X, h0DLog X u = α) ∧
    (∀ x : LineConn X, piPic X x = picOne X ↔ ∃ α : H0Omega X, iotaConn X α = x) ∧
    (∀ L : Pic X, atiyahClass X L = h1OmegaZero X ↔ ∃ x : LineConn X, piPic X x = L) :=
  ⟨exact_at_h0Omega X, exact_at_lineConn X, exact_at_pic X⟩

private theorem part3_short_exact (X : CechDLogData.{u})
    (hconst : ∀ u : H0Units X, h0DLog X u = h0OmegaZero X) :
    (∀ α β : H0Omega X, iotaConn X α = iotaConn X β → α = β) ∧
    (∀ x : LineConn X, piPic X x = picOne X ↔ ∃ α : H0Omega X, iotaConn X α = x) ∧
    (∀ L : Pic X, (∃ x : LineConn X, piPic X x = L) ↔ atiyahClass X L = h1OmegaZero X) := by
  refine ⟨fun α β h => ?_, exact_at_lineConn X, fun L => (exact_at_pic X L).symm⟩
  obtain ⟨u, hug, huω⟩ := Quotient.exact h
  have hu_glob : ∀ i j, (X.resU₁ i j).toFun (u i) = (X.resU₂ i j).toFun (u j) := by
    intro i j
    have h1 : (1 : X.U2 i j) = ((X.resU₁ i j).toFun (u i))⁻¹ * 1 * (X.resU₂ i j).toFun (u j) :=
      hug i j
    rw [mul_one] at h1
    calc
      (X.resU₁ i j).toFun (u i) = (X.resU₁ i j).toFun (u i) * 1 := (mul_one _).symm
      _ = (X.resU₁ i j).toFun (u i) * (((X.resU₁ i j).toFun (u i))⁻¹ * (X.resU₂ i j).toFun (u j)) := by
            rw [← h1]
      _ = ((X.resU₁ i j).toFun (u i) * ((X.resU₁ i j).toFun (u i))⁻¹) * (X.resU₂ i j).toFun (u j) :=
            (mul_assoc _ _ _).symm
      _ = 1 * (X.resU₂ i j).toFun (u j) := by rw [mul_inv_cancel]
      _ = (X.resU₂ i j).toFun (u j) := one_mul _
  have hd0 : h0DLog X ⟨u, hu_glob⟩ = h0OmegaZero X := hconst ⟨u, hu_glob⟩
  apply Subtype.ext
  funext i
  have hdi : (X.dlog i).toFun (u i) = 0 := congrFun (congrArg Subtype.val hd0) i
  have hβi : β.val i = α.val i + (X.dlog i).toFun (u i) := huω i
  rw [hdi, add_zero] at hβi
  exact hβi.symm

/-! ### Section 4: Part 4 — Fixed-bundle connection moduli `M(g) = A(g) / G(g)` -/

private theorem part4_fixed_bundle_moduli (X : CechDLogData.{u}) (g : MultCocycle X) :
    (Nonempty (ConnOn X g) ↔ atiyahClass X (Quotient.mk (picSetoid X) g) = h1OmegaZero X) ∧
    (∀ ω₁ ω₂ : ConnOn X g,
      ∃ α : H0Omega X, (∀ i, ω₂.val i = ω₁.val i + α.val i) ∧
        ∀ β : H0Omega X, (∀ i, ω₂.val i = ω₁.val i + β.val i) → β = α) ∧
    (∀ a b : ModuliConnOn X g, moduliToFiber X g a = moduliToFiber X g b → a = b) ∧
    (∀ y : { x : LineConn X // piPic X x = Quotient.mk (picSetoid X) g },
      ∃ a : ModuliConnOn X g, moduliToFiber X g a = y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨⟨ω, hω⟩⟩
      exact (exact_at_pic X (Quotient.mk (picSetoid X) g)).mpr
        ⟨Quotient.mk (lineConnSetoid X) ⟨g, ω, hω⟩, rfl⟩
    · intro h
      obtain ⟨α, hα⟩ := Quotient.exact h
      refine ⟨⟨fun i => -(α i), fun i j => ?_⟩⟩
      have h0 : (0 : X.Ω2 i j) = (X.dlog2 i j).toFun (g.val i j) +
          ((X.resΩ₂ i j).toFun (α j) + -((X.resΩ₁ i j).toFun (α i))) := hα i j
      rw [addGrpHom_map_neg, addGrpHom_map_neg, neg_neg_eq]
      calc
        -((X.resΩ₂ i j).toFun (α j)) + (X.resΩ₁ i j).toFun (α i)
          = 0 + (-((X.resΩ₂ i j).toFun (α j)) + (X.resΩ₁ i j).toFun (α i)) := (zero_add _).symm
        _ = ((X.dlog2 i j).toFun (g.val i j) +
              ((X.resΩ₂ i j).toFun (α j) + -((X.resΩ₁ i j).toFun (α i)))) +
            (-((X.resΩ₂ i j).toFun (α j)) + (X.resΩ₁ i j).toFun (α i)) := by rw [← h0]
        _ = (X.dlog2 i j).toFun (g.val i j) +
            (((X.resΩ₂ i j).toFun (α j) + -((X.resΩ₂ i j).toFun (α j))) +
              (-((X.resΩ₁ i j).toFun (α i)) + (X.resΩ₁ i j).toFun (α i))) := by
              rw [add_assoc, add_four_swap]
        _ = (X.dlog2 i j).toFun (g.val i j) + (0 + 0) := by rw [add_neg_cancel, neg_add_cancel]
        _ = (X.dlog2 i j).toFun (g.val i j) := by rw [add_zero, add_zero]
  · intro ω₁ ω₂
    let αfun : ∀ i : X.I, X.Ω i := fun i => ω₂.val i + -(ω₁.val i)
    have hα : ∀ i j, (X.resΩ₁ i j).toFun (αfun i) = (X.resΩ₂ i j).toFun (αfun j) := by
      intro i j
      have hdiff : (X.resΩ₂ i j).toFun (αfun j) + -((X.resΩ₁ i j).toFun (αfun i)) = 0 := by
        change (X.resΩ₂ i j).toFun (ω₂.val j + -(ω₁.val j)) +
          -((X.resΩ₁ i j).toFun (ω₂.val i + -(ω₁.val i))) = 0
        rw [(X.resΩ₂ i j).map_add, (X.resΩ₁ i j).map_add,
            addGrpHom_map_neg, addGrpHom_map_neg, neg_add_rev_eq,
            add_four_swap, ω₂.property i j, ← neg_add_rev_eq, ω₁.property i j, add_neg_cancel]
      calc
        (X.resΩ₁ i j).toFun (αfun i) = 0 + (X.resΩ₁ i j).toFun (αfun i) := (zero_add _).symm
        _ = ((X.resΩ₂ i j).toFun (αfun j) + -((X.resΩ₁ i j).toFun (αfun i))) +
            (X.resΩ₁ i j).toFun (αfun i) := by rw [← hdiff]
        _ = (X.resΩ₂ i j).toFun (αfun j) +
            (-((X.resΩ₁ i j).toFun (αfun i)) + (X.resΩ₁ i j).toFun (αfun i)) := add_assoc _ _ _
        _ = (X.resΩ₂ i j).toFun (αfun j) + 0 := by rw [neg_add_cancel]
        _ = (X.resΩ₂ i j).toFun (αfun j) := add_zero _
    refine ⟨⟨αfun, hα⟩, fun i => ?_, fun β hβ => ?_⟩
    · change ω₂.val i = ω₁.val i + (ω₂.val i + -(ω₁.val i))
      rw [add_comm (ω₂.val i), ← add_assoc, add_neg_cancel, zero_add]
    · apply Subtype.ext
      funext i
      apply add_left_cancel_eq (a := ω₁.val i)
      rw [← hβ i]
      change ω₂.val i = ω₁.val i + (ω₂.val i + -(ω₁.val i))
      rw [add_comm (ω₂.val i), ← add_assoc, add_neg_cancel, zero_add]
  · intro a b hab
    refine Quotient.inductionOn₂ a b (fun ω₁ ω₂ hab => ?_) hab
    have hq : Quotient.mk (lineConnSetoid X) ⟨g, ω₁.val, ω₁.property⟩ =
        Quotient.mk (lineConnSetoid X) ⟨g, ω₂.val, ω₂.property⟩ := congrArg Subtype.val hab
    obtain ⟨u, hug, huω⟩ := Quotient.exact hq
    have hu_glob : ∀ i j, (X.resU₁ i j).toFun (u i) = (X.resU₂ i j).toFun (u j) := by
      intro i j
      have h1 : g.val i j = ((X.resU₁ i j).toFun (u i))⁻¹ * g.val i j * (X.resU₂ i j).toFun (u j) :=
        hug i j
      have h2 : g.val i j * 1 = g.val i j * (((X.resU₁ i j).toFun (u i))⁻¹ * (X.resU₂ i j).toFun (u j)) := by
        rw [mul_one, ← mul_assoc, mul_comm (g.val i j) (((X.resU₁ i j).toFun (u i))⁻¹)]
        exact h1
      have h3 : (1 : X.U2 i j) = ((X.resU₁ i j).toFun (u i))⁻¹ * (X.resU₂ i j).toFun (u j) :=
        mul_left_cancel_eq h2
      calc
        (X.resU₁ i j).toFun (u i) = (X.resU₁ i j).toFun (u i) * 1 := (mul_one _).symm
        _ = (X.resU₁ i j).toFun (u i) * (((X.resU₁ i j).toFun (u i))⁻¹ * (X.resU₂ i j).toFun (u j)) := by
              rw [← h3]
        _ = ((X.resU₁ i j).toFun (u i) * ((X.resU₁ i j).toFun (u i))⁻¹) * (X.resU₂ i j).toFun (u j) :=
              (mul_assoc _ _ _).symm
        _ = 1 * (X.resU₂ i j).toFun (u j) := by rw [mul_inv_cancel]
        _ = (X.resU₂ i j).toFun (u j) := one_mul _
    exact Quotient.sound ⟨⟨u, hu_glob⟩, huω⟩
  · rintro ⟨x, hx⟩
    refine Quotient.inductionOn x (fun c hx => ?_) hx
    obtain ⟨u, hug⟩ := Quotient.exact hx
    let ωfun : ∀ i : X.I, X.Ω i := fun i => c.ω i + (X.dlog i).toFun (u i)
    have hω : ∀ i j, (X.resΩ₂ i j).toFun (ωfun j) + -((X.resΩ₁ i j).toFun (ωfun i)) =
        (X.dlog2 i j).toFun (g.val i j) := by
      intro i j
      change (X.resΩ₂ i j).toFun (c.ω j + (X.dlog j).toFun (u j)) +
        -((X.resΩ₁ i j).toFun (c.ω i + (X.dlog i).toFun (u i))) =
        (X.dlog2 i j).toFun (g.val i j)
      rw [(X.resΩ₂ i j).map_add, (X.resΩ₁ i j).map_add, neg_add_rev_eq, add_four_swap,
          c.compat i j, ← X.dlog_res₁, ← X.dlog_res₂, ← dlogHom_map_inv]
      rw [← (X.dlog2 i j).map_mul, ← (X.dlog2 i j).map_mul]
      rw [hug i j, mul_comm ((X.resU₂ i j).toFun (u j)), ← mul_assoc, mul_comm (c.g.val i j)]
    refine ⟨Quotient.mk (gaugeSetoid X g) ⟨ωfun, hω⟩, ?_⟩
    apply Subtype.ext
    have hEq : Quotient.mk (lineConnSetoid X) c = Quotient.mk (lineConnSetoid X) ⟨g, ωfun, hω⟩ :=
      Quotient.sound ⟨u, hug, fun _ => rfl⟩
    exact hEq.symm

/-! ### Section 5: Part 5 — Concrete projective line `P^1_Z` example -/

/-- Sign group `{+1, -1} = Z[t]^*` represented as `Bool` under `xor`. -/
private abbrev SignGrp : Type := Bool

private instance : CommGroup SignGrp where
  mul := xor
  one := false
  inv := id
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul_cancel a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl

/-- Laurent unit group `{+- t^d | d in Z} = Z[t, t^{-1}]^*` represented as `Bool x Int`. -/
private abbrev LaurentUnit : Type := Bool × Int

private instance : CommGroup LaurentUnit where
  mul a b := (xor a.1 b.1, a.2 + b.2)
  one := (false, 0)
  inv a := (a.1, -a.2)
  mul_assoc := fun ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ =>
    Prod.ext (by cases a1 <;> cases b1 <;> cases c1 <;> rfl) (Int.add_assoc a2 b2 c2)
  one_mul := fun ⟨a1, a2⟩ => Prod.ext (by cases a1 <;> rfl) (Int.zero_add a2)
  mul_one := fun ⟨a1, a2⟩ => Prod.ext (by cases a1 <;> rfl) (Int.add_zero a2)
  inv_mul_cancel := fun ⟨a1, a2⟩ => Prod.ext (by cases a1 <;> rfl) (Int.add_left_neg a2)
  mul_comm := fun ⟨a1, a2⟩ ⟨b1, b2⟩ =>
    Prod.ext (by cases a1 <;> cases b1 <;> rfl) (Int.add_comm a2 b2)

/-- Finitely supported `Nat -> Int` representing `Z[t] dt` (and `Z[s] ds`). -/
private def PolyForm : Type :=
  { f : Nat → Int // ∃ N : Nat, ∀ n : Nat, N ≤ n → f n = 0 }

private theorem polyForm_ext {f g : PolyForm} (h : ∀ n, f.val n = g.val n) : f = g :=
  Subtype.ext (funext h)

private def polyFormZero : PolyForm := ⟨fun _ => 0, ⟨0, fun _ _ => rfl⟩⟩

private def polyFormAdd (f g : PolyForm) : PolyForm :=
  ⟨fun n => f.val n + g.val n, by
    obtain ⟨Nf, hf⟩ := f.property
    obtain ⟨Ng, hg⟩ := g.property
    exact ⟨Nf + Ng, fun n hn => by dsimp only; rw [hf n (by omega), hg n (by omega)]; rfl⟩⟩

private def polyFormNeg (f : PolyForm) : PolyForm :=
  ⟨fun n => -(f.val n), by
    obtain ⟨Nf, hf⟩ := f.property
    exact ⟨Nf, fun n hn => by dsimp only; rw [hf n hn]; rfl⟩⟩

private instance : Zero PolyForm := ⟨polyFormZero⟩
private instance : Add PolyForm := ⟨polyFormAdd⟩
private instance : Neg PolyForm := ⟨polyFormNeg⟩

private instance : AddCommGroup PolyForm where
  add := polyFormAdd
  zero := polyFormZero
  neg := polyFormNeg
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := polyForm_ext (fun n => Int.add_assoc (a.val n) (b.val n) (c.val n))
  zero_add a := polyForm_ext (fun n => Int.zero_add (a.val n))
  add_zero a := polyForm_ext (fun n => Int.add_zero (a.val n))
  neg_add_cancel a := polyForm_ext (fun n => Int.add_left_neg (a.val n))
  add_comm a b := polyForm_ext (fun n => Int.add_comm (a.val n) (b.val n))

/-- Finitely supported `Int -> Int` representing `Z[t, t^{-1}] dt`. -/
private def LaurentForm : Type :=
  { f : Int → Int // ∃ N : Nat, ∀ k : Int, k < -(N : Int) ∨ (N : Int) < k → f k = 0 }

private theorem laurentForm_ext {f g : LaurentForm} (h : ∀ k, f.val k = g.val k) : f = g :=
  Subtype.ext (funext h)

private def laurentFormZero : LaurentForm := ⟨fun _ => 0, ⟨0, fun _ _ => rfl⟩⟩

private def laurentFormAdd (f g : LaurentForm) : LaurentForm :=
  ⟨fun k => f.val k + g.val k, by
    obtain ⟨Nf, hf⟩ := f.property
    obtain ⟨Ng, hg⟩ := g.property
    exact ⟨Nf + Ng, fun k hk => by dsimp only; rw [hf k (by omega), hg k (by omega)]; rfl⟩⟩

private def laurentFormNeg (f : LaurentForm) : LaurentForm :=
  ⟨fun k => -(f.val k), by
    obtain ⟨Nf, hf⟩ := f.property
    exact ⟨Nf, fun k hk => by dsimp only; rw [hf k hk]; rfl⟩⟩

private instance : Zero LaurentForm := ⟨laurentFormZero⟩
private instance : Add LaurentForm := ⟨laurentFormAdd⟩
private instance : Neg LaurentForm := ⟨laurentFormNeg⟩

private instance : AddCommGroup LaurentForm where
  add := laurentFormAdd
  zero := laurentFormZero
  neg := laurentFormNeg
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := laurentForm_ext (fun k => Int.add_assoc (a.val k) (b.val k) (c.val k))
  zero_add a := laurentForm_ext (fun k => Int.zero_add (a.val k))
  add_zero a := laurentForm_ext (fun k => Int.add_zero (a.val k))
  neg_add_cancel a := laurentForm_ext (fun k => Int.add_left_neg (a.val k))
  add_comm a b := laurentForm_ext (fun k => Int.add_comm (a.val k) (b.val k))

private def idGrpHom (G : Type) [CommGroup G] : GrpHom G G where
  toFun x := x
  map_mul _ _ := rfl

private def signToLaurent : GrpHom SignGrp LaurentUnit where
  toFun s := (s, 0)
  map_mul _ _ := rfl

private def idAddGrpHom (A : Type) [AddCommGroup A] : AddGrpHom A A where
  toFun x := x
  map_add _ _ := rfl

/-- Restriction `Z[t] dt -> Z[t, t^{-1}] dt` (supported on `k >= 0`). -/
private def polyFormToLaurent0 : AddGrpHom PolyForm LaurentForm where
  toFun f := ⟨fun k => if 0 ≤ k then f.val (Int.toNat k) else 0, by
    obtain ⟨N, hN⟩ := f.property
    refine ⟨N, fun k hk => ?_⟩
    dsimp only
    split
    · exact hN (Int.toNat k) (by omega)
    · rfl⟩
  map_add f g := laurentForm_ext (fun k => by
    change (if 0 ≤ k then f.val (Int.toNat k) + g.val (Int.toNat k) else 0) =
      (if 0 ≤ k then f.val (Int.toNat k) else 0) + (if 0 ≤ k then g.val (Int.toNat k) else 0)
    split <;> rfl)

/-- Restriction `Z[s] ds -> Z[t, t^{-1}] dt` via `ds = -t^{-2} dt` (supported on `k <= -2`). -/
private def polyFormToLaurent1 : AddGrpHom PolyForm LaurentForm where
  toFun f := ⟨fun k => if k ≤ -2 then -(f.val (Int.toNat (-k - 2))) else 0, by
    obtain ⟨N, hN⟩ := f.property
    refine ⟨N + 2, fun k hk => ?_⟩
    dsimp only
    split
    · rw [hN (Int.toNat (-k - 2)) (by omega)]; rfl
    · rfl⟩
  map_add f g := laurentForm_ext (fun k => by
    change (if k ≤ -2 then -(f.val (Int.toNat (-k - 2)) + g.val (Int.toNat (-k - 2))) else 0) =
      (if k ≤ -2 then -(f.val (Int.toNat (-k - 2))) else 0) +
      (if k ≤ -2 then -(g.val (Int.toNat (-k - 2))) else 0)
    split
    · omega
    · rfl)

private def dlogSign : DLogHom SignGrp PolyForm where
  toFun _ := 0
  map_mul _ _ := by exact (add_zero (0 : PolyForm)).symm

/-- Logarithmic derivative `dlog(+- t^d) = d * t^{-1} dt` (supported on `k = -1`). -/
private def dlogLaurent : DLogHom LaurentUnit LaurentForm where
  toFun u := ⟨fun k => if k = -1 then u.2 else 0, ⟨1, fun k hk => by dsimp only; rw [if_neg]; omega⟩⟩
  map_mul a b := laurentForm_ext (fun k => by
    change (if k = -1 then a.2 + b.2 else 0) = (if k = -1 then a.2 else 0) + (if k = -1 then b.2 else 0)
    split <;> rfl)

private abbrev p1U2 : Fin 2 → Fin 2 → Type
  | ⟨0, _⟩, ⟨0, _⟩ => SignGrp
  | ⟨1, _⟩, ⟨1, _⟩ => SignGrp
  | ⟨0, _⟩, ⟨1, _⟩ => LaurentUnit
  | ⟨1, _⟩, ⟨0, _⟩ => LaurentUnit

private instance p1InstU2 : ∀ i j : Fin 2, CommGroup (p1U2 i j)
  | ⟨0, _⟩, ⟨0, _⟩ => (inferInstance : CommGroup SignGrp)
  | ⟨1, _⟩, ⟨1, _⟩ => (inferInstance : CommGroup SignGrp)
  | ⟨0, _⟩, ⟨1, _⟩ => (inferInstance : CommGroup LaurentUnit)
  | ⟨1, _⟩, ⟨0, _⟩ => (inferInstance : CommGroup LaurentUnit)

private abbrev p1U3 : Fin 2 → Fin 2 → Fin 2 → Type
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => SignGrp
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => SignGrp
  | _, _, _ => LaurentUnit

private instance p1InstU3 : ∀ i j k : Fin 2, CommGroup (p1U3 i j k)
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => (inferInstance : CommGroup SignGrp)
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => (inferInstance : CommGroup SignGrp)
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => (inferInstance : CommGroup LaurentUnit)
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => (inferInstance : CommGroup LaurentUnit)
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => (inferInstance : CommGroup LaurentUnit)
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => (inferInstance : CommGroup LaurentUnit)
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => (inferInstance : CommGroup LaurentUnit)
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => (inferInstance : CommGroup LaurentUnit)

private abbrev p1Ω2 : Fin 2 → Fin 2 → Type
  | ⟨0, _⟩, ⟨0, _⟩ => PolyForm
  | ⟨1, _⟩, ⟨1, _⟩ => PolyForm
  | ⟨0, _⟩, ⟨1, _⟩ => LaurentForm
  | ⟨1, _⟩, ⟨0, _⟩ => LaurentForm

private instance p1InstΩ2 : ∀ i j : Fin 2, AddCommGroup (p1Ω2 i j)
  | ⟨0, _⟩, ⟨0, _⟩ => (inferInstance : AddCommGroup PolyForm)
  | ⟨1, _⟩, ⟨1, _⟩ => (inferInstance : AddCommGroup PolyForm)
  | ⟨0, _⟩, ⟨1, _⟩ => (inferInstance : AddCommGroup LaurentForm)
  | ⟨1, _⟩, ⟨0, _⟩ => (inferInstance : AddCommGroup LaurentForm)

private abbrev p1Ω3 : Fin 2 → Fin 2 → Fin 2 → Type
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => PolyForm
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => PolyForm
  | _, _, _ => LaurentForm

private instance p1InstΩ3 : ∀ i j k : Fin 2, AddCommGroup (p1Ω3 i j k)
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => (inferInstance : AddCommGroup PolyForm)
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => (inferInstance : AddCommGroup PolyForm)
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => (inferInstance : AddCommGroup LaurentForm)
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => (inferInstance : AddCommGroup LaurentForm)
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => (inferInstance : AddCommGroup LaurentForm)
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => (inferInstance : AddCommGroup LaurentForm)
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => (inferInstance : AddCommGroup LaurentForm)
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => (inferInstance : AddCommGroup LaurentForm)

private def p1ResU₁ : ∀ i j : Fin 2, @GrpHom SignGrp (p1U2 i j) inferInstance (p1InstU2 i j)
  | ⟨0, _⟩, ⟨0, _⟩ => idGrpHom SignGrp
  | ⟨1, _⟩, ⟨1, _⟩ => idGrpHom SignGrp
  | ⟨0, _⟩, ⟨1, _⟩ => signToLaurent
  | ⟨1, _⟩, ⟨0, _⟩ => signToLaurent

private def p1ResU₂ : ∀ i j : Fin 2, @GrpHom SignGrp (p1U2 i j) inferInstance (p1InstU2 i j)
  | ⟨0, _⟩, ⟨0, _⟩ => idGrpHom SignGrp
  | ⟨1, _⟩, ⟨1, _⟩ => idGrpHom SignGrp
  | ⟨0, _⟩, ⟨1, _⟩ => signToLaurent
  | ⟨1, _⟩, ⟨0, _⟩ => signToLaurent

private def p1ResU₁₂ : ∀ i j k : Fin 2, @GrpHom (p1U2 i j) (p1U3 i j k) (p1InstU2 i j) (p1InstU3 i j k)
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => idGrpHom SignGrp
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => idGrpHom SignGrp
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => signToLaurent
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => idGrpHom LaurentUnit
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => idGrpHom LaurentUnit
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => idGrpHom LaurentUnit
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => idGrpHom LaurentUnit
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => signToLaurent

private def p1ResU₂₃ : ∀ i j k : Fin 2, @GrpHom (p1U2 j k) (p1U3 i j k) (p1InstU2 j k) (p1InstU3 i j k)
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => idGrpHom SignGrp
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => idGrpHom SignGrp
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => idGrpHom LaurentUnit
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => idGrpHom LaurentUnit
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => signToLaurent
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => signToLaurent
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => idGrpHom LaurentUnit
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => idGrpHom LaurentUnit

private def p1ResU₁₃ : ∀ i j k : Fin 2, @GrpHom (p1U2 i k) (p1U3 i j k) (p1InstU2 i k) (p1InstU3 i j k)
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => idGrpHom SignGrp
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => idGrpHom SignGrp
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => idGrpHom LaurentUnit
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => signToLaurent
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => idGrpHom LaurentUnit
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => idGrpHom LaurentUnit
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => signToLaurent
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => idGrpHom LaurentUnit

private def p1ResΩ₁ : ∀ i j : Fin 2, @AddGrpHom PolyForm (p1Ω2 i j) inferInstance (p1InstΩ2 i j)
  | ⟨0, _⟩, ⟨0, _⟩ => idAddGrpHom PolyForm
  | ⟨1, _⟩, ⟨1, _⟩ => idAddGrpHom PolyForm
  | ⟨0, _⟩, ⟨1, _⟩ => polyFormToLaurent0
  | ⟨1, _⟩, ⟨0, _⟩ => polyFormToLaurent1

private def p1ResΩ₂ : ∀ i j : Fin 2, @AddGrpHom PolyForm (p1Ω2 i j) inferInstance (p1InstΩ2 i j)
  | ⟨0, _⟩, ⟨0, _⟩ => idAddGrpHom PolyForm
  | ⟨1, _⟩, ⟨1, _⟩ => idAddGrpHom PolyForm
  | ⟨0, _⟩, ⟨1, _⟩ => polyFormToLaurent1
  | ⟨1, _⟩, ⟨0, _⟩ => polyFormToLaurent0

private def p1ResΩ₁₂ : ∀ i j k : Fin 2, @AddGrpHom (p1Ω2 i j) (p1Ω3 i j k) (p1InstΩ2 i j) (p1InstΩ3 i j k)
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => idAddGrpHom PolyForm
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => idAddGrpHom PolyForm
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => polyFormToLaurent0
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => idAddGrpHom LaurentForm
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => idAddGrpHom LaurentForm
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => idAddGrpHom LaurentForm
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => idAddGrpHom LaurentForm
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => polyFormToLaurent1

private def p1ResΩ₂₃ : ∀ i j k : Fin 2, @AddGrpHom (p1Ω2 j k) (p1Ω3 i j k) (p1InstΩ2 j k) (p1InstΩ3 i j k)
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => idAddGrpHom PolyForm
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => idAddGrpHom PolyForm
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => idAddGrpHom LaurentForm
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => idAddGrpHom LaurentForm
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => polyFormToLaurent1
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => polyFormToLaurent0
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => idAddGrpHom LaurentForm
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => idAddGrpHom LaurentForm

private def p1ResΩ₁₃ : ∀ i j k : Fin 2, @AddGrpHom (p1Ω2 i k) (p1Ω3 i j k) (p1InstΩ2 i k) (p1InstΩ3 i j k)
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => idAddGrpHom PolyForm
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => idAddGrpHom PolyForm
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => idAddGrpHom LaurentForm
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => polyFormToLaurent0
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => idAddGrpHom LaurentForm
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => idAddGrpHom LaurentForm
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => polyFormToLaurent1
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => idAddGrpHom LaurentForm

private def p1DLog2 : ∀ i j : Fin 2, @DLogHom (p1U2 i j) (p1Ω2 i j) (p1InstU2 i j) (p1InstΩ2 i j)
  | ⟨0, _⟩, ⟨0, _⟩ => dlogSign
  | ⟨1, _⟩, ⟨1, _⟩ => dlogSign
  | ⟨0, _⟩, ⟨1, _⟩ => dlogLaurent
  | ⟨1, _⟩, ⟨0, _⟩ => dlogLaurent

private def p1DLog3 : ∀ i j k : Fin 2, @DLogHom (p1U3 i j k) (p1Ω3 i j k) (p1InstU3 i j k) (p1InstΩ3 i j k)
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => dlogSign
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => dlogSign
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => dlogLaurent
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => dlogLaurent
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => dlogLaurent
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => dlogLaurent
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => dlogLaurent
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => dlogLaurent

private theorem dlog_signToLaurent (s : SignGrp) :
    dlogLaurent.toFun (signToLaurent.toFun s) = laurentFormZero :=
  laurentForm_ext (fun k => by change (if k = -1 then (0 : Int) else 0) = 0; split <;> rfl)

private theorem polyFormToLaurent0_zero :
    polyFormToLaurent0.toFun 0 = laurentFormZero :=
  laurentForm_ext (fun k => by change (if 0 ≤ k then (0 : Int) else 0) = 0; split <;> rfl)

private theorem polyFormToLaurent1_zero :
    polyFormToLaurent1.toFun 0 = laurentFormZero :=
  laurentForm_ext (fun k => by change (if k ≤ -2 then -(0 : Int) else 0) = 0; split <;> rfl)

/-- Standard two-chart affine cover of `P^1_Z` as a `CechDLogData.{0}`. -/
private def P1Data : CechDLogData.{0} where
  I := Fin 2
  U _ := SignGrp
  instU _ := inferInstance
  U2 := p1U2
  instU2 := p1InstU2
  U3 := p1U3
  instU3 := p1InstU3
  Ω _ := PolyForm
  instΩ _ := inferInstance
  Ω2 := p1Ω2
  instΩ2 := p1InstΩ2
  Ω3 := p1Ω3
  instΩ3 := p1InstΩ3
  resU₁ := p1ResU₁
  resU₂ := p1ResU₂
  resU₁₂ := p1ResU₁₂
  resU₂₃ := p1ResU₂₃
  resU₁₃ := p1ResU₁₃
  resU_compat_1 := fun ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ _ => by
    match i, j, k with
    | 0, 0, 0 | 0, 0, 1 | 0, 1, 0 | 0, 1, 1 | 1, 0, 0 | 1, 0, 1 | 1, 1, 0 | 1, 1, 1 => rfl
  resU_compat_2 := fun ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ _ => by
    match i, j, k with
    | 0, 0, 0 | 0, 0, 1 | 0, 1, 0 | 0, 1, 1 | 1, 0, 0 | 1, 0, 1 | 1, 1, 0 | 1, 1, 1 => rfl
  resU_compat_3 := fun ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ _ => by
    match i, j, k with
    | 0, 0, 0 | 0, 0, 1 | 0, 1, 0 | 0, 1, 1 | 1, 0, 0 | 1, 0, 1 | 1, 1, 0 | 1, 1, 1 => rfl
  resΩ₁ := p1ResΩ₁
  resΩ₂ := p1ResΩ₂
  resΩ₁₂ := p1ResΩ₁₂
  resΩ₂₃ := p1ResΩ₂₃
  resΩ₁₃ := p1ResΩ₁₃
  resΩ_compat_1 := fun ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ _ => by
    match i, j, k with
    | 0, 0, 0 | 0, 0, 1 | 0, 1, 0 | 0, 1, 1 | 1, 0, 0 | 1, 0, 1 | 1, 1, 0 | 1, 1, 1 => rfl
  resΩ_compat_2 := fun ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ _ => by
    match i, j, k with
    | 0, 0, 0 | 0, 0, 1 | 0, 1, 0 | 0, 1, 1 | 1, 0, 0 | 1, 0, 1 | 1, 1, 0 | 1, 1, 1 => rfl
  resΩ_compat_3 := fun ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ _ => by
    match i, j, k with
    | 0, 0, 0 | 0, 0, 1 | 0, 1, 0 | 0, 1, 1 | 1, 0, 0 | 1, 0, 1 | 1, 1, 0 | 1, 1, 1 => rfl
  dlog _ := dlogSign
  dlog2 := p1DLog2
  dlog3 := p1DLog3
  dlog_res₁ := fun ⟨i, hi⟩ ⟨j, hj⟩ u => by
    match i, j with
    | 0, 0 | 1, 1 => rfl
    | 0, 1 => exact (dlog_signToLaurent u).trans polyFormToLaurent0_zero.symm
    | 1, 0 => exact (dlog_signToLaurent u).trans polyFormToLaurent1_zero.symm
  dlog_res₂ := fun ⟨i, hi⟩ ⟨j, hj⟩ u => by
    match i, j with
    | 0, 0 | 1, 1 => rfl
    | 0, 1 => exact (dlog_signToLaurent u).trans polyFormToLaurent1_zero.symm
    | 1, 0 => exact (dlog_signToLaurent u).trans polyFormToLaurent0_zero.symm
  dlog_res₁₂ := fun ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ g => by
    match i, j, k with
    | 0, 0, 0 | 1, 1, 1 | 0, 1, 0 | 0, 1, 1 | 1, 0, 0 | 1, 0, 1 => rfl
    | 0, 0, 1 => exact (dlog_signToLaurent g).trans polyFormToLaurent0_zero.symm
    | 1, 1, 0 => exact (dlog_signToLaurent g).trans polyFormToLaurent1_zero.symm
  dlog_res₂₃ := fun ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ g => by
    match i, j, k with
    | 0, 0, 0 | 1, 1, 1 | 0, 0, 1 | 0, 1, 0 | 1, 0, 1 | 1, 1, 0 => rfl
    | 0, 1, 1 => exact (dlog_signToLaurent g).trans polyFormToLaurent1_zero.symm
    | 1, 0, 0 => exact (dlog_signToLaurent g).trans polyFormToLaurent0_zero.symm
  dlog_res₁₃ := fun ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ g => by
    match i, j, k with
    | 0, 0, 0 | 1, 1, 1 | 0, 0, 1 | 0, 1, 1 | 1, 0, 0 | 1, 1, 0 => rfl
    | 0, 1, 0 => exact (dlog_signToLaurent g).trans polyFormToLaurent0_zero.symm
    | 1, 0, 1 => exact (dlog_signToLaurent g).trans polyFormToLaurent1_zero.symm

/-- Line bundle cocycle `O_{P^1}(l)` with transition function `g_{01} = t^l`. -/
private def p1LineBundleCocycle (l : Int) : MultCocycle P1Data :=
  ⟨fun i j =>
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => false
    | ⟨1, _⟩, ⟨1, _⟩ => false
    | ⟨0, _⟩, ⟨1, _⟩ => (false, l)
    | ⟨1, _⟩, ⟨0, _⟩ => (false, -l),
  fun ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ => by
    match i, j, k with
    | 0, 0, 0 | 1, 1, 1 => rfl
    | 0, 0, 1 => exact Prod.ext rfl (Int.zero_add l)
    | 0, 1, 1 => exact Prod.ext rfl (Int.add_zero l)
    | 1, 0, 0 => exact Prod.ext rfl (Int.add_zero (-l))
    | 1, 1, 0 => exact Prod.ext rfl (Int.zero_add (-l))
    | 0, 1, 0 => exact Prod.ext rfl (Int.add_right_neg l)
    | 1, 0, 1 => exact Prod.ext rfl (Int.add_left_neg l)⟩

private def p1L (l : Int) : Pic P1Data :=
  Quotient.mk (picSetoid P1Data) (p1LineBundleCocycle l)

private theorem p1_atiyah_eq_zero_iff (l : Int) :
    atiyahClass P1Data (p1L l) = h1OmegaZero P1Data ↔ l = 0 := by
  constructor
  · intro h
    obtain ⟨α, hα⟩ := Quotient.exact h
    have h01 := hα ⟨0, by decide⟩ ⟨1, by decide⟩
    have hval := congrArg (fun f : LaurentForm => f.val (-1)) h01
    change (0 : Int) = (if (-1 : Int) = -1 then l else 0) +
      ((if (-1 : Int) ≤ -2 then -((α ⟨1, by decide⟩).val (Int.toNat (-(-1 : Int) - 2))) else 0) +
       -(if 0 ≤ (-1 : Int) then (α ⟨0, by decide⟩).val (Int.toNat (-1)) else 0)) at hval
    simp only [↓reduceIte] at hval
    have h1 : ¬((-1 : Int) ≤ -2) := by omega
    have h2 : ¬((0 : Int) ≤ -1) := by omega
    rw [if_neg h1, if_neg h2] at hval
    omega
  · rintro rfl
    apply Quotient.sound
    refine ⟨fun _ => 0, fun ⟨i, hi⟩ ⟨j, hj⟩ => ?_⟩
    match i, j with
    | 0, 0 | 1, 1 =>
      apply polyForm_ext; intro n; rfl
    | 0, 1 =>
      apply laurentForm_ext; intro k
      change (0 : Int) = (if k = -1 then 0 else 0) +
        ((if k ≤ -2 then -(0 : Int) else 0) + -(if 0 ≤ k then (0 : Int) else 0))
      split <;> split <;> split <;> rfl
    | 1, 0 =>
      apply laurentForm_ext; intro k
      change (0 : Int) = (if k = -1 then -0 else 0) +
        ((if 0 ≤ k then (0 : Int) else 0) + -(if k ≤ -2 then -(0 : Int) else 0))
      split <;> split <;> split <;> rfl

private theorem part5_p1_example :
    ∃ (X : CechDLogData.{0}) (L : Int → Pic X),
      (∀ l₁ l₂ : Int, L l₁ = L l₂ → l₁ = l₂) ∧
      (∀ P : Pic X, ∃ l : Int, L l = P) ∧
      (∀ α : H0Omega X, α = h0OmegaZero X) ∧
      (∀ u : H0Units X, h0DLog X u = h0OmegaZero X) ∧
      (∀ l : Int, (∃ x : LineConn X, piPic X x = L l) ↔ l = 0) ∧
      (∀ x : LineConn X, x = lineConnZero X) ∧
      atiyahClass X (L 1) ≠ h1OmegaZero X := by
  have hH0Omega : ∀ α : H0Omega P1Data, α = h0OmegaZero P1Data := by
    intro α
    apply Subtype.ext
    funext ⟨i, hi⟩
    have h01 := α.property ⟨0, by decide⟩ ⟨1, by decide⟩
    match i with
    | 0 =>
      apply polyForm_ext
      intro n
      have hval := congrArg (fun f : LaurentForm => f.val (n : Int)) h01
      change (if (0 : Int) ≤ n then (α.val ⟨0, by decide⟩).val (Int.toNat n) else 0) =
             (if (n : Int) ≤ -2 then -((α.val ⟨1, by decide⟩).val (Int.toNat (-(n : Int) - 2))) else 0) at hval
      rw [if_pos (by omega), if_neg (by omega)] at hval
      change (α.val ⟨0, by decide⟩).val n = 0
      simpa using hval
    | 1 =>
      apply polyForm_ext
      intro n
      have hval := congrArg (fun f : LaurentForm => f.val (-(n : Int) - 2)) h01
      change (if (0 : Int) ≤ -(n : Int) - 2 then (α.val ⟨0, by decide⟩).val (Int.toNat (-(n : Int) - 2)) else 0) =
             (if -(n : Int) - 2 ≤ -2 then -((α.val ⟨1, by decide⟩).val (Int.toNat (-(-(n : Int) - 2) - 2))) else 0) at hval
      rw [if_neg (by omega), if_pos (by omega)] at hval
      have hnat : Int.toNat (-(-(n : Int) - 2) - 2) = n := by omega
      rw [hnat] at hval
      change (α.val ⟨1, by decide⟩).val n = 0
      omega
  have hH0DLog : ∀ u : H0Units P1Data, h0DLog P1Data u = h0OmegaZero P1Data :=
    fun u => hH0Omega (h0DLog P1Data u)
  have hLinj : ∀ l₁ l₂ : Int, p1L l₁ = p1L l₂ → l₁ = l₂ := by
    intro l₁ l₂ h
    obtain ⟨u, hu⟩ := Quotient.exact h
    have h01 := hu ⟨0, by decide⟩ ⟨1, by decide⟩
    have hdeg := congrArg Prod.snd h01
    change l₂ = 0 + l₁ + 0 at hdeg
    omega
  have hLsurj : ∀ P : Pic P1Data, ∃ l : Int, p1L l = P := by
    intro P
    refine Quotient.inductionOn P (fun g => ?_)
    have hg00 : g.val ⟨0, by decide⟩ ⟨0, by decide⟩ = false := by
      have h := g.property ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
      change xor (g.val ⟨0, by decide⟩ ⟨0, by decide⟩) (g.val ⟨0, by decide⟩ ⟨0, by decide⟩) =
        g.val ⟨0, by decide⟩ ⟨0, by decide⟩ at h
      generalize g.val ⟨0, by decide⟩ ⟨0, by decide⟩ = b at h ⊢
      cases b
      · rfl
      · exact Bool.noConfusion h
    have hg11 : g.val ⟨1, by decide⟩ ⟨1, by decide⟩ = false := by
      have h := g.property ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩
      change xor (g.val ⟨1, by decide⟩ ⟨1, by decide⟩) (g.val ⟨1, by decide⟩ ⟨1, by decide⟩) =
        g.val ⟨1, by decide⟩ ⟨1, by decide⟩ at h
      generalize g.val ⟨1, by decide⟩ ⟨1, by decide⟩ = b at h ⊢
      cases b
      · rfl
      · exact Bool.noConfusion h
    let g01 : LaurentUnit := g.val ⟨0, by decide⟩ ⟨1, by decide⟩
    let g10 : LaurentUnit := g.val ⟨1, by decide⟩ ⟨0, by decide⟩
    have hg01_10 : g01 * g10 = (false, 0) := by
      have h := g.property ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩
      change g01 * g10 = (g.val ⟨0, by decide⟩ ⟨0, by decide⟩, 0) at h
      rw [hg00] at h
      exact h
    let s : Bool := (g.val ⟨0, by decide⟩ ⟨1, by decide⟩).1
    let l : Int := (g.val ⟨0, by decide⟩ ⟨1, by decide⟩).2
    have hg10 : g.val ⟨1, by decide⟩ ⟨0, by decide⟩ = (s, -l) := by
      have h1 := congrArg Prod.fst hg01_10
      have h2 := congrArg Prod.snd hg01_10
      change xor s (g.val ⟨1, by decide⟩ ⟨0, by decide⟩).1 = false at h1
      change l + (g.val ⟨1, by decide⟩ ⟨0, by decide⟩).2 = 0 at h2
      apply Prod.ext
      · change g10.1 = s
        change xor s g10.1 = false at h1
        generalize g10.1 = t at h1 ⊢
        generalize s = s' at h1 ⊢
        cases s' <;> cases t <;> first | rfl | exact Bool.noConfusion h1
      · omega
    refine ⟨l, Quotient.sound ⟨fun i => match i with | ⟨0, _⟩ => false | ⟨1, _⟩ => s,
      fun ⟨i, hi⟩ ⟨j, hj⟩ => ?_⟩⟩
    match i, j with
    | 0, 0 =>
      change g.val ⟨0, by decide⟩ ⟨0, by decide⟩ = xor false (xor false false)
      exact hg00
    | 1, 1 =>
      change g.val ⟨1, by decide⟩ ⟨1, by decide⟩ = xor (xor s false) s
      rw [hg11]; cases s <;> rfl
    | 0, 1 =>
      apply Prod.ext
      · change s = xor (xor false false) s; cases s <;> rfl
      · change l = 0 + l + 0; omega
    | 1, 0 =>
      rw [hg10]
      apply Prod.ext
      · change s = xor (xor s false) false; cases s <;> rfl
      · change -l = 0 + -l + 0; omega
  have hConnIff : ∀ l : Int, (∃ x : LineConn P1Data, piPic P1Data x = p1L l) ↔ l = 0 := by
    intro l
    rw [← exact_at_pic P1Data (p1L l), p1_atiyah_eq_zero_iff l]
  have hLCTriv : ∀ x : LineConn P1Data, x = lineConnZero P1Data := by
    intro x
    obtain ⟨l, hl⟩ := hLsurj (piPic P1Data x)
    have hl0 : l = 0 := (hConnIff l).mp ⟨x, hl.symm⟩
    subst hl0
    have hpi : piPic P1Data x = picOne P1Data := by
      rw [← hl]
      apply congrArg (Quotient.mk (picSetoid P1Data))
      apply Subtype.ext
      funext ⟨i, hi⟩; funext ⟨j, hj⟩
      match i, j with
      | 0, 0 | 1, 1 | 0, 1 | 1, 0 => rfl
    obtain ⟨α, hα⟩ := (exact_at_lineConn P1Data x).mp hpi
    rw [← hα, hH0Omega α]
    rfl
  refine ⟨P1Data, p1L, hLinj, hLsurj, hH0Omega, hH0DLog, hConnIff, hLCTriv, ?_⟩
  intro h1
  have h0 : (1 : Int) = 0 := (p1_atiyah_eq_zero_iff 1).mp h1
  omega

/-- Complete proof of `OMA.S_mo_294107.main`. -/
private theorem proof_main : type_of% @OMA.S_mo_294107.main :=
  ⟨part1_group_structure,
   part2_five_term_exact,
   part3_short_exact,
   part4_fixed_bundle_moduli,
   part5_p1_example⟩

end OMA.P_mo_294107

theorem OMA.solution : type_of% @OMA.S_mo_294107.main :=
  OMA.P_mo_294107.proof_main
