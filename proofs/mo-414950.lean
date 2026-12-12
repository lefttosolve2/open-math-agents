import OMAStatements.S_mo_414950

namespace OMA.P_mo_414950

open OMA.S_mo_414950

/-! ## 0. Basic Algebraic & Quotient Helpers -/

private theorem field_add_zero {k : FieldData} (a : k.Carrier) : k.add a k.zero = a := by
  rw [k.add_comm, k.zero_add]

private theorem field_add_neg_cancel {k : FieldData} (a : k.Carrier) :
    k.add a (k.neg a) = k.zero := by
  rw [k.add_comm, k.add_left_neg]

private theorem field_mul_one {k : FieldData} (a : k.Carrier) : k.mul a k.one = a := by
  rw [k.mul_comm, k.one_mul]

private theorem field_mul_zero {k : FieldData} (a : k.Carrier) : k.mul a k.zero = k.zero := by
  have h2 : k.add (k.mul a k.zero) (k.mul a k.zero) = k.mul a k.zero := by
    rw [← k.left_distrib, k.zero_add]
  calc k.mul a k.zero
      = k.add (k.mul a k.zero) (k.add (k.mul a k.zero) (k.neg (k.mul a k.zero))) := by
          rw [field_add_neg_cancel, field_add_zero]
    _ = k.add (k.add (k.mul a k.zero) (k.mul a k.zero)) (k.neg (k.mul a k.zero)) :=
        (k.add_assoc _ _ _).symm
    _ = k.zero := by rw [h2, field_add_neg_cancel]

private theorem field_zero_mul {k : FieldData} (a : k.Carrier) : k.mul k.zero a = k.zero := by
  rw [k.mul_comm, field_mul_zero]

private theorem alg_add_zero {k : FieldData} (A : KAlg k) (a : A.Carrier) :
    A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private theorem alg_add_neg_cancel {k : FieldData} (A : KAlg k) (a : A.Carrier) :
    A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem alg_neg_unique {k : FieldData} (A : KAlg k) {a b : A.Carrier}
    (h : A.add b a = A.zero) : b = A.neg a := by
  calc b = A.add b A.zero := (alg_add_zero A b).symm
    _ = A.add b (A.add a (A.neg a)) := by rw [alg_add_neg_cancel]
    _ = A.add (A.add b a) (A.neg a) := (A.add_assoc _ _ _).symm
    _ = A.neg a := by rw [h, A.zero_add]

private theorem alg_neg_zero {k : FieldData} (A : KAlg k) : A.neg A.zero = A.zero :=
  (alg_neg_unique A (A.zero_add A.zero)).symm

private theorem alg_neg_neg {k : FieldData} (A : KAlg k) (a : A.Carrier) :
    A.neg (A.neg a) = a :=
  (alg_neg_unique A (alg_add_neg_cancel A a)).symm

private theorem alg_neg_add_distrib {k : FieldData} (A : KAlg k) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  symm
  apply alg_neg_unique A
  calc A.add (A.add (A.neg a) (A.neg b)) (A.add a b)
      = A.add (A.neg a) (A.add (A.neg b) (A.add b a)) := by rw [A.add_assoc, A.add_comm a b]
    _ = A.add (A.neg a) (A.add (A.add (A.neg b) b) a) := by rw [← A.add_assoc (A.neg b)]
    _ = A.add (A.neg a) a := by rw [A.add_left_neg, A.zero_add]
    _ = A.zero := A.add_left_neg a

private theorem alg_smul_zero {k : FieldData} (A : KAlg k) (c : k.Carrier) :
    A.smul c A.zero = A.zero := by
  have h2 : A.add (A.smul c A.zero) (A.smul c A.zero) = A.smul c A.zero := by
    rw [← A.smul_add, A.zero_add]
  calc A.smul c A.zero
      = A.add (A.smul c A.zero) (A.add (A.smul c A.zero) (A.neg (A.smul c A.zero))) := by
          rw [alg_add_neg_cancel, alg_add_zero]
    _ = A.add (A.add (A.smul c A.zero) (A.smul c A.zero)) (A.neg (A.smul c A.zero)) :=
        (A.add_assoc _ _ _).symm
    _ = A.zero := by rw [h2, alg_add_neg_cancel]

private theorem alg_zero_mul {k : FieldData} (A : KAlg k) (b : A.Carrier) :
    A.mul A.zero b = A.zero := by
  have h2 : A.add (A.mul A.zero b) (A.mul A.zero b) = A.mul A.zero b := by
    rw [← A.right_distrib, A.zero_add]
  calc A.mul A.zero b
      = A.add (A.mul A.zero b) (A.add (A.mul A.zero b) (A.neg (A.mul A.zero b))) := by
          rw [alg_add_neg_cancel, alg_add_zero]
    _ = A.add (A.add (A.mul A.zero b) (A.mul A.zero b)) (A.neg (A.mul A.zero b)) :=
        (A.add_assoc _ _ _).symm
    _ = A.zero := by rw [h2, alg_add_neg_cancel]

private theorem alg_mul_zero {k : FieldData} (A : KAlg k) (a : A.Carrier) :
    A.mul a A.zero = A.zero := by
  have h2 : A.add (A.mul a A.zero) (A.mul a A.zero) = A.mul a A.zero := by
    rw [← A.left_distrib, A.zero_add]
  calc A.mul a A.zero
      = A.add (A.mul a A.zero) (A.add (A.mul a A.zero) (A.neg (A.mul a A.zero))) := by
          rw [alg_add_neg_cancel, alg_add_zero]
    _ = A.add (A.add (A.mul a A.zero) (A.mul a A.zero)) (A.neg (A.mul a A.zero)) :=
        (A.add_assoc _ _ _).symm
    _ = A.zero := by rw [h2, alg_add_neg_cancel]

private theorem alg_neg_mul {k : FieldData} (A : KAlg k) (a b : A.Carrier) :
    A.mul (A.neg a) b = A.neg (A.mul a b) :=
  alg_neg_unique A (by rw [← A.right_distrib, A.add_left_neg, alg_zero_mul])

private theorem alg_mul_neg {k : FieldData} (A : KAlg k) (a b : A.Carrier) :
    A.mul a (A.neg b) = A.neg (A.mul a b) :=
  alg_neg_unique A (by rw [← A.left_distrib, A.add_left_neg, alg_mul_zero])

private theorem alg_smul_neg {k : FieldData} (A : KAlg k) (c : k.Carrier) (a : A.Carrier) :
    A.smul c (A.neg a) = A.neg (A.smul c a) :=
  alg_neg_unique A (by rw [← A.smul_add, A.add_left_neg, alg_smul_zero])

private theorem algHom_map_neg {k : FieldData} {A B : KAlg k} (f : KAlgHom A B) (a : A.Carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) :=
  alg_neg_unique B (by rw [← f.map_add, A.add_left_neg, f.map_zero])

private theorem algHom_ext {k : FieldData} {A B : KAlg k} {f g : KAlgHom A B}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f with | mk f1 _ _ _ _ _ =>
  cases g with | mk g1 _ _ _ _ _ =>
  have hf : f1 = g1 := funext h
  subst hf; rfl

private theorem ch_add_zero {k : FieldData} (C : ChLe0 k) (n : Nat) (a : C.Carrier n) :
    C.add n a (C.zero n) = a := by
  rw [C.add_comm, C.zero_add]

private theorem ch_add_neg_cancel {k : FieldData} (C : ChLe0 k) (n : Nat) (a : C.Carrier n) :
    C.add n a (C.neg n a) = C.zero n := by
  rw [C.add_comm, C.add_left_neg]

private theorem ch_neg_unique {k : FieldData} (C : ChLe0 k) (n : Nat) {a b : C.Carrier n}
    (h : C.add n b a = C.zero n) : b = C.neg n a := by
  calc b = C.add n b (C.zero n) := (ch_add_zero C n b).symm
    _ = C.add n b (C.add n a (C.neg n a)) := by rw [ch_add_neg_cancel]
    _ = C.add n (C.add n b a) (C.neg n a) := (C.add_assoc n _ _ _).symm
    _ = C.neg n a := by rw [h, C.zero_add]

private theorem ch_neg_add_distrib {k : FieldData} (C : ChLe0 k) (n : Nat) (a b : C.Carrier n) :
    C.neg n (C.add n a b) = C.add n (C.neg n a) (C.neg n b) := by
  symm
  apply ch_neg_unique C n
  calc C.add n (C.add n (C.neg n a) (C.neg n b)) (C.add n a b)
      = C.add n (C.neg n a) (C.add n (C.neg n b) (C.add n b a)) := by rw [C.add_assoc, C.add_comm n a b]
    _ = C.add n (C.neg n a) (C.add n (C.add n (C.neg n b) b) a) := by rw [← C.add_assoc n (C.neg n b)]
    _ = C.add n (C.neg n a) a := by rw [C.add_left_neg, C.zero_add]
    _ = C.zero n := C.add_left_neg n a

private theorem ch_d_neg {k : FieldData} (C : ChLe0 k) (n : Nat) (x : C.Carrier (n + 1)) :
    C.d n (C.neg (n + 1) x) = C.neg n (C.d n x) :=
  ch_neg_unique C n (by rw [← C.d_add, C.add_left_neg, C.d_zero])

private theorem chHom_map_neg {k : FieldData} {C D : ChLe0 k} (f : ChLe0Hom C D) (n : Nat)
    (x : C.Carrier n) : f.map n (C.neg n x) = D.neg n (f.map n x) :=
  ch_neg_unique D n (by rw [← f.map_add, C.add_left_neg, f.map_zero])

private theorem dgAlgHom_ext {k : FieldData} {R S : DGAlgLe0 k} {f g : DGAlgLe0Hom R S}
    (h : ∀ n x, f.map n x = g.map n x) : f = g := by
  cases f with | mk fc _ _ =>
  cases g with | mk gc _ _ =>
  cases fc with | mk fm _ _ _ _ =>
  cases gc with | mk gm _ _ _ _ =>
  have hm : fm = gm := funext (fun n => funext (h n))
  subst hm; rfl

private theorem salghom_ext {k : FieldData} {A B : SAlg k} {f g : SAlgHom A B}
    (h : ∀ n x, (f.level n).toFun x = (g.level n).toFun x) : f = g := by
  cases f with | mk fl _ =>
  cases g with | mk gl _ =>
  have hl : fl = gl := funext (fun n => algHom_ext (h n))
  subst hl; rfl

/-- Binary map descent for `Quot`. -/
private def quotBinMap {α : Type} {r : α → α → Prop} (f : α → α → α)
    (hR : ∀ a b₁ b₂, r b₁ b₂ → r (f a b₁) (f a b₂))
    (hL : ∀ a₁ a₂ b, r a₁ a₂ → r (f a₁ b) (f a₂ b)) :
    Quot r → Quot r → Quot r :=
  Quot.lift
    (fun a => Quot.lift (fun b => Quot.mk r (f a b)) (fun _ _ h => Quot.sound (hR a _ _ h)))
    (fun _ _ h => funext (fun q => Quot.inductionOn q (fun b => Quot.sound (hL _ _ b h))))

/-! ## 1. Full Faithfulness, `H^0`-Reflection, and Limit Preservation of `ι` -/

private theorem iota_full_faithful (k : FieldData) (A B : KAlg k) :
    (∀ f g : KAlgHom A B, iotaHom f = iotaHom g → f = g) ∧
    (∀ φ : DGAlgLe0Hom (iotaAlg k A) (iotaAlg k B), ∃ f : KAlgHom A B, iotaHom f = φ) := by
  constructor
  · intro f g h
    apply algHom_ext
    intro x
    have h0 := congrArg (fun (ψ : DGAlgLe0Hom (iotaAlg k A) (iotaAlg k B)) => ψ.map 0 x) h
    exact h0
  · intro φ
    refine ⟨{
      toFun := φ.map 0
      map_zero := φ.map_zero 0
      map_one := φ.map_one
      map_add := φ.map_add 0
      map_mul := φ.map_mul 0 0
      map_smul := φ.map_smul 0
    }, ?_⟩
    apply dgAlgHom_ext
    intro n x
    cases n with
    | zero => rfl
    | succ m => rfl

/-- The `H^0` relation on `R.Carrier 0`: `x ~ y` iff `x - y = d(z)` for some `z ∈ R^{-1}`. -/
private def H0Rel {k : FieldData} (R : DGAlgLe0 k) (x y : R.Carrier 0) : Prop :=
  ∃ z : R.Carrier 1, R.d 0 z = R.add 0 x (R.neg 0 y)

private theorem h0Rel_refl {k : FieldData} (R : DGAlgLe0 k) (x : R.Carrier 0) : H0Rel R x x :=
  ⟨R.zero 1, by rw [R.d_zero, ch_add_neg_cancel R.toChLe0]⟩

private theorem h0Rel_add {k : FieldData} (R : DGAlgLe0 k) {x₁ x₂ y₁ y₂ : R.Carrier 0}
    (hx : H0Rel R x₁ x₂) (hy : H0Rel R y₁ y₂) :
    H0Rel R (R.add 0 x₁ y₁) (R.add 0 x₂ y₂) := by
  obtain ⟨zx, hzx⟩ := hx
  obtain ⟨zy, hzy⟩ := hy
  refine ⟨R.add 1 zx zy, ?_⟩
  rw [R.d_add, hzx, hzy, ch_neg_add_distrib R.toChLe0]
  calc R.add 0 (R.add 0 x₁ (R.neg 0 x₂)) (R.add 0 y₁ (R.neg 0 y₂))
      = R.add 0 x₁ (R.add 0 (R.neg 0 x₂) (R.add 0 y₁ (R.neg 0 y₂))) := R.add_assoc 0 _ _ _
    _ = R.add 0 x₁ (R.add 0 (R.add 0 (R.neg 0 x₂) y₁) (R.neg 0 y₂)) := by rw [← R.add_assoc 0 (R.neg 0 x₂)]
    _ = R.add 0 x₁ (R.add 0 (R.add 0 y₁ (R.neg 0 x₂)) (R.neg 0 y₂)) := by rw [R.add_comm 0 (R.neg 0 x₂) y₁]
    _ = R.add 0 x₁ (R.add 0 y₁ (R.add 0 (R.neg 0 x₂) (R.neg 0 y₂))) := by rw [R.add_assoc 0 y₁]
    _ = R.add 0 (R.add 0 x₁ y₁) (R.add 0 (R.neg 0 x₂) (R.neg 0 y₂)) := (R.add_assoc 0 _ _ _).symm

private theorem h0Rel_neg {k : FieldData} (R : DGAlgLe0 k) {x y : R.Carrier 0}
    (h : H0Rel R x y) : H0Rel R (R.neg 0 x) (R.neg 0 y) := by
  obtain ⟨z, hz⟩ := h
  refine ⟨R.neg 1 z, ?_⟩
  rw [ch_d_neg R.toChLe0, hz, ch_neg_add_distrib R.toChLe0]

private theorem h0Rel_smul {k : FieldData} (R : DGAlgLe0 k) (c : k.Carrier) {x y : R.Carrier 0}
    (h : H0Rel R x y) : H0Rel R (R.smul 0 c x) (R.smul 0 c y) := by
  obtain ⟨z, hz⟩ := h
  refine ⟨R.smul 1 c z, ?_⟩
  have hsn : R.smul 0 c (R.neg 0 y) = R.neg 0 (R.smul 0 c y) := by
    apply ch_neg_unique R.toChLe0 0
    rw [← R.smul_add, R.add_left_neg]
    have h2 : R.add 0 (R.smul 0 c (R.zero 0)) (R.smul 0 c (R.zero 0)) = R.smul 0 c (R.zero 0) := by
      rw [← R.smul_add, R.zero_add]
    calc R.smul 0 c (R.zero 0)
        = R.add 0 (R.smul 0 c (R.zero 0)) (R.add 0 (R.smul 0 c (R.zero 0)) (R.neg 0 (R.smul 0 c (R.zero 0)))) := by
            rw [ch_add_neg_cancel R.toChLe0, ch_add_zero R.toChLe0]
      _ = R.add 0 (R.add 0 (R.smul 0 c (R.zero 0)) (R.smul 0 c (R.zero 0))) (R.neg 0 (R.smul 0 c (R.zero 0))) :=
          (R.add_assoc 0 _ _ _).symm
      _ = R.zero 0 := by rw [h2, ch_add_neg_cancel R.toChLe0]
  rw [R.d_smul, hz, R.smul_add, hsn]

private theorem dg_mul0_neg_right {k : FieldData} (R : DGAlgLe0 k) (a b : R.Carrier 0) :
    R.mul 0 0 a (R.neg 0 b) = R.neg 0 (R.mul 0 0 a b) := by
  apply ch_neg_unique R.toChLe0 0
  rw [← R.left_distrib 0 0, R.add_left_neg]
  have h2 : R.add 0 (R.mul 0 0 a (R.zero 0)) (R.mul 0 0 a (R.zero 0)) = R.mul 0 0 a (R.zero 0) := by
    rw [← R.left_distrib 0 0, R.zero_add]
  calc R.mul 0 0 a (R.zero 0)
      = R.add 0 (R.mul 0 0 a (R.zero 0)) (R.add 0 (R.mul 0 0 a (R.zero 0)) (R.neg 0 (R.mul 0 0 a (R.zero 0)))) := by
          rw [ch_add_neg_cancel R.toChLe0, ch_add_zero R.toChLe0]
    _ = R.add 0 (R.add 0 (R.mul 0 0 a (R.zero 0)) (R.mul 0 0 a (R.zero 0))) (R.neg 0 (R.mul 0 0 a (R.zero 0))) :=
        (R.add_assoc 0 _ _ _).symm
    _ = R.zero 0 := by rw [h2, ch_add_neg_cancel R.toChLe0]

private theorem dg_mul0_neg_left {k : FieldData} (R : DGAlgLe0 k) (a b : R.Carrier 0) :
    R.mul 0 0 (R.neg 0 a) b = R.neg 0 (R.mul 0 0 a b) := by
  apply ch_neg_unique R.toChLe0 0
  rw [← R.right_distrib 0 0, R.add_left_neg]
  have h2 : R.add 0 (R.mul 0 0 (R.zero 0) b) (R.mul 0 0 (R.zero 0) b) = R.mul 0 0 (R.zero 0) b := by
    rw [← R.right_distrib 0 0, R.zero_add]
  calc R.mul 0 0 (R.zero 0) b
      = R.add 0 (R.mul 0 0 (R.zero 0) b) (R.add 0 (R.mul 0 0 (R.zero 0) b) (R.neg 0 (R.mul 0 0 (R.zero 0) b))) := by
          rw [ch_add_neg_cancel R.toChLe0, ch_add_zero R.toChLe0]
    _ = R.add 0 (R.add 0 (R.mul 0 0 (R.zero 0) b) (R.mul 0 0 (R.zero 0) b)) (R.neg 0 (R.mul 0 0 (R.zero 0) b)) :=
        (R.add_assoc 0 _ _ _).symm
    _ = R.zero 0 := by rw [h2, ch_add_neg_cancel R.toChLe0]

private theorem h0Rel_mul_right {k : FieldData} (R : DGAlgLe0 k) (a : R.Carrier 0)
    {b₁ b₂ : R.Carrier 0} (h : H0Rel R b₁ b₂) : H0Rel R (R.mul 0 0 a b₁) (R.mul 0 0 a b₂) := by
  obtain ⟨z, hz⟩ := h
  refine ⟨cast (congrArg R.Carrier (Nat.zero_add 1)) (R.mul 0 1 a z), ?_⟩
  have hL := R.leibniz_left0 0 a z
  simpa [hz, R.left_distrib, dg_mul0_neg_right] using hL

private theorem h0Rel_mul_left {k : FieldData} (R : DGAlgLe0 k) {a₁ a₂ : R.Carrier 0}
    (b : R.Carrier 0) (h : H0Rel R a₁ a₂) : H0Rel R (R.mul 0 0 a₁ b) (R.mul 0 0 a₂ b) := by
  obtain ⟨z, hz⟩ := h
  refine ⟨R.mul 1 0 z b, ?_⟩
  rw [R.leibniz_right0 0 z b, hz, R.right_distrib, dg_mul0_neg_left]

/-- The 0-th cohomology `k`-algebra `H^0(R) = R^0 / d(R^{-1})`. -/
private def H0Alg {k : FieldData} (R : DGAlgLe0 k) : KAlg k where
  Carrier := Quot (H0Rel R)
  zero := Quot.mk (H0Rel R) (R.zero 0)
  one := Quot.mk (H0Rel R) R.one
  add := quotBinMap (R.add 0) (fun a _ _ h => h0Rel_add R (h0Rel_refl R a) h)
    (fun _ _ b h => h0Rel_add R h (h0Rel_refl R b))
  neg := Quot.map (R.neg 0) (fun _ _ h => h0Rel_neg R h)
  mul := quotBinMap (R.mul 0 0) (fun a _ _ h => h0Rel_mul_right R a h)
    (fun _ _ b h => h0Rel_mul_left R b h)
  smul c := Quot.map (R.smul 0 c) (fun _ _ h => h0Rel_smul R c h)
  add_assoc a b c := Quot.inductionOn a (fun x => Quot.inductionOn b (fun y => Quot.inductionOn c
    (fun z => congrArg (Quot.mk (H0Rel R)) (R.add_assoc 0 x y z))))
  zero_add a := Quot.inductionOn a (fun x => congrArg (Quot.mk (H0Rel R)) (R.zero_add 0 x))
  add_left_neg a := Quot.inductionOn a (fun x => congrArg (Quot.mk (H0Rel R)) (R.add_left_neg 0 x))
  add_comm a b := Quot.inductionOn a (fun x => Quot.inductionOn b
    (fun y => congrArg (Quot.mk (H0Rel R)) (R.add_comm 0 x y)))
  mul_assoc a b c := Quot.inductionOn a (fun x => Quot.inductionOn b (fun y => Quot.inductionOn c
    (fun z => congrArg (Quot.mk (H0Rel R)) (R.mul_assoc 0 0 0 x y z))))
  one_mul a := Quot.inductionOn a (fun x => congrArg (Quot.mk (H0Rel R)) (R.one_mul 0 x))
  mul_one a := Quot.inductionOn a (fun x => congrArg (Quot.mk (H0Rel R)) (R.mul_one 0 x))
  left_distrib a b c := Quot.inductionOn a (fun x => Quot.inductionOn b (fun y => Quot.inductionOn c
    (fun z => congrArg (Quot.mk (H0Rel R)) (R.left_distrib 0 0 x y z))))
  right_distrib a b c := Quot.inductionOn a (fun x => Quot.inductionOn b (fun y => Quot.inductionOn c
    (fun z => congrArg (Quot.mk (H0Rel R)) (R.right_distrib 0 0 x y z))))
  smul_one a := Quot.inductionOn a (fun x => congrArg (Quot.mk (H0Rel R)) (R.smul_one 0 x))
  smul_mul c d a := Quot.inductionOn a (fun x => congrArg (Quot.mk (H0Rel R)) (R.smul_mul 0 c d x))
  smul_add c a b := Quot.inductionOn a (fun x => Quot.inductionOn b
    (fun y => congrArg (Quot.mk (H0Rel R)) (R.smul_add 0 c x y)))
  add_smul c d a := Quot.inductionOn a (fun x => congrArg (Quot.mk (H0Rel R)) (R.add_smul 0 c d x))
  mul_smul_left c a b := Quot.inductionOn a (fun x => Quot.inductionOn b
    (fun y => congrArg (Quot.mk (H0Rel R)) (R.mul_smul_left 0 0 c x y)))
  mul_smul_right c a b := Quot.inductionOn a (fun x => Quot.inductionOn b
    (fun y => congrArg (Quot.mk (H0Rel R)) (R.mul_smul_right 0 0 c x y)))

/-- Unit of the `H^0 ⊣ ι` adjunction: `R → ι(H^0(R))`. -/
private def h0Unit {k : FieldData} (R : DGAlgLe0 k) : DGAlgLe0Hom R (iotaAlg k (H0Alg R)) where
  map
    | 0, x => Quot.mk (H0Rel R) x
    | _ + 1, _ => PUnit.unit
  map_zero
    | 0 => rfl
    | _ + 1 => rfl
  map_add
    | 0, _, _ => rfl
    | _ + 1, _, _ => rfl
  map_smul
    | 0, _, _ => rfl
    | _ + 1, _, _ => rfl
  map_d
    | 0, z => Quot.sound ⟨z, by
        have hnz : R.neg 0 (R.zero 0) = R.zero 0 :=
          (ch_neg_unique R.toChLe0 0 (R.zero_add 0 (R.zero 0))).symm
        rw [hnz, ch_add_zero R.toChLe0]⟩
    | _ + 1, _ => rfl
  map_one := rfl
  map_mul
    | 0, 0, _, _ => rfl
    | 0, _ + 1, _, _ => rfl
    | _ + 1, 0, _, _ => rfl
    | _ + 1, _ + 1, _, _ => rfl

private theorem h0_reflection (k : FieldData) :
    ∃ (H0 : DGAlgLe0 k → KAlg k) (unit : ∀ R, DGAlgLe0Hom R (iotaAlg k (H0 R))),
      (∀ (R : DGAlgLe0 k) (A : KAlg k) (φ : DGAlgLe0Hom R (iotaAlg k A)),
        ∃! ψ : KAlgHom (H0 R) A,
          ∀ n x, (iotaHom ψ).map n ((unit R).map n x) = φ.map n x) ∧
      (∀ A : KAlg k, Nonempty (KAlgIso (H0 (iotaAlg k A)) A)) := by
  refine ⟨H0Alg, h0Unit, ?_, ?_⟩
  · intro R A φ
    have hresp : ∀ x y, H0Rel R x y → φ.map 0 x = φ.map 0 y := by
      intro x y ⟨z, hz⟩
      have hd : A.add (φ.map 0 x) (A.neg (φ.map 0 y)) = A.zero := by
        have h1 : φ.map 0 (R.d 0 z) = A.zero := φ.map_d 0 z
        rw [hz, φ.map_add 0, chHom_map_neg φ.toChLe0Hom 0] at h1
        exact h1
      let a : A.Carrier := φ.map 0 x
      let b : A.Carrier := φ.map 0 y
      calc a = A.add a A.zero := (alg_add_zero A a).symm
        _ = A.add a (A.add (A.neg b) b) := by rw [A.add_left_neg]
        _ = A.add (A.add a (A.neg b)) b := (A.add_assoc a (A.neg b) b).symm
        _ = b := by rw [hd, A.zero_add]
    let ψ : KAlgHom (H0Alg R) A := {
      toFun := Quot.lift (φ.map 0) hresp
      map_zero := φ.map_zero 0
      map_one := φ.map_one
      map_add a b := Quot.inductionOn a (fun x => Quot.inductionOn b (fun y => φ.map_add 0 x y))
      map_mul a b := Quot.inductionOn a (fun x => Quot.inductionOn b (fun y => φ.map_mul 0 0 x y))
      map_smul c a := Quot.inductionOn a (fun x => φ.map_smul 0 c x)
    }
    refine ⟨ψ, ?_, ?_⟩
    · intro n x; cases n with | zero => rfl | succ _ => rfl
    · intro ψ' hψ'
      apply algHom_ext
      intro q
      exact Quot.inductionOn q (fun x => hψ' 0 x)
  · intro A
    have hresp : ∀ x y, H0Rel (iotaAlg k A) x y → x = y := by
      intro x y ⟨_, hz⟩
      let a : A.Carrier := x
      let b : A.Carrier := y
      have h0 : A.add a (A.neg b) = A.zero := hz.symm
      calc a = A.add a A.zero := (alg_add_zero A a).symm
        _ = A.add a (A.add (A.neg b) b) := by rw [A.add_left_neg]
        _ = A.add (A.add a (A.neg b)) b := (A.add_assoc a (A.neg b) b).symm
        _ = b := by rw [h0, A.zero_add]
    let toH : KAlgHom (H0Alg (iotaAlg k A)) A := {
      toFun := Quot.lift (fun x => x) hresp
      map_zero := rfl
      map_one := rfl
      map_add a b := Quot.inductionOn a (fun _ => Quot.inductionOn b (fun _ => rfl))
      map_mul a b := Quot.inductionOn a (fun _ => Quot.inductionOn b (fun _ => rfl))
      map_smul _ a := Quot.inductionOn a (fun _ => rfl)
    }
    let invH : KAlgHom A (H0Alg (iotaAlg k A)) := {
      toFun := Quot.mk (H0Rel (iotaAlg k A))
      map_zero := rfl
      map_one := rfl
      map_add _ _ := rfl
      map_mul _ _ := rfl
      map_smul _ _ := rfl
    }
    exact ⟨⟨toH, invH, fun a => Quot.inductionOn a (fun _ => rfl), fun _ => rfl⟩⟩

private theorem iota_preserves_prod (k : FieldData) (A B : KAlg k) :
    ∃ (P : KAlg k) (p₁ : KAlgHom P A) (p₂ : KAlgHom P B),
      ∀ (R : DGAlgLe0 k) (f : DGAlgLe0Hom R (iotaAlg k A)) (g : DGAlgLe0Hom R (iotaAlg k B)),
        ∃! h : DGAlgLe0Hom R (iotaAlg k P),
          (∀ n x, (iotaHom p₁).map n (h.map n x) = f.map n x) ∧
          (∀ n x, (iotaHom p₂).map n (h.map n x) = g.map n x) := by
  let P : KAlg k := {
    Carrier := A.Carrier × B.Carrier
    zero := (A.zero, B.zero)
    one := (A.one, B.one)
    add x y := (A.add x.1 y.1, B.add x.2 y.2)
    neg x := (A.neg x.1, B.neg x.2)
    mul x y := (A.mul x.1 y.1, B.mul x.2 y.2)
    smul c x := (A.smul c x.1, B.smul c x.2)
    add_assoc x y z := Prod.ext (A.add_assoc _ _ _) (B.add_assoc _ _ _)
    zero_add x := Prod.ext (A.zero_add _) (B.zero_add _)
    add_left_neg x := Prod.ext (A.add_left_neg _) (B.add_left_neg _)
    add_comm x y := Prod.ext (A.add_comm _ _) (B.add_comm _ _)
    mul_assoc x y z := Prod.ext (A.mul_assoc _ _ _) (B.mul_assoc _ _ _)
    one_mul x := Prod.ext (A.one_mul _) (B.one_mul _)
    mul_one x := Prod.ext (A.mul_one _) (B.mul_one _)
    left_distrib x y z := Prod.ext (A.left_distrib _ _ _) (B.left_distrib _ _ _)
    right_distrib x y z := Prod.ext (A.right_distrib _ _ _) (B.right_distrib _ _ _)
    smul_one x := Prod.ext (A.smul_one _) (B.smul_one _)
    smul_mul c d x := Prod.ext (A.smul_mul _ _ _) (B.smul_mul _ _ _)
    smul_add c x y := Prod.ext (A.smul_add _ _ _) (B.smul_add _ _ _)
    add_smul c d x := Prod.ext (A.add_smul _ _ _) (B.add_smul _ _ _)
    mul_smul_left c x y := Prod.ext (A.mul_smul_left _ _ _) (B.mul_smul_left _ _ _)
    mul_smul_right c x y := Prod.ext (A.mul_smul_right _ _ _) (B.mul_smul_right _ _ _)
  }
  let p₁ : KAlgHom P A := ⟨Prod.fst, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  let p₂ : KAlgHom P B := ⟨Prod.snd, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  refine ⟨P, p₁, p₂, ?_⟩
  intro R f g
  let h : DGAlgLe0Hom R (iotaAlg k P) := {
    map
      | 0, x => (f.map 0 x, g.map 0 x)
      | _ + 1, _ => PUnit.unit
    map_zero
      | 0 => Prod.ext (f.map_zero 0) (g.map_zero 0)
      | _ + 1 => rfl
    map_add
      | 0, x, y => Prod.ext (f.map_add 0 x y) (g.map_add 0 x y)
      | _ + 1, _, _ => rfl
    map_smul
      | 0, c, x => Prod.ext (f.map_smul 0 c x) (g.map_smul 0 c x)
      | _ + 1, _, _ => rfl
    map_d
      | 0, x => Prod.ext (f.map_d 0 x) (g.map_d 0 x)
      | _ + 1, _ => rfl
    map_one := Prod.ext f.map_one g.map_one
    map_mul
      | 0, 0, a, b => Prod.ext (f.map_mul 0 0 a b) (g.map_mul 0 0 a b)
      | 0, _ + 1, _, _ => rfl
      | _ + 1, 0, _, _ => rfl
      | _ + 1, _ + 1, _, _ => rfl
  }
  refine ⟨h, ⟨fun n x => by cases n <;> rfl, fun n x => by cases n <;> rfl⟩, ?_⟩
  intro h' ⟨h1, h2⟩
  apply dgAlgHom_ext
  intro n x
  cases n with
  | zero => exact Prod.ext (h1 0 x) (h2 0 x)
  | succ _ => rfl

private theorem iota_preserves_eq (k : FieldData) (A B : KAlg k) (u v : KAlgHom A B) :
    ∃ (E : KAlg k) (e : KAlgHom E A),
      (∀ x, u.toFun (e.toFun x) = v.toFun (e.toFun x)) ∧
      (∀ (R : DGAlgLe0 k) (h : DGAlgLe0Hom R (iotaAlg k A)),
        (∀ n x, (iotaHom u).map n (h.map n x) = (iotaHom v).map n (h.map n x)) →
        ∃! t : DGAlgLe0Hom R (iotaAlg k E),
          ∀ n x, (iotaHom e).map n (t.map n x) = h.map n x) := by
  let E : KAlg k := {
    Carrier := { a : A.Carrier // u.toFun a = v.toFun a }
    zero := ⟨A.zero, by rw [u.map_zero, v.map_zero]⟩
    one := ⟨A.one, by rw [u.map_one, v.map_one]⟩
    add x y := ⟨A.add x.1 y.1, by rw [u.map_add, v.map_add, x.2, y.2]⟩
    neg x := ⟨A.neg x.1, by rw [algHom_map_neg u, algHom_map_neg v, x.2]⟩
    mul x y := ⟨A.mul x.1 y.1, by rw [u.map_mul, v.map_mul, x.2, y.2]⟩
    smul c x := ⟨A.smul c x.1, by rw [u.map_smul, v.map_smul, x.2]⟩
    add_assoc x y z := Subtype.ext (A.add_assoc _ _ _)
    zero_add x := Subtype.ext (A.zero_add _)
    add_left_neg x := Subtype.ext (A.add_left_neg _)
    add_comm x y := Subtype.ext (A.add_comm _ _)
    mul_assoc x y z := Subtype.ext (A.mul_assoc _ _ _)
    one_mul x := Subtype.ext (A.one_mul _)
    mul_one x := Subtype.ext (A.mul_one _)
    left_distrib x y z := Subtype.ext (A.left_distrib _ _ _)
    right_distrib x y z := Subtype.ext (A.right_distrib _ _ _)
    smul_one x := Subtype.ext (A.smul_one _)
    smul_mul c d x := Subtype.ext (A.smul_mul _ _ _)
    smul_add c x y := Subtype.ext (A.smul_add _ _ _)
    add_smul c d x := Subtype.ext (A.add_smul _ _ _)
    mul_smul_left c x y := Subtype.ext (A.mul_smul_left _ _ _)
    mul_smul_right c x y := Subtype.ext (A.mul_smul_right _ _ _)
  }
  let e : KAlgHom E A := ⟨Subtype.val, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  refine ⟨E, e, fun x => x.2, ?_⟩
  intro R h heq
  let t : DGAlgLe0Hom R (iotaAlg k E) := {
    map
      | 0, x => ⟨h.map 0 x, heq 0 x⟩
      | _ + 1, _ => PUnit.unit
    map_zero
      | 0 => Subtype.ext (h.map_zero 0)
      | _ + 1 => rfl
    map_add
      | 0, x, y => Subtype.ext (h.map_add 0 x y)
      | _ + 1, _, _ => rfl
    map_smul
      | 0, c, x => Subtype.ext (h.map_smul 0 c x)
      | _ + 1, _, _ => rfl
    map_d
      | 0, x => Subtype.ext (h.map_d 0 x)
      | _ + 1, _ => rfl
    map_one := Subtype.ext h.map_one
    map_mul
      | 0, 0, a, b => Subtype.ext (h.map_mul 0 0 a b)
      | 0, _ + 1, _, _ => rfl
      | _ + 1, 0, _, _ => rfl
      | _ + 1, _ + 1, _, _ => rfl
  }
  refine ⟨t, fun n x => by cases n <;> rfl, ?_⟩
  intro t' ht'
  apply dgAlgHom_ext
  intro n x
  cases n with
  | zero => exact Subtype.ext (ht' 0 x)
  | succ _ => rfl

/-! ## 2. Refutation of the Naive Yoneda / Limit / Chain-Enrichment Attempts -/

private theorem field_right_distrib {k : FieldData} (a b c : k.Carrier) :
    k.mul (k.add a b) c = k.add (k.mul a c) (k.mul b c) := by
  rw [k.mul_comm, k.left_distrib, k.mul_comm c a, k.mul_comm c b]

private theorem field_mul_smul_right {k : FieldData} (c a b : k.Carrier) :
    k.mul a (k.mul c b) = k.mul c (k.mul a b) := by
  rw [← k.mul_assoc, k.mul_comm a c, k.mul_assoc]

private abbrev dualCarrier (k : FieldData) : Nat → Type
  | 0 => k.Carrier
  | 1 => k.Carrier
  | _ + 2 => PUnit

private def dualMul (k : FieldData) :
    ∀ p q, dualCarrier k p → dualCarrier k q → dualCarrier k (p + q)
  | 0, 0, a, b => k.mul a b
  | 1, 0, a, b => k.mul a b
  | _ + 2, 0, _, _ => PUnit.unit
  | 0, 1, a, b => k.mul a b
  | _ + 1, 1, _, _ => PUnit.unit
  | _, _ + 2, _, _ => PUnit.unit

/-- The square-zero dg-algebra `k[ε]/(ε²)` with `|ε| = -1` and `d = 0`. -/
private theorem field_neg_zero (k : FieldData) : k.neg k.zero = k.zero := by
  calc k.neg k.zero = k.add (k.neg k.zero) k.zero := (field_add_zero _).symm
    _ = k.zero := k.add_left_neg k.zero

private theorem dualCarrier_subsingleton (k : FieldData) (m : Nat) (hm : 2 ≤ m)
    (x y : dualCarrier k m) : x = y := by
  match m, hm, x, y with
  | _ + 2, _, PUnit.unit, PUnit.unit => rfl

private abbrev dualNumDGAlg (k : FieldData) : DGAlgLe0 k where
  Carrier := dualCarrier k
  zero
    | 0 => k.zero
    | 1 => k.zero
    | _ + 2 => PUnit.unit
  add
    | 0, a, b => k.add a b
    | 1, a, b => k.add a b
    | _ + 2, _, _ => PUnit.unit
  neg
    | 0, a => k.neg a
    | 1, a => k.neg a
    | _ + 2, _ => PUnit.unit
  smul
    | 0, c, a => k.mul c a
    | 1, c, a => k.mul c a
    | _ + 2, _, _ => PUnit.unit
  add_assoc
    | 0, a, b, c => k.add_assoc a b c
    | 1, a, b, c => k.add_assoc a b c
    | _ + 2, _, _, _ => rfl
  zero_add
    | 0, a => k.zero_add a
    | 1, a => k.zero_add a
    | _ + 2, _ => rfl
  add_left_neg
    | 0, a => k.add_left_neg a
    | 1, a => k.add_left_neg a
    | _ + 2, _ => rfl
  add_comm
    | 0, a, b => k.add_comm a b
    | 1, a, b => k.add_comm a b
    | _ + 2, _, _ => rfl
  smul_one
    | 0, a => k.one_mul a
    | 1, a => k.one_mul a
    | _ + 2, _ => rfl
  smul_mul
    | 0, c, d, a => k.mul_assoc c d a
    | 1, c, d, a => k.mul_assoc c d a
    | _ + 2, _, _, _ => rfl
  smul_add
    | 0, c, a, b => k.left_distrib c a b
    | 1, c, a, b => k.left_distrib c a b
    | _ + 2, _, _, _ => rfl
  add_smul
    | 0, c, d, a => field_right_distrib c d a
    | 1, c, d, a => field_right_distrib c d a
    | _ + 2, _, _, _ => rfl
  d
    | 0, _ => k.zero
    | 1, _ => k.zero
    | _ + 2, _ => PUnit.unit
  d_zero
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl
  d_add
    | 0, _, _ => (k.zero_add k.zero).symm
    | 1, _, _ => (k.zero_add k.zero).symm
    | _ + 2, _, _ => rfl
  d_smul
    | 0, c, _ => (field_mul_zero c).symm
    | 1, c, _ => (field_mul_zero c).symm
    | _ + 2, _, _ => rfl
  d_comp
    | 0, _ => rfl
    | 1, _ => rfl
    | _ + 2, _ => rfl
  one := k.one
  mul := dualMul k
  mul_assoc
    | 0, 0, 0, a, b, c => k.mul_assoc a b c
    | 0, 0, 1, a, b, c => k.mul_assoc a b c
    | 0, 1, 0, a, b, c => k.mul_assoc a b c
    | 1, 0, 0, a, b, c => k.mul_assoc a b c
    | 0, 0, _ + 2, _, _, _ => dualCarrier_subsingleton k _ (by omega) _ _
    | 0, 1, _ + 1, _, _, _ => dualCarrier_subsingleton k _ (by omega) _ _
    | 0, _ + 2, 0, _, _, _ => dualCarrier_subsingleton k _ (by omega) _ _
    | 0, _ + 2, _ + 1, _, _, _ => dualCarrier_subsingleton k _ (by omega) _ _
    | 1, 0, _ + 1, _, _, _ => dualCarrier_subsingleton k _ (by omega) _ _
    | 1, _ + 1, 0, _, _, _ => dualCarrier_subsingleton k _ (by omega) _ _
    | 1, _ + 1, _ + 1, _, _, _ => dualCarrier_subsingleton k _ (by omega) _ _
    | _ + 2, 0, 0, _, _, _ => dualCarrier_subsingleton k _ (by omega) _ _
    | _ + 2, 0, _ + 1, _, _, _ => dualCarrier_subsingleton k _ (by omega) _ _
    | _ + 2, _ + 1, 0, _, _, _ => dualCarrier_subsingleton k _ (by omega) _ _
    | _ + 2, _ + 1, _ + 1, _, _, _ => dualCarrier_subsingleton k _ (by omega) _ _
  one_mul
    | 0, a => k.one_mul a
    | 1, a => k.one_mul a
    | _ + 2, _ => rfl
  mul_one
    | 0, a => field_mul_one a
    | 1, a => field_mul_one a
    | _ + 2, _ => rfl
  left_distrib
    | 0, 0, a, b, c => k.left_distrib a b c
    | 1, 0, a, b, c => k.left_distrib a b c
    | _ + 2, 0, _, _, _ => rfl
    | 0, 1, a, b, c => k.left_distrib a b c
    | _ + 1, 1, _, _, _ => rfl
    | _, _ + 2, _, _, _ => rfl
  right_distrib
    | 0, 0, a, b, c => field_right_distrib a b c
    | 1, 0, a, b, c => field_right_distrib a b c
    | _ + 2, 0, _, _, _ => rfl
    | 0, 1, a, b, c => field_right_distrib a b c
    | _ + 1, 1, _, _, _ => rfl
    | _, _ + 2, _, _, _ => rfl
  mul_smul_left
    | 0, 0, c, a, b => k.mul_assoc c a b
    | 1, 0, c, a, b => k.mul_assoc c a b
    | _ + 2, 0, _, _, _ => rfl
    | 0, 1, c, a, b => k.mul_assoc c a b
    | _ + 1, 1, _, _, _ => rfl
    | _, _ + 2, _, _, _ => rfl
  mul_smul_right
    | 0, 0, c, a, b => field_mul_smul_right c a b
    | 1, 0, c, a, b => field_mul_smul_right c a b
    | _ + 2, 0, _, _, _ => rfl
    | 0, 1, c, a, b => field_mul_smul_right c a b
    | _ + 1, 1, _, _, _ => rfl
    | _, _ + 2, _, _, _ => rfl
  leibniz_right0
    | 0, _, b => (field_zero_mul b).symm
    | 1, _, b => (field_zero_mul b).symm
    | _ + 2, _, _ => rfl
  leibniz_left0
    | 0, a, _ => (field_mul_zero a).symm
    | 1, a, _ => (field_mul_zero a).symm
    | _ + 2, _, _ => rfl
  leibniz_pos
    | 0, 0, a, b => by
      change k.zero = k.add (k.mul k.zero b) (k.neg (k.mul a k.zero))
      rw [field_zero_mul, field_mul_zero, field_neg_zero, k.zero_add]
    | 0, _ + 1, _, _ => rfl
    | _ + 1, 0, _, _ => rfl
    | _ + 1, _ + 1, _, _ => rfl

private theorem obstruction_neg_cohom (k : FieldData) :
    ∃ R : DGAlgLe0 k,
      HasNonzeroNegCohom R.toChLe0 0 ∧
      (∀ (A : KAlg k) (f : DGAlgLe0Hom R (iotaAlg k A)), ¬ IsQuasiIso f.toChLe0Hom) ∧
      (∀ (A : KAlg k) (f : DGAlgLe0Hom (iotaAlg k A) R), ¬ IsQuasiIso f.toChLe0Hom) := by
  have hnc : HasNonzeroNegCohom (dualNumDGAlg k).toChLe0 0 := by
    refine ⟨k.one, rfl, ?_⟩
    rintro ⟨_, h⟩
    exact k.zero_ne_one h
  refine ⟨dualNumDGAlg k, hnc, ?_, ?_⟩
  · intro A f hqi
    obtain ⟨_, _, _, hinj⟩ := hqi
    have hcb : IsCoboundary (iotaAlg k A).toChLe0 1 (f.map 1 k.one) := ⟨PUnit.unit, rfl⟩
    have hcbR : IsCoboundary (dualNumDGAlg k).toChLe0 1 k.one := hinj 0 k.one rfl hcb
    obtain ⟨_, h⟩ := hcbR
    exact k.zero_ne_one h
  · intro A f hqi
    obtain ⟨_, _, hsurj, _⟩ := hqi
    obtain ⟨x, _, ⟨_, h⟩⟩ := hsurj 0 k.one rfl
    have hfx : f.map 1 x = k.zero := by
      have : x = PUnit.unit := rfl
      rw [this]
      exact f.map_zero 1
    change k.zero = k.add (f.map 1 x) (k.neg k.one) at h
    rw [hfx, k.zero_add] at h
    have h1 : k.zero = k.one := by
      calc k.zero = k.add k.zero k.one := by rw [k.zero_add]; exact (by
            have h0 : k.add k.zero k.one = k.add (k.neg k.one) k.one := by rw [h]
            rw [k.zero_add, k.add_left_neg] at h0
            exact h0.symm)
        _ = k.one := k.zero_add k.one
    exact k.zero_ne_one h1

private theorem obstruction_yoneda_coprod (k : FieldData) (R : KAlg k) :
    ¬ Nonempty (AlgPShIso (algPShCoprod (yonedaAlg k (baseKAlg k)) (yonedaAlg k (baseKAlg k)))
      (yonedaAlg k R)) := by
  rintro ⟨iso⟩
  let idK := KAlgHom.id (baseKAlg k)
  let x1 : (algPShCoprod (yonedaAlg k (baseKAlg k)) (yonedaAlg k (baseKAlg k))).Obj (baseKAlg k) :=
    Sum.inl idK
  let x2 : (algPShCoprod (yonedaAlg k (baseKAlg k)) (yonedaAlg k (baseKAlg k))).Obj (baseKAlg k) :=
    Sum.inr idK
  have hsub : ∀ f g : KAlgHom (baseKAlg k) R, f = g := by
    intro f g
    apply algHom_ext
    intro c
    have hf : f.toFun c = R.smul c R.one := by
      calc f.toFun c = f.toFun ((baseKAlg k).smul c (baseKAlg k).one) := by
            rw [show (baseKAlg k).smul c (baseKAlg k).one = c from field_mul_one c]
        _ = R.smul c (f.toFun (baseKAlg k).one) := f.map_smul c _
        _ = R.smul c R.one := by rw [f.map_one]
    have hg : g.toFun c = R.smul c R.one := by
      calc g.toFun c = g.toFun ((baseKAlg k).smul c (baseKAlg k).one) := by
            rw [show (baseKAlg k).smul c (baseKAlg k).one = c from field_mul_one c]
        _ = R.smul c (g.toFun (baseKAlg k).one) := g.map_smul c _
        _ = R.smul c R.one := by rw [g.map_one]
    rw [hf, hg]
  have heq : iso.toFun (baseKAlg k) x1 = iso.toFun (baseKAlg k) x2 := hsub _ _
  have h12 : x1 = x2 := by
    calc x1 = iso.invFun (baseKAlg k) (iso.toFun (baseKAlg k) x1) := (iso.left_inv _ _).symm
      _ = iso.invFun (baseKAlg k) (iso.toFun (baseKAlg k) x2) := by rw [heq]
      _ = x2 := iso.left_inv _ _
  dsimp only [x1, x2] at h12
  cases h12

private theorem obstruction_enrichment (k : FieldData) (A B : KAlg k) (hB : B.zero ≠ B.one) :
    (¬ ∃ f : KAlgHom A B, ∀ a, f.toFun a = B.zero) ∧
    (∀ f g : KAlgHom A B, ¬ ∃ h : KAlgHom A B, ∀ a, h.toFun a = B.add (f.toFun a) (g.toFun a)) := by
  constructor
  · rintro ⟨f, hf⟩
    exact hB ((hf A.one).symm.trans f.map_one)
  · intro f g
    rintro ⟨h, hh⟩
    have h1 : B.one = B.add B.one B.one := by
      calc B.one = h.toFun A.one := h.map_one.symm
        _ = B.add (f.toFun A.one) (g.toFun A.one) := hh A.one
        _ = B.add B.one B.one := by rw [f.map_one, g.map_one]
    have h0 : B.zero = B.one := by
      calc B.zero = B.add (B.neg B.one) B.one := (B.add_left_neg B.one).symm
        _ = B.add (B.neg B.one) (B.add B.one B.one) := by rw [← h1]
        _ = B.add (B.add (B.neg B.one) B.one) B.one := (B.add_assoc _ _ _).symm
        _ = B.one := by rw [B.add_left_neg, B.zero_add]
    exact hB h0

/-! ## 3. Free Associative `k`-Algebras and the Lawvere Equivalence `Alg_k ≃ Fun^×(FreeAlg_k^op, Set)` -/

/-- Formal expressions for the free associative unital `k`-algebra on `n` generators. -/
private inductive FreeExpr (k : FieldData) (n : Nat) : Type
  | zero : FreeExpr k n
  | one : FreeExpr k n
  | var : Fin n → FreeExpr k n
  | add : FreeExpr k n → FreeExpr k n → FreeExpr k n
  | neg : FreeExpr k n → FreeExpr k n
  | mul : FreeExpr k n → FreeExpr k n → FreeExpr k n
  | smul : k.Carrier → FreeExpr k n → FreeExpr k n

/-- Congruence relation imposing the associative unital `k`-algebra axioms. -/
private inductive FreeRel (k : FieldData) (n : Nat) : FreeExpr k n → FreeExpr k n → Prop
  | refl (x) : FreeRel k n x x
  | symm {x y} : FreeRel k n x y → FreeRel k n y x
  | trans {x y z} : FreeRel k n x y → FreeRel k n y z → FreeRel k n x z
  | add_congr {x₁ x₂ y₁ y₂} : FreeRel k n x₁ x₂ → FreeRel k n y₁ y₂ → FreeRel k n (.add x₁ y₁) (.add x₂ y₂)
  | neg_congr {x₁ x₂} : FreeRel k n x₁ x₂ → FreeRel k n (.neg x₁) (.neg x₂)
  | mul_congr {x₁ x₂ y₁ y₂} : FreeRel k n x₁ x₂ → FreeRel k n y₁ y₂ → FreeRel k n (.mul x₁ y₁) (.mul x₂ y₂)
  | smul_congr (c) {x₁ x₂} : FreeRel k n x₁ x₂ → FreeRel k n (.smul c x₁) (.smul c x₂)
  | add_assoc (a b c) : FreeRel k n (.add (.add a b) c) (.add a (.add b c))
  | zero_add (a) : FreeRel k n (.add .zero a) a
  | add_left_neg (a) : FreeRel k n (.add (.neg a) a) .zero
  | add_comm (a b) : FreeRel k n (.add a b) (.add b a)
  | mul_assoc (a b c) : FreeRel k n (.mul (.mul a b) c) (.mul a (.mul b c))
  | one_mul (a) : FreeRel k n (.mul .one a) a
  | mul_one (a) : FreeRel k n (.mul a .one) a
  | left_distrib (a b c) : FreeRel k n (.mul a (.add b c)) (.add (.mul a b) (.mul a c))
  | right_distrib (a b c) : FreeRel k n (.mul (.add a b) c) (.add (.mul a c) (.mul b c))
  | smul_one (a) : FreeRel k n (.smul k.one a) a
  | smul_mul (c d a) : FreeRel k n (.smul (k.mul c d) a) (.smul c (.smul d a))
  | smul_add (c a b) : FreeRel k n (.smul c (.add a b)) (.add (.smul c a) (.smul c b))
  | add_smul (c d a) : FreeRel k n (.smul (k.add c d) a) (.add (.smul c a) (.smul d a))
  | mul_smul_left (c a b) : FreeRel k n (.mul (.smul c a) b) (.smul c (.mul a b))
  | mul_smul_right (c a b) : FreeRel k n (.mul a (.smul c b)) (.smul c (.mul a b))

private def evalFreeExpr {k : FieldData} {n : Nat} (A : KAlg k) (v : Fin n → A.Carrier) :
    FreeExpr k n → A.Carrier
  | .zero => A.zero
  | .one => A.one
  | .var i => v i
  | .add a b => A.add (evalFreeExpr A v a) (evalFreeExpr A v b)
  | .neg a => A.neg (evalFreeExpr A v a)
  | .mul a b => A.mul (evalFreeExpr A v a) (evalFreeExpr A v b)
  | .smul c a => A.smul c (evalFreeExpr A v a)

private theorem evalFreeExpr_sound {k : FieldData} {n : Nat} (A : KAlg k) (v : Fin n → A.Carrier)
    {e₁ e₂ : FreeExpr k n} (h : FreeRel k n e₁ e₂) :
    evalFreeExpr A v e₁ = evalFreeExpr A v e₂ := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | add_congr _ _ ih1 ih2 => exact congrArg₂ A.add ih1 ih2
  | neg_congr _ ih => exact congrArg A.neg ih
  | mul_congr _ _ ih1 ih2 => exact congrArg₂ A.mul ih1 ih2
  | smul_congr c _ ih => exact congrArg (A.smul c) ih
  | add_assoc a b c => exact A.add_assoc _ _ _
  | zero_add a => exact A.zero_add _
  | add_left_neg a => exact A.add_left_neg _
  | add_comm a b => exact A.add_comm _ _
  | mul_assoc a b c => exact A.mul_assoc _ _ _
  | one_mul a => exact A.one_mul _
  | mul_one a => exact A.mul_one _
  | left_distrib a b c => exact A.left_distrib _ _ _
  | right_distrib a b c => exact A.right_distrib _ _ _
  | smul_one a => exact A.smul_one _
  | smul_mul c d a => exact A.smul_mul _ _ _
  | smul_add c a b => exact A.smul_add _ _ _
  | add_smul c d a => exact A.add_smul _ _ _
  | mul_smul_left c a b => exact A.mul_smul_left _ _ _
  | mul_smul_right c a b => exact A.mul_smul_right _ _ _

private abbrev freeKAlg (k : FieldData) (n : Nat) : KAlg k where
  Carrier := Quot (FreeRel k n)
  zero := Quot.mk (FreeRel k n) .zero
  one := Quot.mk (FreeRel k n) .one
  add := quotBinMap .add (fun _ _ _ h => .add_congr (.refl _) h) (fun _ _ _ h => .add_congr h (.refl _))
  neg := Quot.map .neg (fun _ _ h => .neg_congr h)
  mul := quotBinMap .mul (fun _ _ _ h => .mul_congr (.refl _) h) (fun _ _ _ h => .mul_congr h (.refl _))
  smul c := Quot.map (.smul c) (fun _ _ h => .smul_congr c h)
  add_assoc a b c := Quot.inductionOn a (fun x => Quot.inductionOn b (fun y => Quot.inductionOn c
    (fun z => Quot.sound (.add_assoc x y z))))
  zero_add a := Quot.inductionOn a (fun x => Quot.sound (.zero_add x))
  add_left_neg a := Quot.inductionOn a (fun x => Quot.sound (.add_left_neg x))
  add_comm a b := Quot.inductionOn a (fun x => Quot.inductionOn b (fun y => Quot.sound (.add_comm x y)))
  mul_assoc a b c := Quot.inductionOn a (fun x => Quot.inductionOn b (fun y => Quot.inductionOn c
    (fun z => Quot.sound (.mul_assoc x y z))))
  one_mul a := Quot.inductionOn a (fun x => Quot.sound (.one_mul x))
  mul_one a := Quot.inductionOn a (fun x => Quot.sound (.mul_one x))
  left_distrib a b c := Quot.inductionOn a (fun x => Quot.inductionOn b (fun y => Quot.inductionOn c
    (fun z => Quot.sound (.left_distrib x y z))))
  right_distrib a b c := Quot.inductionOn a (fun x => Quot.inductionOn b (fun y => Quot.inductionOn c
    (fun z => Quot.sound (.right_distrib x y z))))
  smul_one a := Quot.inductionOn a (fun x => Quot.sound (.smul_one x))
  smul_mul c d a := Quot.inductionOn a (fun x => Quot.sound (.smul_mul c d x))
  smul_add c a b := Quot.inductionOn a (fun x => Quot.inductionOn b (fun y => Quot.sound (.smul_add c x y)))
  add_smul c d a := Quot.inductionOn a (fun x => Quot.sound (.add_smul c d x))
  mul_smul_left c a b := Quot.inductionOn a (fun x => Quot.inductionOn b
    (fun y => Quot.sound (.mul_smul_left c x y)))
  mul_smul_right c a b := Quot.inductionOn a (fun x => Quot.inductionOn b
    (fun y => Quot.sound (.mul_smul_right c x y)))

private abbrev freeAlgSystem (k : FieldData) : FreeAlgSystem k where
  alg := freeKAlg k
  gen n i := Quot.mk (FreeRel k n) (.var i)
  lift A v := {
    toFun := Quot.lift (evalFreeExpr A v) (fun _ _ h => evalFreeExpr_sound A v h)
    map_zero := rfl
    map_one := rfl
    map_add a b := Quot.inductionOn a (fun _ => Quot.inductionOn b (fun _ => rfl))
    map_mul a b := Quot.inductionOn a (fun _ => Quot.inductionOn b (fun _ => rfl))
    map_smul _ a := Quot.inductionOn a (fun _ => rfl)
  }
  lift_gen _ _ _ := rfl
  lift_unique f g h := by
    apply algHom_ext
    intro q
    refine Quot.inductionOn q (fun e => ?_)
    induction e with
    | zero => exact f.map_zero.trans g.map_zero.symm
    | one => exact f.map_one.trans g.map_one.symm
    | var i => exact h i
    | add e₁ e₂ ih1 ih2 =>
      change f.toFun ((freeKAlg k _).add (Quot.mk _ e₁) (Quot.mk _ e₂)) =
        g.toFun ((freeKAlg k _).add (Quot.mk _ e₁) (Quot.mk _ e₂))
      rw [f.map_add, g.map_add, ih1, ih2]
    | neg e₁ ih =>
      change f.toFun ((freeKAlg k _).neg (Quot.mk _ e₁)) =
        g.toFun ((freeKAlg k _).neg (Quot.mk _ e₁))
      rw [algHom_map_neg f, algHom_map_neg g, ih]
    | mul e₁ e₂ ih1 ih2 =>
      change f.toFun ((freeKAlg k _).mul (Quot.mk _ e₁) (Quot.mk _ e₂)) =
        g.toFun ((freeKAlg k _).mul (Quot.mk _ e₁) (Quot.mk _ e₂))
      rw [f.map_mul, g.map_mul, ih1, ih2]
    | smul c e₁ ih =>
      change f.toFun ((freeKAlg k _).smul c (Quot.mk _ e₁)) =
        g.toFun ((freeKAlg k _).smul c (Quot.mk _ e₁))
      rw [f.map_smul, g.map_smul, ih]

/-- Restricted Yoneda functor `Y : Alg_k → ProdPresPSh F`. -/
private abbrev lawvereY {k : FieldData} (F : FreeAlgSystem k) (A : KAlg k) : ProdPresPSh F where
  Obj n := KAlgHom (F.alg n) A
  map f h := KAlgHom.comp h f
  map_id _ _ := rfl
  map_comp _ _ _ := rfl
  equivFin n := {
    toFun := fun h i => h.toFun (F.gen n i) |> fun a => F.lift A (fun _ => a)
    invFun := fun v => F.lift A (fun i => (v i).toFun (F.gen 1 ⟨0, Nat.zero_lt_one⟩))
    left_inv := fun h => by
      apply F.lift_unique
      intro i
      rw [F.lift_gen, F.lift_gen]
    right_inv := fun v => funext (fun i => by
      apply F.lift_unique
      intro j
      have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt)
      subst hj
      rw [F.lift_gen, F.lift_gen])
  }
  equivFin_apply n h i := by
    apply F.lift_unique
    intro j
    have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt)
    subst hj
    show (F.lift A (fun _ => h.toFun (F.gen n i))).toFun (F.gen 1 ⟨0, Nat.zero_lt_one⟩) =
      h.toFun ((F.coordHom n i).toFun (F.gen 1 ⟨0, Nat.zero_lt_one⟩))
    rw [F.lift_gen]
    exact congrArg h.toFun (F.lift_gen (F.alg n) (fun _ => F.gen n i) ⟨0, Nat.zero_lt_one⟩).symm

/-- Functorial action of `lawvereY` on `KAlgHom`. -/
private def lawvereYHom {k : FieldData} (F : FreeAlgSystem k) {A B : KAlg k} (f : KAlgHom A B) :
    ProdPresPShHom (lawvereY F A) (lawvereY F B) where
  app _ h := KAlgHom.comp f h
  nat _ _ := rfl

/-- Universal operation morphisms in `FreeAlg_k`. -/
private def uZero {k : FieldData} (F : FreeAlgSystem k) : KAlgHom (F.alg 1) (F.alg 0) :=
  F.lift (F.alg 0) (fun _ => (F.alg 0).zero)

private def uOne {k : FieldData} (F : FreeAlgSystem k) : KAlgHom (F.alg 1) (F.alg 0) :=
  F.lift (F.alg 0) (fun _ => (F.alg 0).one)

private def uAdd {k : FieldData} (F : FreeAlgSystem k) : KAlgHom (F.alg 1) (F.alg 2) :=
  F.lift (F.alg 2) (fun _ => (F.alg 2).add (F.gen 2 ⟨0, by omega⟩) (F.gen 2 ⟨1, by omega⟩))

private def uNeg {k : FieldData} (F : FreeAlgSystem k) : KAlgHom (F.alg 1) (F.alg 1) :=
  F.lift (F.alg 1) (fun _ => (F.alg 1).neg (F.gen 1 ⟨0, by omega⟩))

private def uMul {k : FieldData} (F : FreeAlgSystem k) : KAlgHom (F.alg 1) (F.alg 2) :=
  F.lift (F.alg 2) (fun _ => (F.alg 2).mul (F.gen 2 ⟨0, by omega⟩) (F.gen 2 ⟨1, by omega⟩))

private def uSmul {k : FieldData} (F : FreeAlgSystem k) (c : k.Carrier) : KAlgHom (F.alg 1) (F.alg 1) :=
  F.lift (F.alg 1) (fun _ => (F.alg 1).smul c (F.gen 1 ⟨0, by omega⟩))

/-- Tuple helper for `Fin 2`. -/
private theorem fin2_all {P : Fin 2 → Prop} (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩) :
    ∀ i : Fin 2, P i := by
  rintro ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact h0
  | 1, _ => exact h1

private def vec2 {α : Type} (a b : α) : Fin 2 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

/-- Tuple helper for `Fin 3`. -/
private def vec3 {α : Type} (a b c : α) : Fin 3 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

/-- Reindexing lemma for `ProdPresPSh`: `X.map (F.lift (F.alg n) w) (equivFin n)⁻¹ v`
equals `(equivFin m)⁻¹ (fun i => X.map (F.lift (F.alg n) (fun _ => w i)) ((equivFin n)⁻¹ v))`. -/
private theorem psh_map_tuple {k : FieldData} {F : FreeAlgSystem k} (X : ProdPresPSh F)
    {m n : Nat} (g : KAlgHom (F.alg m) (F.alg n)) (x : X.Obj n) :
    X.map g x = (X.equivFin m).symm (fun i => X.map (KAlgHom.comp g (F.coordHom m i)) x) := by
  apply (X.equivFin m).injective
  rw [(X.equivFin m).apply_symm_apply]
  funext i
  rw [X.equivFin_apply, ← X.map_comp]

private theorem psh_coord_eval {k : FieldData} {F : FreeAlgSystem k} (X : ProdPresPSh F)
    {n : Nat} (v : Fin n → X.Obj 1) (i : Fin n) :
    X.map (F.coordHom n i) ((X.equivFin n).symm v) = v i := by
  rw [← X.equivFin_apply, (X.equivFin n).apply_symm_apply]

private theorem psh_zero_unique {k : FieldData} {F : FreeAlgSystem k} (X : ProdPresPSh F)
    (x y : X.Obj 0) : x = y := by
  apply (X.equivFin 0).injective
  funext i
  exact Fin.elim0 i

private theorem psh_eval_comp {k : FieldData} {F : FreeAlgSystem k} (X : ProdPresPSh F)
    {m n : Nat} (f : KAlgHom (F.alg 1) (F.alg m)) (g : KAlgHom (F.alg m) (F.alg n))
    (x : X.Obj n) (v : Fin m → X.Obj 1)
    (hv : ∀ i, X.map (KAlgHom.comp g (F.coordHom m i)) x = v i) :
    X.map f ((X.equivFin m).symm v) = X.map (KAlgHom.comp g f) x := by
  have hg : X.map g x = (X.equivFin m).symm v := by
    rw [psh_map_tuple X g x]
    congr 1; funext i; exact hv i
  rw [← hg, ← X.map_comp]

/-- Quasi-inverse functor `E : ProdPresPSh F → Alg_k`. -/
private abbrev lawvereE {k : FieldData} (F : FreeAlgSystem k) (X : ProdPresPSh F) : KAlg k where
  Carrier := X.Obj 1
  zero := X.map (uZero F) ((X.equivFin 0).symm Fin.elim0)
  one := X.map (uOne F) ((X.equivFin 0).symm Fin.elim0)
  add a b := X.map (uAdd F) ((X.equivFin 2).symm (vec2 a b))
  neg a := X.map (uNeg F) a
  mul a b := X.map (uMul F) ((X.equivFin 2).symm (vec2 a b))
  smul c a := X.map (uSmul F c) a
  add_assoc a b c := by
    let x := (X.equivFin 3).symm (vec3 a b c)
    let gL : KAlgHom (F.alg 2) (F.alg 3) :=
      F.lift (F.alg 3) (vec2 ((F.alg 3).add (F.gen 3 ⟨0, by omega⟩) (F.gen 3 ⟨1, by omega⟩)) (F.gen 3 ⟨2, by omega⟩))
    let gR : KAlgHom (F.alg 2) (F.alg 3) :=
      F.lift (F.alg 3) (vec2 (F.gen 3 ⟨0, by omega⟩) ((F.alg 3).add (F.gen 3 ⟨1, by omega⟩) (F.gen 3 ⟨2, by omega⟩)))
    have hL : X.map (uAdd F) ((X.equivFin 2).symm (vec2 (X.map (uAdd F) ((X.equivFin 2).symm (vec2 a b))) c)) =
        X.map (KAlgHom.comp gL (uAdd F)) x := by
      apply psh_eval_comp X (uAdd F) gL x
      refine fin2_all ?_ ?_
      · have h0 : KAlgHom.comp gL (F.coordHom 2 ⟨0, by omega⟩) =
            KAlgHom.comp (F.lift (F.alg 3) (vec2 (F.gen 3 ⟨0, by omega⟩) (F.gen 3 ⟨1, by omega⟩))) (uAdd F) := by
          apply F.lift_unique; intro j
          have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
          simp only [KAlgHom.comp, FreeAlgSystem.coordHom, uAdd, gL]
          rw [F.lift_gen, F.lift_gen, F.lift_gen, (F.lift _ _).map_add, F.lift_gen, F.lift_gen]
          rfl
        rw [h0]
        symm
        apply psh_eval_comp X (uAdd F) _ x
        refine fin2_all ?_ ?_
        · have hc : KAlgHom.comp (F.lift (F.alg 3) (vec2 (F.gen 3 ⟨0, by omega⟩) (F.gen 3 ⟨1, by omega⟩)))
              (F.coordHom 2 ⟨0, by omega⟩) = F.coordHom 3 ⟨0, by omega⟩ := by
            apply F.lift_unique; intro l
            have hl : l = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp l.isLt); subst hl
            simp only [KAlgHom.comp, FreeAlgSystem.coordHom]
            rw [F.lift_gen, F.lift_gen, F.lift_gen]; rfl
          rw [hc, psh_coord_eval]; rfl
        · have hc : KAlgHom.comp (F.lift (F.alg 3) (vec2 (F.gen 3 ⟨0, by omega⟩) (F.gen 3 ⟨1, by omega⟩)))
              (F.coordHom 2 ⟨1, by omega⟩) = F.coordHom 3 ⟨1, by omega⟩ := by
            apply F.lift_unique; intro l
            have hl : l = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp l.isLt); subst hl
            simp only [KAlgHom.comp, FreeAlgSystem.coordHom]
            rw [F.lift_gen, F.lift_gen, F.lift_gen]; rfl
          rw [hc, psh_coord_eval]; rfl
      · have h1 : KAlgHom.comp gL (F.coordHom 2 ⟨1, by omega⟩) = F.coordHom 3 ⟨2, by omega⟩ := by
          apply F.lift_unique; intro j
          have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
          simp only [KAlgHom.comp, FreeAlgSystem.coordHom, gL]
          rw [F.lift_gen, F.lift_gen, F.lift_gen]; rfl
        rw [h1, psh_coord_eval]; rfl
    have hR : X.map (uAdd F) ((X.equivFin 2).symm (vec2 a (X.map (uAdd F) ((X.equivFin 2).symm (vec2 b c))))) =
        X.map (KAlgHom.comp gR (uAdd F)) x := by
      apply psh_eval_comp X (uAdd F) gR x
      refine fin2_all ?_ ?_
      · have h0 : KAlgHom.comp gR (F.coordHom 2 ⟨0, by omega⟩) = F.coordHom 3 ⟨0, by omega⟩ := by
          apply F.lift_unique; intro j
          have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
          simp only [KAlgHom.comp, FreeAlgSystem.coordHom, gR]
          rw [F.lift_gen, F.lift_gen, F.lift_gen]; rfl
        rw [h0, psh_coord_eval]; rfl
      · have h1 : KAlgHom.comp gR (F.coordHom 2 ⟨1, by omega⟩) =
            KAlgHom.comp (F.lift (F.alg 3) (vec2 (F.gen 3 ⟨1, by omega⟩) (F.gen 3 ⟨2, by omega⟩))) (uAdd F) := by
          apply F.lift_unique; intro j
          have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
          simp only [KAlgHom.comp, FreeAlgSystem.coordHom, uAdd, gR]
          rw [F.lift_gen, F.lift_gen, F.lift_gen, (F.lift _ _).map_add, F.lift_gen, F.lift_gen]
          rfl
        rw [h1]
        symm
        apply psh_eval_comp X (uAdd F) _ x
        refine fin2_all ?_ ?_
        · have hc : KAlgHom.comp (F.lift (F.alg 3) (vec2 (F.gen 3 ⟨1, by omega⟩) (F.gen 3 ⟨2, by omega⟩)))
              (F.coordHom 2 ⟨0, by omega⟩) = F.coordHom 3 ⟨1, by omega⟩ := by
            apply F.lift_unique; intro l
            have hl : l = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp l.isLt); subst hl
            simp only [KAlgHom.comp, FreeAlgSystem.coordHom]
            rw [F.lift_gen, F.lift_gen, F.lift_gen]; rfl
          rw [hc, psh_coord_eval]; rfl
        · have hc : KAlgHom.comp (F.lift (F.alg 3) (vec2 (F.gen 3 ⟨1, by omega⟩) (F.gen 3 ⟨2, by omega⟩)))
              (F.coordHom 2 ⟨1, by omega⟩) = F.coordHom 3 ⟨2, by omega⟩ := by
            apply F.lift_unique; intro l
            have hl : l = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp l.isLt); subst hl
            simp only [KAlgHom.comp, FreeAlgSystem.coordHom]
            rw [F.lift_gen, F.lift_gen, F.lift_gen]; rfl
          rw [hc, psh_coord_eval]; rfl
    rw [hL, hR]
    congr 1
    apply F.lift_unique; intro j
    have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
    simp only [KAlgHom.comp, uAdd, gL, gR]
    rw [F.lift_gen, (F.lift _ _).map_add, (F.lift _ _).map_add,
        F.lift_gen, F.lift_gen, F.lift_gen, F.lift_gen]
    exact (F.alg 3).add_assoc _ _ _
  zero_add a := by
    let g : KAlgHom (F.alg 2) (F.alg 1) :=
      F.lift (F.alg 1) (vec2 (F.alg 1).zero (F.gen 1 ⟨0, by omega⟩))
    have hL : X.map (uAdd F) ((X.equivFin 2).symm (vec2 (X.map (uZero F) ((X.equivFin 0).symm Fin.elim0)) a)) =
        X.map (KAlgHom.comp g (uAdd F)) a := by
      apply psh_eval_comp X (uAdd F) g a
      refine fin2_all ?_ ?_
      · let z1 : KAlgHom (F.alg 0) (F.alg 1) := F.lift (F.alg 1) Fin.elim0
        have h0 : KAlgHom.comp g (F.coordHom 2 ⟨0, by omega⟩) = KAlgHom.comp z1 (uZero F) := by
          apply F.lift_unique; intro j
          have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
          simp only [KAlgHom.comp, FreeAlgSystem.coordHom, uZero, g]
          rw [F.lift_gen, F.lift_gen, F.lift_gen, z1.map_zero]; rfl
        rw [h0, X.map_comp, psh_zero_unique X (X.map z1 a) ((X.equivFin 0).symm Fin.elim0)]; rfl
      · have h1 : KAlgHom.comp g (F.coordHom 2 ⟨1, by omega⟩) = KAlgHom.id (F.alg 1) := by
          apply F.lift_unique; intro j
          have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
          simp only [KAlgHom.comp, FreeAlgSystem.coordHom, KAlgHom.id, g]
          rw [F.lift_gen, F.lift_gen]; rfl
        rw [h1, X.map_id]; rfl
    rw [hL]
    have hid : KAlgHom.comp g (uAdd F) = KAlgHom.id (F.alg 1) := by
      apply F.lift_unique; intro j
      have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
      simp only [KAlgHom.comp, uAdd, g, KAlgHom.id]
      rw [F.lift_gen, (F.lift _ _).map_add, F.lift_gen, F.lift_gen]
      exact (F.alg 1).zero_add _
    rw [hid, X.map_id]
  add_left_neg a := by
    let g : KAlgHom (F.alg 2) (F.alg 1) :=
      F.lift (F.alg 1) (vec2 ((F.alg 1).neg (F.gen 1 ⟨0, by omega⟩)) (F.gen 1 ⟨0, by omega⟩))
    have hL : X.map (uAdd F) ((X.equivFin 2).symm (vec2 (X.map (uNeg F) a) a)) =
        X.map (KAlgHom.comp g (uAdd F)) a := by
      apply psh_eval_comp X (uAdd F) g a
      refine fin2_all ?_ ?_
      · have h0 : KAlgHom.comp g (F.coordHom 2 ⟨0, by omega⟩) = uNeg F := by
          apply F.lift_unique; intro j
          have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
          simp only [KAlgHom.comp, FreeAlgSystem.coordHom, uNeg, g]
          rw [F.lift_gen, F.lift_gen, F.lift_gen]; rfl
        rw [h0]; rfl
      · have h1 : KAlgHom.comp g (F.coordHom 2 ⟨1, by omega⟩) = KAlgHom.id (F.alg 1) := by
          apply F.lift_unique; intro j
          have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
          simp only [KAlgHom.comp, FreeAlgSystem.coordHom, KAlgHom.id, g]
          rw [F.lift_gen, F.lift_gen]; rfl
        rw [h1, X.map_id]; rfl
    rw [hL]
    let z1 : KAlgHom (F.alg 0) (F.alg 1) := F.lift (F.alg 1) Fin.elim0
    have hz : KAlgHom.comp g (uAdd F) = KAlgHom.comp z1 (uZero F) := by
      apply F.lift_unique; intro j
      have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
      simp only [KAlgHom.comp, uAdd, uZero, g]
      rw [F.lift_gen, (F.lift _ _).map_add, F.lift_gen, F.lift_gen, F.lift_gen, z1.map_zero]
      exact (F.alg 1).add_left_neg _
    rw [hz, X.map_comp, psh_zero_unique X (X.map z1 a) ((X.equivFin 0).symm Fin.elim0)]
  add_comm a b := by
    let x := (X.equivFin 2).symm (vec2 a b)
    let sw : KAlgHom (F.alg 2) (F.alg 2) :=
      F.lift (F.alg 2) (vec2 (F.gen 2 ⟨1, by omega⟩) (F.gen 2 ⟨0, by omega⟩))
    have hR : X.map (uAdd F) ((X.equivFin 2).symm (vec2 b a)) = X.map (KAlgHom.comp sw (uAdd F)) x := by
      apply psh_eval_comp X (uAdd F) sw x
      refine fin2_all ?_ ?_
      · have h0 : KAlgHom.comp sw (F.coordHom 2 ⟨0, by omega⟩) = F.coordHom 2 ⟨1, by omega⟩ := by
          apply F.lift_unique; intro j
          have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
          simp only [KAlgHom.comp, FreeAlgSystem.coordHom, sw]
          rw [F.lift_gen, F.lift_gen, F.lift_gen]; rfl
        rw [h0, psh_coord_eval]; rfl
      · have h1 : KAlgHom.comp sw (F.coordHom 2 ⟨1, by omega⟩) = F.coordHom 2 ⟨0, by omega⟩ := by
          apply F.lift_unique; intro j
          have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
          simp only [KAlgHom.comp, FreeAlgSystem.coordHom, sw]
          rw [F.lift_gen, F.lift_gen, F.lift_gen]; rfl
        rw [h1, psh_coord_eval]; rfl
    rw [hR]
    congr 1
    apply F.lift_unique; intro j
    have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
    simp only [KAlgHom.comp, uAdd, sw]
    rw [F.lift_gen, (F.lift _ _).map_add, F.lift_gen, F.lift_gen]
    exact (F.alg 2).add_comm _ _
  mul_assoc a b c := by
    let x := (X.equivFin 3).symm (vec3 a b c)
    let gL : KAlgHom (F.alg 2) (F.alg 3) :=
      F.lift (F.alg 3) (vec2 ((F.alg 3).mul (F.gen 3 ⟨0, by omega⟩) (F.gen 3 ⟨1, by omega⟩)) (F.gen 3 ⟨2, by omega⟩))
    let gR : KAlgHom (F.alg 2) (F.alg 3) :=
      F.lift (F.alg 3) (vec2 (F.gen 3 ⟨0, by omega⟩) ((F.alg 3).mul (F.gen 3 ⟨1, by omega⟩) (F.gen 3 ⟨2, by omega⟩)))
    have hL : X.map (uMul F) ((X.equivFin 2).symm (vec2 (X.map (uMul F) ((X.equivFin 2).symm (vec2 a b))) c)) =
        X.map (KAlgHom.comp gL (uMul F)) x := by
      apply psh_eval_comp X (uMul F) gL x
      refine fin2_all ?_ ?_
      · have h0 : KAlgHom.comp gL (F.coordHom 2 ⟨0, by omega⟩) =
            KAlgHom.comp (F.lift (F.alg 3) (vec2 (F.gen 3 ⟨0, by omega⟩) (F.gen 3 ⟨1, by omega⟩))) (uMul F) := by
          apply F.lift_unique; intro j
          have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
          simp only [KAlgHom.comp, FreeAlgSystem.coordHom, uMul, gL]
          rw [F.lift_gen, F.lift_gen, F.lift_gen, (F.lift _ _).map_mul, F.lift_gen, F.lift_gen]; rfl
        rw [h0]; symm; apply psh_eval_comp X (uMul F) _ x
        refine fin2_all ?_ ?_
        · have hc : KAlgHom.comp (F.lift (F.alg 3) (vec2 (F.gen 3 ⟨0, by omega⟩) (F.gen 3 ⟨1, by omega⟩)))
              (F.coordHom 2 ⟨0, by omega⟩) = F.coordHom 3 ⟨0, by omega⟩ := by
            apply F.lift_unique; intro l
            have hl : l = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp l.isLt); subst hl
            simp only [KAlgHom.comp, FreeAlgSystem.coordHom]; rw [F.lift_gen, F.lift_gen, F.lift_gen]; rfl
          rw [hc, psh_coord_eval]; rfl
        · have hc : KAlgHom.comp (F.lift (F.alg 3) (vec2 (F.gen 3 ⟨0, by omega⟩) (F.gen 3 ⟨1, by omega⟩)))
              (F.coordHom 2 ⟨1, by omega⟩) = F.coordHom 3 ⟨1, by omega⟩ := by
            apply F.lift_unique; intro l
            have hl : l = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp l.isLt); subst hl
            simp only [KAlgHom.comp, FreeAlgSystem.coordHom]; rw [F.lift_gen, F.lift_gen, F.lift_gen]; rfl
          rw [hc, psh_coord_eval]; rfl
      · have h1 : KAlgHom.comp gL (F.coordHom 2 ⟨1, by omega⟩) = F.coordHom 3 ⟨2, by omega⟩ := by
          apply F.lift_unique; intro j
          have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
          simp only [KAlgHom.comp, FreeAlgSystem.coordHom, gL]; rw [F.lift_gen, F.lift_gen, F.lift_gen]; rfl
        rw [h1, psh_coord_eval]; rfl
    have hR : X.map (uMul F) ((X.equivFin 2).symm (vec2 a (X.map (uMul F) ((X.equivFin 2).symm (vec2 b c))))) =
        X.map (KAlgHom.comp gR (uMul F)) x := by
      apply psh_eval_comp X (uMul F) gR x
      refine fin2_all ?_ ?_
      · have h0 : KAlgHom.comp gR (F.coordHom 2 ⟨0, by omega⟩) = F.coordHom 3 ⟨0, by omega⟩ := by
          apply F.lift_unique; intro j
          have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
          simp only [KAlgHom.comp, FreeAlgSystem.coordHom, gR]; rw [F.lift_gen, F.lift_gen, F.lift_gen]; rfl
        rw [h0, psh_coord_eval]; rfl
      · have h1 : KAlgHom.comp gR (F.coordHom 2 ⟨1, by omega⟩) =
            KAlgHom.comp (F.lift (F.alg 3) (vec2 (F.gen 3 ⟨1, by omega⟩) (F.gen 3 ⟨2, by omega⟩))) (uMul F) := by
          apply F.lift_unique; intro j
          have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
          simp only [KAlgHom.comp, FreeAlgSystem.coordHom, uMul, gR]
          rw [F.lift_gen, F.lift_gen, F.lift_gen, (F.lift _ _).map_mul, F.lift_gen, F.lift_gen]; rfl
        rw [h1]; symm; apply psh_eval_comp X (uMul F) _ x
        refine fin2_all ?_ ?_
        · have hc : KAlgHom.comp (F.lift (F.alg 3) (vec2 (F.gen 3 ⟨1, by omega⟩) (F.gen 3 ⟨2, by omega⟩)))
              (F.coordHom 2 ⟨0, by omega⟩) = F.coordHom 3 ⟨1, by omega⟩ := by
            apply F.lift_unique; intro l
            have hl : l = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp l.isLt); subst hl
            simp only [KAlgHom.comp, FreeAlgSystem.coordHom]; rw [F.lift_gen, F.lift_gen, F.lift_gen]; rfl
          rw [hc, psh_coord_eval]; rfl
        · have hc : KAlgHom.comp (F.lift (F.alg 3) (vec2 (F.gen 3 ⟨1, by omega⟩) (F.gen 3 ⟨2, by omega⟩)))
              (F.coordHom 2 ⟨1, by omega⟩) = F.coordHom 3 ⟨2, by omega⟩ := by
            apply F.lift_unique; intro l
            have hl : l = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp l.isLt); subst hl
            simp only [KAlgHom.comp, FreeAlgSystem.coordHom]; rw [F.lift_gen, F.lift_gen, F.lift_gen]; rfl
          rw [hc, psh_coord_eval]; rfl
    rw [hL, hR]
    congr 1
    apply F.lift_unique; intro j
    have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
    simp only [KAlgHom.comp, uMul, gL, gR]
    rw [F.lift_gen, (F.lift _ _).map_mul, (F.lift _ _).map_mul,
        F.lift_gen, F.lift_gen, F.lift_gen, F.lift_gen]
    exact (F.alg 3).mul_assoc _ _ _
  one_mul a := by
    let g : KAlgHom (F.alg 2) (F.alg 1) :=
      F.lift (F.alg 1) (vec2 (F.alg 1).one (F.gen 1 ⟨0, by omega⟩))
    have hL : X.map (uMul F) ((X.equivFin 2).symm (vec2 (X.map (uOne F) ((X.equivFin 0).symm Fin.elim0)) a)) =
        X.map (KAlgHom.comp g (uMul F)) a := by
      apply psh_eval_comp X (uMul F) g a
      refine fin2_all ?_ ?_
      · let z1 : KAlgHom (F.alg 0) (F.alg 1) := F.lift (F.alg 1) Fin.elim0
        have h0 : KAlgHom.comp g (F.coordHom 2 ⟨0, by omega⟩) = KAlgHom.comp z1 (uOne F) := by
          apply F.lift_unique; intro j
          have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
          simp only [KAlgHom.comp, FreeAlgSystem.coordHom, uOne, g]
          rw [F.lift_gen, F.lift_gen, F.lift_gen, z1.map_one]; rfl
        rw [h0, X.map_comp, psh_zero_unique X (X.map z1 a) ((X.equivFin 0).symm Fin.elim0)]; rfl
      · have h1 : KAlgHom.comp g (F.coordHom 2 ⟨1, by omega⟩) = KAlgHom.id (F.alg 1) := by
          apply F.lift_unique; intro j
          have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
          simp only [KAlgHom.comp, FreeAlgSystem.coordHom, KAlgHom.id, g]
          rw [F.lift_gen, F.lift_gen]; rfl
        rw [h1, X.map_id]; rfl
    rw [hL]
    have hid : KAlgHom.comp g (uMul F) = KAlgHom.id (F.alg 1) := by
      apply F.lift_unique; intro j
      have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
      simp only [KAlgHom.comp, uMul, g, KAlgHom.id]
      rw [F.lift_gen, (F.lift _ _).map_mul, F.lift_gen, F.lift_gen]
      exact (F.alg 1).one_mul _
    rw [hid, X.map_id]
  mul_one a := by
    let g : KAlgHom (F.alg 2) (F.alg 1) :=
      F.lift (F.alg 1) (vec2 (F.gen 1 ⟨0, by omega⟩) (F.alg 1).one)
    have hL : X.map (uMul F) ((X.equivFin 2).symm (vec2 a (X.map (uOne F) ((X.equivFin 0).symm Fin.elim0)))) =
        X.map (KAlgHom.comp g (uMul F)) a := by
      apply psh_eval_comp X (uMul F) g a
      refine fin2_all ?_ ?_
      · have h0 : KAlgHom.comp g (F.coordHom 2 ⟨0, by omega⟩) = KAlgHom.id (F.alg 1) := by
          apply F.lift_unique; intro j
          have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
          simp only [KAlgHom.comp, FreeAlgSystem.coordHom, KAlgHom.id, g]
          rw [F.lift_gen, F.lift_gen]; rfl
        rw [h0, X.map_id]; rfl
      · let z1 : KAlgHom (F.alg 0) (F.alg 1) := F.lift (F.alg 1) Fin.elim0
        have h1 : KAlgHom.comp g (F.coordHom 2 ⟨1, by omega⟩) = KAlgHom.comp z1 (uOne F) := by
          apply F.lift_unique; intro j
          have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
          simp only [KAlgHom.comp, FreeAlgSystem.coordHom, uOne, g]
          rw [F.lift_gen, F.lift_gen, F.lift_gen, z1.map_one]; rfl
        rw [h1, X.map_comp, psh_zero_unique X (X.map z1 a) ((X.equivFin 0).symm Fin.elim0)]; rfl
    rw [hL]
    have hid : KAlgHom.comp g (uMul F) = KAlgHom.id (F.alg 1) := by
      apply F.lift_unique; intro j
      have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
      simp only [KAlgHom.comp, uMul, g, KAlgHom.id]
      rw [F.lift_gen, (F.lift _ _).map_mul, F.lift_gen, F.lift_gen]
      exact (F.alg 1).mul_one _
    rw [hid, X.map_id]
  left_distrib a b c := by
    let x := (X.equivFin 3).symm (vec3 a b c)
    let gL : KAlgHom (F.alg 2) (F.alg 3) :=
      F.lift (F.alg 3) (vec2 (F.gen 3 ⟨0, by omega⟩) ((F.alg 3).add (F.gen 3 ⟨1, by omega⟩) (F.gen 3 ⟨2, by omega⟩)))
    let gR : KAlgHom (F.alg 2) (F.alg 3) :=
      F.lift (F.alg 3) (vec2 ((F.alg 3).mul (F.gen 3 ⟨0, by omega⟩) (F.gen 3 ⟨1, by omega⟩))
        ((F.alg 3).mul (F.gen 3 ⟨0, by omega⟩) (F.gen 3 ⟨2, by omega⟩)))
    have hL : X.map (uMul F) ((X.equivFin 2).symm (vec2 a (X.map (uAdd F) ((X.equivFin 2).symm (vec2 b c))))) =
        X.map (KAlgHom.comp gL (uMul F)) x := by
      apply psh_eval_comp X (uMul F) gL x
      refine fin2_all ?_ ?_
      · have h0 : KAlgHom.comp gL (F.coordHom 2 ⟨0, by omega⟩) = F.coordHom 3 ⟨0, by omega⟩ := by
          apply F.lift_unique; intro j
          have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
          simp only [KAlgHom.comp, FreeAlgSystem.coordHom, gL]; rw [F.lift_gen, F.lift_gen, F.lift_gen]; rfl
        rw [h0, psh_coord_eval]; rfl
      · have h1 : KAlgHom.comp gL (F.coordHom 2 ⟨1, by omega⟩) =
            KAlgHom.comp (F.lift (F.alg 3) (vec2 (F.gen 3 ⟨1, by omega⟩) (F.gen 3 ⟨2, by omega⟩))) (uAdd F) := by
          apply F.lift_unique; intro j
          have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
          simp only [KAlgHom.comp, FreeAlgSystem.coordHom, uAdd, gL]
          rw [F.lift_gen, F.lift_gen, F.lift_gen, (F.lift _ _).map_add, F.lift_gen, F.lift_gen]; rfl
        rw [h1]; symm; apply psh_eval_comp X (uAdd F) _ x
        refine fin2_all ?_ ?_
        · have hc : KAlgHom.comp (F.lift (F.alg 3) (vec2 (F.gen 3 ⟨1, by omega⟩) (F.gen 3 ⟨2, by omega⟩)))
              (F.coordHom 2 ⟨0, by omega⟩) = F.coordHom 3 ⟨1, by omega⟩ := by
            apply F.lift_unique; intro l
            have hl : l = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp l.isLt); subst hl
            simp only [KAlgHom.comp, FreeAlgSystem.coordHom]; rw [F.lift_gen, F.lift_gen, F.lift_gen]; rfl
          rw [hc, psh_coord_eval]; rfl
        · have hc : KAlgHom.comp (F.lift (F.alg 3) (vec2 (F.gen 3 ⟨1, by omega⟩) (F.gen 3 ⟨2, by omega⟩)))
              (F.coordHom 2 ⟨1, by omega⟩) = F.coordHom 3 ⟨2, by omega⟩ := by
            apply F.lift_unique; intro l
            have hl : l = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp l.isLt); subst hl
            simp only [KAlgHom.comp, FreeAlgSystem.coordHom]; rw [F.lift_gen, F.lift_gen, F.lift_gen]; rfl
          rw [hc, psh_coord_eval]; rfl
    have hR : X.map (uAdd F) ((X.equivFin 2).symm (vec2 (X.map (uMul F) ((X.equivFin 2).symm (vec2 a b)))
          (X.map (uMul F) ((X.equivFin 2).symm (vec2 a c))))) =
        X.map (KAlgHom.comp gR (uAdd F)) x := by
      apply psh_eval_comp X (uAdd F) gR x
      refine fin2_all ?_ ?_
      · have h0 : KAlgHom.comp gR (F.coordHom 2 ⟨0, by omega⟩) =
            KAlgHom.comp (F.lift (F.alg 3) (vec2 (F.gen 3 ⟨0, by omega⟩) (F.gen 3 ⟨1, by omega⟩))) (uMul F) := by
          apply F.lift_unique; intro j
          have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
          simp only [KAlgHom.comp, FreeAlgSystem.coordHom, uMul, gR]
          rw [F.lift_gen, F.lift_gen, F.lift_gen, (F.lift _ _).map_mul, F.lift_gen, F.lift_gen]; rfl
        rw [h0]; symm; apply psh_eval_comp X (uMul F) _ x
        refine fin2_all ?_ ?_
        · have hc : KAlgHom.comp (F.lift (F.alg 3) (vec2 (F.gen 3 ⟨0, by omega⟩) (F.gen 3 ⟨1, by omega⟩)))
              (F.coordHom 2 ⟨0, by omega⟩) = F.coordHom 3 ⟨0, by omega⟩ := by
            apply F.lift_unique; intro l
            have hl : l = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp l.isLt); subst hl
            simp only [KAlgHom.comp, FreeAlgSystem.coordHom]; rw [F.lift_gen, F.lift_gen, F.lift_gen]; rfl
          rw [hc, psh_coord_eval]; rfl
        · have hc : KAlgHom.comp (F.lift (F.alg 3) (vec2 (F.gen 3 ⟨0, by omega⟩) (F.gen 3 ⟨1, by omega⟩)))
              (F.coordHom 2 ⟨1, by omega⟩) = F.coordHom 3 ⟨1, by omega⟩ := by
            apply F.lift_unique; intro l
            have hl : l = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp l.isLt); subst hl
            simp only [KAlgHom.comp, FreeAlgSystem.coordHom]; rw [F.lift_gen, F.lift_gen, F.lift_gen]; rfl
          rw [hc, psh_coord_eval]; rfl
      · have h1 : KAlgHom.comp gR (F.coordHom 2 ⟨1, by omega⟩) =
            KAlgHom.comp (F.lift (F.alg 3) (vec2 (F.gen 3 ⟨0, by omega⟩) (F.gen 3 ⟨2, by omega⟩))) (uMul F) := by
          apply F.lift_unique; intro j
          have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
          simp only [KAlgHom.comp, FreeAlgSystem.coordHom, uMul, gR]
          rw [F.lift_gen, F.lift_gen, F.lift_gen, (F.lift _ _).map_mul, F.lift_gen, F.lift_gen]; rfl
        rw [h1]; symm; apply psh_eval_comp X (uMul F) _ x
        refine fin2_all ?_ ?_
        · have hc : KAlgHom.comp (F.lift (F.alg 3) (vec2 (F.gen 3 ⟨0, by omega⟩) (F.gen 3 ⟨2, by omega⟩)))
              (F.coordHom 2 ⟨0, by omega⟩) = F.coordHom 3 ⟨0, by omega⟩ := by
            apply F.lift_unique; intro l
            have hl : l = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp l.isLt); subst hl
            simp only [KAlgHom.comp, FreeAlgSystem.coordHom]; rw [F.lift_gen, F.lift_gen, F.lift_gen]; rfl
          rw [hc, psh_coord_eval]; rfl
        · have hc : KAlgHom.comp (F.lift (F.alg 3) (vec2 (F.gen 3 ⟨0, by omega⟩) (F.gen 3 ⟨2, by omega⟩)))
              (F.coordHom 2 ⟨1, by omega⟩) = F.coordHom 3 ⟨2, by omega⟩ := by
            apply F.lift_unique; intro l
            have hl : l = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp l.isLt); subst hl
            simp only [KAlgHom.comp, FreeAlgSystem.coordHom]; rw [F.lift_gen, F.lift_gen, F.lift_gen]; rfl
          rw [hc, psh_coord_eval]; rfl
    rw [hL, hR]
    congr 1
    apply F.lift_unique; intro j
    have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
    simp only [KAlgHom.comp, uMul, uAdd, gL, gR]
    rw [F.lift_gen, F.lift_gen, (F.lift _ _).map_mul, (F.lift _ _).map_add,
        F.lift_gen, F.lift_gen, F.lift_gen, F.lift_gen]
    exact (F.alg 3).left_distrib _ _ _
  right_distrib a b c := by
    let x := (X.equivFin 3).symm (vec3 a b c)
    let gL : KAlgHom (F.alg 2) (F.alg 3) :=
      F.lift (F.alg 3) (vec2 ((F.alg 3).add (F.gen 3 ⟨0, by omega⟩) (F.gen 3 ⟨1, by omega⟩)) (F.gen 3 ⟨2, by omega⟩))
    let gR : KAlgHom (F.alg 2) (F.alg 3) :=
      F.lift (F.alg 3) (vec2 ((F.alg 3).mul (F.gen 3 ⟨0, by omega⟩) (F.gen 3 ⟨2, by omega⟩))
        ((F.alg 3).mul (F.gen 3 ⟨1, by omega⟩) (F.gen 3 ⟨2, by omega⟩)))
    have hL : X.map (uMul F) ((X.equivFin 2).symm (vec2 (X.map (uAdd F) ((X.equivFin 2).symm (vec2 a b))) c)) =
        X.map (KAlgHom.comp gL (uMul F)) x := by
      apply psh_eval_comp X (uMul F) gL x
      refine fin2_all ?_ ?_
      · have h0 : KAlgHom.comp gL (F.coordHom 2 ⟨0, by omega⟩) =
            KAlgHom.comp (F.lift (F.alg 3) (vec2 (F.gen 3 ⟨0, by omega⟩) (F.gen 3 ⟨1, by omega⟩))) (uAdd F) := by
          apply F.lift_unique; intro j
          have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
          simp only [KAlgHom.comp, FreeAlgSystem.coordHom, uAdd, gL]
          rw [F.lift_gen, F.lift_gen, F.lift_gen, (F.lift _ _).map_add, F.lift_gen, F.lift_gen]; rfl
        rw [h0]; symm; apply psh_eval_comp X (uAdd F) _ x
        refine fin2_all ?_ ?_
        · have hc : KAlgHom.comp (F.lift (F.alg 3) (vec2 (F.gen 3 ⟨0, by omega⟩) (F.gen 3 ⟨1, by omega⟩)))
              (F.coordHom 2 ⟨0, by omega⟩) = F.coordHom 3 ⟨0, by omega⟩ := by
            apply F.lift_unique; intro l
            have hl : l = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp l.isLt); subst hl
            simp only [KAlgHom.comp, FreeAlgSystem.coordHom]; rw [F.lift_gen, F.lift_gen, F.lift_gen]; rfl
          rw [hc, psh_coord_eval]; rfl
        · have hc : KAlgHom.comp (F.lift (F.alg 3) (vec2 (F.gen 3 ⟨0, by omega⟩) (F.gen 3 ⟨1, by omega⟩)))
              (F.coordHom 2 ⟨1, by omega⟩) = F.coordHom 3 ⟨1, by omega⟩ := by
            apply F.lift_unique; intro l
            have hl : l = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp l.isLt); subst hl
            simp only [KAlgHom.comp, FreeAlgSystem.coordHom]; rw [F.lift_gen, F.lift_gen, F.lift_gen]; rfl
          rw [hc, psh_coord_eval]; rfl
      · have h1 : KAlgHom.comp gL (F.coordHom 2 ⟨1, by omega⟩) = F.coordHom 3 ⟨2, by omega⟩ := by
          apply F.lift_unique; intro j
          have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
          simp only [KAlgHom.comp, FreeAlgSystem.coordHom, gL]; rw [F.lift_gen, F.lift_gen, F.lift_gen]; rfl
        rw [h1, psh_coord_eval]; rfl
    have hR : X.map (uAdd F) ((X.equivFin 2).symm (vec2 (X.map (uMul F) ((X.equivFin 2).symm (vec2 a c)))
          (X.map (uMul F) ((X.equivFin 2).symm (vec2 b c))))) =
        X.map (KAlgHom.comp gR (uAdd F)) x := by
      apply psh_eval_comp X (uAdd F) gR x
      refine fin2_all ?_ ?_
      · have h0 : KAlgHom.comp gR (F.coordHom 2 ⟨0, by omega⟩) =
            KAlgHom.comp (F.lift (F.alg 3) (vec2 (F.gen 3 ⟨0, by omega⟩) (F.gen 3 ⟨2, by omega⟩))) (uMul F) := by
          apply F.lift_unique; intro j
          have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
          simp only [KAlgHom.comp, FreeAlgSystem.coordHom, uMul, gR]
          rw [F.lift_gen, F.lift_gen, F.lift_gen, (F.lift _ _).map_mul, F.lift_gen, F.lift_gen]; rfl
        rw [h0]; symm; apply psh_eval_comp X (uMul F) _ x
        refine fin2_all ?_ ?_
        · have hc : KAlgHom.comp (F.lift (F.alg 3) (vec2 (F.gen 3 ⟨0, by omega⟩) (F.gen 3 ⟨2, by omega⟩)))
              (F.coordHom 2 ⟨0, by omega⟩) = F.coordHom 3 ⟨0, by omega⟩ := by
            apply F.lift_unique; intro l
            have hl : l = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp l.isLt); subst hl
            simp only [KAlgHom.comp, FreeAlgSystem.coordHom]; rw [F.lift_gen, F.lift_gen, F.lift_gen]; rfl
          rw [hc, psh_coord_eval]; rfl
        · have hc : KAlgHom.comp (F.lift (F.alg 3) (vec2 (F.gen 3 ⟨0, by omega⟩) (F.gen 3 ⟨2, by omega⟩)))
              (F.coordHom 2 ⟨1, by omega⟩) = F.coordHom 3 ⟨2, by omega⟩ := by
            apply F.lift_unique; intro l
            have hl : l = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp l.isLt); subst hl
            simp only [KAlgHom.comp, FreeAlgSystem.coordHom]; rw [F.lift_gen, F.lift_gen, F.lift_gen]; rfl
          rw [hc, psh_coord_eval]; rfl
      · have h1 : KAlgHom.comp gR (F.coordHom 2 ⟨1, by omega⟩) =
            KAlgHom.comp (F.lift (F.alg 3) (vec2 (F.gen 3 ⟨1, by omega⟩) (F.gen 3 ⟨2, by omega⟩))) (uMul F) := by
          apply F.lift_unique; intro j
          have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
          simp only [KAlgHom.comp, FreeAlgSystem.coordHom, uMul, gR]
          rw [F.lift_gen, F.lift_gen, F.lift_gen, (F.lift _ _).map_mul, F.lift_gen, F.lift_gen]; rfl
        rw [h1]; symm; apply psh_eval_comp X (uMul F) _ x
        refine fin2_all ?_ ?_
        · have hc : KAlgHom.comp (F.lift (F.alg 3) (vec2 (F.gen 3 ⟨1, by omega⟩) (F.gen 3 ⟨2, by omega⟩)))
              (F.coordHom 2 ⟨0, by omega⟩) = F.coordHom 3 ⟨1, by omega⟩ := by
            apply F.lift_unique; intro l
            have hl : l = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp l.isLt); subst hl
            simp only [KAlgHom.comp, FreeAlgSystem.coordHom]; rw [F.lift_gen, F.lift_gen, F.lift_gen]; rfl
          rw [hc, psh_coord_eval]; rfl
        · have hc : KAlgHom.comp (F.lift (F.alg 3) (vec2 (F.gen 3 ⟨1, by omega⟩) (F.gen 3 ⟨2, by omega⟩)))
              (F.coordHom 2 ⟨1, by omega⟩) = F.coordHom 3 ⟨2, by omega⟩ := by
            apply F.lift_unique; intro l
            have hl : l = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp l.isLt); subst hl
            simp only [KAlgHom.comp, FreeAlgSystem.coordHom]; rw [F.lift_gen, F.lift_gen, F.lift_gen]; rfl
          rw [hc, psh_coord_eval]; rfl
    rw [hL, hR]
    congr 1
    apply F.lift_unique; intro j
    have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
    simp only [KAlgHom.comp, uMul, uAdd, gL, gR]
    rw [F.lift_gen, F.lift_gen, (F.lift _ _).map_mul, (F.lift _ _).map_add,
        F.lift_gen, F.lift_gen, F.lift_gen, F.lift_gen]
    exact (F.alg 3).right_distrib _ _ _
  smul_one a := by
    have h1 : uSmul F k.one = KAlgHom.id (F.alg 1) := by
      apply F.lift_unique; intro j
      have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
      simp only [uSmul, KAlgHom.id]
      rw [F.lift_gen]
      exact (F.alg 1).smul_one _
    rw [h1, X.map_id]
  smul_mul c d a := by
    rw [← X.map_comp]
    congr 1
    apply F.lift_unique; intro j
    have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
    simp only [KAlgHom.comp, uSmul]
    rw [F.lift_gen, F.lift_gen, (F.lift _ _).map_smul, F.lift_gen]
    exact (F.alg 1).smul_mul c d _
  smul_add c a b := by
    let x := (X.equivFin 2).symm (vec2 a b)
    let gR : KAlgHom (F.alg 2) (F.alg 2) :=
      F.lift (F.alg 2) (vec2 ((F.alg 2).smul c (F.gen 2 ⟨0, by omega⟩)) ((F.alg 2).smul c (F.gen 2 ⟨1, by omega⟩)))
    have hR : X.map (uAdd F) ((X.equivFin 2).symm (vec2 (X.map (uSmul F c) a) (X.map (uSmul F c) b))) =
        X.map (KAlgHom.comp gR (uAdd F)) x := by
      apply psh_eval_comp X (uAdd F) gR x
      refine fin2_all ?_ ?_
      · have h0 : KAlgHom.comp gR (F.coordHom 2 ⟨0, by omega⟩) =
            KAlgHom.comp (F.coordHom 2 ⟨0, by omega⟩) (uSmul F c) := by
          apply F.lift_unique; intro j
          have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
          simp only [KAlgHom.comp, FreeAlgSystem.coordHom, uSmul, gR]
          rw [F.lift_gen, F.lift_gen, F.lift_gen, (F.lift _ _).map_smul, F.lift_gen]; rfl
        rw [h0, X.map_comp, psh_coord_eval]; rfl
      · have h1 : KAlgHom.comp gR (F.coordHom 2 ⟨1, by omega⟩) =
            KAlgHom.comp (F.coordHom 2 ⟨1, by omega⟩) (uSmul F c) := by
          apply F.lift_unique; intro j
          have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
          simp only [KAlgHom.comp, FreeAlgSystem.coordHom, uSmul, gR]
          rw [F.lift_gen, F.lift_gen, F.lift_gen, (F.lift _ _).map_smul, F.lift_gen]; rfl
        rw [h1, X.map_comp, psh_coord_eval]; rfl
    rw [← X.map_comp, hR]
    congr 1
    apply F.lift_unique; intro j
    have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
    simp only [KAlgHom.comp, uSmul, uAdd, gR]
    rw [F.lift_gen, F.lift_gen, (F.lift _ _).map_smul, F.lift_gen, (F.lift _ _).map_add, F.lift_gen, F.lift_gen]
    exact (F.alg 2).smul_add c _ _
  add_smul c d a := by
    let gR : KAlgHom (F.alg 2) (F.alg 1) :=
      F.lift (F.alg 1) (vec2 ((F.alg 1).smul c (F.gen 1 ⟨0, by omega⟩)) ((F.alg 1).smul d (F.gen 1 ⟨0, by omega⟩)))
    have hR : X.map (uAdd F) ((X.equivFin 2).symm (vec2 (X.map (uSmul F c) a) (X.map (uSmul F d) a))) =
        X.map (KAlgHom.comp gR (uAdd F)) a := by
      apply psh_eval_comp X (uAdd F) gR a
      refine fin2_all ?_ ?_
      · have h0 : KAlgHom.comp gR (F.coordHom 2 ⟨0, by omega⟩) = uSmul F c := by
          apply F.lift_unique; intro j
          have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
          simp only [KAlgHom.comp, FreeAlgSystem.coordHom, uSmul, gR]
          rw [F.lift_gen, F.lift_gen, F.lift_gen]; rfl
        rw [h0]; rfl
      · have h1 : KAlgHom.comp gR (F.coordHom 2 ⟨1, by omega⟩) = uSmul F d := by
          apply F.lift_unique; intro j
          have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
          simp only [KAlgHom.comp, FreeAlgSystem.coordHom, uSmul, gR]
          rw [F.lift_gen, F.lift_gen, F.lift_gen]; rfl
        rw [h1]; rfl
    rw [hR]
    congr 1
    apply F.lift_unique; intro j
    have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
    simp only [KAlgHom.comp, uSmul, uAdd, gR]
    rw [F.lift_gen, F.lift_gen, (F.lift _ _).map_add, F.lift_gen, F.lift_gen]
    exact (F.alg 1).add_smul c d _
  mul_smul_left c a b := by
    let x := (X.equivFin 2).symm (vec2 a b)
    let gL : KAlgHom (F.alg 2) (F.alg 2) :=
      F.lift (F.alg 2) (vec2 ((F.alg 2).smul c (F.gen 2 ⟨0, by omega⟩)) (F.gen 2 ⟨1, by omega⟩))
    have hL : X.map (uMul F) ((X.equivFin 2).symm (vec2 (X.map (uSmul F c) a) b)) =
        X.map (KAlgHom.comp gL (uMul F)) x := by
      apply psh_eval_comp X (uMul F) gL x
      refine fin2_all ?_ ?_
      · have h0 : KAlgHom.comp gL (F.coordHom 2 ⟨0, by omega⟩) =
            KAlgHom.comp (F.coordHom 2 ⟨0, by omega⟩) (uSmul F c) := by
          apply F.lift_unique; intro j
          have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
          simp only [KAlgHom.comp, FreeAlgSystem.coordHom, uSmul, gL]
          rw [F.lift_gen, F.lift_gen, F.lift_gen, (F.lift _ _).map_smul, F.lift_gen]; rfl
        rw [h0, X.map_comp, psh_coord_eval]; rfl
      · have h1 : KAlgHom.comp gL (F.coordHom 2 ⟨1, by omega⟩) = F.coordHom 2 ⟨1, by omega⟩ := by
          apply F.lift_unique; intro j
          have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
          simp only [KAlgHom.comp, FreeAlgSystem.coordHom, gL]
          rw [F.lift_gen, F.lift_gen]; rfl
        rw [h1, psh_coord_eval]; rfl
    rw [hL, ← X.map_comp]
    congr 1
    apply F.lift_unique; intro j
    have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
    simp only [KAlgHom.comp, uSmul, uMul, gL]
    rw [F.lift_gen, F.lift_gen, (F.lift _ _).map_mul, F.lift_gen, F.lift_gen, (F.lift _ _).map_smul, F.lift_gen]
    exact (F.alg 2).mul_smul_left c _ _
  mul_smul_right c a b := by
    let x := (X.equivFin 2).symm (vec2 a b)
    let gL : KAlgHom (F.alg 2) (F.alg 2) :=
      F.lift (F.alg 2) (vec2 (F.gen 2 ⟨0, by omega⟩) ((F.alg 2).smul c (F.gen 2 ⟨1, by omega⟩)))
    have hL : X.map (uMul F) ((X.equivFin 2).symm (vec2 a (X.map (uSmul F c) b))) =
        X.map (KAlgHom.comp gL (uMul F)) x := by
      apply psh_eval_comp X (uMul F) gL x
      refine fin2_all ?_ ?_
      · have h0 : KAlgHom.comp gL (F.coordHom 2 ⟨0, by omega⟩) = F.coordHom 2 ⟨0, by omega⟩ := by
          apply F.lift_unique; intro j
          have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
          simp only [KAlgHom.comp, FreeAlgSystem.coordHom, gL]
          rw [F.lift_gen, F.lift_gen]; rfl
        rw [h0, psh_coord_eval]; rfl
      · have h1 : KAlgHom.comp gL (F.coordHom 2 ⟨1, by omega⟩) =
            KAlgHom.comp (F.coordHom 2 ⟨1, by omega⟩) (uSmul F c) := by
          apply F.lift_unique; intro j
          have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
          simp only [KAlgHom.comp, FreeAlgSystem.coordHom, uSmul, gL]
          rw [F.lift_gen, F.lift_gen, F.lift_gen, (F.lift _ _).map_smul, F.lift_gen]; rfl
        rw [h1, X.map_comp, psh_coord_eval]; rfl
    rw [hL, ← X.map_comp]
    congr 1
    apply F.lift_unique; intro j
    have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
    simp only [KAlgHom.comp, uSmul, uMul, gL]
    rw [F.lift_gen, F.lift_gen, (F.lift _ _).map_mul, F.lift_gen, F.lift_gen, (F.lift _ _).map_smul, F.lift_gen]
    exact (F.alg 2).mul_smul_right c _ _

/-- Functorial action of `lawvereE` on `ProdPresPShHom`. -/
private def lawvereEHom {k : FieldData} {F : FreeAlgSystem k} {X Y : ProdPresPSh F}
    (η : ProdPresPShHom X Y) : KAlgHom (lawvereE F X) (lawvereE F Y) where
  toFun := η.app 1
  map_zero := by
    show η.app 1 (X.map (uZero F) ((X.equivFin 0).symm Fin.elim0)) =
      Y.map (uZero F) ((Y.equivFin 0).symm Fin.elim0)
    rw [η.nat]; congr 1; exact psh_zero_unique Y _ _
  map_one := by
    show η.app 1 (X.map (uOne F) ((X.equivFin 0).symm Fin.elim0)) =
      Y.map (uOne F) ((Y.equivFin 0).symm Fin.elim0)
    rw [η.nat]; congr 1; exact psh_zero_unique Y _ _
  map_add a b := by
    show η.app 1 (X.map (uAdd F) ((X.equivFin 2).symm (vec2 a b))) =
      Y.map (uAdd F) ((Y.equivFin 2).symm (vec2 (η.app 1 a) (η.app 1 b)))
    rw [η.nat]
    congr 1
    apply (Y.equivFin 2).injective
    rw [(Y.equivFin 2).apply_symm_apply]
    funext i
    rw [Y.equivFin_apply, ← η.nat, psh_coord_eval]
    rcases i with ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
  map_mul a b := by
    show η.app 1 (X.map (uMul F) ((X.equivFin 2).symm (vec2 a b))) =
      Y.map (uMul F) ((Y.equivFin 2).symm (vec2 (η.app 1 a) (η.app 1 b)))
    rw [η.nat]
    congr 1
    apply (Y.equivFin 2).injective
    rw [(Y.equivFin 2).apply_symm_apply]
    funext i
    rw [Y.equivFin_apply, ← η.nat, psh_coord_eval]
    rcases i with ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
  map_smul c a := η.nat (uSmul F c) a

/-- Naturality of `lawvereE`: evaluating a `FreeExpr` on `X` agrees with `X.map`. -/
private theorem psh_eval_freeExpr {k : FieldData} (X : ProdPresPSh (freeAlgSystem k))
    {n : Nat} (e : FreeExpr k n) (v : Fin n → X.Obj 1) :
    X.map ((freeAlgSystem k).lift (freeKAlg k n) (fun _ => Quot.mk (FreeRel k n) e))
      ((X.equivFin n).symm v) =
    evalFreeExpr (lawvereE (freeAlgSystem k) X) v e := by
  let F := freeAlgSystem k
  induction e with
  | zero =>
    let z : KAlgHom (F.alg 0) (F.alg n) := F.lift (F.alg n) Fin.elim0
    have h : F.lift (F.alg n) (fun _ => (F.alg n).zero) = KAlgHom.comp z (uZero F) := by
      apply F.lift_unique; intro j
      have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
      simp only [KAlgHom.comp, uZero]
      rw [F.lift_gen, F.lift_gen, z.map_zero]
    rw [h, X.map_comp, psh_zero_unique X (X.map z _) ((X.equivFin 0).symm Fin.elim0)]
    rfl
  | one =>
    let z : KAlgHom (F.alg 0) (F.alg n) := F.lift (F.alg n) Fin.elim0
    have h : F.lift (F.alg n) (fun _ => (F.alg n).one) = KAlgHom.comp z (uOne F) := by
      apply F.lift_unique; intro j
      have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
      simp only [KAlgHom.comp, uOne]
      rw [F.lift_gen, F.lift_gen, z.map_one]
    rw [h, X.map_comp, psh_zero_unique X (X.map z _) ((X.equivFin 0).symm Fin.elim0)]
    rfl
  | var i =>
    exact psh_coord_eval X v i
  | add e₁ e₂ ih1 ih2 =>
    let g : KAlgHom (F.alg 2) (F.alg n) :=
      F.lift (F.alg n) (vec2 (Quot.mk (FreeRel k n) e₁) (Quot.mk (FreeRel k n) e₂))
    have h : F.lift (F.alg n) (fun _ => Quot.mk (FreeRel k n) (.add e₁ e₂)) =
        KAlgHom.comp g (uAdd F) := by
      apply F.lift_unique; intro j
      have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
      simp only [KAlgHom.comp, uAdd, g]
      rw [F.lift_gen, F.lift_gen, (F.lift _ _).map_add, F.lift_gen, F.lift_gen]; rfl
    rw [h]
    symm
    change X.map (uAdd F) ((X.equivFin 2).symm (vec2 (evalFreeExpr (lawvereE F X) v e₁)
      (evalFreeExpr (lawvereE F X) v e₂))) = _
    apply psh_eval_comp X (uAdd F) g ((X.equivFin n).symm v)
    refine fin2_all ?_ ?_
    · have hc : KAlgHom.comp g (F.coordHom 2 ⟨0, by omega⟩) =
          F.lift (F.alg n) (fun _ => Quot.mk (FreeRel k n) e₁) := by
        apply F.lift_unique; intro j
        have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
        simp only [KAlgHom.comp, FreeAlgSystem.coordHom, g]
        rw [F.lift_gen, F.lift_gen, F.lift_gen]; rfl
      rw [hc, ih1]; rfl
    · have hc : KAlgHom.comp g (F.coordHom 2 ⟨1, by omega⟩) =
          F.lift (F.alg n) (fun _ => Quot.mk (FreeRel k n) e₂) := by
        apply F.lift_unique; intro j
        have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
        simp only [KAlgHom.comp, FreeAlgSystem.coordHom, g]
        rw [F.lift_gen, F.lift_gen, F.lift_gen]; rfl
      rw [hc, ih2]; rfl
  | neg e₁ ih =>
    let g : KAlgHom (F.alg 1) (F.alg n) :=
      F.lift (F.alg n) (fun _ => Quot.mk (FreeRel k n) e₁)
    have h : F.lift (F.alg n) (fun _ => Quot.mk (FreeRel k n) (.neg e₁)) =
        KAlgHom.comp g (uNeg F) := by
      apply F.lift_unique; intro j
      have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
      simp only [KAlgHom.comp, uNeg, g]
      rw [F.lift_gen, F.lift_gen, algHom_map_neg, F.lift_gen]; rfl
    rw [h, X.map_comp, ih]; rfl
  | mul e₁ e₂ ih1 ih2 =>
    let g : KAlgHom (F.alg 2) (F.alg n) :=
      F.lift (F.alg n) (vec2 (Quot.mk (FreeRel k n) e₁) (Quot.mk (FreeRel k n) e₂))
    have h : F.lift (F.alg n) (fun _ => Quot.mk (FreeRel k n) (.mul e₁ e₂)) =
        KAlgHom.comp g (uMul F) := by
      apply F.lift_unique; intro j
      have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
      simp only [KAlgHom.comp, uMul, g]
      rw [F.lift_gen, F.lift_gen, (F.lift _ _).map_mul, F.lift_gen, F.lift_gen]; rfl
    rw [h]
    symm
    change X.map (uMul F) ((X.equivFin 2).symm (vec2 (evalFreeExpr (lawvereE F X) v e₁)
      (evalFreeExpr (lawvereE F X) v e₂))) = _
    apply psh_eval_comp X (uMul F) g ((X.equivFin n).symm v)
    refine fin2_all ?_ ?_
    · have hc : KAlgHom.comp g (F.coordHom 2 ⟨0, by omega⟩) =
          F.lift (F.alg n) (fun _ => Quot.mk (FreeRel k n) e₁) := by
        apply F.lift_unique; intro j
        have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
        simp only [KAlgHom.comp, FreeAlgSystem.coordHom, g]
        rw [F.lift_gen, F.lift_gen, F.lift_gen]; rfl
      rw [hc, ih1]; rfl
    · have hc : KAlgHom.comp g (F.coordHom 2 ⟨1, by omega⟩) =
          F.lift (F.alg n) (fun _ => Quot.mk (FreeRel k n) e₂) := by
        apply F.lift_unique; intro j
        have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
        simp only [KAlgHom.comp, FreeAlgSystem.coordHom, g]
        rw [F.lift_gen, F.lift_gen, F.lift_gen]; rfl
      rw [hc, ih2]; rfl
  | smul c e₁ ih =>
    let g : KAlgHom (F.alg 1) (F.alg n) :=
      F.lift (F.alg n) (fun _ => Quot.mk (FreeRel k n) e₁)
    have h : F.lift (F.alg n) (fun _ => Quot.mk (FreeRel k n) (.smul c e₁)) =
        KAlgHom.comp g (uSmul F c) := by
      apply F.lift_unique; intro j
      have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
      simp only [KAlgHom.comp, uSmul, g]
      rw [F.lift_gen, F.lift_gen, (F.lift _ _).map_smul, F.lift_gen]; rfl
    rw [h, X.map_comp, ih]; rfl

/-- Iso `E (Y A) ≅ A`. -/
private abbrev lawvereEYIso {k : FieldData} (F : FreeAlgSystem k) (A : KAlg k) :
    KAlgIso (lawvereE F (lawvereY F A)) A where
  toHom := {
    toFun := fun h => h.toFun (F.gen 1 ⟨0, Nat.zero_lt_one⟩)
    map_zero := by
      show ((F.lift A _).comp (uZero F)).toFun (F.gen 1 ⟨0, Nat.zero_lt_one⟩) = A.zero
      simp only [KAlgHom.comp, uZero]
      rw [F.lift_gen, (F.lift A _).map_zero]
    map_one := by
      show ((F.lift A _).comp (uOne F)).toFun (F.gen 1 ⟨0, Nat.zero_lt_one⟩) = A.one
      simp only [KAlgHom.comp, uOne]
      rw [F.lift_gen, (F.lift A _).map_one]
    map_add := fun a b => by
      show ((F.lift A _).comp (uAdd F)).toFun (F.gen 1 ⟨0, Nat.zero_lt_one⟩) = _
      simp only [KAlgHom.comp, uAdd]
      rw [F.lift_gen, (F.lift A _).map_add, F.lift_gen, F.lift_gen]; rfl
    map_mul := fun a b => by
      show ((F.lift A _).comp (uMul F)).toFun (F.gen 1 ⟨0, Nat.zero_lt_one⟩) = _
      simp only [KAlgHom.comp, uMul]
      rw [F.lift_gen, (F.lift A _).map_mul, F.lift_gen, F.lift_gen]; rfl
    map_smul := fun c a => by
      show (a.comp (uSmul F c)).toFun (F.gen 1 ⟨0, Nat.zero_lt_one⟩) = _
      simp only [KAlgHom.comp, uSmul]
      rw [F.lift_gen, a.map_smul]
  }
  invHom := {
    toFun := fun a => F.lift A (fun _ => a)
    map_zero := by
      apply F.lift_unique; intro j
      have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
      simp only [KAlgHom.comp, uZero, Equiv.symm, Equiv.coe_fn_mk]
      rw [F.lift_gen, F.lift_gen, (F.lift A _).map_zero]
    map_one := by
      apply F.lift_unique; intro j
      have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
      simp only [KAlgHom.comp, uOne, Equiv.symm, Equiv.coe_fn_mk]
      rw [F.lift_gen, F.lift_gen, (F.lift A _).map_one]
    map_add := fun a b => by
      apply F.lift_unique; intro j
      have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
      simp only [KAlgHom.comp, uAdd, Equiv.symm, Equiv.coe_fn_mk]
      rw [F.lift_gen, F.lift_gen, (F.lift A _).map_add, F.lift_gen, F.lift_gen]
      show A.add a b = A.add ((F.lift A (fun _ => a)).toFun (F.gen 1 ⟨0, Nat.zero_lt_one⟩))
        ((F.lift A (fun _ => b)).toFun (F.gen 1 ⟨0, Nat.zero_lt_one⟩))
      rw [F.lift_gen, F.lift_gen]
    map_mul := fun a b => by
      apply F.lift_unique; intro j
      have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
      simp only [KAlgHom.comp, uMul, Equiv.symm, Equiv.coe_fn_mk]
      rw [F.lift_gen, F.lift_gen, (F.lift A _).map_mul, F.lift_gen, F.lift_gen]
      show A.mul a b = A.mul ((F.lift A (fun _ => a)).toFun (F.gen 1 ⟨0, Nat.zero_lt_one⟩))
        ((F.lift A (fun _ => b)).toFun (F.gen 1 ⟨0, Nat.zero_lt_one⟩))
      rw [F.lift_gen, F.lift_gen]
    map_smul := fun c a => by
      apply F.lift_unique; intro j
      have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
      simp only [KAlgHom.comp, uSmul]
      rw [F.lift_gen, F.lift_gen, (F.lift A _).map_smul, F.lift_gen]
  }
  left_inv := fun h => by
    apply F.lift_unique; intro j
    have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
    exact F.lift_gen A (fun _ => h.toFun (F.gen 1 ⟨0, Nat.zero_lt_one⟩)) ⟨0, Nat.zero_lt_one⟩
  right_inv := fun a => F.lift_gen A (fun _ => a) ⟨0, Nat.zero_lt_one⟩

/-- Iso `Y (E X) ≅ X` for `F = freeAlgSystem k`. -/
private abbrev lawvereYEIso {k : FieldData} (X : ProdPresPSh (freeAlgSystem k)) :
    ProdPresPShIso (lawvereY (freeAlgSystem k) (lawvereE (freeAlgSystem k) X)) X where
  toHom := {
    app := fun n h => (X.equivFin n).symm (fun i => h.toFun ((freeAlgSystem k).gen n i))
    nat := fun {m n} f h => by
      let F := freeAlgSystem k
      apply (X.equivFin m).injective
      rw [(X.equivFin m).apply_symm_apply]
      funext i
      rw [X.equivFin_apply, ← X.map_comp]
      have hcf : KAlgHom.comp f (F.coordHom m i) =
          F.lift (F.alg n) (fun _ => f.toFun (F.gen m i)) := by
        apply F.lift_unique; intro j
        have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
        simp only [KAlgHom.comp, FreeAlgSystem.coordHom]
        rw [F.lift_gen, F.lift_gen]
      rw [hcf]
      have hq : ∀ q : (F.alg n).Carrier,
          X.map (F.lift (F.alg n) (fun _ => q)) ((X.equivFin n).symm (fun j => h.toFun (F.gen n j))) =
            h.toFun q := by
        intro q
        refine Quot.inductionOn q (fun e => ?_)
        rw [psh_eval_freeExpr X e]
        have hev : ∀ e' : FreeExpr k n,
            evalFreeExpr (lawvereE F X) (fun j => h.toFun (F.gen n j)) e' =
              h.toFun (Quot.mk (FreeRel k n) e') := by
          intro e'
          induction e' with
          | zero => exact h.map_zero.symm
          | one => exact h.map_one.symm
          | var j => rfl
          | add e₁ e₂ ih1 ih2 =>
            change (lawvereE F X).add _ _ = h.toFun ((F.alg n).add (Quot.mk _ e₁) (Quot.mk _ e₂))
            rw [h.map_add, ih1, ih2]
          | neg e₁ ih =>
            change (lawvereE F X).neg _ = h.toFun ((F.alg n).neg (Quot.mk _ e₁))
            rw [algHom_map_neg h, ih]
          | mul e₁ e₂ ih1 ih2 =>
            change (lawvereE F X).mul _ _ = h.toFun ((F.alg n).mul (Quot.mk _ e₁) (Quot.mk _ e₂))
            rw [h.map_mul, ih1, ih2]
          | smul c e₁ ih =>
            change (lawvereE F X).smul c _ = h.toFun ((F.alg n).smul c (Quot.mk _ e₁))
            rw [h.map_smul, ih]
        exact hev e
      exact (hq (f.toFun (F.gen m i))).symm
  }
  invHom := {
    app := fun n x => (freeAlgSystem k).lift (lawvereE (freeAlgSystem k) X) (X.equivFin n x)
    nat := fun {m n} f x => by
      let F := freeAlgSystem k
      apply F.lift_unique; intro i
      rw [F.lift_gen]
      show X.equivFin m (X.map f x) i =
        (F.lift (lawvereE F X) (X.equivFin n x)).toFun (f.toFun (F.gen m i))
      rw [X.equivFin_apply, ← X.map_comp]
      have hcf : KAlgHom.comp f (F.coordHom m i) =
          F.lift (F.alg n) (fun _ => f.toFun (F.gen m i)) := by
        apply F.lift_unique; intro j
        have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
        simp only [KAlgHom.comp, FreeAlgSystem.coordHom]
        rw [F.lift_gen, F.lift_gen]
      rw [hcf, ← (X.equivFin n).symm_apply_apply x]
      refine Quot.inductionOn (f.toFun (F.gen m i)) (fun e => ?_)
      rw [psh_eval_freeExpr X e, (X.equivFin n).apply_symm_apply]
  }
  left_inv := fun n h => by
    apply (freeAlgSystem k).lift_unique; intro i
    rw [(freeAlgSystem k).lift_gen, (X.equivFin n).apply_symm_apply]
  right_inv := fun n x => by
    have h : (fun i => ((freeAlgSystem k).lift (lawvereE (freeAlgSystem k) X) (X.equivFin n x)).toFun
        ((freeAlgSystem k).gen n i)) = X.equivFin n x :=
      funext (fun i => (freeAlgSystem k).lift_gen _ _ i)
    dsimp only; rw [h, (X.equivFin n).symm_apply_apply]

/-! ## 4. Simplicial Equivalence `sAlg_k ≃ Fun^×(FreeAlg_k^op, sSet)`, `π₀`, and Moore Chains -/

private abbrev simLawvereY {k : FieldData} (F : FreeAlgSystem k) (S : SAlg k) : ProdPresSPSh F where
  level n := lawvereY F (S.obj n)
  smap θ := lawvereYHom F (S.map θ)
  smap_id n _ h := algHom_ext (fun x => S.map_id n (h.toFun x))
  smap_comp g f _ h := algHom_ext (fun x => S.map_comp g f (h.toFun x))

private abbrev simLawvereE {k : FieldData} (F : FreeAlgSystem k) (X : ProdPresSPSh F) : SAlg k where
  obj n := lawvereE F (X.level n)
  map θ := lawvereEHom (X.smap θ)
  map_id n x := X.smap_id n 1 x
  map_comp g f x := X.smap_comp g f 1 x

private def simLawvereEYIso {k : FieldData} (F : FreeAlgSystem k) (S : SAlg k) :
    SAlgIso (simLawvereE F (simLawvereY F S)) S where
  toHom := {
    level := fun n => (lawvereEYIso F (S.obj n)).toHom
    nat := fun θ h => rfl
  }
  invHom := {
    level := fun n => (lawvereEYIso F (S.obj n)).invHom
    nat := fun θ x => by
      apply F.lift_unique; intro j
      have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
      show (F.lift (S.obj _) (fun _ => (S.map θ).toFun x)).toFun (F.gen 1 ⟨0, Nat.zero_lt_one⟩) =
        (S.map θ).toFun ((F.lift (S.obj _) (fun _ => x)).toFun (F.gen 1 ⟨0, Nat.zero_lt_one⟩))
      rw [F.lift_gen, F.lift_gen]
  }
  left_inv := fun n h => (lawvereEYIso F (S.obj n)).left_inv h
  right_inv := fun n x => (lawvereEYIso F (S.obj n)).right_inv x

private def simLawvereYEIso {k : FieldData} (X : ProdPresSPSh (freeAlgSystem k)) :
    ProdPresSPShIso (simLawvereY (freeAlgSystem k) (simLawvereE (freeAlgSystem k) X)) X where
  toHom := {
    app := fun n => (lawvereYEIso (X.level n)).toHom
    snat := fun θ r h => by
      let F := freeAlgSystem k
      apply ((X.level _).equivFin r).injective
      rw [((X.level _).equivFin r).apply_symm_apply]
      funext i
      rw [(X.level _).equivFin_apply, ← (X.smap θ).nat, psh_coord_eval]
      rfl
  }
  invHom := {
    app := fun n => (lawvereYEIso (X.level n)).invHom
    snat := fun θ r x => by
      let F := freeAlgSystem k
      apply F.lift_unique; intro i
      rw [F.lift_gen]
      show (X.level _).equivFin r ((X.smap θ).app r x) i =
        (X.smap θ).app 1 ((F.lift (lawvereE F (X.level _)) ((X.level _).equivFin r x)).toFun (F.gen r i))
      rw [F.lift_gen, (X.level _).equivFin_apply, (X.level _).equivFin_apply, (X.smap θ).nat]
  }
  left_inv := fun n r h => (lawvereYEIso (X.level n)).left_inv r h
  right_inv := fun n r x => (lawvereYEIso (X.level n)).right_inv r x

private theorem constSAlg_full_faithful (k : FieldData) (A B : KAlg k) :
    (∀ f g : KAlgHom A B, constSAlgHom f = constSAlgHom g → f = g) ∧
    (∀ φ : SAlgHom (constSAlg A) (constSAlg B), ∃ f : KAlgHom A B, constSAlgHom f = φ) := by
  constructor
  · intro f g h
    apply algHom_ext; intro x
    exact congrArg (fun (ψ : SAlgHom (constSAlg A) (constSAlg B)) => (ψ.level 0).toFun x) h
  · intro φ
    refine ⟨φ.level 0, ?_⟩
    apply salghom_ext
    intro n x
    let θ : MonoMap 0 n := ⟨fun _ => ⟨0, Nat.zero_lt_succ n⟩, fun _ _ _ => Nat.le_refl 0⟩
    exact φ.nat θ x

/-- The `i`-th coface map `δ^i : [n] → [n+1]` skipping `i : Fin (n + 2)`. -/
private def faceMap (n : Nat) (i : Fin (n + 2)) : MonoMap n (n + 1) where
  toFun j := if j.val < i.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
  mono a b hab := by
    by_cases ha : a.val < i.val <;> by_cases hb : b.val < i.val <;>
      simp only [ha, hb, ite_true, ite_false, Fin.le_def] <;> omega

/-- The `0`-th codegeneracy map `σ^0 : [1] → [0]`. -/
private def degen0 : MonoMap 1 0 where
  toFun _ := ⟨0, Nat.zero_lt_one⟩
  mono _ _ _ := Nat.le_refl 0

private theorem monoMap_ext {m n : Nat} {f g : MonoMap m n}
    (h : ∀ i, f.toFun i = g.toFun i) : f = g := by
  cases f with | mk ff _ =>
  cases g with | mk gf _ =>
  have hf : ff = gf := funext h
  subst hf; rfl

private theorem degen0_comp_face0 (i : Fin 2) :
    MonoMap.comp degen0 (faceMap 0 i) = MonoMap.id 0 := by
  apply monoMap_ext
  intro j
  exact Fin.ext (Nat.lt_one_iff.mp j.isLt).symm

/-- Cosimplicial identity: for `i ≤ j` in `Fin (n + 2)`,
`δ^{j+1} ∘ δ^i = δ^i ∘ δ^j : [n] → [n+2]`. -/
private theorem faceMap_comp (n : Nat) (i j : Fin (n + 2)) (hij : i.val ≤ j.val) :
    MonoMap.comp (faceMap (n + 1) j.succ) (faceMap n i) =
    MonoMap.comp (faceMap (n + 1) i.castSucc) (faceMap n j) := by
  apply monoMap_ext
  intro x
  apply Fin.ext
  simp only [MonoMap.comp, faceMap, Fin.val_succ, Fin.val_castSucc]
  by_cases hxi : x.val < i.val <;> by_cases hxj : x.val < j.val <;>
    simp only [hxi, hxj, ite_true, ite_false] <;> (try split) <;> (try split) <;> dsimp only <;> omega

/-- Finite sum in a `KAlg k`. -/
private def finSum {k : FieldData} (A : KAlg k) : ∀ m, (Fin m → A.Carrier) → A.Carrier
  | 0, _ => A.zero
  | m + 1, f => A.add (finSum A m (fun i => f i.castSucc)) (f (Fin.last m))

private theorem finSum_congr {k : FieldData} (A : KAlg k) {m : Nat} {f g : Fin m → A.Carrier}
    (h : ∀ i, f i = g i) : finSum A m f = finSum A m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last m)]

private theorem finSum_zero {k : FieldData} (A : KAlg k) (m : Nat) :
    finSum A m (fun _ => A.zero) = A.zero := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [finSum, ih, A.zero_add]

private theorem finSum_add {k : FieldData} (A : KAlg k) (m : Nat) (f g : Fin m → A.Carrier) :
    finSum A m (fun i => A.add (f i) (g i)) = A.add (finSum A m f) (finSum A m g) := by
  induction m with
  | zero => exact (A.zero_add A.zero).symm
  | succ m ih =>
    simp only [finSum]
    rw [ih]
    calc A.add (A.add (finSum A m fun i => f i.castSucc) (finSum A m fun i => g i.castSucc))
          (A.add (f (Fin.last m)) (g (Fin.last m)))
        = A.add (finSum A m fun i => f i.castSucc)
          (A.add (finSum A m fun i => g i.castSucc) (A.add (f (Fin.last m)) (g (Fin.last m)))) :=
            A.add_assoc _ _ _
      _ = A.add (finSum A m fun i => f i.castSucc)
          (A.add (A.add (finSum A m fun i => g i.castSucc) (f (Fin.last m))) (g (Fin.last m))) := by
            rw [← A.add_assoc (finSum A m fun i => g i.castSucc)]
      _ = A.add (finSum A m fun i => f i.castSucc)
          (A.add (A.add (f (Fin.last m)) (finSum A m fun i => g i.castSucc)) (g (Fin.last m))) := by
            rw [A.add_comm (finSum A m fun i => g i.castSucc)]
      _ = A.add (finSum A m fun i => f i.castSucc)
          (A.add (f (Fin.last m)) (A.add (finSum A m fun i => g i.castSucc) (g (Fin.last m)))) := by
            rw [A.add_assoc (f (Fin.last m))]
      _ = A.add (A.add (finSum A m fun i => f i.castSucc) (f (Fin.last m)))
          (A.add (finSum A m fun i => g i.castSucc) (g (Fin.last m))) := (A.add_assoc _ _ _).symm

private theorem finSum_neg {k : FieldData} (A : KAlg k) (m : Nat) (f : Fin m → A.Carrier) :
    finSum A m (fun i => A.neg (f i)) = A.neg (finSum A m f) := by
  induction m with
  | zero => exact (alg_neg_zero A).symm
  | succ m ih =>
    simp only [finSum]
    rw [ih, alg_neg_add_distrib]

private theorem finSum_smul {k : FieldData} (A : KAlg k) (m : Nat) (c : k.Carrier)
    (f : Fin m → A.Carrier) :
    finSum A m (fun i => A.smul c (f i)) = A.smul c (finSum A m f) := by
  induction m with
  | zero => exact (alg_smul_zero A c).symm
  | succ m ih =>
    simp only [finSum]
    rw [ih, A.smul_add]

private theorem finSum_hom {k : FieldData} {A B : KAlg k} (φ : KAlgHom A B) (m : Nat)
    (f : Fin m → A.Carrier) :
    φ.toFun (finSum A m f) = finSum B m (fun i => φ.toFun (f i)) := by
  induction m with
  | zero => exact φ.map_zero
  | succ m ih =>
    simp only [finSum]
    rw [φ.map_add, ih]

/-- Pairwise cancellation for triangular antisymmetric double sums `∑_{i < M} ∑_{j < M+1} g i j = 0`. -/
private theorem finSum_double_cancel {k : FieldData} (A : KAlg k) :
    ∀ (M : Nat) (g : Fin M → Fin (M + 1) → A.Carrier),
      (∀ (i j : Fin M), i.val ≤ j.val → g i j.succ = A.neg (g j i.castSucc)) →
      finSum A M (fun i => finSum A (M + 1) (fun j => g i j)) = A.zero
  | 0, _, _ => rfl
  | M + 1, g, hg => by
    -- Peel off i = Fin.last M from outer sum, and j = Fin.last (M + 1) from inner sums
    have hsplit : ∀ i : Fin M,
        finSum A (M + 2) (fun j => g i.castSucc j) =
          A.add (finSum A (M + 1) (fun j => g i.castSucc j.castSucc))
                (g i.castSucc (Fin.last (M + 1))) := fun _ => rfl
    have houter : finSum A (M + 1) (fun i => finSum A (M + 2) (fun j => g i j)) =
        A.add (finSum A M (fun i => finSum A (M + 2) (fun j => g i.castSucc j)))
              (finSum A (M + 2) (fun j => g (Fin.last M) j)) := rfl
    rw [houter]
    rw [finSum_congr A hsplit, finSum_add]
    have hih : finSum A M (fun i => finSum A (M + 1) (fun j => g i.castSucc j.castSucc)) = A.zero := by
      apply finSum_double_cancel A M (fun i j => g i.castSucc j.castSucc)
      intro i j hij
      have h1 : g i.castSucc j.castSucc.succ = g i.castSucc j.succ.castSucc := rfl
      have h2 : g j.castSucc i.castSucc.castSucc = g j.castSucc i.castSucc.castSucc := rfl
      have := hg i.castSucc j.castSucc hij
      exact this
    rw [hih, A.zero_add]
    -- Now peel off the last two entries of the last row: j = Fin.last (M+1) and j = (Fin.last M).castSucc
    have hlast_row : finSum A (M + 2) (fun j => g (Fin.last M) j) =
        A.add (A.add (finSum A M (fun i => g (Fin.last M) i.castSucc.castSucc))
                     (g (Fin.last M) (Fin.last M).castSucc))
              (g (Fin.last M) (Fin.last (M + 1))) := rfl
    rw [hlast_row]
    have hdiag : g (Fin.last M) (Fin.last (M + 1)) = A.neg (g (Fin.last M) (Fin.last M).castSucc) := by
      have := hg (Fin.last M) (Fin.last M) (Nat.le_refl M)
      exact this
    rw [hdiag, A.add_assoc, alg_add_neg_cancel, alg_add_zero]
    have hcol : finSum A M (fun i => g i.castSucc (Fin.last (M + 1))) =
        A.neg (finSum A M (fun i => g (Fin.last M) i.castSucc.castSucc)) := by
      rw [← finSum_neg]
      apply finSum_congr A
      intro i
      have hi : i.castSucc.val ≤ (Fin.last M).val := Nat.le_of_lt i.isLt
      exact hg i.castSucc (Fin.last M) hi
    rw [hcol, A.add_left_neg]

private def algSign {k : FieldData} (A : KAlg k) (p : Nat) (x : A.Carrier) : A.Carrier :=
  if p % 2 = 0 then x else A.neg x

private theorem algSign_zero {k : FieldData} (A : KAlg k) (p : Nat) :
    algSign A p A.zero = A.zero := by
  unfold algSign; split
  · rfl
  · exact alg_neg_zero A

private theorem algSign_add {k : FieldData} (A : KAlg k) (p : Nat) (x y : A.Carrier) :
    algSign A p (A.add x y) = A.add (algSign A p x) (algSign A p y) := by
  unfold algSign; split
  · rfl
  · exact alg_neg_add_distrib A x y

private theorem algSign_smul {k : FieldData} (A : KAlg k) (p : Nat) (c : k.Carrier) (x : A.Carrier) :
    algSign A p (A.smul c x) = A.smul c (algSign A p x) := by
  unfold algSign; split
  · rfl
  · exact (alg_smul_neg A c x).symm

private theorem algSign_hom {k : FieldData} {A B : KAlg k} (φ : KAlgHom A B) (p : Nat) (x : A.Carrier) :
    φ.toFun (algSign A p x) = algSign B p (φ.toFun x) := by
  unfold algSign; split
  · rfl
  · exact algHom_map_neg φ x

private theorem algSign_comp {k : FieldData} (A : KAlg k) (p q : Nat) (x : A.Carrier) :
    algSign A p (algSign A q x) = algSign A (p + q) x := by
  unfold algSign
  by_cases hp : p % 2 = 0 <;> by_cases hq : q % 2 = 0
  · have hpq : (p + q) % 2 = 0 := by omega
    simp [hp, hq, hpq]
  · have hpq : (p + q) % 2 ≠ 0 := by omega
    simp [hp, hq, hpq]
  · have hpq : (p + q) % 2 ≠ 0 := by omega
    simp [hp, hq, hpq]
  · have hpq : (p + q) % 2 = 0 := by omega
    simp [hp, hq, hpq, alg_neg_neg]

private theorem algSign_succ {k : FieldData} (A : KAlg k) (p : Nat) (x : A.Carrier) :
    algSign A (p + 1) x = A.neg (algSign A p x) := by
  unfold algSign
  by_cases hp : p % 2 = 0
  · have hp1 : (p + 1) % 2 ≠ 0 := by omega
    simp [hp, hp1]
  · have hp1 : (p + 1) % 2 = 0 := by omega
    simp [hp, hp1, alg_neg_neg]

/-- Alternating Moore chain complex `C_*(S)` of a simplicial `k`-algebra `S`. -/
private abbrev mooreCh {k : FieldData} (S : SAlg k) : ChLe0 k where
  Carrier n := (S.obj n).Carrier
  zero n := (S.obj n).zero
  add n := (S.obj n).add
  neg n := (S.obj n).neg
  smul n := (S.obj n).smul
  add_assoc n := (S.obj n).add_assoc
  zero_add n := (S.obj n).zero_add
  add_left_neg n := (S.obj n).add_left_neg
  add_comm n := (S.obj n).add_comm
  smul_one n := (S.obj n).smul_one
  smul_mul n := (S.obj n).smul_mul
  smul_add n := (S.obj n).smul_add
  add_smul n := (S.obj n).add_smul
  d n x := finSum (S.obj n) (n + 2) (fun i => algSign (S.obj n) i.val ((S.map (faceMap n i)).toFun x))
  d_zero n := by
    have h : ∀ i : Fin (n + 2),
        algSign (S.obj n) i.val ((S.map (faceMap n i)).toFun (S.obj (n + 1)).zero) = (S.obj n).zero := by
      intro i
      rw [(S.map (faceMap n i)).map_zero, algSign_zero]
    rw [finSum_congr (S.obj n) h, finSum_zero]
  d_add n x y := by
    rw [← finSum_add]
    apply finSum_congr (S.obj n)
    intro i
    rw [(S.map (faceMap n i)).map_add, algSign_add]
  d_smul n c x := by
    rw [← finSum_smul]
    apply finSum_congr (S.obj n)
    intro i
    rw [(S.map (faceMap n i)).map_smul, algSign_smul]
  d_comp n x := by
    have hstep : ∀ i : Fin (n + 2),
        algSign (S.obj n) i.val
          ((S.map (faceMap n i)).toFun
            (finSum (S.obj (n + 1)) (n + 3)
              (fun j => algSign (S.obj (n + 1)) j.val ((S.map (faceMap (n + 1) j)).toFun x)))) =
        finSum (S.obj n) (n + 3)
          (fun j => algSign (S.obj n) (i.val + j.val)
            ((S.map (MonoMap.comp (faceMap (n + 1) j) (faceMap n i))).toFun x)) := by
      intro i
      rw [finSum_hom (S.map (faceMap n i))]
      have hsign_sum : ∀ (m : Nat) (f : Fin m → (S.obj n).Carrier),
          algSign (S.obj n) i.val (finSum (S.obj n) m f) =
            finSum (S.obj n) m (fun j => algSign (S.obj n) i.val (f j)) := by
        intro m f
        unfold algSign; split
        · rfl
        · exact (finSum_neg (S.obj n) m f).symm
      rw [hsign_sum]
      apply finSum_congr (S.obj n)
      intro j
      rw [algSign_hom (S.map (faceMap n i)), algSign_comp, ← S.map_comp]
    rw [finSum_congr (S.obj n) hstep]
    apply finSum_double_cancel (S.obj n) (n + 2)
    intro i j hij
    rw [faceMap_comp n i j hij]
    change algSign (S.obj n) (i.val + (j.val + 1)) _ = (S.obj n).neg (algSign (S.obj n) (j.val + i.val) _)
    have hcomm : i.val + (j.val + 1) = (j.val + i.val) + 1 := by omega
    rw [hcomm, algSign_succ]

/-- In degree `0`, `mooreCh S`'s differential is `d_0(y) - d_1(y)`. -/
private theorem mooreCh_d0 {k : FieldData} (S : SAlg k) (y : (S.obj 1).Carrier) :
    (mooreCh S).d 0 y =
      (S.obj 0).add ((S.map (faceMap 0 ⟨0, by omega⟩)).toFun y)
        ((S.obj 0).neg ((S.map (faceMap 0 ⟨1, by omega⟩)).toFun y)) := by
  change (S.obj 0).add
      ((S.obj 0).add (S.obj 0).zero
        (algSign (S.obj 0) 0 ((S.map (faceMap 0 ⟨0, by omega⟩)).toFun y)))
      (algSign (S.obj 0) 1 ((S.map (faceMap 0 ⟨1, by omega⟩)).toFun y)) = _
  rw [(S.obj 0).zero_add]
  rfl

/-- `π₀` equivalence relation on `S.obj 0`: `x₁ ~ x₂` iff `x₁ - x₂ = d_0(y) - d_1(y)`. -/
private def Pi0Rel {k : FieldData} (S : SAlg k) (x₁ x₂ : (S.obj 0).Carrier) : Prop :=
  ∃ y : (S.obj 1).Carrier,
    (mooreCh S).d 0 y = (S.obj 0).add x₁ ((S.obj 0).neg x₂)

private theorem pi0Rel_refl {k : FieldData} (S : SAlg k) (x : (S.obj 0).Carrier) : Pi0Rel S x x :=
  ⟨(S.obj 1).zero, by rw [(mooreCh S).d_zero, alg_add_neg_cancel]⟩

private theorem pi0Rel_add {k : FieldData} (S : SAlg k) {x₁ x₂ y₁ y₂ : (S.obj 0).Carrier}
    (hx : Pi0Rel S x₁ x₂) (hy : Pi0Rel S y₁ y₂) :
    Pi0Rel S ((S.obj 0).add x₁ y₁) ((S.obj 0).add x₂ y₂) := by
  obtain ⟨zx, hzx⟩ := hx
  obtain ⟨zy, hzy⟩ := hy
  refine ⟨(S.obj 1).add zx zy, ?_⟩
  rw [(mooreCh S).d_add, hzx, hzy, alg_neg_add_distrib]
  let A := S.obj 0
  calc A.add (A.add x₁ (A.neg x₂)) (A.add y₁ (A.neg y₂))
      = A.add x₁ (A.add (A.neg x₂) (A.add y₁ (A.neg y₂))) := A.add_assoc _ _ _
    _ = A.add x₁ (A.add (A.add (A.neg x₂) y₁) (A.neg y₂)) := by rw [← A.add_assoc (A.neg x₂)]
    _ = A.add x₁ (A.add (A.add y₁ (A.neg x₂)) (A.neg y₂)) := by rw [A.add_comm (A.neg x₂) y₁]
    _ = A.add x₁ (A.add y₁ (A.add (A.neg x₂) (A.neg y₂))) := by rw [A.add_assoc y₁]
    _ = A.add (A.add x₁ y₁) (A.add (A.neg x₂) (A.neg y₂)) := (A.add_assoc _ _ _).symm

private theorem pi0Rel_neg {k : FieldData} (S : SAlg k) {x y : (S.obj 0).Carrier}
    (h : Pi0Rel S x y) : Pi0Rel S ((S.obj 0).neg x) ((S.obj 0).neg y) := by
  obtain ⟨z, hz⟩ := h
  refine ⟨(S.obj 1).neg z, ?_⟩
  rw [ch_d_neg (mooreCh S) 0 z, hz]; dsimp only [mooreCh]; rw [alg_neg_add_distrib]

private theorem pi0Rel_smul {k : FieldData} (S : SAlg k) (c : k.Carrier) {x y : (S.obj 0).Carrier}
    (h : Pi0Rel S x y) : Pi0Rel S ((S.obj 0).smul c x) ((S.obj 0).smul c y) := by
  obtain ⟨z, hz⟩ := h
  refine ⟨(S.obj 1).smul c z, ?_⟩
  rw [(mooreCh S).d_smul, hz]; dsimp only [mooreCh]; rw [(S.obj 0).smul_add, alg_smul_neg]

private theorem pi0Rel_mul_right {k : FieldData} (S : SAlg k) (a : (S.obj 0).Carrier)
    {b₁ b₂ : (S.obj 0).Carrier} (h : Pi0Rel S b₁ b₂) :
    Pi0Rel S ((S.obj 0).mul a b₁) ((S.obj 0).mul a b₂) := by
  obtain ⟨z, hz⟩ := h
  refine ⟨(S.obj 1).mul ((S.map degen0).toFun a) z, ?_⟩
  rw [mooreCh_d0, (S.map (faceMap 0 ⟨0, by omega⟩)).map_mul, (S.map (faceMap 0 ⟨1, by omega⟩)).map_mul]
  have h0 : (S.map (faceMap 0 ⟨0, by omega⟩)).toFun ((S.map degen0).toFun a) = a := by
    rw [← S.map_comp, degen0_comp_face0, S.map_id]
  have h1 : (S.map (faceMap 0 ⟨1, by omega⟩)).toFun ((S.map degen0).toFun a) = a := by
    rw [← S.map_comp, degen0_comp_face0, S.map_id]
  rw [h0, h1, ← alg_mul_neg, ← (S.obj 0).left_distrib, ← mooreCh_d0, hz,
      (S.obj 0).left_distrib, alg_mul_neg]

private theorem pi0Rel_mul_left {k : FieldData} (S : SAlg k) {a₁ a₂ : (S.obj 0).Carrier}
    (b : (S.obj 0).Carrier) (h : Pi0Rel S a₁ a₂) :
    Pi0Rel S ((S.obj 0).mul a₁ b) ((S.obj 0).mul a₂ b) := by
  obtain ⟨z, hz⟩ := h
  refine ⟨(S.obj 1).mul z ((S.map degen0).toFun b), ?_⟩
  rw [mooreCh_d0, (S.map (faceMap 0 ⟨0, by omega⟩)).map_mul, (S.map (faceMap 0 ⟨1, by omega⟩)).map_mul]
  have h0 : (S.map (faceMap 0 ⟨0, by omega⟩)).toFun ((S.map degen0).toFun b) = b := by
    rw [← S.map_comp, degen0_comp_face0, S.map_id]
  have h1 : (S.map (faceMap 0 ⟨1, by omega⟩)).toFun ((S.map degen0).toFun b) = b := by
    rw [← S.map_comp, degen0_comp_face0, S.map_id]
  rw [h0, h1, ← alg_neg_mul, ← (S.obj 0).right_distrib, ← mooreCh_d0, hz,
      (S.obj 0).right_distrib, alg_neg_mul]

/-- The `π₀` reflection `k`-algebra `π₀(S) = S_0 / im(d_0 - d_1)`. -/
private abbrev pi0Alg {k : FieldData} (S : SAlg k) : KAlg k where
  Carrier := Quot (Pi0Rel S)
  zero := Quot.mk (Pi0Rel S) (S.obj 0).zero
  one := Quot.mk (Pi0Rel S) (S.obj 0).one
  add := quotBinMap (S.obj 0).add (fun a _ _ h => pi0Rel_add S (pi0Rel_refl S a) h)
    (fun _ _ b h => pi0Rel_add S h (pi0Rel_refl S b))
  neg := Quot.map (S.obj 0).neg (fun _ _ h => pi0Rel_neg S h)
  mul := quotBinMap (S.obj 0).mul (fun a _ _ h => pi0Rel_mul_right S a h)
    (fun _ _ b h => pi0Rel_mul_left S b h)
  smul c := Quot.map ((S.obj 0).smul c) (fun _ _ h => pi0Rel_smul S c h)
  add_assoc a b c := Quot.inductionOn a (fun x => Quot.inductionOn b (fun y => Quot.inductionOn c
    (fun z => congrArg (Quot.mk (Pi0Rel S)) ((S.obj 0).add_assoc x y z))))
  zero_add a := Quot.inductionOn a (fun x => congrArg (Quot.mk (Pi0Rel S)) ((S.obj 0).zero_add x))
  add_left_neg a := Quot.inductionOn a (fun x => congrArg (Quot.mk (Pi0Rel S)) ((S.obj 0).add_left_neg x))
  add_comm a b := Quot.inductionOn a (fun x => Quot.inductionOn b
    (fun y => congrArg (Quot.mk (Pi0Rel S)) ((S.obj 0).add_comm x y)))
  mul_assoc a b c := Quot.inductionOn a (fun x => Quot.inductionOn b (fun y => Quot.inductionOn c
    (fun z => congrArg (Quot.mk (Pi0Rel S)) ((S.obj 0).mul_assoc x y z))))
  one_mul a := Quot.inductionOn a (fun x => congrArg (Quot.mk (Pi0Rel S)) ((S.obj 0).one_mul x))
  mul_one a := Quot.inductionOn a (fun x => congrArg (Quot.mk (Pi0Rel S)) ((S.obj 0).mul_one x))
  left_distrib a b c := Quot.inductionOn a (fun x => Quot.inductionOn b (fun y => Quot.inductionOn c
    (fun z => congrArg (Quot.mk (Pi0Rel S)) ((S.obj 0).left_distrib x y z))))
  right_distrib a b c := Quot.inductionOn a (fun x => Quot.inductionOn b (fun y => Quot.inductionOn c
    (fun z => congrArg (Quot.mk (Pi0Rel S)) ((S.obj 0).right_distrib x y z))))
  smul_one a := Quot.inductionOn a (fun x => congrArg (Quot.mk (Pi0Rel S)) ((S.obj 0).smul_one x))
  smul_mul c d a := Quot.inductionOn a (fun x => congrArg (Quot.mk (Pi0Rel S)) ((S.obj 0).smul_mul c d x))
  smul_add c a b := Quot.inductionOn a (fun x => Quot.inductionOn b
    (fun y => congrArg (Quot.mk (Pi0Rel S)) ((S.obj 0).smul_add c x y)))
  add_smul c d a := Quot.inductionOn a (fun x => congrArg (Quot.mk (Pi0Rel S)) ((S.obj 0).add_smul c d x))
  mul_smul_left c a b := Quot.inductionOn a (fun x => Quot.inductionOn b
    (fun y => congrArg (Quot.mk (Pi0Rel S)) ((S.obj 0).mul_smul_left c x y)))
  mul_smul_right c a b := Quot.inductionOn a (fun x => Quot.inductionOn b
    (fun y => congrArg (Quot.mk (Pi0Rel S)) ((S.obj 0).mul_smul_right c x y)))

private def pi0Quot {k : FieldData} (S : SAlg k) : KAlgHom (S.obj 0) (pi0Alg S) where
  toFun := Quot.mk (Pi0Rel S)
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl
  map_smul _ _ := rfl

private theorem pi0Rel_symm {k : FieldData} (S : SAlg k) {x y : (S.obj 0).Carrier}
    (h : Pi0Rel S x y) : Pi0Rel S y x := by
  obtain ⟨z, hz⟩ := h
  refine ⟨(S.obj 1).neg z, ?_⟩
  rw [ch_d_neg (mooreCh S) 0 z, hz]; dsimp only [mooreCh]; rw [alg_neg_add_distrib, alg_neg_neg, (S.obj 0).add_comm]

private theorem pi0Rel_trans {k : FieldData} (S : SAlg k) {x y z : (S.obj 0).Carrier}
    (h1 : Pi0Rel S x y) (h2 : Pi0Rel S y z) : Pi0Rel S x z := by
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  refine ⟨(S.obj 1).add u v, ?_⟩
  rw [(mooreCh S).d_add, hu, hv]
  let A := S.obj 0
  calc A.add (A.add x (A.neg y)) (A.add y (A.neg z))
      = A.add x (A.add (A.neg y) (A.add y (A.neg z))) := A.add_assoc _ _ _
    _ = A.add x (A.add (A.add (A.neg y) y) (A.neg z)) := by rw [← A.add_assoc (A.neg y)]
    _ = A.add x (A.neg z) := by rw [A.add_left_neg, A.zero_add]

private theorem pi0_eq_iff {k : FieldData} (S : SAlg k) (x y : (S.obj 0).Carrier) :
    Quot.mk (Pi0Rel S) x = Quot.mk (Pi0Rel S) y ↔ Pi0Rel S x y := by
  constructor
  · intro h
    let P : Quot (Pi0Rel S) → Prop :=
      Quot.lift (fun z => Pi0Rel S x z) (fun a b hab =>
        propext ⟨fun hxa => pi0Rel_trans S hxa hab, fun hxb => pi0Rel_trans S hxb (pi0Rel_symm S hab)⟩)
    have hx : P (Quot.mk (Pi0Rel S) x) := pi0Rel_refl S x
    rw [h] at hx
    exact hx
  · exact Quot.sound

/-- Alternating sum of `m` copies of `a` in a `KAlg k`: `0` for even `m`, `a` for odd `m`. -/
private theorem finSum_const_alt {k : FieldData} (A : KAlg k) (a : A.Carrier) :
    ∀ m : Nat, finSum A m (fun i => algSign A i.val a) = if m % 2 = 0 then A.zero else a
  | 0 => rfl
  | m + 1 => by
    change A.add (finSum A m (fun i => algSign A i.val a)) (algSign A m a) = _
    rw [finSum_const_alt A a m]
    by_cases hm : m % 2 = 0
    · have hm1 : (m + 1) % 2 ≠ 0 := by omega
      simp only [hm, hm1, ite_true, ite_false, algSign, A.zero_add]
    · have hm1 : (m + 1) % 2 = 0 := by omega
      simp only [hm, hm1, ite_true, ite_false, algSign, alg_add_neg_cancel]

private theorem moore_const_d {k : FieldData} (A : KAlg k) (n : Nat) (x : A.Carrier) :
    (mooreCh (constSAlg A)).d n x = if n % 2 = 0 then A.zero else x := by
  change finSum A (n + 2) (fun i => algSign A i.val x) = _
  rw [finSum_const_alt A x (n + 2)]
  have hmod : (n + 2) % 2 = n % 2 := by omega
  rw [hmod]

private theorem pi0_and_moore_part (k : FieldData) :
    ∃ (pi0 : SAlg k → KAlg k) (q : ∀ S, KAlgHom (S.obj 0) (pi0 S))
      (moore : SAlg k → ChLe0 k) (e0 : ∀ S, (S.obj 0).Carrier ≃ (moore S).Carrier 0),
      (∀ (S : SAlg k) (A : KAlg k) (φ : SAlgHom S (constSAlg A)),
        ∃! ψ : KAlgHom (pi0 S) A, ∀ x, ψ.toFun ((q S).toFun x) = (φ.level 0).toFun x) ∧
      (∀ A : KAlg k, Nonempty (KAlgIso (pi0 (constSAlg A)) A)) ∧
      (∀ S : SAlg k,
        (∀ y : (pi0 S).Carrier, ∃ x : (S.obj 0).Carrier, (q S).toFun x = y) ∧
        (∀ x : (S.obj 0).Carrier, (q S).toFun x = (pi0 S).zero ↔
          IsCoboundary (moore S) 0 (e0 S x))) ∧
      (∀ A : KAlg k, ∃ φ : ChLe0Hom (moore (constSAlg A)) (iotaAlg k A).toChLe0,
        IsQuasiIso φ) := by
  refine ⟨pi0Alg, pi0Quot, mooreCh, fun _ => Equiv.refl _, ?_, ?_, ?_, ?_⟩
  · intro S A φ
    have hresp : ∀ x y, Pi0Rel S x y → (φ.level 0).toFun x = (φ.level 0).toFun y := by
      intro x y ⟨z, hz⟩
      have hd0 := φ.nat (faceMap 0 ⟨0, by omega⟩) z
      have hd1 := φ.nat (faceMap 0 ⟨1, by omega⟩) z
      have hdiff : (φ.level 0).toFun ((mooreCh S).d 0 z) = A.zero := by
        rw [mooreCh_d0, (φ.level 0).map_add, algHom_map_neg (φ.level 0), hd0, hd1]
        exact alg_add_neg_cancel A ((φ.level 1).toFun z)
      rw [hz, (φ.level 0).map_add, algHom_map_neg (φ.level 0)] at hdiff
      let fx : A.Carrier := (φ.level 0).toFun x
      let fy : A.Carrier := (φ.level 0).toFun y
      have hdiff' : A.add fx (A.neg fy) = A.zero := hdiff
      calc fx = A.add fx A.zero := (alg_add_zero A fx).symm
        _ = A.add fx (A.add (A.neg fy) fy) := by rw [A.add_left_neg]
        _ = A.add (A.add fx (A.neg fy)) fy := (A.add_assoc _ _ _).symm
        _ = fy := by rw [hdiff', A.zero_add]
    let ψ : KAlgHom (pi0Alg S) A := {
      toFun := Quot.lift (φ.level 0).toFun hresp
      map_zero := (φ.level 0).map_zero
      map_one := (φ.level 0).map_one
      map_add a b := Quot.inductionOn a (fun x => Quot.inductionOn b (fun y => (φ.level 0).map_add x y))
      map_mul a b := Quot.inductionOn a (fun x => Quot.inductionOn b (fun y => (φ.level 0).map_mul x y))
      map_smul c a := Quot.inductionOn a (fun x => (φ.level 0).map_smul c x)
    }
    refine ⟨ψ, fun _ => rfl, ?_⟩
    intro ψ' hψ'
    apply algHom_ext
    intro u
    exact Quot.inductionOn u (fun x => hψ' x)
  · intro A
    have hresp : ∀ x y, Pi0Rel (constSAlg A) x y → x = y := by
      intro x y ⟨z, hz⟩
      rw [moore_const_d A 0 z] at hz
      let x' : A.Carrier := x
      let y' : A.Carrier := y
      have h0 : A.add x' (A.neg y') = A.zero := hz.symm
      calc x' = A.add x' A.zero := (alg_add_zero A x').symm
        _ = A.add x' (A.add (A.neg y') y') := by rw [A.add_left_neg]
        _ = A.add (A.add x' (A.neg y')) y' := (A.add_assoc _ _ _).symm
        _ = y' := by rw [h0, A.zero_add]
    let toH : KAlgHom (pi0Alg (constSAlg A)) A := {
      toFun := Quot.lift (fun x => x) hresp
      map_zero := rfl
      map_one := rfl
      map_add a b := Quot.inductionOn a (fun _ => Quot.inductionOn b (fun _ => rfl))
      map_mul a b := Quot.inductionOn a (fun _ => Quot.inductionOn b (fun _ => rfl))
      map_smul _ a := Quot.inductionOn a (fun _ => rfl)
    }
    let invH : KAlgHom A (pi0Alg (constSAlg A)) := pi0Quot (constSAlg A)
    exact ⟨⟨toH, invH, fun a => Quot.inductionOn a (fun _ => rfl), fun _ => rfl⟩⟩
  · intro S
    constructor
    · intro y; exact Quot.inductionOn y (fun x => ⟨x, rfl⟩)
    · intro x
      rw [show (pi0Quot S).toFun x = Quot.mk (Pi0Rel S) x from rfl,
          show (pi0Alg S).zero = Quot.mk (Pi0Rel S) (S.obj 0).zero from rfl,
          pi0_eq_iff]
      constructor
      · rintro ⟨y, hy⟩
        rw [alg_neg_zero, alg_add_zero] at hy
        exact ⟨y, hy⟩
      · rintro ⟨y, hy⟩
        refine ⟨y, ?_⟩
        rw [alg_neg_zero, alg_add_zero]
        exact hy
  · intro A
    let φ : ChLe0Hom (mooreCh (constSAlg A)) (iotaAlg k A).toChLe0 := {
      map
        | 0, x => x
        | _ + 1, _ => PUnit.unit
      map_zero
        | 0 => rfl
        | _ + 1 => rfl
      map_add
        | 0, _, _ => rfl
        | _ + 1, _, _ => rfl
      map_smul
        | 0, _, _ => rfl
        | _ + 1, _, _ => rfl
      map_d
        | 0, x => by
            show (mooreCh (constSAlg A)).d 0 x = A.zero
            rw [moore_const_d A 0 x]; rfl
        | _ + 1, _ => rfl
    }
    refine ⟨φ, ?_, ?_, ?_, ?_⟩
    · intro y
      refine ⟨y, PUnit.unit, ?_⟩
      show A.zero = A.add y (A.neg y)
      exact (alg_add_neg_cancel A y).symm
    · intro x ⟨_, h⟩
      have hx : x = A.zero := h.symm
      rw [hx]
      exact ⟨A.zero, (mooreCh (constSAlg A)).d_zero 0⟩
    · intro n _ _
      exact ⟨A.zero, (mooreCh (constSAlg A)).d_zero n, PUnit.unit, rfl⟩
    · intro n x hcoc _
      by_cases hn : n % 2 = 0
      · refine ⟨x, ?_⟩
        rw [moore_const_d A (n + 1) x]
        have hn1 : (n + 1) % 2 ≠ 0 := by omega
        simp [hn1]
      · let x' : A.Carrier := x
        have hdx : (mooreCh (constSAlg A)).d n x = x :=
          (moore_const_d A n x').trans (if_neg hn)
        have hx0 : x = A.zero := hdx.symm.trans hcoc
        rw [hx0]
        exact ⟨A.zero, (mooreCh (constSAlg A)).d_zero (n + 1)⟩

private theorem main_proof : type_of% @OMA.S_mo_414950.main := by
  intro k
  refine ⟨iota_full_faithful k, h0_reflection k, iota_preserves_prod k, iota_preserves_eq k,
    obstruction_neg_cohom k, obstruction_yoneda_coprod k, obstruction_enrichment k, ?_⟩
  let F := freeAlgSystem k
  refine ⟨F,
    ⟨lawvereY F, lawvereE F, fun A => ⟨lawvereEYIso F A⟩, fun X => ⟨lawvereYEIso X⟩⟩,
    ⟨simLawvereY F, simLawvereE F, fun S => ⟨simLawvereEYIso F S⟩, fun X => ⟨simLawvereYEIso X⟩⟩,
    constSAlg_full_faithful k, pi0_and_moore_part k⟩

end OMA.P_mo_414950

theorem OMA.solution : type_of% @OMA.S_mo_414950.main := OMA.P_mo_414950.main_proof
