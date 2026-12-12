import OMAStatements.S_mo_382082

namespace OMA.S_mo_382082_Proof

open OMA.S_mo_382082

/-! ### Section 1: Minimal AddCommGroup, List, additive category, sign, and eqHom helpers -/

private lemma add_left_comm' {M : Type} [AddCommGroup M] (a b c : M) :
    a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

private lemma add_add_add_comm' {M : Type} [AddCommGroup M] (a b c d : M) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [add_assoc, add_left_comm' b c d, ← add_assoc]

private lemma neg_zero' {M : Type} [AddCommGroup M] : -(0 : M) = 0 := by
  exact (eq_neg_of_add_eq_zero_left (add_zero (0 : M))).symm

private lemma neg_add' {M : Type} [AddCommGroup M] (a b : M) : -(a + b) = -a + -b := by
  apply (eq_neg_of_add_eq_zero_left _).symm
  rw [add_add_add_comm', neg_add_cancel, neg_add_cancel, add_zero]

private lemma neg_eq_of_eq_neg' {M : Type} [AddCommGroup M] {a b : M} (h : a = -b) : -a = b := by
  rw [h, neg_neg]

private lemma sub_add_sub_cancel' {M : Type} [AddCommGroup M] (a b c : M) :
    (a - b) + (b - c) = a - c := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-b) b (-c),
      neg_add_cancel, zero_add]

private lemma nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {L : List α} (hnd : L.Nodup) : (L.map f).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, ih hnd.2⟩
    rcases List.mem_map.mp hmem with ⟨b, hb, hba⟩
    exact hnd.1 (hinj b a hba ▸ hb)

private lemma comp_zero (C : AddMonoidalCat) {X Y Z : C.Obj} (g : C.Hom Y Z) :
    C.comp g (0 : C.Hom X Y) = 0 := by
  apply add_right_cancel (b := C.comp g 0)
  rw [← C.comp_add, add_zero, zero_add]

private lemma zero_comp (C : AddMonoidalCat) {X Y Z : C.Obj} (f : C.Hom X Y) :
    C.comp (0 : C.Hom Y Z) f = 0 := by
  apply add_right_cancel (b := C.comp 0 f)
  rw [← C.add_comp, add_zero, zero_add]

private lemma comp_neg (C : AddMonoidalCat) {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp g (-f) = -(C.comp g f) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← C.comp_add, neg_add_cancel, comp_zero]

private lemma neg_comp (C : AddMonoidalCat) {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (-g) f = -(C.comp g f) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← C.add_comp, neg_add_cancel, zero_comp]

private lemma comp_sub (C : AddMonoidalCat) {X Y Z : C.Obj} (g : C.Hom Y Z) (f₁ f₂ : C.Hom X Y) :
    C.comp g (f₁ - f₂) = C.comp g f₁ - C.comp g f₂ := by
  rw [sub_eq_add_neg, C.comp_add, comp_neg, ← sub_eq_add_neg]

private lemma sub_comp (C : AddMonoidalCat) {X Y Z : C.Obj} (g₁ g₂ : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (g₁ - g₂) f = C.comp g₁ f - C.comp g₂ f := by
  rw [sub_eq_add_neg, C.add_comp, neg_comp, ← sub_eq_add_neg]

private lemma tensor_zero_left (C : AddMonoidalCat) {X X' Y Y' : C.Obj} (g : C.Hom Y Y') :
    C.tensorHom (0 : C.Hom X X') g = 0 := by
  apply add_right_cancel (b := C.tensorHom 0 g)
  rw [← C.tensor_add_left, add_zero, zero_add]

private lemma tensor_zero_right (C : AddMonoidalCat) {X X' Y Y' : C.Obj} (f : C.Hom X X') :
    C.tensorHom f (0 : C.Hom Y Y') = 0 := by
  apply add_right_cancel (b := C.tensorHom f 0)
  rw [← C.tensor_add_right, add_zero, zero_add]

private lemma tensor_neg_left (C : AddMonoidalCat) {X X' Y Y' : C.Obj}
    (f : C.Hom X X') (g : C.Hom Y Y') :
    C.tensorHom (-f) g = -(C.tensorHom f g) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← C.tensor_add_left, neg_add_cancel, tensor_zero_left]

private lemma tensor_neg_right (C : AddMonoidalCat) {X X' Y Y' : C.Obj}
    (f : C.Hom X X') (g : C.Hom Y Y') :
    C.tensorHom f (-g) = -(C.tensorHom f g) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← C.tensor_add_right, neg_add_cancel, tensor_zero_right]

private lemma tensor_sub_left (C : AddMonoidalCat) {X X' Y Y' : C.Obj}
    (f₁ f₂ : C.Hom X X') (g : C.Hom Y Y') :
    C.tensorHom (f₁ - f₂) g = C.tensorHom f₁ g - C.tensorHom f₂ g := by
  rw [sub_eq_add_neg, C.tensor_add_left, tensor_neg_left, ← sub_eq_add_neg]

private lemma tensor_sub_right (C : AddMonoidalCat) {X X' Y Y' : C.Obj}
    (f : C.Hom X X') (g₁ g₂ : C.Hom Y Y') :
    C.tensorHom f (g₁ - g₂) = C.tensorHom f g₁ - C.tensorHom f g₂ := by
  rw [sub_eq_add_neg, C.tensor_add_right, tensor_neg_right, ← sub_eq_add_neg]

private lemma zero_of_id_zero_left (C : AddMonoidalCat) {X Y : C.Obj}
    (hX : C.id X = 0) (f : C.Hom X Y) : f = 0 := by
  rw [← C.comp_id f, hX, comp_zero]

private lemma zero_of_id_zero_right (C : AddMonoidalCat) {X Y : C.Obj}
    (hY : C.id Y = 0) (f : C.Hom X Y) : f = 0 := by
  rw [← C.id_comp f, hY, zero_comp]

private lemma tensor_id_zero_left (C : AddMonoidalCat) {X Y : C.Obj} (hX : C.id X = 0) :
    C.id (C.tensorObj X Y) = 0 := by
  rw [← C.tensor_id, hX, tensor_zero_left]

private lemma tensor_id_zero_right (C : AddMonoidalCat) {X Y : C.Obj} (hY : C.id Y = 0) :
    C.id (C.tensorObj X Y) = 0 := by
  rw [← C.tensor_id, hY, tensor_zero_right]

private lemma biprod_id_zero (C : AddMonoidalCat) {X Y : C.Obj}
    (hX : C.id X = 0) (hY : C.id Y = 0) : C.id (C.biprod X Y) = 0 := by
  rw [← C.biprod_id, zero_of_id_zero_left C hX C.inl, zero_of_id_zero_left C hY C.inr,
      zero_comp, zero_comp, add_zero]

private lemma signSmul_zero (p : ℤ) {M : Type} [AddCommGroup M] :
    signSmul p (0 : M) = 0 := by
  unfold signSmul
  split
  · rfl
  · exact neg_zero'

private lemma signSmul_add (p : ℤ) {M : Type} [AddCommGroup M] (x y : M) :
    signSmul p (x + y) = signSmul p x + signSmul p y := by
  unfold signSmul; split
  · rfl
  · apply add_left_cancel (a := x + y)
    rw [add_neg_cancel, add_comm (-x) (-y), ← add_assoc, add_assoc x, add_neg_cancel, add_zero, add_neg_cancel]

private lemma signSmul_neg (p : ℤ) {M : Type} [AddCommGroup M] (x : M) :
    signSmul p (-x) = -(signSmul p x) := by
  unfold signSmul
  split <;> rfl

private lemma signSmul_signSmul (p : ℤ) {M : Type} [AddCommGroup M] (x : M) :
    signSmul p (signSmul p x) = x := by
  unfold signSmul
  split
  · rfl
  · exact neg_neg x

private lemma signSmul_add_one (p : ℤ) {M : Type} [AddCommGroup M] (x : M) :
    signSmul (p + 1) x = -(signSmul p x) := by
  unfold signSmul
  by_cases h : p % 2 = 0
  · have h1 : (p + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (p + 1) % 2 = 0 := by omega
    simp [h, h1]

private lemma signSmul_sub_one (p : ℤ) {M : Type} [AddCommGroup M] (x : M) :
    signSmul (p - 1) x = -(signSmul p x) := by
  have h := signSmul_add_one (p - 1) x
  rw [Int.sub_add_cancel] at h
  exact (neg_eq_of_eq_neg' h).symm

private lemma signSmul_comp_left (C : AddMonoidalCat) (p : ℤ) {X Y Z : C.Obj}
    (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (signSmul p g) f = signSmul p (C.comp g f) := by
  unfold signSmul
  split
  · rfl
  · exact neg_comp C g f

private lemma signSmul_comp_right (C : AddMonoidalCat) (p : ℤ) {X Y Z : C.Obj}
    (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp g (signSmul p f) = signSmul p (C.comp g f) := by
  unfold signSmul
  split
  · rfl
  · exact comp_neg C g f

private lemma signSmul_tensor_left (C : AddMonoidalCat) (p : ℤ) {X X' Y Y' : C.Obj}
    (f : C.Hom X X') (g : C.Hom Y Y') :
    C.tensorHom (signSmul p f) g = signSmul p (C.tensorHom f g) := by
  unfold signSmul
  split
  · rfl
  · exact tensor_neg_left C f g

private lemma signSmul_tensor_right (C : AddMonoidalCat) (p : ℤ) {X X' Y Y' : C.Obj}
    (f : C.Hom X X') (g : C.Hom Y Y') :
    C.tensorHom f (signSmul p g) = signSmul p (C.tensorHom f g) := by
  unfold signSmul
  split
  · rfl
  · exact tensor_neg_right C f g

private lemma eqHom_rfl (C : AddMonoidalCat) (F : ℤ → C.Obj) (a : ℤ) :
    eqHom C F (rfl : a = a) = C.id (F a) := rfl

private lemma eqHom_shift (C : AddMonoidalCat) (F : ℤ → C.Obj) {a b : ℤ} (h : a = b) :
    eqHom C (fun k => F (k + 1)) h = eqHom C F (congrArg (· + 1) h) := by
  subst h; rfl

private lemma eqHom_trans (C : AddMonoidalCat) (F : ℤ → C.Obj) {a b c : ℤ}
    (h1 : a = b) (h2 : b = c) :
    C.comp (eqHom C F h2) (eqHom C F h1) = eqHom C F (h1.trans h2) := by
  subst h1; subst h2; exact C.id_comp _

private lemma eqHom_comp_d (C : AddMonoidalCat) (X : BoundedComplex C) {a b : ℤ} (h : a = b) :
    C.comp (eqHom C X.obj (congrArg (· + 1) h)) (X.d a) =
    C.comp (X.d b) (eqHom C X.obj h) := by
  subst h; rw [eqHom_rfl, eqHom_rfl, C.id_comp, C.comp_id]

private lemma eqHom_comp_map (C : AddMonoidalCat) {X Y : BoundedComplex C} (φ : ChainMap X Y)
    {a b : ℤ} (h : a = b) :
    C.comp (eqHom C Y.obj h) (φ.f a) = C.comp (φ.f b) (eqHom C X.obj h) := by
  subst h; rw [eqHom_rfl, eqHom_rfl, C.id_comp, C.comp_id]

private def mkChainIso {C : AddMonoidalCat} {X Y : BoundedComplex C}
    (toFun : ChainMap X Y) (invDeg : ∀ n, C.Hom (Y.obj n) (X.obj n))
    (inv_to : ∀ n, C.comp (invDeg n) (toFun.f n) = C.id (X.obj n))
    (to_inv : ∀ n, C.comp (toFun.f n) (invDeg n) = C.id (Y.obj n)) :
    ChainIso X Y where
  toFun := toFun
  invFun :=
    { f := invDeg
      comm := fun n => by
        rw [← C.id_comp (C.comp (X.d n) (invDeg n)), ← inv_to (n + 1),
            ← C.comp_assoc (invDeg (n + 1)), C.comp_assoc (toFun.f (n + 1)),
            ← toFun.comm n, ← C.comp_assoc (Y.d n), to_inv n, C.comp_id] }
  inv_to := inv_to
  to_inv := to_inv

/-! ### Section 2: Finite sums and biproduct matrix algebra -/

private def listSum {M : Type} [AddCommGroup M] : List M → M
  | [] => 0
  | x :: xs => x + listSum xs

private lemma listSum_map_congr {α M : Type} [AddCommGroup M] (L : List α)
    (f g : α → M) (h : ∀ a, a ∈ L → f a = g a) :
    listSum (L.map f) = listSum (L.map g) := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, listSum]
    rw [h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

private lemma listSum_map_zero {α M : Type} [AddCommGroup M] (L : List α)
    (f : α → M) (h : ∀ a, a ∈ L → f a = 0) :
    listSum (L.map f) = 0 := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, listSum]
    rw [h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem a hb)), add_zero]

private lemma listSum_map_single {α M : Type} [AddCommGroup M]
    (L : List α) (hnd : L.Nodup) (x : α) (hx : x ∈ L) (f : α → M)
    (hzero : ∀ a, a ∈ L → a ≠ x → f a = 0) :
    listSum (L.map f) = f x := by
  induction L with
  | nil => cases hx
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, listSum]
    rcases List.mem_cons.mp hx with hxa | hmem
    · subst hxa
      have hrest : listSum (as.map f) = 0 :=
        listSum_map_zero as f fun b hb => hzero b (List.mem_cons_of_mem x hb) (fun h => hnd.1 (h ▸ hb))
      rw [hrest, add_zero]
    · have ha : f a = 0 := hzero a List.mem_cons_self (fun h => hnd.1 (h ▸ hmem))
      rw [ha, zero_add]
      exact ih hnd.2 hmem (fun b hb hne => hzero b (List.mem_cons_of_mem a hb) hne)

private lemma listSum_map_two {α M : Type} [AddCommGroup M]
    (L : List α) (hnd : L.Nodup) (x y : α) (hxy : x ≠ y) (hx : x ∈ L) (hy : y ∈ L)
    (f : α → M) (hzero : ∀ a, a ∈ L → a ≠ x → a ≠ y → f a = 0) :
    listSum (L.map f) = f x + f y := by
  induction L with
  | nil => cases hx
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, listSum]
    rcases List.mem_cons.mp hx with hxa | hxm
    · subst hxa
      have hym : y ∈ as := by
        rcases List.mem_cons.mp hy with hyx | h
        · exact absurd hyx.symm hxy
        · exact h
      rw [listSum_map_single as hnd.2 y hym f fun b hb hby =>
        hzero b (List.mem_cons_of_mem x hb) (fun hbx => hnd.1 (hbx ▸ hb)) hby]
    · rcases List.mem_cons.mp hy with hya | hym
      · subst hya
        rw [listSum_map_single as hnd.2 x hxm f fun b hb hbx =>
          hzero b (List.mem_cons_of_mem y hb) hbx (fun hby => hnd.1 (hby ▸ hb)), add_comm]
      · have ha : f a = 0 :=
          hzero a List.mem_cons_self (fun h => hnd.1 (h ▸ hxm)) (fun h => hnd.1 (h ▸ hym))
        rw [ha, zero_add]
        exact ih hnd.2 hxm hym (fun b hb h1 h2 => hzero b (List.mem_cons_of_mem a hb) h1 h2)

private lemma mem_intRange {lo hi p : ℤ} : p ∈ intRange lo hi ↔ lo ≤ p ∧ p ≤ hi := by
  unfold intRange
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨Int.toNat (p - lo), ?_, ?_⟩ <;> omega

private lemma outside_of_not_mem_intRange {lo hi p : ℤ} (h : p ∉ intRange lo hi) :
    p < lo ∨ hi < p := by
  by_cases h1 : p < lo
  · exact Or.inl h1
  · by_cases h2 : hi < p
    · exact Or.inr h2
    · exact absurd (mem_intRange.mpr ⟨by omega, by omega⟩) h

private lemma intRange_nodup (lo hi : ℤ) : (intRange lo hi).Nodup := by
  unfold intRange
  exact nodup_map_of_inj (fun a b h => by omega) List.nodup_range

private lemma finBiprod_id_zero (C : AddMonoidalCat) {α : Type} (L : List α) (F : α → C.Obj)
    (h : ∀ a, a ∈ L → C.id (F a) = 0) : C.id (finBiprod C L F) = 0 := by
  induction L with
  | nil => exact C.zero_id
  | cons a as ih =>
    exact biprod_id_zero C (h a List.mem_cons_self)
      (ih fun b hb => h b (List.mem_cons_of_mem a hb))

private lemma biprodFrom_congr (C : AddMonoidalCat) {α : Type} (L : List α) (F : α → C.Obj)
    (B : C.Obj) (f g : ∀ a, C.Hom (F a) B) (h : ∀ a, a ∈ L → f a = g a) :
    biprodFrom C L F B f = biprodFrom C L F B g := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    dsimp only [biprodFrom, finBiprod]
    rw [h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

private lemma biprodTo_congr (C : AddMonoidalCat) {α : Type} (M : List α) (G : α → C.Obj)
    (A : C.Obj) (f g : ∀ b, C.Hom A (G b)) (h : ∀ b, b ∈ M → f b = g b) :
    biprodTo C M G A f = biprodTo C M G A g := by
  induction M with
  | nil => rfl
  | cons b bs ih =>
    dsimp only [biprodTo, finBiprod]
    rw [h b List.mem_cons_self, ih (fun c hc => h c (List.mem_cons_of_mem b hc))]

private lemma biprodMatrix_congr (C : AddMonoidalCat) {α β : Type} (L : List α) (M : List β)
    (F : α → C.Obj) (G : β → C.Obj) (m₁ m₂ : ∀ a b, C.Hom (F a) (G b))
    (h : ∀ a, a ∈ L → ∀ b, b ∈ M → m₁ a b = m₂ a b) :
    biprodMatrix C L M F G m₁ = biprodMatrix C L M F G m₂ :=
  biprodFrom_congr C L F _ _ _ fun a ha => biprodTo_congr C M G _ _ _ fun b hb => h a ha b hb

private lemma biprodTo_zero (C : AddMonoidalCat) {α : Type} (M : List α) (G : α → C.Obj)
    (A : C.Obj) : biprodTo C M G A (fun _ => 0) = 0 := by
  induction M with
  | nil => rfl
  | cons b bs ih =>
    show (C.comp C.inl (0 : C.Hom A (G b)) + C.comp C.inr (biprodTo C bs G A (fun _ => 0)) :
      C.Hom A (C.biprod (G b) (finBiprod C bs G))) = 0
    rw [ih, comp_zero, comp_zero, add_zero]

private lemma biprodFrom_zero (C : AddMonoidalCat) {α : Type} (L : List α) (F : α → C.Obj)
    (B : C.Obj) : biprodFrom C L F B (fun _ => 0) = 0 := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    show (C.comp (0 : C.Hom (F a) B) C.fst + C.comp (biprodFrom C as F B (fun _ => 0)) C.snd :
      C.Hom (C.biprod (F a) (finBiprod C as F)) B) = 0
    rw [ih, zero_comp, zero_comp, add_zero]

private lemma biprodMatrix_zero (C : AddMonoidalCat) {α β : Type} (L : List α) (M : List β)
    (F : α → C.Obj) (G : β → C.Obj) :
    biprodMatrix C L M F G (fun _ _ => 0) = 0 := by
  unfold biprodMatrix
  rw [biprodFrom_congr C L F _ _ (fun _ => 0) (fun a _ => biprodTo_zero C M G (F a))]
  exact biprodFrom_zero C L F _

private lemma biprodFrom_add (C : AddMonoidalCat) {α : Type} (L : List α) (F : α → C.Obj)
    (B : C.Obj) (f g : ∀ a, C.Hom (F a) B) :
    biprodFrom C L F B (fun a => f a + g a) = biprodFrom C L F B f + biprodFrom C L F B g := by
  induction L with
  | nil => exact (add_zero (0 : C.Hom C.zeroObj B)).symm
  | cons a as ih =>
    show (C.comp (f a + g a) C.fst + C.comp (biprodFrom C as F B (fun a => f a + g a)) C.snd :
      C.Hom (C.biprod (F a) (finBiprod C as F)) B) =
      (C.comp (f a) C.fst + C.comp (biprodFrom C as F B f) C.snd) +
      (C.comp (g a) C.fst + C.comp (biprodFrom C as F B g) C.snd)
    rw [ih, C.add_comp, C.add_comp, add_add_add_comm']
    rfl

private lemma biprodTo_add (C : AddMonoidalCat) {α : Type} (M : List α) (G : α → C.Obj)
    (A : C.Obj) (f g : ∀ b, C.Hom A (G b)) :
    biprodTo C M G A (fun b => f b + g b) = biprodTo C M G A f + biprodTo C M G A g := by
  induction M with
  | nil => exact (add_zero (0 : C.Hom A C.zeroObj)).symm
  | cons b bs ih =>
    show (C.comp C.inl (f b + g b) + C.comp C.inr (biprodTo C bs G A (fun b => f b + g b)) :
      C.Hom A (C.biprod (G b) (finBiprod C bs G))) =
      (C.comp C.inl (f b) + C.comp C.inr (biprodTo C bs G A f)) +
      (C.comp C.inl (g b) + C.comp C.inr (biprodTo C bs G A g))
    rw [ih, C.comp_add, C.comp_add, add_add_add_comm']
    rfl

private lemma biprodMatrix_add (C : AddMonoidalCat) {α β : Type} (L : List α) (M : List β)
    (F : α → C.Obj) (G : β → C.Obj) (m₁ m₂ : ∀ a b, C.Hom (F a) (G b)) :
    biprodMatrix C L M F G (fun a b => m₁ a b + m₂ a b) =
    biprodMatrix C L M F G m₁ + biprodMatrix C L M F G m₂ := by
  unfold biprodMatrix
  rw [← biprodFrom_add]
  exact biprodFrom_congr C L F _ _ _ fun a _ => biprodTo_add C M G (F a) (m₁ a) (m₂ a)

private lemma biprodFrom_neg (C : AddMonoidalCat) {α : Type} (L : List α) (F : α → C.Obj)
    (B : C.Obj) (f : ∀ a, C.Hom (F a) B) :
    biprodFrom C L F B (fun a => -(f a)) = -(biprodFrom C L F B f) := by
  induction L with
  | nil => exact neg_zero'.symm
  | cons a as ih =>
    show (C.comp (-(f a)) C.fst + C.comp (biprodFrom C as F B (fun a => -(f a))) C.snd :
      C.Hom (C.biprod (F a) (finBiprod C as F)) B) =
      -(C.comp (f a) C.fst + C.comp (biprodFrom C as F B f) C.snd)
    rw [ih, neg_comp, neg_comp, neg_add']

private lemma biprodTo_neg (C : AddMonoidalCat) {α : Type} (M : List α) (G : α → C.Obj)
    (A : C.Obj) (g : ∀ b, C.Hom A (G b)) :
    biprodTo C M G A (fun b => -(g b)) = -(biprodTo C M G A g) := by
  induction M with
  | nil => exact neg_zero'.symm
  | cons b bs ih =>
    show (C.comp C.inl (-(g b)) + C.comp C.inr (biprodTo C bs G A (fun b => -(g b))) :
      C.Hom A (C.biprod (G b) (finBiprod C bs G))) =
      -(C.comp C.inl (g b) + C.comp C.inr (biprodTo C bs G A g))
    rw [ih, comp_neg, comp_neg, neg_add']

private lemma biprodMatrix_neg (C : AddMonoidalCat) {α β : Type} (L : List α) (M : List β)
    (F : α → C.Obj) (G : β → C.Obj) (m : ∀ a b, C.Hom (F a) (G b)) :
    biprodMatrix C L M F G (fun a b => -(m a b)) = -(biprodMatrix C L M F G m) := by
  unfold biprodMatrix
  rw [← biprodFrom_neg]
  exact biprodFrom_congr C L F _ _ _ fun a _ => biprodTo_neg C M G (F a) (m a)

private lemma comp_biprodFrom (C : AddMonoidalCat) {α : Type} (L : List α) (F : α → C.Obj)
    {B B' : C.Obj} (h : C.Hom B B') (f : ∀ a, C.Hom (F a) B) :
    C.comp h (biprodFrom C L F B f) = biprodFrom C L F B' (fun a => C.comp h (f a)) := by
  induction L with
  | nil => exact comp_zero C h
  | cons a as ih =>
    dsimp only [biprodFrom, finBiprod]
    rw [C.comp_add, C.comp_assoc, C.comp_assoc, ih]

private lemma biprodTo_comp (C : AddMonoidalCat) {α : Type} (M : List α) (G : α → C.Obj)
    {A A' : C.Obj} (g : ∀ b, C.Hom A' (G b)) (h : C.Hom A A') :
    C.comp (biprodTo C M G A' g) h = biprodTo C M G A (fun b => C.comp (g b) h) := by
  induction M with
  | nil => exact zero_comp C h
  | cons b bs ih =>
    dsimp only [biprodTo, finBiprod]
    rw [C.add_comp, ← C.comp_assoc, ← C.comp_assoc, ih]

private lemma biprodFrom_comp_biprodTo (C : AddMonoidalCat) {α : Type} (L : List α)
    (F : α → C.Obj) {A B : C.Obj} (f : ∀ a, C.Hom (F a) B) (g : ∀ a, C.Hom A (F a)) :
    C.comp (biprodFrom C L F B f) (biprodTo C L F A g) =
    listSum (L.map fun a => C.comp (f a) (g a)) := by
  induction L with
  | nil => exact comp_zero C 0
  | cons a as ih =>
    dsimp only [biprodFrom, biprodTo, finBiprod, List.map_cons, listSum]
    rw [C.add_comp, C.comp_add, C.comp_add]
    rw [← C.comp_assoc (f a) C.fst, C.comp_assoc C.fst C.inl (g a), C.fst_inl, C.id_comp]
    rw [← C.comp_assoc (f a) C.fst, C.comp_assoc C.fst C.inr, C.fst_inr, zero_comp, comp_zero, add_zero]
    rw [← C.comp_assoc (biprodFrom C as F B f) C.snd, C.comp_assoc C.snd C.inl, C.snd_inl,
        zero_comp, comp_zero, zero_add]
    rw [← C.comp_assoc (biprodFrom C as F B f) C.snd, C.comp_assoc C.snd C.inr, C.snd_inr,
        C.id_comp, ih]
    rfl

private lemma biprodMatrix_comp (C : AddMonoidalCat) {α β γ : Type}
    (L : List α) (M : List β) (N : List γ)
    (F : α → C.Obj) (G : β → C.Obj) (H : γ → C.Obj)
    (m₂ : ∀ b c, C.Hom (G b) (H c)) (m₁ : ∀ a b, C.Hom (F a) (G b)) :
    C.comp (biprodMatrix C M N G H m₂) (biprodMatrix C L M F G m₁) =
    biprodMatrix C L N F H (fun a c => listSum (M.map fun b => C.comp (m₂ b c) (m₁ a b))) := by
  unfold biprodMatrix
  rw [comp_biprodFrom]
  apply biprodFrom_congr C L F
  intro a _
  rw [biprodFrom_comp_biprodTo]
  have hpush : ∀ (K : List β) (u : ∀ b, C.Hom (F a) (G b)),
      listSum (K.map fun b => C.comp (biprodTo C N H (G b) (m₂ b)) (u b)) =
      biprodTo C N H (F a) (fun c => listSum (K.map fun b => C.comp (m₂ b c) (u b))) := by
    intro K u
    induction K with
    | nil =>
      simp only [List.map_nil, listSum]
      exact (biprodTo_zero C N H (F a)).symm
    | cons b bs ihK =>
      simp only [List.map_cons, listSum]
      rw [biprodTo_comp, ihK, ← biprodTo_add]
  exact hpush M (m₁ a)

private lemma biprodFrom_comp_biprodMatrix (C : AddMonoidalCat) {α β : Type}
    (L : List α) (M : List β) (F : α → C.Obj) (G : β → C.Obj) (B : C.Obj)
    (f : ∀ b, C.Hom (G b) B) (m : ∀ a b, C.Hom (F a) (G b)) :
    C.comp (biprodFrom C M G B f) (biprodMatrix C L M F G m) =
    biprodFrom C L F B (fun a => listSum (M.map fun b => C.comp (f b) (m a b))) := by
  unfold biprodMatrix
  rw [comp_biprodFrom]
  apply biprodFrom_congr C L F
  intro a _
  exact biprodFrom_comp_biprodTo C M G f (m a)

private lemma biprodMatrix_comp_biprodTo (C : AddMonoidalCat) {α β : Type}
    (L : List α) (M : List β) (F : α → C.Obj) (G : β → C.Obj) (A : C.Obj)
    (m : ∀ a b, C.Hom (F a) (G b)) (g : ∀ a, C.Hom A (F a)) :
    C.comp (biprodMatrix C L M F G m) (biprodTo C L F A g) =
    biprodTo C M G A (fun b => listSum (L.map fun a => C.comp (m a b) (g a))) := by
  unfold biprodMatrix
  rw [biprodFrom_comp_biprodTo]
  induction L with
  | nil =>
    simp only [List.map_nil, listSum]
    exact (biprodTo_zero C M G A).symm
  | cons a as ih =>
    simp only [List.map_cons, listSum]
    rw [biprodTo_comp, ih, ← biprodTo_add]

private lemma biprodMatrix_id (C : AddMonoidalCat) {α : Type} [DecidableEq α]
    (L : List α) (hnd : L.Nodup) (F : α → C.Obj) :
    biprodMatrix C L L F F (fun a b => if h : b = a then h ▸ C.id (F a) else 0) =
    C.id (finBiprod C L F) := by
  induction L with
  | nil => exact C.zero_id.symm
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    unfold biprodMatrix
    dsimp only [biprodFrom, biprodTo, finBiprod]
    simp only [↓reduceDIte]
    have hrest_a : biprodTo C as F (F a) (fun b => if h : b = a then h ▸ C.id (F a) else 0) = 0 := by
      rw [biprodTo_congr C as F (F a) _ (fun _ => 0) fun b hb => by
        have hne : b ≠ a := fun h => hnd.1 (h ▸ hb)
        simp [hne]]
      exact biprodTo_zero C as F (F a)
    rw [hrest_a, comp_zero, add_zero, C.comp_id]
    have htail : biprodFrom C as F (C.biprod (F a) (finBiprod C as F))
        (fun x => C.comp C.inl (if h : a = x then h ▸ C.id (F x) else (0 : C.Hom (F x) (F a))) +
          C.comp C.inr (biprodTo C as F (F x) (fun b => if h : b = x then h ▸ C.id (F x) else 0))) =
        C.comp C.inr (biprodMatrix C as as F F (fun x b => if h : b = x then h ▸ C.id (F x) else 0)) := by
      unfold biprodMatrix
      rw [comp_biprodFrom]
      apply biprodFrom_congr C as F
      intro x hx
      have hne : a ≠ x := fun h => hnd.1 (h ▸ hx)
      simp [hne, comp_zero]
    rw [htail, ih hnd.2, C.comp_id, C.biprod_id]

private lemma eqHom_totalTensorObj {C : AddMonoidalCat} (X Y : BoundedComplex C) {m n : ℤ}
    (h : m = n) :
    eqHom C (totalTensorObj X Y) h =
    biprodMatrix C (intRange X.lo X.hi) (intRange X.lo X.hi)
      (fun q => C.tensorObj (X.obj q) (Y.obj (m - q)))
      (fun r => C.tensorObj (X.obj r) (Y.obj (n - r)))
      (fun q r => if hqr : r = q then
        C.tensorHom (eqHom C X.obj hqr.symm)
          (eqHom C Y.obj (show m - q = n - r from h ▸ hqr.symm ▸ rfl))
      else 0) := by
  subst h
  rw [eqHom_rfl]
  unfold totalTensorObj
  rw [← biprodMatrix_id C (intRange X.lo X.hi) (intRange_nodup X.lo X.hi)]
  apply biprodMatrix_congr C
  intro q _ r _
  by_cases hqr : r = q
  · subst r; simp [eqHom_rfl, C.tensor_id]
  · simp [hqr]

/-! ### Section 3: Total tensor product complex, maps, and homotopy invariance -/

private lemma totalTensorDiff_sq {C : AddMonoidalCat} (X Y : BoundedComplex C) (n : ℤ) :
    C.comp (totalTensorDiff X Y (n + 1)) (totalTensorDiff X Y n) = 0 := by
  dsimp only [totalTensorDiff, totalTensorObj]
  rw [biprodMatrix_comp]
  rw [biprodMatrix_congr C _ _ _ _ _ (fun _ _ => 0)]
  · exact biprodMatrix_zero C _ _ _ _
  intro p hp r hr
  have hnd := intRange_nodup X.lo X.hi
  by_cases hrp : r = p
  · subst r
    rw [listSum_map_single (intRange X.lo X.hi) hnd p hp _ fun q _ hqp => by
      unfold totalTensorDiffEntry
      by_cases h1 : q = p
      · exact absurd h1 hqp
      · by_cases h2 : q = p + 1
        · have h3 : p ≠ q := fun h => hqp h.symm
          have h4 : p ≠ q + 1 := by omega
          simp [h3, h4, zero_comp]
        · simp [h1, h2, comp_zero]]
    unfold totalTensorDiffEntry
    simp only [↓reduceDIte]
    rw [← C.tensor_comp, eqHom_rfl, C.id_comp]
    rw [signSmul_comp_right, signSmul_comp_left, signSmul_comp_right, signSmul_comp_right, signSmul_signSmul]
    have hsub : n + 1 - p = n - p + 1 := by omega
    have hdd : C.comp (Y.d (n + 1 - p))
        (C.comp (eqHom C Y.obj (show n - p + 1 = n + 1 - p by omega)) (Y.d (n - p))) = 0 := by
      rw [C.comp_assoc, ← eqHom_comp_d C Y hsub.symm, ← C.comp_assoc, Y.d_sq, comp_zero]
    rw [← C.comp_assoc (eqHom C Y.obj _), hdd, comp_zero, tensor_zero_right]
  · by_cases hrp1 : r = p + 1
    · subst hrp1
      rw [listSum_map_two (intRange X.lo X.hi) hnd p (p + 1) (by omega) hp hr _ fun q _ h1 h2 => by
        unfold totalTensorDiffEntry
        simp [h1, h2, comp_zero]]
      unfold totalTensorDiffEntry
      have hne1 : p + 1 ≠ p := by omega
      simp only [↓reduceDIte, hne1]
      rw [← C.tensor_comp, ← C.tensor_comp]
      simp only [eqHom_rfl, C.id_comp, C.comp_id]
      rw [signSmul_comp_right, signSmul_comp_right, signSmul_tensor_right,
          signSmul_comp_right, signSmul_comp_left, signSmul_tensor_right, signSmul_add_one]
      have hYeq : C.comp (eqHom C Y.obj (show n + 1 - (p + 1) + 1 = n + 1 + 1 - (p + 1) by omega))
          (C.comp (Y.d (n + 1 - (p + 1))) (eqHom C Y.obj (show n - p = n + 1 - (p + 1) by omega))) =
          C.comp (eqHom C Y.obj (show n - p + 1 = n + 1 + 1 - (p + 1) by omega)) (Y.d (n - p)) := by
        have h1 : n - p = n + 1 - (p + 1) := by omega
        rw [← eqHom_comp_d C Y h1, C.comp_assoc, eqHom_trans]
      have hYeq2 : C.comp (eqHom C Y.obj (show n + 1 - p = n + 1 + 1 - (p + 1) by omega))
          (C.comp (eqHom C Y.obj (show n - p + 1 = n + 1 - p by omega)) (Y.d (n - p))) =
          C.comp (eqHom C Y.obj (show n - p + 1 = n + 1 + 1 - (p + 1) by omega)) (Y.d (n - p)) := by
        rw [C.comp_assoc, eqHom_trans]
      rw [← C.comp_assoc (eqHom C Y.obj _), hYeq, hYeq2]; exact add_neg_cancel _
    · by_cases hrp2 : r = p + 2
      · subst hrp2
        have hp1_mem : p + 1 ∈ intRange X.lo X.hi := by
          rw [mem_intRange] at hp hr ⊢; omega
        rw [listSum_map_single (intRange X.lo X.hi) hnd (p + 1) hp1_mem _ fun q _ hqp1 => by
          unfold totalTensorDiffEntry
          by_cases h1 : q = p
          · have h3 : p + 2 ≠ q := by omega
            have h4 : p + 2 ≠ q + 1 := by omega
            simp [h3, h4, zero_comp]
          · simp [h1, hqp1, comp_zero]]
        unfold totalTensorDiffEntry
        have hne1 : p + 1 ≠ p := by omega
        have hne2 : p + 1 + 1 ≠ p + 1 := by omega
        have heq2 : p + 2 = p + 1 + 1 := by omega
        simp only [hne1, ↓reduceDIte, heq2, hne2]
        rw [← C.tensor_comp, eqHom_rfl, C.id_comp, ← C.comp_assoc, X.d_sq, comp_zero, tensor_zero_left]
      · apply listSum_map_zero (intRange X.lo X.hi)
        intro q _
        unfold totalTensorDiffEntry
        by_cases h1 : q = p
        · subst h1
          have h3 : r ≠ q := hrp
          have h4 : r ≠ q + 1 := hrp1
          simp [h3, h4, zero_comp]
        · by_cases h2 : q = p + 1
          · subst h2
            have h3 : r ≠ p + 1 := hrp1
            have h4 : r ≠ p + 1 + 1 := by omega
            simp [h3, h4, zero_comp]
          · simp [h1, h2, comp_zero]

private def totalTensor {C : AddMonoidalCat} (X Y : BoundedComplex C) : BoundedComplex C where
  obj := totalTensorObj X Y
  d := totalTensorDiff X Y
  d_sq := totalTensorDiff_sq X Y
  lo := X.lo + Y.lo
  hi := X.hi + Y.hi
  lo_le_hi := Int.add_le_add X.lo_le_hi Y.lo_le_hi
  zero_outside := fun n hn => by
    apply finBiprod_id_zero C
    intro p hp
    rw [mem_intRange] at hp
    have hY : n - p < Y.lo ∨ Y.hi < n - p := by omega
    exact tensor_id_zero_right C (Y.zero_outside (n - p) hY)

private def totalTensorMap {C : AddMonoidalCat} {X X' Y Y' : BoundedComplex C}
    (φ : ChainMap X X') (ψ : ChainMap Y Y') :
    ChainMap (totalTensor X Y) (totalTensor X' Y') where
  f := totalTensorMapDeg φ ψ
  comm := fun n => by
    dsimp only [totalTensor, totalTensorDiff, totalTensorMapDeg, totalTensorObj]
    rw [biprodMatrix_comp, biprodMatrix_comp]
    apply biprodMatrix_congr C
    intro p hp r hr
    have hnd := intRange_nodup X.lo X.hi
    have hnd' := intRange_nodup X'.lo X'.hi
    by_cases hrp : r = p
    · subst r
      have hp' : p ∈ intRange X'.lo X'.hi := hr
      rw [listSum_map_single (intRange X'.lo X'.hi) hnd' p hp' _ fun q _ hqp => by
        simp [hqp, comp_zero]]
      rw [listSum_map_single (intRange X.lo X.hi) hnd p hp _ fun q _ hqp => by
        have hne : p ≠ q := fun h => hqp h.symm
        simp [hne, zero_comp]]
      unfold totalTensorDiffEntry
      simp only [↓reduceDIte, eqHom_rfl, C.id_comp]
      rw [← C.tensor_comp, ← C.tensor_comp, C.id_comp, C.comp_id]
      rw [signSmul_comp_right, signSmul_comp_left, signSmul_comp_right, signSmul_comp_right]
      have hcomm : C.comp (eqHom C Y'.obj (show n - p + 1 = n + 1 - p by omega))
          (C.comp (Y'.d (n - p)) (ψ.f (n - p))) =
          C.comp (ψ.f (n + 1 - p))
            (C.comp (eqHom C Y.obj (show n - p + 1 = n + 1 - p by omega)) (Y.d (n - p))) := by
        rw [ψ.comm (n - p), C.comp_assoc, eqHom_comp_map C ψ (show n - p + 1 = n + 1 - p by omega),
            ← C.comp_assoc]
      rw [← C.comp_assoc, hcomm]
    · by_cases hrp1 : r = p + 1
      · subst hrp1
        have hLHS : listSum ((intRange X'.lo X'.hi).map fun q =>
            C.comp (totalTensorDiffEntry X' Y' n q (p + 1))
              (if h : q = p then
                C.tensorHom (C.comp (eqHom C X'.obj h.symm) (φ.f p))
                  (C.comp (eqHom C Y'.obj (congrArg (n - ·) h.symm)) (ψ.f (n - p)))
              else 0)) =
            if p ∈ intRange X'.lo X'.hi then
              C.tensorHom (C.comp (X'.d p) (φ.f p))
                (C.comp (eqHom C Y'.obj (show n - p = n + 1 - (p + 1) by omega)) (ψ.f (n - p)))
            else 0 := by
          split
          · rename_i hp'
            rw [listSum_map_single (intRange X'.lo X'.hi) hnd' p hp' _ fun q _ hqp => by
              simp [hqp, comp_zero]]
            unfold totalTensorDiffEntry
            have hne : p + 1 ≠ p := by omega
            simp only [↓reduceDIte, hne, eqHom_rfl, C.id_comp]
            rw [← C.tensor_comp]
          · rename_i hp'
            apply listSum_map_zero (intRange X'.lo X'.hi)
            intro q hq
            have hne : q ≠ p := fun h => hp' (h ▸ hq)
            simp [hne, comp_zero]
        have hRHS : listSum ((intRange X.lo X.hi).map fun q =>
            C.comp (if h : p + 1 = q then
                C.tensorHom (C.comp (eqHom C X'.obj h.symm) (φ.f q))
                  (C.comp (eqHom C Y'.obj (congrArg (n + 1 - ·) h.symm)) (ψ.f (n + 1 - q)))
              else 0)
              (totalTensorDiffEntry X Y n p q)) =
            if p + 1 ∈ intRange X.lo X.hi then
              C.tensorHom (C.comp (φ.f (p + 1)) (X.d p))
                (C.comp (ψ.f (n + 1 - (p + 1))) (eqHom C Y.obj (show n - p = n + 1 - (p + 1) by omega)))
            else 0 := by
          split
          · rename_i hp1
            rw [listSum_map_single (intRange X.lo X.hi) hnd (p + 1) hp1 _ fun q _ hqp1 => by
              have hne : p + 1 ≠ q := fun h => hqp1 h.symm
              simp [hne, zero_comp]]
            unfold totalTensorDiffEntry
            have hne : p + 1 ≠ p := by omega
            simp only [↓reduceDIte, hne, eqHom_rfl, C.id_comp]
            rw [← C.tensor_comp]
          · rename_i hp1
            apply listSum_map_zero (intRange X.lo X.hi)
            intro q hq
            have hne : p + 1 ≠ q := fun h => hp1 (h ▸ hq)
            simp [hne, zero_comp]
        rw [hLHS, hRHS]
        have hYeq : C.comp (eqHom C Y'.obj (show n - p = n + 1 - (p + 1) by omega)) (ψ.f (n - p)) =
            C.comp (ψ.f (n + 1 - (p + 1))) (eqHom C Y.obj (show n - p = n + 1 - (p + 1) by omega)) :=
          eqHom_comp_map C ψ (show n - p = n + 1 - (p + 1) by omega)
        split <;> split
        · rw [φ.comm p, hYeq]
        · rename_i _ hnp1
          rw [φ.comm p, zero_of_id_zero_right C (X.zero_outside (p + 1) (outside_of_not_mem_intRange hnp1)) (X.d p),
              comp_zero, tensor_zero_left]
        · rename_i hnp' _
          rw [← φ.comm p, zero_of_id_zero_right C (X'.zero_outside p (outside_of_not_mem_intRange hnp')) (φ.f p),
              comp_zero, tensor_zero_left]
        · rfl
      · have hLHS : listSum ((intRange X'.lo X'.hi).map fun q =>
            C.comp (totalTensorDiffEntry X' Y' n q r)
              (if h : q = p then
                C.tensorHom (C.comp (eqHom C X'.obj h.symm) (φ.f p))
                  (C.comp (eqHom C Y'.obj (congrArg (n - ·) h.symm)) (ψ.f (n - p)))
              else 0)) = 0 := by
          apply listSum_map_zero (intRange X'.lo X'.hi)
          intro q _
          by_cases hq : q = p
          · subst hq; unfold totalTensorDiffEntry; simp [hrp, hrp1, zero_comp]
          · simp [hq, comp_zero]
        have hRHS : listSum ((intRange X.lo X.hi).map fun q =>
            C.comp (if h : r = q then
                C.tensorHom (C.comp (eqHom C X'.obj h.symm) (φ.f q))
                  (C.comp (eqHom C Y'.obj (congrArg (n + 1 - ·) h.symm)) (ψ.f (n + 1 - q)))
              else 0)
              (totalTensorDiffEntry X Y n p q)) = 0 := by
          apply listSum_map_zero (intRange X.lo X.hi)
          intro q _
          by_cases hq : r = q
          · subst hq; unfold totalTensorDiffEntry; simp [hrp, hrp1, comp_zero]
          · simp [hq, zero_comp]
        rw [hLHS, hRHS]

private lemma totalTensorMap_id {C : AddMonoidalCat} (X Y : BoundedComplex C) (n : ℤ) :
    (totalTensorMap (idChainMap X) (idChainMap Y)).f n = C.id ((totalTensor X Y).obj n) := by
  dsimp only [totalTensorMap, totalTensorMapDeg, totalTensor, totalTensorObj]
  rw [← biprodMatrix_id C (intRange X.lo X.hi) (intRange_nodup X.lo X.hi)]
  apply biprodMatrix_congr C
  intro p _ q _
  by_cases h : q = p
  · subst h
    simp only [↓reduceDIte, idChainMap, eqHom_rfl, C.id_comp, C.tensor_id]
  · simp [h]

private lemma totalTensorMap_comp {C : AddMonoidalCat} {X X' X'' Y Y' Y'' : BoundedComplex C}
    (f₂ : ChainMap X' X'') (f₁ : ChainMap X X')
    (g₂ : ChainMap Y' Y'') (g₁ : ChainMap Y Y') (n : ℤ) :
    (totalTensorMap (compChainMap f₂ f₁) (compChainMap g₂ g₁)).f n =
    (compChainMap (totalTensorMap f₂ g₂) (totalTensorMap f₁ g₁)).f n := by
  dsimp only [totalTensorMap, totalTensorMapDeg, compChainMap, totalTensor, totalTensorObj]
  rw [biprodMatrix_comp]
  apply biprodMatrix_congr C
  intro p _ r _
  have hnd' := intRange_nodup X'.lo X'.hi
  by_cases hrp : r = p
  · subst r
    simp only [↓reduceDIte, eqHom_rfl, C.id_comp]
    by_cases hp' : p ∈ intRange X'.lo X'.hi
    · rw [listSum_map_single (intRange X'.lo X'.hi) hnd' p hp' _ fun q _ hqp => by
        simp [hqp, comp_zero]]
      simp only [↓reduceDIte, eqHom_rfl, C.id_comp, ← C.tensor_comp]
    · rw [listSum_map_zero (intRange X'.lo X'.hi) _ fun q hq => by
        have hne : q ≠ p := fun h => hp' (h ▸ hq)
        simp [hne, comp_zero]]
      rw [zero_of_id_zero_right C (X'.zero_outside p (outside_of_not_mem_intRange hp')) (f₁.f p),
          comp_zero, tensor_zero_left]
  · simp only [hrp, ↓reduceDIte]
    symm
    apply listSum_map_zero (intRange X'.lo X'.hi)
    intro q _
    by_cases hq : q = p
    · subst hq; simp [hrp, zero_comp]
    · simp [hq, comp_zero]

private lemma totalTensorMap_homotopic_left {C : AddMonoidalCat} {X X' Y : BoundedComplex C}
    (f₁ f₂ : ChainMap X X') (hf : ChainHomotopic f₁ f₂) :
    ChainHomotopic (totalTensorMap f₁ (idChainMap Y)) (totalTensorMap f₂ (idChainMap Y)) := by
  rcases hf with ⟨s, hs⟩
  refine ⟨fun n => biprodMatrix C (intRange X.lo X.hi) (intRange X'.lo X'.hi)
    (fun p => C.tensorObj (X.obj p) (Y.obj (n - p)))
    (fun q => C.tensorObj (X'.obj q) (Y.obj (n - 1 - q)))
    (fun p q => if h : q = p - 1 then
      C.tensorHom (C.comp (eqHom C X'.obj h.symm) (s p))
        (eqHom C Y.obj (show n - p = n - 1 - q from h.symm ▸ by omega))
    else 0), fun n => ?_⟩
  rw [sub_eq_add_neg]
  dsimp only [totalTensor, totalTensorMap]
  rw [eqHom_totalTensorObj X' Y (Int.sub_add_cancel n 1),
      eqHom_totalTensorObj X' Y (Int.add_sub_cancel n 1)]
  dsimp only [totalTensorMapDeg, totalTensorDiff]
  show (biprodMatrix C (intRange X.lo X.hi) (intRange X'.lo X'.hi)
      (fun p => C.tensorObj (X.obj p) (Y.obj (n - p)))
      (fun q => C.tensorObj (X'.obj q) (Y.obj (n - q))) _ +
    -(biprodMatrix C (intRange X.lo X.hi) (intRange X'.lo X'.hi)
      (fun p => C.tensorObj (X.obj p) (Y.obj (n - p)))
      (fun q => C.tensorObj (X'.obj q) (Y.obj (n - q))) _) :
    C.Hom (finBiprod C (intRange X.lo X.hi) fun p => C.tensorObj (X.obj p) (Y.obj (n - p)))
          (finBiprod C (intRange X'.lo X'.hi) fun q => C.tensorObj (X'.obj q) (Y.obj (n - q)))) =
    (C.comp (biprodMatrix C (intRange X'.lo X'.hi) (intRange X'.lo X'.hi) _ _ _)
      (C.comp (biprodMatrix C (intRange X'.lo X'.hi) (intRange X'.lo X'.hi) _ _ _)
        (biprodMatrix C (intRange X.lo X.hi) (intRange X'.lo X'.hi) _ _ _)) +
     C.comp (biprodMatrix C (intRange X'.lo X'.hi) (intRange X'.lo X'.hi) _ _ _)
      (C.comp (biprodMatrix C (intRange X.lo X.hi) (intRange X'.lo X'.hi) _ _ _)
        (biprodMatrix C (intRange X.lo X.hi) (intRange X.lo X.hi) _ _ _)))
  rw [← biprodMatrix_neg, ← biprodMatrix_add]
  rw [biprodMatrix_comp, biprodMatrix_comp, biprodMatrix_comp, biprodMatrix_comp]
  refine Eq.trans ?_ (biprodMatrix_add C _ _ _ _ _ _)
  apply biprodMatrix_congr C
  intro p hp r hr
  have hnd := intRange_nodup X.lo X.hi
  have hnd' := intRange_nodup X'.lo X'.hi
  have houter1 : ∀ (m : ∀ b, C.Hom (C.tensorObj (X.obj p) (Y.obj (n - p)))
      (C.tensorObj (X'.obj b) (Y.obj (n - 1 + 1 - b)))),
      listSum ((intRange X'.lo X'.hi).map fun b =>
        C.comp (if h : r = b then
            C.tensorHom (eqHom C X'.obj h.symm)
              (eqHom C Y.obj (show n - 1 + 1 - b = n - r by omega))
          else 0) (m b)) =
      C.comp (C.tensorHom (C.id (X'.obj r))
        (eqHom C Y.obj (show n - 1 + 1 - r = n - r by omega))) (m r) := by
    intro m
    rw [listSum_map_single (intRange X'.lo X'.hi) hnd' r hr _ fun b _ hbr => by
      have hne : r ≠ b := fun h => hbr h.symm; simp [hne, zero_comp]]
    simp [eqHom_rfl]
  have houter2 : ∀ (m : ∀ b, C.Hom (C.tensorObj (X.obj p) (Y.obj (n - p)))
      (C.tensorObj (X'.obj b) (Y.obj (n + 1 - 1 - b)))),
      listSum ((intRange X'.lo X'.hi).map fun b =>
        C.comp (if h : r = b then
            C.tensorHom (eqHom C X'.obj h.symm)
              (eqHom C Y.obj (show n + 1 - 1 - b = n - r by omega))
          else 0) (m b)) =
      C.comp (C.tensorHom (C.id (X'.obj r))
        (eqHom C Y.obj (show n + 1 - 1 - r = n - r by omega))) (m r) := by
    intro m
    rw [listSum_map_single (intRange X'.lo X'.hi) hnd' r hr _ fun b _ hbr => by
      have hne : r ≠ b := fun h => hbr h.symm; simp [hne, zero_comp]]
    simp [eqHom_rfl]
  rw [houter1, houter2]
  by_cases hrp : r = p
  · subst r
    simp only [↓reduceDIte, idChainMap, eqHom_rfl, C.id_comp, ← sub_eq_add_neg, ← tensor_sub_left, hs p]
    rw [C.tensor_add_left]
    have hT1 : C.comp (C.tensorHom (C.id (X'.obj p)) (eqHom C Y.obj (show n - 1 + 1 - p = n - p by omega)))
        (listSum ((intRange X'.lo X'.hi).map fun q =>
          C.comp (totalTensorDiffEntry X' Y (n - 1) q p)
            (if h : q = p - 1 then
              C.tensorHom (C.comp (eqHom C X'.obj h.symm) (s p))
                (eqHom C Y.obj (show n - p = n - 1 - q from h.symm ▸ by omega))
            else 0))) =
        C.tensorHom (C.comp (eqHom C X'.obj (Int.sub_add_cancel p 1)) (C.comp (X'.d (p - 1)) (s p)))
          (C.id (Y.obj (n - p))) := by
      by_cases hp1 : p - 1 ∈ intRange X'.lo X'.hi
      · rw [listSum_map_single (intRange X'.lo X'.hi) hnd' (p - 1) hp1 _ fun q _ hq => by
          simp [hq, comp_zero]]
        unfold totalTensorDiffEntry
        have hne : p ≠ p - 1 := by omega
        have heq : p = p - 1 + 1 := (Int.sub_add_cancel p 1).symm
        rw [dif_neg hne, dif_pos heq]
        simp only [↓reduceDIte, eqHom_rfl, C.id_comp]
        rw [← C.tensor_comp, ← C.tensor_comp, C.id_comp, eqHom_trans, eqHom_trans, eqHom_rfl,
            C.comp_assoc]
      · rw [listSum_map_zero (intRange X'.lo X'.hi) _ fun q hq => by
          have hne : q ≠ p - 1 := fun h => hp1 (h ▸ hq); simp [hne, comp_zero]]
        rw [comp_zero, zero_of_id_zero_right C (X'.zero_outside (p - 1) (outside_of_not_mem_intRange hp1)) (s p),
            comp_zero, comp_zero, tensor_zero_left]
    have hT2 : C.comp (C.tensorHom (C.id (X'.obj p)) (eqHom C Y.obj (show n + 1 - 1 - p = n - p by omega)))
        (listSum ((intRange X.lo X.hi).map fun q =>
          C.comp (if h : p = q - 1 then
              C.tensorHom (C.comp (eqHom C X'.obj h.symm) (s q))
                (eqHom C Y.obj (show n + 1 - q = n + 1 - 1 - p from h.symm ▸ by omega))
            else 0)
            (totalTensorDiffEntry X Y n p q))) =
        C.tensorHom (C.comp (eqHom C X'.obj (Int.add_sub_cancel p 1)) (C.comp (s (p + 1)) (X.d p)))
          (C.id (Y.obj (n - p))) := by
      by_cases hp1 : p + 1 ∈ intRange X.lo X.hi
      · rw [listSum_map_single (intRange X.lo X.hi) hnd (p + 1) hp1 _ fun q _ hq => by
          have hne : p ≠ q - 1 := by omega
          simp [hne, zero_comp]]
        unfold totalTensorDiffEntry
        have hne : p + 1 ≠ p := by omega
        have heq : p = p + 1 - 1 := (Int.add_sub_cancel p 1).symm
        rw [dif_pos heq, dif_neg hne]
        simp only [↓reduceDIte, eqHom_rfl, C.id_comp]
        rw [← C.tensor_comp, ← C.tensor_comp, C.id_comp, eqHom_trans, eqHom_trans, eqHom_rfl,
            C.comp_assoc]
      · rw [listSum_map_zero (intRange X.lo X.hi) _ fun q hq => by
          have hne : p ≠ q - 1 := fun h => hp1 ((show q = p + 1 by omega) ▸ hq)
          simp only [hne, ↓reduceDIte]; exact zero_comp C _]
        rw [comp_zero, zero_of_id_zero_right C (X.zero_outside (p + 1) (outside_of_not_mem_intRange hp1)) (X.d p),
            comp_zero, comp_zero, tensor_zero_left]
    rw [hT1, hT2]
  · by_cases hrp1 : r = p - 1
    · subst hrp1
      simp only [hrp, ↓reduceDIte, neg_zero', add_zero]
      have hT1 : C.comp (C.tensorHom (C.id (X'.obj (p - 1)))
          (eqHom C Y.obj (show n - 1 + 1 - (p - 1) = n - (p - 1) by omega)))
          (listSum ((intRange X'.lo X'.hi).map fun q =>
            C.comp (totalTensorDiffEntry X' Y (n - 1) q (p - 1))
              (if h : q = p - 1 then
                C.tensorHom (C.comp (eqHom C X'.obj h.symm) (s p))
                  (eqHom C Y.obj (show n - p = n - 1 - q from h.symm ▸ by omega))
              else 0))) =
          signSmul (p - 1) (C.tensorHom (s p)
            (C.comp (eqHom C Y.obj (show n - p + 1 = n - (p - 1) by omega)) (Y.d (n - p)))) := by
        rw [listSum_map_single (intRange X'.lo X'.hi) hnd' (p - 1) hr _ fun q _ hq => by
          simp [hq, comp_zero]]
        unfold totalTensorDiffEntry
        simp only [↓reduceDIte, eqHom_rfl, C.id_comp]
        rw [← C.tensor_comp, ← C.tensor_comp, C.id_comp, C.id_comp]
        rw [signSmul_comp_right, signSmul_comp_left, signSmul_comp_right, signSmul_tensor_right]
        congr 2
        have h1 : n - p = n - 1 - (p - 1) := by omega
        rw [← C.comp_assoc (eqHom C Y.obj _), ← eqHom_comp_d C Y h1, C.comp_assoc, C.comp_assoc,
            eqHom_trans, eqHom_trans]
      have hT2 : C.comp (C.tensorHom (C.id (X'.obj (p - 1)))
          (eqHom C Y.obj (show n + 1 - 1 - (p - 1) = n - (p - 1) by omega)))
          (listSum ((intRange X.lo X.hi).map fun q =>
            C.comp (if h : p - 1 = q - 1 then
                C.tensorHom (C.comp (eqHom C X'.obj h.symm) (s q))
                  (eqHom C Y.obj (show n + 1 - q = n + 1 - 1 - (p - 1) from h.symm ▸ by omega))
              else 0)
              (totalTensorDiffEntry X Y n p q))) =
          signSmul p (C.tensorHom (s p)
            (C.comp (eqHom C Y.obj (show n - p + 1 = n - (p - 1) by omega)) (Y.d (n - p)))) := by
        rw [listSum_map_single (intRange X.lo X.hi) hnd p hp _ fun q _ hq => by
          have hne : p - 1 ≠ q - 1 := by omega
          simp [hne, zero_comp]]
        unfold totalTensorDiffEntry
        simp only [↓reduceDIte, eqHom_rfl, C.id_comp]
        rw [← C.tensor_comp, ← C.tensor_comp, C.id_comp, C.comp_id]
        rw [signSmul_comp_right, signSmul_comp_right, signSmul_comp_right, signSmul_tensor_right]
        congr 2
        rw [C.comp_assoc, eqHom_trans, C.comp_assoc, eqHom_trans]
      rw [hT1, hT2, signSmul_sub_one, neg_add_cancel]
    · simp only [hrp, ↓reduceDIte, neg_zero', add_zero]
      have hT1 : listSum ((intRange X'.lo X'.hi).map fun q =>
          C.comp (totalTensorDiffEntry X' Y (n - 1) q r)
            (if h : q = p - 1 then
              C.tensorHom (C.comp (eqHom C X'.obj h.symm) (s p))
                (eqHom C Y.obj (show n - p = n - 1 - q from h.symm ▸ by omega))
            else 0)) = 0 := by
        apply listSum_map_zero (intRange X'.lo X'.hi)
        intro q _
        by_cases hq : q = p - 1
        · subst hq
          unfold totalTensorDiffEntry
          have h1 : r ≠ p - 1 := hrp1
          have h2 : r ≠ p - 1 + 1 := by omega
          rw [dif_neg h1, dif_neg h2]; exact zero_comp C _
        · simp only [hq, ↓reduceDIte]; exact comp_zero C _
      have hT2 : listSum ((intRange X.lo X.hi).map fun q =>
          C.comp (if h : r = q - 1 then
              C.tensorHom (C.comp (eqHom C X'.obj h.symm) (s q))
                (eqHom C Y.obj (show n + 1 - q = n + 1 - 1 - r from h.symm ▸ by omega))
            else 0)
            (totalTensorDiffEntry X Y n p q)) = 0 := by
        apply listSum_map_zero (intRange X.lo X.hi)
        intro q _
        by_cases hq : r = q - 1
        · unfold totalTensorDiffEntry
          have h1 : q ≠ p := by omega
          have h2 : q ≠ p + 1 := by omega
          simp [h1, h2, comp_zero]
        · simp [hq, zero_comp]
      rw [hT1, hT2, comp_zero, comp_zero, add_zero]

private lemma totalTensorMap_homotopic_right {C : AddMonoidalCat} {X Y Y' : BoundedComplex C}
    (g₁ g₂ : ChainMap Y Y') (hg : ChainHomotopic g₁ g₂) :
    ChainHomotopic (totalTensorMap (idChainMap X) g₁) (totalTensorMap (idChainMap X) g₂) := by
  rcases hg with ⟨t, ht⟩
  refine ⟨fun n => biprodMatrix C (intRange X.lo X.hi) (intRange X.lo X.hi)
    (fun p => C.tensorObj (X.obj p) (Y.obj (n - p)))
    (fun q => C.tensorObj (X.obj q) (Y'.obj (n - 1 - q)))
    (fun p q => if h : q = p then
      C.tensorHom (eqHom C X.obj h.symm)
        (C.comp (eqHom C Y'.obj (show n - p - 1 = n - 1 - q from h.symm ▸ by omega))
          (signSmul p (t (n - p))))
    else 0), fun n => ?_⟩
  rw [sub_eq_add_neg]
  dsimp only [totalTensor, totalTensorMap]
  rw [eqHom_totalTensorObj X Y' (Int.sub_add_cancel n 1),
      eqHom_totalTensorObj X Y' (Int.add_sub_cancel n 1)]
  dsimp only [totalTensorMapDeg, totalTensorDiff]
  show (biprodMatrix C (intRange X.lo X.hi) (intRange X.lo X.hi)
      (fun p => C.tensorObj (X.obj p) (Y.obj (n - p)))
      (fun q => C.tensorObj (X.obj q) (Y'.obj (n - q))) _ +
    -(biprodMatrix C (intRange X.lo X.hi) (intRange X.lo X.hi)
      (fun p => C.tensorObj (X.obj p) (Y.obj (n - p)))
      (fun q => C.tensorObj (X.obj q) (Y'.obj (n - q))) _) :
    C.Hom (finBiprod C (intRange X.lo X.hi) fun p => C.tensorObj (X.obj p) (Y.obj (n - p)))
          (finBiprod C (intRange X.lo X.hi) fun q => C.tensorObj (X.obj q) (Y'.obj (n - q)))) =
    (C.comp (biprodMatrix C (intRange X.lo X.hi) (intRange X.lo X.hi) _ _ _)
      (C.comp (biprodMatrix C (intRange X.lo X.hi) (intRange X.lo X.hi) _ _ _)
        (biprodMatrix C (intRange X.lo X.hi) (intRange X.lo X.hi) _ _ _)) +
     C.comp (biprodMatrix C (intRange X.lo X.hi) (intRange X.lo X.hi) _ _ _)
      (C.comp (biprodMatrix C (intRange X.lo X.hi) (intRange X.lo X.hi) _ _ _)
        (biprodMatrix C (intRange X.lo X.hi) (intRange X.lo X.hi) _ _ _)))
  rw [← biprodMatrix_neg, ← biprodMatrix_add]
  rw [biprodMatrix_comp, biprodMatrix_comp, biprodMatrix_comp, biprodMatrix_comp]
  refine Eq.trans ?_ (biprodMatrix_add C _ _ _ _ _ _)
  apply biprodMatrix_congr C
  intro p hp r hr
  have hnd := intRange_nodup X.lo X.hi
  have houter1 : ∀ (m : ∀ b, C.Hom (C.tensorObj (X.obj p) (Y.obj (n - p)))
      (C.tensorObj (X.obj b) (Y'.obj (n - 1 + 1 - b)))),
      listSum ((intRange X.lo X.hi).map fun b =>
        C.comp (if h : r = b then
            C.tensorHom (eqHom C X.obj h.symm)
              (eqHom C Y'.obj (show n - 1 + 1 - b = n - r by omega))
          else 0) (m b)) =
      C.comp (C.tensorHom (C.id (X.obj r))
        (eqHom C Y'.obj (show n - 1 + 1 - r = n - r by omega))) (m r) := by
    intro m
    rw [listSum_map_single (intRange X.lo X.hi) hnd r hr _ fun b _ hbr => by
      have hne : r ≠ b := fun h => hbr h.symm; simp [hne, zero_comp]]
    simp [eqHom_rfl]
  have houter2 : ∀ (m : ∀ b, C.Hom (C.tensorObj (X.obj p) (Y.obj (n - p)))
      (C.tensorObj (X.obj b) (Y'.obj (n + 1 - 1 - b)))),
      listSum ((intRange X.lo X.hi).map fun b =>
        C.comp (if h : r = b then
            C.tensorHom (eqHom C X.obj h.symm)
              (eqHom C Y'.obj (show n + 1 - 1 - b = n - r by omega))
          else 0) (m b)) =
      C.comp (C.tensorHom (C.id (X.obj r))
        (eqHom C Y'.obj (show n + 1 - 1 - r = n - r by omega))) (m r) := by
    intro m
    rw [listSum_map_single (intRange X.lo X.hi) hnd r hr _ fun b _ hbr => by
      have hne : r ≠ b := fun h => hbr h.symm; simp [hne, zero_comp]]
    simp [eqHom_rfl]
  rw [houter1, houter2]
  by_cases hrp : r = p
  · subst r
    simp only [↓reduceDIte, idChainMap, eqHom_rfl, C.id_comp, ← sub_eq_add_neg, ← tensor_sub_right, ht (n - p)]
    rw [C.tensor_add_right]
    have hT1 : C.comp (C.tensorHom (C.id (X.obj p)) (eqHom C Y'.obj (show n - 1 + 1 - p = n - p by omega)))
        (listSum ((intRange X.lo X.hi).map fun q =>
          C.comp (totalTensorDiffEntry X Y' (n - 1) q p)
            (if h : q = p then
              C.tensorHom (eqHom C X.obj h.symm)
                (C.comp (eqHom C Y'.obj (show n - p - 1 = n - 1 - q from h.symm ▸ by omega))
                  (signSmul p (t (n - p))))
            else 0))) =
        C.tensorHom (C.id (X.obj p))
          (C.comp (eqHom C Y'.obj (Int.sub_add_cancel (n - p) 1)) (C.comp (Y'.d (n - p - 1)) (t (n - p)))) := by
      rw [listSum_map_single (intRange X.lo X.hi) hnd p hp _ fun q _ hq => by
        simp [hq, comp_zero]]
      unfold totalTensorDiffEntry
      simp only [↓reduceDIte, eqHom_rfl]
      rw [← C.tensor_comp, ← C.tensor_comp, C.id_comp, C.id_comp]
      rw [signSmul_comp_right, signSmul_comp_left, signSmul_comp_right, signSmul_comp_right,
          signSmul_comp_right, signSmul_comp_right, signSmul_signSmul]
      congr 1
      have h1 : n - p - 1 = n - 1 - p := by omega
      rw [← C.comp_assoc (eqHom C Y'.obj _), C.comp_assoc (Y'.d (n - 1 - p)),
          ← eqHom_comp_d C Y' h1, C.comp_assoc, C.comp_assoc,
          C.comp_assoc (eqHom C Y'.obj _), eqHom_trans, C.comp_assoc, eqHom_trans]
    have hT2 : C.comp (C.tensorHom (C.id (X.obj p)) (eqHom C Y'.obj (show n + 1 - 1 - p = n - p by omega)))
        (listSum ((intRange X.lo X.hi).map fun q =>
          C.comp (if h : p = q then
              C.tensorHom (eqHom C X.obj h.symm)
                (C.comp (eqHom C Y'.obj (show n + 1 - q - 1 = n + 1 - 1 - p from h.symm ▸ by omega))
                  (signSmul q (t (n + 1 - q))))
            else 0)
            (totalTensorDiffEntry X Y n p q))) =
        C.tensorHom (C.id (X.obj p))
          (C.comp (eqHom C Y'.obj (Int.add_sub_cancel (n - p) 1)) (C.comp (t (n - p + 1)) (Y.d (n - p)))) := by
      rw [listSum_map_single (intRange X.lo X.hi) hnd p hp _ fun q _ hq => by
        have hne : p ≠ q := fun h => hq h.symm; simp [hne, zero_comp]]
      unfold totalTensorDiffEntry
      simp only [↓reduceDIte, eqHom_rfl]
      rw [← C.tensor_comp, ← C.tensor_comp, C.id_comp, C.id_comp]
      rw [signSmul_comp_right, signSmul_comp_left, signSmul_comp_right, signSmul_comp_right,
          signSmul_comp_right, signSmul_comp_right, signSmul_signSmul]
      congr 1
      have h1 : n - p + 1 = n + 1 - p := by omega
      have ht_eq : C.comp (eqHom C Y'.obj (congrArg (· - 1) h1)) (t (n - p + 1)) =
          C.comp (t (n + 1 - p)) (eqHom C Y.obj h1) := by
        generalize n + 1 - p = k at h1 ⊢; subst h1
        rw [eqHom_rfl, eqHom_rfl, C.id_comp, C.comp_id]
      rw [← C.comp_assoc (eqHom C Y'.obj _), C.comp_assoc (t (n + 1 - p)),
          ← ht_eq, C.comp_assoc, C.comp_assoc,
          C.comp_assoc (eqHom C Y'.obj _), eqHom_trans, C.comp_assoc, eqHom_trans]
    rw [hT1, hT2]
  · by_cases hrp1 : r = p + 1
    · subst hrp1
      simp only [hrp, ↓reduceDIte, neg_zero', add_zero]
      have hT1 : C.comp (C.tensorHom (C.id (X.obj (p + 1)))
          (eqHom C Y'.obj (show n - 1 + 1 - (p + 1) = n - (p + 1) by omega)))
          (listSum ((intRange X.lo X.hi).map fun q =>
            C.comp (totalTensorDiffEntry X Y' (n - 1) q (p + 1))
              (if h : q = p then
                C.tensorHom (eqHom C X.obj h.symm)
                  (C.comp (eqHom C Y'.obj (show n - p - 1 = n - 1 - q from h.symm ▸ by omega))
                    (signSmul p (t (n - p))))
              else 0))) =
          signSmul p (C.tensorHom (X.d p)
            (C.comp (eqHom C Y'.obj (show n - p - 1 = n - (p + 1) by omega)) (t (n - p)))) := by
        rw [listSum_map_single (intRange X.lo X.hi) hnd p hp _ fun q _ hq => by
          simp [hq, comp_zero]]
        unfold totalTensorDiffEntry
        have hne : p + 1 ≠ p := by omega
        simp only [↓reduceDIte, hne, eqHom_rfl, C.id_comp]
        rw [← C.tensor_comp, ← C.tensor_comp, C.id_comp, C.comp_id]
        rw [signSmul_comp_right, signSmul_comp_right, signSmul_comp_right, signSmul_tensor_right]
        congr 2
        rw [C.comp_assoc, eqHom_trans, C.comp_assoc, eqHom_trans]
      have hT2 : C.comp (C.tensorHom (C.id (X.obj (p + 1)))
          (eqHom C Y'.obj (show n + 1 - 1 - (p + 1) = n - (p + 1) by omega)))
          (listSum ((intRange X.lo X.hi).map fun q =>
            C.comp (if h : p + 1 = q then
                C.tensorHom (eqHom C X.obj h.symm)
                  (C.comp (eqHom C Y'.obj (show n + 1 - q - 1 = n + 1 - 1 - (p + 1) from h.symm ▸ by omega))
                    (signSmul q (t (n + 1 - q))))
              else 0)
              (totalTensorDiffEntry X Y n p q))) =
          signSmul (p + 1) (C.tensorHom (X.d p)
            (C.comp (eqHom C Y'.obj (show n - p - 1 = n - (p + 1) by omega)) (t (n - p)))) := by
        rw [listSum_map_single (intRange X.lo X.hi) hnd (p + 1) hr _ fun q _ hq => by
          have hne : p + 1 ≠ q := fun h => hq h.symm; simp [hne, zero_comp]]
        unfold totalTensorDiffEntry
        have hne : p + 1 ≠ p := by omega
        simp only [↓reduceDIte, hne, eqHom_rfl, C.id_comp]
        rw [← C.tensor_comp, ← C.tensor_comp, C.id_comp, C.id_comp]
        rw [signSmul_comp_right, signSmul_comp_left, signSmul_comp_right, signSmul_tensor_right]
        congr 2
        have h1 : n - p = n + 1 - (p + 1) := by omega
        have ht_eq : C.comp (eqHom C Y'.obj (congrArg (· - 1) h1)) (t (n - p)) =
            C.comp (t (n + 1 - (p + 1))) (eqHom C Y.obj h1) := by
          generalize n + 1 - (p + 1) = k at h1 ⊢; subst h1
          rw [eqHom_rfl, eqHom_rfl, C.id_comp, C.comp_id]
        rw [← C.comp_assoc (eqHom C Y'.obj _), ← ht_eq, C.comp_assoc, C.comp_assoc,
            eqHom_trans, eqHom_trans]
      rw [hT1, hT2, signSmul_add_one, add_neg_cancel]
    · simp only [hrp, ↓reduceDIte, neg_zero', add_zero]
      have hT1 : listSum ((intRange X.lo X.hi).map fun q =>
          C.comp (totalTensorDiffEntry X Y' (n - 1) q r)
            (if h : q = p then
              C.tensorHom (eqHom C X.obj h.symm)
                (C.comp (eqHom C Y'.obj (show n - p - 1 = n - 1 - q from h.symm ▸ by omega))
                  (signSmul p (t (n - p))))
            else 0)) = 0 := by
        apply listSum_map_zero (intRange X.lo X.hi)
        intro q _
        by_cases hq : q = p
        · subst hq; unfold totalTensorDiffEntry; simp [hrp, hrp1, zero_comp]
        · simp only [hq, ↓reduceDIte]; exact comp_zero C _
      have hT2 : listSum ((intRange X.lo X.hi).map fun q =>
          C.comp (if h : r = q then
              C.tensorHom (eqHom C X.obj h.symm)
                (C.comp (eqHom C Y'.obj (show n + 1 - q - 1 = n + 1 - 1 - r from h.symm ▸ by omega))
                  (signSmul q (t (n + 1 - q))))
            else 0)
            (totalTensorDiffEntry X Y n p q)) = 0 := by
        apply listSum_map_zero (intRange X.lo X.hi)
        intro q _
        by_cases hq : r = q
        · subst hq; unfold totalTensorDiffEntry; simp [hrp, hrp1, comp_zero]
        · simp [hq, zero_comp]
      rw [hT1, hT2, comp_zero, comp_zero, add_zero]

private lemma chainHomotopic_trans {C : AddMonoidalCat} {X Y : BoundedComplex C}
    {f g h : ChainMap X Y} (h1 : ChainHomotopic f g) (h2 : ChainHomotopic g h) :
    ChainHomotopic f h := by
  rcases h1 with ⟨s₁, hs₁⟩
  rcases h2 with ⟨s₂, hs₂⟩
  refine ⟨fun n => s₁ n + s₂ n, fun n => ?_⟩
  rw [← sub_add_sub_cancel' (f.f n) (g.f n) (h.f n), hs₁ n, hs₂ n,
      C.comp_add, C.comp_add, C.add_comp, C.comp_add, add_add_add_comm']

private lemma chainHomotopic_comp_left {C : AddMonoidalCat} {X Y Z : BoundedComplex C}
    (h : ChainMap Y Z) {f g : ChainMap X Y} (hfg : ChainHomotopic f g) :
    ChainHomotopic (compChainMap h f) (compChainMap h g) := by
  rcases hfg with ⟨s, hs⟩
  refine ⟨fun n => C.comp (h.f (n - 1)) (s n), fun n => ?_⟩
  dsimp only [compChainMap]
  rw [← comp_sub, hs n, C.comp_add]
  congr 1
  · rw [C.comp_assoc, ← eqHom_comp_map C h (Int.sub_add_cancel n 1), ← C.comp_assoc,
        C.comp_assoc (h.f (n - 1 + 1)), ← h.comm (n - 1), ← C.comp_assoc (Z.d (n - 1))]
  · rw [C.comp_assoc, ← eqHom_comp_map C h (Int.add_sub_cancel n 1), ← C.comp_assoc,
        C.comp_assoc (h.f (n + 1 - 1))]

private lemma chainHomotopic_comp_right {C : AddMonoidalCat} {X Y Z : BoundedComplex C}
    {f g : ChainMap Y Z} (hfg : ChainHomotopic f g) (h : ChainMap X Y) :
    ChainHomotopic (compChainMap f h) (compChainMap g h) := by
  rcases hfg with ⟨s, hs⟩
  refine ⟨fun n => C.comp (s n) (h.f n), fun n => ?_⟩
  dsimp only [compChainMap]
  rw [← sub_comp, hs n, C.add_comp, ← C.comp_assoc, ← C.comp_assoc, ← C.comp_assoc, ← C.comp_assoc]
  congr 1
  rw [← C.comp_assoc (s (n + 1)), ← h.comm n, C.comp_assoc (s (n + 1))]

private lemma chainMap_ext {C : AddMonoidalCat} {X Y : BoundedComplex C}
    {φ ψ : ChainMap X Y} (h : ∀ n, φ.f n = ψ.f n) : φ = ψ := by
  cases φ; cases ψ
  congr 1
  funext n
  exact h n

private lemma totalTensorMap_homotopic {C : AddMonoidalCat} {X X' Y Y' : BoundedComplex C}
    (f₁ f₂ : ChainMap X X') (g₁ g₂ : ChainMap Y Y')
    (hf : ChainHomotopic f₁ f₂) (hg : ChainHomotopic g₁ g₂) :
    ChainHomotopic (totalTensorMap f₁ g₁) (totalTensorMap f₂ g₂) := by
  have h1 : totalTensorMap f₁ g₁ =
      compChainMap (totalTensorMap f₁ (idChainMap Y')) (totalTensorMap (idChainMap X) g₁) := by
    apply chainMap_ext
    intro n
    rw [← totalTensorMap_comp]
    have hf1 : compChainMap f₁ (idChainMap X) = f₁ := chainMap_ext fun m => C.comp_id _
    have hg1 : compChainMap (idChainMap Y') g₁ = g₁ := chainMap_ext fun m => C.id_comp _
    rw [hf1, hg1]
  have h2 : totalTensorMap f₂ g₂ =
      compChainMap (totalTensorMap f₂ (idChainMap Y')) (totalTensorMap (idChainMap X) g₂) := by
    apply chainMap_ext
    intro n
    rw [← totalTensorMap_comp]
    have hf2 : compChainMap f₂ (idChainMap X) = f₂ := chainMap_ext fun m => C.comp_id _
    have hg2 : compChainMap (idChainMap Y') g₂ = g₂ := chainMap_ext fun m => C.id_comp _
    rw [hf2, hg2]
  rw [h1, h2]
  exact chainHomotopic_trans
    (chainHomotopic_comp_left (totalTensorMap f₁ (idChainMap Y')) (totalTensorMap_homotopic_right g₁ g₂ hg))
    (chainHomotopic_comp_right (totalTensorMap_homotopic_left f₁ f₂ hf) (totalTensorMap (idChainMap X) g₂))

/-! ### Section 4: Monoidal unitors and associator on bounded complexes -/

private def leftUnitorIso {C : AddMonoidalCat} (X : BoundedComplex C) :
    ChainIso (totalTensor (unitComplex C) X) X :=
  mkChainIso
    { f := fun n =>
        biprodFrom C (intRange (unitComplex C).lo (unitComplex C).hi)
          (fun p => C.tensorObj ((unitComplex C).obj p) (X.obj (n - p)))
          (X.obj n)
          (fun p => if h : p = 0 then
            C.comp (eqHom C X.obj (show n - p = n from h ▸ Int.sub_zero n))
              (C.comp (C.leftUnitorHom (X.obj (n - p)))
                (C.tensorHom (eqHom C (unitComplex C).obj h) (C.id (X.obj (n - p)))))
          else 0)
      comm := fun n => by
        dsimp only [totalTensor, totalTensorDiff, totalTensorObj]
        rw [comp_biprodFrom, biprodFrom_comp_biprodMatrix]
        apply biprodFrom_congr C
        intro p hp
        have hp0 : p = 0 := by rw [mem_intRange] at hp; dsimp only [unitComplex] at hp; omega
        subst hp0
        have hnd := intRange_nodup (unitComplex C).lo (unitComplex C).hi
        rw [listSum_map_single _ hnd 0 hp _ fun q _ hq => by simp [hq, zero_comp]]
        unfold totalTensorDiffEntry
        dsimp only [unitComplex, signSmul]
        simp only [↓reduceDIte, show (0 : ℤ) % 2 = 0 by omega, eqHom_rfl, C.tensor_id, C.comp_id]
        change C.comp (X.d n) (C.comp (eqHom C X.obj _) (C.leftUnitorHom (X.obj (n - 0)))) =
          C.comp (C.comp (eqHom C X.obj _) (C.leftUnitorHom (X.obj (n + 1 - 0))))
            (C.tensorHom (C.id C.unit) (C.comp (eqHom C X.obj _) (X.d (n - 0))))
        rw [← C.comp_assoc (eqHom C X.obj _), C.leftUnitor_nat, C.comp_assoc, C.comp_assoc,
            C.comp_assoc (eqHom C X.obj _), eqHom_trans]
        have h1 : n - 0 = n := Int.sub_zero n
        rw [eqHom_comp_d C X h1] }
    (fun n =>
      biprodTo C (intRange (unitComplex C).lo (unitComplex C).hi)
        (fun p => C.tensorObj ((unitComplex C).obj p) (X.obj (n - p)))
        (X.obj n)
        (fun p => if h : p = 0 then
          C.comp (C.tensorHom (eqHom C (unitComplex C).obj h.symm) (C.id (X.obj (n - p))))
            (C.comp (C.leftUnitorInv (X.obj (n - p)))
              (eqHom C X.obj (show n = n - p from h ▸ (Int.sub_zero n).symm)))
        else 0))
    (fun n => by
      dsimp only [totalTensor, totalTensorObj]
      rw [← biprodMatrix_id C (intRange (unitComplex C).lo (unitComplex C).hi) (intRange_nodup _ _)]
      unfold biprodMatrix
      rw [comp_biprodFrom]
      apply biprodFrom_congr C
      intro p hp
      rw [biprodTo_comp]
      apply biprodTo_congr C
      intro q hq
      have hp0 : p = 0 := by rw [mem_intRange] at hp; dsimp only [unitComplex] at hp; omega
      have hq0 : q = 0 := by rw [mem_intRange] at hq; dsimp only [unitComplex] at hq; omega
      subst hp0; subst hq0
      dsimp only [unitComplex]
      simp only [↓reduceDIte, eqHom_rfl, C.tensor_id, C.id_comp, C.comp_id]
      change C.comp (C.comp (C.leftUnitorInv (X.obj (n - 0))) (eqHom C X.obj _))
        (C.comp (eqHom C X.obj _) (C.leftUnitorHom (X.obj (n - 0)))) =
        C.id (C.tensorObj C.unit (X.obj (n - 0)))
      rw [← C.comp_assoc (C.leftUnitorInv _), C.comp_assoc (eqHom C X.obj _), eqHom_trans, eqHom_rfl,
          C.id_comp, C.leftUnitor_inv_hom])
    (fun n => by
      dsimp only
      refine (biprodFrom_comp_biprodTo C _ _ _ _).trans ?_
      have h0 : (0 : ℤ) ∈ intRange (unitComplex C).lo (unitComplex C).hi := by
        rw [mem_intRange]; dsimp only [unitComplex]; omega
      rw [listSum_map_single _ (intRange_nodup _ _) 0 h0 _ fun p _ hp => by simp [hp, comp_zero]]
      simp only [↓reduceDIte, eqHom_rfl]
      calc _ = C.comp (C.comp (eqHom C X.obj (Int.sub_zero n)) (C.leftUnitorHom (X.obj (n - 0))))
              (C.comp (C.leftUnitorInv (X.obj (n - 0))) (eqHom C X.obj (Int.sub_zero n).symm)) :=
            congrArg₂ C.comp
              (congrArg (C.comp _) ((congrArg (C.comp _) (C.tensor_id _ _)).trans (C.comp_id _)))
              ((congrArg (fun f => C.comp f _) (C.tensor_id _ _)).trans (C.id_comp _))
        _ = C.comp (eqHom C X.obj (Int.sub_zero n))
              (C.comp (C.comp (C.leftUnitorHom (X.obj (n - 0))) (C.leftUnitorInv (X.obj (n - 0))))
                (eqHom C X.obj (Int.sub_zero n).symm)) :=
            (C.comp_assoc _ _ _).symm.trans (congrArg _ (C.comp_assoc _ _ _))
        _ = C.id (X.obj n) := by
            rw [C.leftUnitor_hom_inv, C.id_comp, eqHom_trans, eqHom_rfl])

private def rightUnitorIso {C : AddMonoidalCat} (X : BoundedComplex C) :
    ChainIso (totalTensor X (unitComplex C)) X :=
  mkChainIso
    { f := fun n =>
        biprodFrom C (intRange X.lo X.hi)
          (fun p => C.tensorObj (X.obj p) ((unitComplex C).obj (n - p)))
          (X.obj n)
          (fun p => if h : n - p = 0 then
            C.comp (eqHom C X.obj (show p = n by omega))
              (C.comp (C.rightUnitorHom (X.obj p))
                (C.tensorHom (C.id (X.obj p)) (eqHom C (unitComplex C).obj h)))
          else 0)
      comm := fun n => by
        dsimp only [totalTensor, totalTensorDiff, totalTensorObj]
        rw [comp_biprodFrom, biprodFrom_comp_biprodMatrix]
        apply biprodFrom_congr C
        intro p _
        have hnd := intRange_nodup X.lo X.hi
        by_cases hnp : n - p = 0
        · have hpn : p = n := by omega
          subst hpn
          simp only [hnp, ↓reduceDIte, eqHom_rfl, C.id_comp]
          by_cases hp1 : p + 1 ∈ intRange X.lo X.hi
          · rw [listSum_map_single (intRange X.lo X.hi) hnd (p + 1) hp1 _ fun q _ hq => by
              have hne : p + 1 - q ≠ 0 := by omega
              simp [hne, zero_comp]]
            have h0 : p + 1 - (p + 1) = 0 := by omega
            have hne : p + 1 ≠ p := by omega
            unfold totalTensorDiffEntry
            simp only [h0, ↓reduceDIte, hne, eqHom_rfl, C.id_comp]
            rw [← C.comp_assoc (C.rightUnitorHom (X.obj (p + 1)))]
            calc C.comp (X.d p) (C.comp (C.rightUnitorHom (X.obj p))
                    (C.tensorHom (C.id (X.obj p)) (eqHom C (unitComplex C).obj hnp)))
                = C.comp (C.comp (X.d p) (C.rightUnitorHom (X.obj p)))
                    (C.tensorHom (C.id (X.obj p)) (eqHom C (unitComplex C).obj hnp)) := C.comp_assoc _ _ _
              _ = C.comp (C.comp (C.rightUnitorHom (X.obj (p + 1))) (C.tensorHom (X.d p) (C.id C.unit)))
                    (C.tensorHom (C.id (X.obj p)) (eqHom C (unitComplex C).obj hnp)) := by rw [C.rightUnitor_nat]
              _ = C.comp (C.rightUnitorHom (X.obj (p + 1)))
                    (C.comp (C.tensorHom (X.d p) (C.id C.unit))
                      (C.tensorHom (C.id (X.obj p)) (eqHom C (unitComplex C).obj hnp))) := (C.comp_assoc _ _ _).symm
              _ = C.comp (C.rightUnitorHom (X.obj (p + 1)))
                    (C.tensorHom (C.comp (X.d p) (C.id (X.obj p)))
                      (C.comp (C.id C.unit) (eqHom C (unitComplex C).obj hnp))) :=
                  congrArg _ (C.tensor_comp _ _ _ _).symm
              _ = C.comp (C.rightUnitorHom (X.obj (p + 1)))
                    (C.tensorHom (C.comp (C.id (X.obj (p + 1))) (X.d p))
                      (C.comp (eqHom C (unitComplex C).obj h0)
                        (eqHom C (unitComplex C).obj (show p - p = p + 1 - (p + 1) by omega)))) :=
                  congrArg _ (congrArg₂ C.tensorHom
                    ((C.comp_id (X.d p)).trans (C.id_comp (X.d p)).symm)
                    ((C.id_comp (eqHom C (unitComplex C).obj hnp)).trans (eqHom_trans C (unitComplex C).obj _ _).symm))
              _ = _ := congrArg _ (C.tensor_comp _ _ _ _)
          · rw [listSum_map_zero (intRange X.lo X.hi) _ fun q hq => by
              have hne : p + 1 - q ≠ 0 := fun h => hp1 ((show q = p + 1 by omega) ▸ hq)
              simp [hne, zero_comp]]
            rw [zero_of_id_zero_right C (X.zero_outside (p + 1) (outside_of_not_mem_intRange hp1)) (X.d p), zero_comp]
        · simp only [hnp, ↓reduceDIte, comp_zero]
          symm
          apply listSum_map_zero (intRange X.lo X.hi)
          intro q _
          by_cases hq : n + 1 - q = 0
          · unfold totalTensorDiffEntry
            by_cases h1 : q = p
            · subst h1
              simp only [↓reduceDIte]
              have hd0 : (unitComplex C).d (n - q) = 0 := rfl
              rw [hd0, signSmul_zero, comp_zero, tensor_zero_right, comp_zero]
            · by_cases h2 : q = p + 1
              · omega
              · simp [h1, h2, comp_zero]
          · simp [hq, zero_comp] }
    (fun n =>
      biprodTo C (intRange X.lo X.hi)
        (fun p => C.tensorObj (X.obj p) ((unitComplex C).obj (n - p)))
        (X.obj n)
        (fun p => if h : n - p = 0 then
          C.comp (C.tensorHom (C.id (X.obj p)) (eqHom C (unitComplex C).obj h.symm))
            (C.comp (C.rightUnitorInv (X.obj p)) (eqHom C X.obj (show n = p by omega)))
        else 0))
    (fun n => by
      dsimp only [totalTensor, totalTensorObj]
      rw [← biprodMatrix_id C (intRange X.lo X.hi) (intRange_nodup _ _)]
      unfold biprodMatrix
      rw [comp_biprodFrom]
      apply biprodFrom_congr C
      intro p _
      rw [biprodTo_comp]
      apply biprodTo_congr C
      intro q _
      by_cases hqp : q = p
      · subst q
        simp only [↓reduceDIte]
        by_cases hnp : n - p = 0
        · simp only [hnp, ↓reduceDIte]
          have hpn : p = n := by omega
          subst hpn
          simp only [eqHom_rfl, C.id_comp]
          calc C.comp (C.comp (C.tensorHom (C.id (X.obj p)) (eqHom C (unitComplex C).obj hnp.symm))
                  (C.comp (C.rightUnitorInv (X.obj p)) (C.id (X.obj p))))
                (C.comp (C.rightUnitorHom (X.obj p))
                  (C.tensorHom (C.id (X.obj p)) (eqHom C (unitComplex C).obj hnp)))
              = C.comp (C.tensorHom (C.id (X.obj p)) (eqHom C (unitComplex C).obj hnp.symm))
                  (C.comp (C.comp (C.rightUnitorInv (X.obj p)) (C.id (X.obj p)))
                    (C.comp (C.rightUnitorHom (X.obj p))
                      (C.tensorHom (C.id (X.obj p)) (eqHom C (unitComplex C).obj hnp)))) := (C.comp_assoc _ _ _).symm
            _ = C.comp (C.tensorHom (C.id (X.obj p)) (eqHom C (unitComplex C).obj hnp.symm))
                  (C.comp (C.comp (C.rightUnitorInv (X.obj p)) (C.rightUnitorHom (X.obj p)))
                    (C.tensorHom (C.id (X.obj p)) (eqHom C (unitComplex C).obj hnp))) :=
                congrArg _ ((congrArg (fun f => C.comp f _) (C.comp_id (C.rightUnitorInv (X.obj p)))).trans (C.comp_assoc _ _ _))
            _ = C.comp (C.tensorHom (C.id (X.obj p)) (eqHom C (unitComplex C).obj hnp.symm))
                  (C.tensorHom (C.id (X.obj p)) (eqHom C (unitComplex C).obj hnp)) :=
                congrArg _ ((congrArg (fun f => C.comp f _) (C.rightUnitor_inv_hom (X.obj p))).trans (C.id_comp _))
            _ = C.tensorHom (C.comp (C.id (X.obj p)) (C.id (X.obj p)))
                  (C.comp (eqHom C (unitComplex C).obj hnp.symm) (eqHom C (unitComplex C).obj hnp)) :=
                (C.tensor_comp _ _ _ _).symm
            _ = _ := by rw [C.id_comp, eqHom_trans, eqHom_rfl, C.tensor_id]
        · simp only [hnp, ↓reduceDIte, comp_zero]
          have h0 : C.id ((unitComplex C).obj (n - p)) = 0 := by
            have hA : (unitComplex C).obj (n - p) = C.zeroObj := if_neg hnp
            exact Eq.rec (motive := fun A _ => C.id A = 0) C.zero_id hA.symm
          exact (tensor_id_zero_right C h0).symm
      · simp only [hqp, ↓reduceDIte]
        by_cases hnp : n - p = 0
        · have hnq : n - q ≠ 0 := by omega
          simp [hnq, zero_comp]
        · simp [hnp, comp_zero])
    (fun n => by
      dsimp only
      refine (biprodFrom_comp_biprodTo C _ _ _ _).trans ?_
      by_cases hn_mem : n ∈ intRange X.lo X.hi
      · rw [listSum_map_single (intRange X.lo X.hi) (intRange_nodup X.lo X.hi) n hn_mem _ fun p _ hp => by
          have hne : n - p ≠ 0 := by omega
          simp [hne, comp_zero]]
        have h0 : n - n = 0 := by omega
        simp only [h0, ↓reduceDIte, eqHom_rfl, C.id_comp]
        calc C.comp (C.comp (C.rightUnitorHom (X.obj n)) (C.tensorHom (C.id (X.obj n)) (eqHom C (unitComplex C).obj h0)))
              (C.comp (C.tensorHom (C.id (X.obj n)) (eqHom C (unitComplex C).obj h0.symm))
                (C.comp (C.rightUnitorInv (X.obj n)) (C.id (X.obj n))))
            = C.comp (C.rightUnitorHom (X.obj n))
                (C.comp (C.comp (C.tensorHom (C.id (X.obj n)) (eqHom C (unitComplex C).obj h0))
                  (C.tensorHom (C.id (X.obj n)) (eqHom C (unitComplex C).obj h0.symm)))
                  (C.comp (C.rightUnitorInv (X.obj n)) (C.id (X.obj n)))) :=
              (C.comp_assoc _ _ _).symm.trans (congrArg _ (C.comp_assoc _ _ _))
          _ = C.comp (C.rightUnitorHom (X.obj n))
                (C.comp (C.tensorHom (C.comp (C.id (X.obj n)) (C.id (X.obj n)))
                  (C.comp (eqHom C (unitComplex C).obj h0) (eqHom C (unitComplex C).obj h0.symm)))
                  (C.comp (C.rightUnitorInv (X.obj n)) (C.id (X.obj n)))) :=
              congrArg _ (congrArg (fun f => C.comp f _) (C.tensor_comp _ _ _ _).symm)
          _ = C.comp (C.rightUnitorHom (X.obj n)) (C.rightUnitorInv (X.obj n)) :=
              congrArg _ ((congrArg (fun f => C.comp f _)
                ((congrArg₂ C.tensorHom (C.id_comp _)
                  ((eqHom_trans C (unitComplex C).obj h0.symm h0).trans (eqHom_rfl C (unitComplex C).obj 0))).trans
                  (C.tensor_id _ _))).trans ((C.id_comp _).trans (C.comp_id _)))
          _ = C.id (X.obj n) := C.rightUnitor_hom_inv (X.obj n)
      · rw [listSum_map_zero (intRange X.lo X.hi) _ fun p hp => by
          have hne : n - p ≠ 0 := fun h => hn_mem ((show p = n by omega) ▸ hp)
          simp only [hne, ↓reduceDIte]; exact comp_zero C _]
        exact (X.zero_outside n (outside_of_not_mem_intRange hn_mem)).symm)

/-! ### Distribution of tensor over finite biproducts (for associator) -/

private def distLeft (C : AddMonoidalCat) {α : Type} :
    ∀ (L : List α) (F : α → C.Obj) (Z : C.Obj),
      C.Hom (C.tensorObj (finBiprod C L F) Z) (finBiprod C L fun a => C.tensorObj (F a) Z)
  | [], _, _ => 0
  | _ :: as, F, Z =>
      C.comp C.inl (C.tensorHom C.fst (C.id Z)) +
      C.comp C.inr (C.comp (distLeft C as F Z) (C.tensorHom C.snd (C.id Z)))

private def distLeftInv (C : AddMonoidalCat) {α : Type} :
    ∀ (L : List α) (F : α → C.Obj) (Z : C.Obj),
      C.Hom (finBiprod C L fun a => C.tensorObj (F a) Z) (C.tensorObj (finBiprod C L F) Z)
  | [], _, _ => 0
  | _ :: as, F, Z =>
      C.comp (C.tensorHom C.inl (C.id Z)) C.fst +
      C.comp (C.tensorHom C.inr (C.id Z)) (C.comp (distLeftInv C as F Z) C.snd)

private lemma distLeft_inv_hom (C : AddMonoidalCat) {α : Type} (L : List α)
    (F : α → C.Obj) (Z : C.Obj) :
    C.comp (distLeftInv C L F Z) (distLeft C L F Z) = C.id (C.tensorObj (finBiprod C L F) Z) := by
  induction L with
  | nil => exact (comp_zero C 0).trans (tensor_id_zero_left C C.zero_id).symm
  | cons a as ih =>
    dsimp only [distLeft, distLeftInv, finBiprod]
    rw [C.add_comp, C.comp_add, C.comp_add]
    rw [← C.comp_assoc (C.tensorHom C.inl _), C.comp_assoc C.fst C.inl, C.fst_inl, C.id_comp]
    rw [← C.comp_assoc (C.tensorHom C.inl _), C.comp_assoc C.fst C.inr, C.fst_inr, zero_comp, comp_zero, add_zero]
    rw [← C.comp_assoc (C.tensorHom C.inr _), ← C.comp_assoc (distLeftInv C as F Z),
        C.comp_assoc C.snd C.inl, C.snd_inl, zero_comp, comp_zero, comp_zero, zero_add]
    rw [← C.comp_assoc (C.tensorHom C.inr _), ← C.comp_assoc (distLeftInv C as F Z),
        C.comp_assoc C.snd C.inr, C.snd_inr, C.id_comp, C.comp_assoc (distLeftInv C as F Z),
        ih, C.id_comp, ← C.tensor_comp, ← C.tensor_comp, C.id_comp, ← C.tensor_add_left,
        C.biprod_id, C.tensor_id]

private lemma distLeft_hom_inv (C : AddMonoidalCat) {α : Type} (L : List α)
    (F : α → C.Obj) (Z : C.Obj) :
    C.comp (distLeft C L F Z) (distLeftInv C L F Z) =
    C.id (finBiprod C L fun a => C.tensorObj (F a) Z) := by
  induction L with
  | nil => exact (comp_zero C 0).trans C.zero_id.symm
  | cons a as ih =>
    dsimp only [distLeft, distLeftInv, finBiprod]
    rw [C.add_comp, C.comp_add, C.comp_add]
    rw [← C.comp_assoc C.inl, C.comp_assoc (C.tensorHom C.fst _), ← C.tensor_comp,
        C.fst_inl, C.id_comp, C.tensor_id, C.id_comp]
    rw [← C.comp_assoc C.inl, C.comp_assoc (C.tensorHom C.fst _), ← C.tensor_comp,
        C.fst_inr, C.id_comp, tensor_zero_left, zero_comp, comp_zero, add_zero]
    rw [← C.comp_assoc C.inr, ← C.comp_assoc (distLeft C as F Z),
        C.comp_assoc (C.tensorHom C.snd _), ← C.tensor_comp, C.snd_inl, C.id_comp,
        tensor_zero_left, zero_comp, comp_zero, comp_zero, zero_add]
    rw [← C.comp_assoc C.inr, ← C.comp_assoc (distLeft C as F Z),
        C.comp_assoc (C.tensorHom C.snd _), ← C.tensor_comp, C.snd_inr, C.id_comp,
        C.tensor_id, C.id_comp, C.comp_assoc (distLeft C as F Z), ih, C.id_comp, C.biprod_id]

private lemma distLeft_tensor_biprodFrom (C : AddMonoidalCat) {α : Type} (L : List α)
    (F : α → C.Obj) {B Z Z' : C.Obj} (f : ∀ a, C.Hom (F a) B) (h : C.Hom Z Z') :
    C.comp (C.tensorHom (biprodFrom C L F B f) h) (distLeftInv C L F Z) =
    biprodFrom C L (fun a => C.tensorObj (F a) Z) (C.tensorObj B Z') (fun a => C.tensorHom (f a) h) := by
  induction L with
  | nil => exact comp_zero C _
  | cons a as ih =>
    dsimp only [biprodFrom, distLeftInv, finBiprod]
    rw [C.comp_add, C.comp_assoc, C.comp_assoc, C.tensor_add_left]; simp only [C.add_comp]
    rw [← C.tensor_comp, ← C.tensor_comp, C.comp_id,
        ← C.comp_assoc (f a), C.fst_inl, C.comp_id,
        ← C.comp_assoc (biprodFrom C as F B f), C.snd_inl, comp_zero, tensor_zero_left, zero_comp, add_zero]
    rw [← C.tensor_comp, ← C.tensor_comp, C.comp_id,
        ← C.comp_assoc (f a), C.fst_inr, comp_zero, tensor_zero_left, zero_comp, zero_add,
        ← C.comp_assoc (biprodFrom C as F B f), C.snd_inr, C.comp_id,
        C.comp_assoc (C.tensorHom _ h), ih]

private lemma distLeft_tensor_biprodTo (C : AddMonoidalCat) {α : Type} (M : List α)
    (G : α → C.Obj) {A Z Z' : C.Obj} (g : ∀ b, C.Hom A (G b)) (h : C.Hom Z Z') :
    C.comp (distLeft C M G Z') (C.tensorHom (biprodTo C M G A g) h) =
    biprodTo C M (fun b => C.tensorObj (G b) Z') (C.tensorObj A Z) (fun b => C.tensorHom (g b) h) := by
  induction M with
  | nil => exact zero_comp C _
  | cons b bs ih =>
    dsimp only [biprodTo, distLeft, finBiprod]
    rw [C.add_comp, ← C.comp_assoc C.inl, ← C.comp_assoc C.inr, ← C.comp_assoc (distLeft C bs G Z')]
    rw [C.tensor_add_left]; simp only [C.comp_add]
    rw [← C.tensor_comp, ← C.tensor_comp, C.id_comp,
        C.comp_assoc C.fst C.inl, C.fst_inl, C.id_comp,
        C.comp_assoc C.fst C.inr, C.fst_inr, zero_comp, tensor_zero_left, comp_zero, add_zero]
    rw [← C.tensor_comp, ← C.tensor_comp, C.id_comp,
        C.comp_assoc C.snd C.inl, C.snd_inl, zero_comp, tensor_zero_left, comp_zero, comp_zero, zero_add,
        C.comp_assoc C.snd C.inr, C.snd_inr, C.id_comp, ih]

private lemma distLeft_tensor_biprodMatrix (C : AddMonoidalCat) {α β : Type}
    (L : List α) (M : List β) (F : α → C.Obj) (G : β → C.Obj) {Z Z' : C.Obj}
    (m : ∀ a b, C.Hom (F a) (G b)) (h : C.Hom Z Z') :
    C.comp (distLeft C M G Z') (C.comp (C.tensorHom (biprodMatrix C L M F G m) h) (distLeftInv C L F Z)) =
    biprodMatrix C L M (fun a => C.tensorObj (F a) Z) (fun b => C.tensorObj (G b) Z')
      (fun a b => C.tensorHom (m a b) h) := by
  unfold biprodMatrix
  rw [distLeft_tensor_biprodFrom, comp_biprodFrom]
  apply biprodFrom_congr C L
  intro a _
  exact distLeft_tensor_biprodTo C M G (m a) h

private def distRight (C : AddMonoidalCat) {α : Type} :
    ∀ (M : List α) (X : C.Obj) (G : α → C.Obj),
      C.Hom (C.tensorObj X (finBiprod C M G)) (finBiprod C M fun b => C.tensorObj X (G b))
  | [], _, _ => 0
  | _ :: bs, X, G =>
      C.comp C.inl (C.tensorHom (C.id X) C.fst) +
      C.comp C.inr (C.comp (distRight C bs X G) (C.tensorHom (C.id X) C.snd))

private def distRightInv (C : AddMonoidalCat) {α : Type} :
    ∀ (M : List α) (X : C.Obj) (G : α → C.Obj),
      C.Hom (finBiprod C M fun b => C.tensorObj X (G b)) (C.tensorObj X (finBiprod C M G))
  | [], _, _ => 0
  | _ :: bs, X, G =>
      C.comp (C.tensorHom (C.id X) C.inl) C.fst +
      C.comp (C.tensorHom (C.id X) C.inr) (C.comp (distRightInv C bs X G) C.snd)

private lemma distRight_inv_hom (C : AddMonoidalCat) {α : Type} (M : List α)
    (X : C.Obj) (G : α → C.Obj) :
    C.comp (distRightInv C M X G) (distRight C M X G) = C.id (C.tensorObj X (finBiprod C M G)) := by
  induction M with
  | nil => exact (comp_zero C 0).trans (tensor_id_zero_right C C.zero_id).symm
  | cons b bs ih =>
    dsimp only [distRight, distRightInv, finBiprod]
    rw [C.add_comp, C.comp_add, C.comp_add]
    rw [← C.comp_assoc (C.tensorHom _ C.inl), C.comp_assoc C.fst C.inl, C.fst_inl, C.id_comp]
    rw [← C.comp_assoc (C.tensorHom _ C.inl), C.comp_assoc C.fst C.inr, C.fst_inr, zero_comp, comp_zero, add_zero]
    rw [← C.comp_assoc (C.tensorHom _ C.inr), ← C.comp_assoc (distRightInv C bs X G),
        C.comp_assoc C.snd C.inl, C.snd_inl, zero_comp, comp_zero, comp_zero, zero_add]
    rw [← C.comp_assoc (C.tensorHom _ C.inr), ← C.comp_assoc (distRightInv C bs X G),
        C.comp_assoc C.snd C.inr, C.snd_inr, C.id_comp, C.comp_assoc (distRightInv C bs X G),
        ih, C.id_comp, ← C.tensor_comp, ← C.tensor_comp, C.id_comp, ← C.tensor_add_right,
        C.biprod_id, C.tensor_id]

private lemma distRight_hom_inv (C : AddMonoidalCat) {α : Type} (M : List α)
    (X : C.Obj) (G : α → C.Obj) :
    C.comp (distRight C M X G) (distRightInv C M X G) =
    C.id (finBiprod C M fun b => C.tensorObj X (G b)) := by
  induction M with
  | nil => exact (comp_zero C 0).trans C.zero_id.symm
  | cons b bs ih =>
    dsimp only [distRight, distRightInv, finBiprod]
    rw [C.add_comp, C.comp_add, C.comp_add]
    rw [← C.comp_assoc C.inl, C.comp_assoc (C.tensorHom _ C.fst), ← C.tensor_comp,
        C.fst_inl, C.id_comp, C.tensor_id, C.id_comp]
    rw [← C.comp_assoc C.inl, C.comp_assoc (C.tensorHom _ C.fst), ← C.tensor_comp,
        C.fst_inr, C.id_comp, tensor_zero_right, zero_comp, comp_zero, add_zero]
    rw [← C.comp_assoc C.inr, ← C.comp_assoc (distRight C bs X G),
        C.comp_assoc (C.tensorHom _ C.snd), ← C.tensor_comp, C.snd_inl, C.id_comp,
        tensor_zero_right, zero_comp, comp_zero, comp_zero, zero_add]
    rw [← C.comp_assoc C.inr, ← C.comp_assoc (distRight C bs X G),
        C.comp_assoc (C.tensorHom _ C.snd), ← C.tensor_comp, C.snd_inr, C.id_comp,
        C.tensor_id, C.id_comp, C.comp_assoc (distRight C bs X G), ih, C.id_comp, C.biprod_id]

private lemma distRight_tensor_biprodFrom (C : AddMonoidalCat) {α : Type} (L : List α)
    (F : α → C.Obj) {X X' B : C.Obj} (h : C.Hom X X') (f : ∀ a, C.Hom (F a) B) :
    C.comp (C.tensorHom h (biprodFrom C L F B f)) (distRightInv C L X F) =
    biprodFrom C L (fun a => C.tensorObj X (F a)) (C.tensorObj X' B) (fun a => C.tensorHom h (f a)) := by
  induction L with
  | nil => exact comp_zero C _
  | cons a as ih =>
    dsimp only [biprodFrom, distRightInv, finBiprod]
    rw [C.comp_add, C.comp_assoc, C.comp_assoc, C.tensor_add_right]; simp only [C.add_comp]
    rw [← C.tensor_comp, ← C.tensor_comp, C.comp_id,
        ← C.comp_assoc (f a), C.fst_inl, C.comp_id,
        ← C.comp_assoc (biprodFrom C as F B f), C.snd_inl, comp_zero, tensor_zero_right, zero_comp, add_zero]
    rw [← C.tensor_comp, ← C.tensor_comp, C.comp_id,
        ← C.comp_assoc (f a), C.fst_inr, comp_zero, tensor_zero_right, zero_comp, zero_add,
        ← C.comp_assoc (biprodFrom C as F B f), C.snd_inr, C.comp_id,
        C.comp_assoc (C.tensorHom h _), ih]

private lemma distRight_tensor_biprodTo (C : AddMonoidalCat) {α : Type} (M : List α)
    (G : α → C.Obj) {X X' A : C.Obj} (h : C.Hom X X') (g : ∀ b, C.Hom A (G b)) :
    C.comp (distRight C M X' G) (C.tensorHom h (biprodTo C M G A g)) =
    biprodTo C M (fun b => C.tensorObj X' (G b)) (C.tensorObj X A) (fun b => C.tensorHom h (g b)) := by
  induction M with
  | nil => exact zero_comp C _
  | cons b bs ih =>
    dsimp only [biprodTo, distRight, finBiprod]
    rw [C.add_comp, ← C.comp_assoc C.inl, ← C.comp_assoc C.inr, ← C.comp_assoc (distRight C bs X' G)]
    rw [C.tensor_add_right]; simp only [C.comp_add]
    rw [← C.tensor_comp, ← C.tensor_comp, C.id_comp,
        C.comp_assoc C.fst C.inl, C.fst_inl, C.id_comp,
        C.comp_assoc C.fst C.inr, C.fst_inr, zero_comp, tensor_zero_right, comp_zero, add_zero]
    rw [← C.tensor_comp, ← C.tensor_comp, C.id_comp,
        C.comp_assoc C.snd C.inl, C.snd_inl, zero_comp, tensor_zero_right, comp_zero, comp_zero, zero_add,
        C.comp_assoc C.snd C.inr, C.snd_inr, C.id_comp, ih]

private lemma distRight_tensor_biprodMatrix (C : AddMonoidalCat) {α β : Type}
    (L : List α) (M : List β) (F : α → C.Obj) (G : β → C.Obj) {X X' : C.Obj}
    (h : C.Hom X X') (m : ∀ a b, C.Hom (F a) (G b)) :
    C.comp (distRight C M X' G) (C.comp (C.tensorHom h (biprodMatrix C L M F G m)) (distRightInv C L X F)) =
    biprodMatrix C L M (fun a => C.tensorObj X (F a)) (fun b => C.tensorObj X' (G b))
      (fun a b => C.tensorHom h (m a b)) := by
  unfold biprodMatrix
  rw [distRight_tensor_biprodFrom, comp_biprodFrom]
  apply biprodFrom_congr C L
  intro a _
  exact distRight_tensor_biprodTo C M G h (m a)

/-! ### Associator: (X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z) -/

private def assocDeg {C : AddMonoidalCat} (X Y Z : BoundedComplex C) (n : ℤ) :
    C.Hom (totalTensorObj (totalTensor X Y) Z n) (totalTensorObj X (totalTensor Y Z) n) :=
  biprodMatrix C (intRange (X.lo + Y.lo) (X.hi + Y.hi)) (intRange X.lo X.hi)
    (fun s => C.tensorObj (finBiprod C (intRange X.lo X.hi) fun a => C.tensorObj (X.obj a) (Y.obj (s - a))) (Z.obj (n - s)))
    (fun p => C.tensorObj (X.obj p) (finBiprod C (intRange Y.lo Y.hi) fun q => C.tensorObj (Y.obj q) (Z.obj (n - p - q))))
    (fun s p =>
      C.comp (distRightInv C (intRange Y.lo Y.hi) (X.obj p)
        (fun q => C.tensorObj (Y.obj q) (Z.obj (n - p - q))))
        (C.comp (biprodMatrix C (intRange X.lo X.hi) (intRange Y.lo Y.hi)
          (fun a => C.tensorObj (C.tensorObj (X.obj a) (Y.obj (s - a))) (Z.obj (n - s)))
          (fun q => C.tensorObj (X.obj p) (C.tensorObj (Y.obj q) (Z.obj (n - p - q))))
          (fun a q => if h1 : a = p then if h2 : q = s - p then
            C.comp (C.tensorHom (eqHom C X.obj h1)
              (C.tensorHom (eqHom C Y.obj (show s - a = q from h1 ▸ h2.symm))
                (eqHom C Z.obj (show n - s = n - p - q from h2.symm ▸ by omega))))
              (C.assocHom (X.obj a) (Y.obj (s - a)) (Z.obj (n - s)))
          else 0 else 0))
          (distLeft C (intRange X.lo X.hi) (fun a => C.tensorObj (X.obj a) (Y.obj (s - a))) (Z.obj (n - s)))))

private def assocInvDeg {C : AddMonoidalCat} (X Y Z : BoundedComplex C) (n : ℤ) :
    C.Hom (totalTensorObj X (totalTensor Y Z) n) (totalTensorObj (totalTensor X Y) Z n) :=
  biprodMatrix C (intRange X.lo X.hi) (intRange (X.lo + Y.lo) (X.hi + Y.hi))
    (fun p => C.tensorObj (X.obj p) (finBiprod C (intRange Y.lo Y.hi) fun q => C.tensorObj (Y.obj q) (Z.obj (n - p - q))))
    (fun s => C.tensorObj (finBiprod C (intRange X.lo X.hi) fun a => C.tensorObj (X.obj a) (Y.obj (s - a))) (Z.obj (n - s)))
    (fun p s =>
      C.comp (distLeftInv C (intRange X.lo X.hi)
        (fun a => C.tensorObj (X.obj a) (Y.obj (s - a))) (Z.obj (n - s)))
        (C.comp (biprodMatrix C (intRange Y.lo Y.hi) (intRange X.lo X.hi)
          (fun q => C.tensorObj (X.obj p) (C.tensorObj (Y.obj q) (Z.obj (n - p - q))))
          (fun a => C.tensorObj (C.tensorObj (X.obj a) (Y.obj (s - a))) (Z.obj (n - s)))
          (fun q a => if h1 : a = p then if h2 : q = s - p then
            C.comp (C.assocInv (X.obj a) (Y.obj (s - a)) (Z.obj (n - s)))
              (C.tensorHom (eqHom C X.obj h1.symm)
                (C.tensorHom (eqHom C Y.obj (show q = s - a from h1 ▸ h2))
                  (eqHom C Z.obj (show n - p - q = n - s from h2 ▸ by omega))))
          else 0 else 0))
          (distRight C (intRange Y.lo Y.hi) (X.obj p) (fun q => C.tensorObj (Y.obj q) (Z.obj (n - p - q))))))

private lemma assocIso_inv_to {C : AddMonoidalCat} (X Y Z : BoundedComplex C) (n : ℤ) :
    C.comp (assocInvDeg X Y Z n) (assocDeg X Y Z n) = C.id (totalTensorObj (totalTensor X Y) Z n) := by
  dsimp only [assocInvDeg, assocDeg, totalTensorObj, totalTensor]
  rw [biprodMatrix_comp, ← biprodMatrix_id C (intRange (X.lo + Y.lo) (X.hi + Y.hi)) (intRange_nodup _ _)]
  apply biprodMatrix_congr C
  intro s _ t _
  have hndX := intRange_nodup X.lo X.hi
  have hndY := intRange_nodup Y.lo Y.hi
  have hpull : ∀ (L : List ℤ) (m : ℤ → ∀ a b, C.Hom
      (C.tensorObj (C.tensorObj (X.obj a) (Y.obj (s - a))) (Z.obj (n - s)))
      (C.tensorObj (C.tensorObj (X.obj b) (Y.obj (t - b))) (Z.obj (n - t)))),
      listSum (L.map fun p =>
        C.comp (distLeftInv C (intRange X.lo X.hi) (fun a => C.tensorObj (X.obj a) (Y.obj (t - a))) (Z.obj (n - t)))
          (C.comp (biprodMatrix C (intRange X.lo X.hi) (intRange X.lo X.hi) _ _ (m p))
            (distLeft C (intRange X.lo X.hi) (fun a => C.tensorObj (X.obj a) (Y.obj (s - a))) (Z.obj (n - s))))) =
      C.comp (distLeftInv C (intRange X.lo X.hi) (fun a => C.tensorObj (X.obj a) (Y.obj (t - a))) (Z.obj (n - t)))
        (C.comp (biprodMatrix C (intRange X.lo X.hi) (intRange X.lo X.hi) _ _
          (fun a b => listSum (L.map fun p => m p a b)))
          (distLeft C (intRange X.lo X.hi) (fun a => C.tensorObj (X.obj a) (Y.obj (s - a))) (Z.obj (n - s)))) := by
    intro L m
    induction L with
    | nil =>
      simp only [List.map_nil, listSum]
      rw [biprodMatrix_zero, zero_comp, comp_zero]
    | cons p ps ihL =>
      simp only [List.map_cons, listSum]
      rw [ihL, ← C.comp_add, ← C.add_comp, ← biprodMatrix_add]
  have hinner : ∀ p,
      C.comp
        (C.comp (distLeftInv C (intRange X.lo X.hi) (fun a => C.tensorObj (X.obj a) (Y.obj (t - a))) (Z.obj (n - t)))
          (C.comp (biprodMatrix C (intRange Y.lo Y.hi) (intRange X.lo X.hi) _ _
            (fun q b => if h1 : b = p then if h2 : q = t - p then
              C.comp (C.assocInv (X.obj b) (Y.obj (t - b)) (Z.obj (n - t)))
                (C.tensorHom (eqHom C X.obj h1.symm)
                  (C.tensorHom (eqHom C Y.obj (show q = t - b from h1 ▸ h2))
                    (eqHom C Z.obj (show n - p - q = n - t from h2 ▸ by omega))))
            else 0 else 0))
            (distRight C (intRange Y.lo Y.hi) (X.obj p) _)))
        (C.comp (distRightInv C (intRange Y.lo Y.hi) (X.obj p) _)
          (C.comp (biprodMatrix C (intRange X.lo X.hi) (intRange Y.lo Y.hi) _ _
            (fun a q => if h1 : a = p then if h2 : q = s - p then
              C.comp (C.tensorHom (eqHom C X.obj h1)
                (C.tensorHom (eqHom C Y.obj (show s - a = q from h1 ▸ h2.symm))
                  (eqHom C Z.obj (show n - s = n - p - q from h2.symm ▸ by omega))))
                (C.assocHom (X.obj a) (Y.obj (s - a)) (Z.obj (n - s)))
            else 0 else 0))
            (distLeft C (intRange X.lo X.hi) (fun a => C.tensorObj (X.obj a) (Y.obj (s - a))) (Z.obj (n - s))))) =
      C.comp (distLeftInv C (intRange X.lo X.hi) (fun a => C.tensorObj (X.obj a) (Y.obj (t - a))) (Z.obj (n - t)))
        (C.comp (biprodMatrix C (intRange X.lo X.hi) (intRange X.lo X.hi) _ _
          (fun a b => listSum ((intRange Y.lo Y.hi).map fun q =>
            C.comp
              (if h1 : b = p then if h2 : q = t - p then
                C.comp (C.assocInv (X.obj b) (Y.obj (t - b)) (Z.obj (n - t)))
                  (C.tensorHom (eqHom C X.obj h1.symm)
                    (C.tensorHom (eqHom C Y.obj (show q = t - b from h1 ▸ h2))
                      (eqHom C Z.obj (show n - p - q = n - t from h2 ▸ by omega))))
              else 0 else 0)
              (if h1 : a = p then if h2 : q = s - p then
                C.comp (C.tensorHom (eqHom C X.obj h1)
                  (C.tensorHom (eqHom C Y.obj (show s - a = q from h1 ▸ h2.symm))
                    (eqHom C Z.obj (show n - s = n - p - q from h2.symm ▸ by omega))))
                  (C.assocHom (X.obj a) (Y.obj (s - a)) (Z.obj (n - s)))
              else 0 else 0))))
          (distLeft C (intRange X.lo X.hi) (fun a => C.tensorObj (X.obj a) (Y.obj (s - a))) (Z.obj (n - s)))) := by
    intro p
    rw [← C.comp_assoc (distLeftInv C _ _ _)]
    congr 1
    rw [← C.comp_assoc (biprodMatrix C (intRange Y.lo Y.hi) _ _ _ _),
        C.comp_assoc (distRight C _ _ _), distRight_hom_inv, C.id_comp,
        C.comp_assoc (biprodMatrix C (intRange Y.lo Y.hi) _ _ _ _), biprodMatrix_comp]
  rw [listSum_map_congr (intRange X.lo X.hi) _ _ (fun p _ => hinner p), hpull]
  by_cases hts : t = s
  · subst t
    simp only [↓reduceDIte]
    have hmid : biprodMatrix C (intRange X.lo X.hi) (intRange X.lo X.hi)
        (fun a => C.tensorObj (C.tensorObj (X.obj a) (Y.obj (s - a))) (Z.obj (n - s)))
        (fun b => C.tensorObj (C.tensorObj (X.obj b) (Y.obj (s - b))) (Z.obj (n - s)))
        (fun a b => listSum ((intRange X.lo X.hi).map fun p =>
          listSum ((intRange Y.lo Y.hi).map fun q =>
            C.comp
              (if h1 : b = p then if h2 : q = s - p then
                C.comp (C.assocInv (X.obj b) (Y.obj (s - b)) (Z.obj (n - s)))
                  (C.tensorHom (eqHom C X.obj h1.symm)
                    (C.tensorHom (eqHom C Y.obj (show q = s - b from h1 ▸ h2))
                      (eqHom C Z.obj (show n - p - q = n - s from h2 ▸ by omega))))
              else 0 else 0)
              (if h1 : a = p then if h2 : q = s - p then
                C.comp (C.tensorHom (eqHom C X.obj h1)
                  (C.tensorHom (eqHom C Y.obj (show s - a = q from h1 ▸ h2.symm))
                    (eqHom C Z.obj (show n - s = n - p - q from h2.symm ▸ by omega))))
                  (C.assocHom (X.obj a) (Y.obj (s - a)) (Z.obj (n - s)))
              else 0 else 0)))) =
        C.id (finBiprod C (intRange X.lo X.hi) fun a =>
          C.tensorObj (C.tensorObj (X.obj a) (Y.obj (s - a))) (Z.obj (n - s))) := by
      rw [← biprodMatrix_id C (intRange X.lo X.hi) hndX]
      apply biprodMatrix_congr C
      intro a ha b _
      by_cases hba : b = a
      · subst b
        simp only [↓reduceDIte]
        rw [listSum_map_single (intRange X.lo X.hi) hndX a ha _ fun p _ hpa => by
          apply listSum_map_zero (intRange Y.lo Y.hi)
          intro q _
          have hne : a ≠ p := fun h => hpa h.symm
          simp [hne, comp_zero]]
        by_cases hsa : s - a ∈ intRange Y.lo Y.hi
        · rw [listSum_map_single (intRange Y.lo Y.hi) hndY (s - a) hsa _ fun q _ hq => by
            simp [hq, comp_zero]]
          simp only [↓reduceDIte, eqHom_rfl]
          rw [C.comp_assoc, ← C.comp_assoc (C.assocInv _ _ _), ← C.tensor_comp, C.id_comp,
              ← C.tensor_comp, C.id_comp, eqHom_trans, eqHom_rfl, C.tensor_id, C.tensor_id,
              C.comp_id, C.assoc_inv_hom]
        · rw [listSum_map_zero (intRange Y.lo Y.hi) _ fun q hq => by
            have hne : q ≠ s - a := fun h => hsa (h ▸ hq); simp [hne, comp_zero]]
          exact (tensor_id_zero_left C (tensor_id_zero_right C (Y.zero_outside (s - a) (outside_of_not_mem_intRange hsa)))).symm
      · simp only [hba, ↓reduceDIte]
        apply listSum_map_zero (intRange X.lo X.hi)
        intro p _
        apply listSum_map_zero (intRange Y.lo Y.hi)
        intro q _
        by_cases h1 : a = p
        · subst h1; simp [hba, zero_comp]
        · simp [h1, comp_zero]
    rw [hmid, C.id_comp, distLeft_inv_hom]
  · simp only [hts, ↓reduceDIte]
    rw [biprodMatrix_congr C _ _ _ _ _ (fun _ _ => 0) fun a _ b _ => by
      apply listSum_map_zero (intRange X.lo X.hi)
      intro p _
      apply listSum_map_zero (intRange Y.lo Y.hi)
      intro q _
      by_cases h1 : a = p
      · by_cases h2 : q = s - p
        · have h3 : q ≠ t - p := by omega
          by_cases h4 : b = p
          · simp [h4, h3, zero_comp]
          · simp [h4, zero_comp]
        · simp [h1, h2, comp_zero]
      · simp [h1, comp_zero]]
    rw [biprodMatrix_zero, zero_comp, comp_zero]

private lemma assocIso_to_inv {C : AddMonoidalCat} (X Y Z : BoundedComplex C) (n : ℤ) :
    C.comp (assocDeg X Y Z n) (assocInvDeg X Y Z n) = C.id (totalTensorObj X (totalTensor Y Z) n) := by
  dsimp only [assocDeg, assocInvDeg, totalTensorObj, totalTensor]
  rw [biprodMatrix_comp, ← biprodMatrix_id C (intRange X.lo X.hi) (intRange_nodup _ _)]
  apply biprodMatrix_congr C
  intro p hp r _
  have hndX := intRange_nodup X.lo X.hi
  have hndY := intRange_nodup Y.lo Y.hi
  have hndS := intRange_nodup (X.lo + Y.lo) (X.hi + Y.hi)
  have hpull : ∀ (L : List ℤ) (m : ℤ → ∀ q₁ q₂, C.Hom
      (C.tensorObj (X.obj p) (C.tensorObj (Y.obj q₁) (Z.obj (n - p - q₁))))
      (C.tensorObj (X.obj r) (C.tensorObj (Y.obj q₂) (Z.obj (n - r - q₂))))),
      listSum (L.map fun s =>
        C.comp (distRightInv C (intRange Y.lo Y.hi) (X.obj r) (fun q => C.tensorObj (Y.obj q) (Z.obj (n - r - q))))
          (C.comp (biprodMatrix C (intRange Y.lo Y.hi) (intRange Y.lo Y.hi) _ _ (m s))
            (distRight C (intRange Y.lo Y.hi) (X.obj p) (fun q => C.tensorObj (Y.obj q) (Z.obj (n - p - q)))))) =
      C.comp (distRightInv C (intRange Y.lo Y.hi) (X.obj r) (fun q => C.tensorObj (Y.obj q) (Z.obj (n - r - q))))
        (C.comp (biprodMatrix C (intRange Y.lo Y.hi) (intRange Y.lo Y.hi) _ _
          (fun q₁ q₂ => listSum (L.map fun s => m s q₁ q₂)))
          (distRight C (intRange Y.lo Y.hi) (X.obj p) (fun q => C.tensorObj (Y.obj q) (Z.obj (n - p - q))))) := by
    intro L m
    induction L with
    | nil =>
      simp only [List.map_nil, listSum]
      rw [biprodMatrix_zero, zero_comp, comp_zero]
    | cons s ss ihL =>
      simp only [List.map_cons, listSum]
      rw [ihL, ← C.comp_add, ← C.add_comp, ← biprodMatrix_add]
  have hinner : ∀ s,
      C.comp
        (C.comp (distRightInv C (intRange Y.lo Y.hi) (X.obj r) (fun q => C.tensorObj (Y.obj q) (Z.obj (n - r - q))))
          (C.comp (biprodMatrix C (intRange X.lo X.hi) (intRange Y.lo Y.hi) _ _
            (fun a q₂ => if h1 : a = r then if h2 : q₂ = s - r then
              C.comp (C.tensorHom (eqHom C X.obj h1)
                (C.tensorHom (eqHom C Y.obj (show s - a = q₂ from h1 ▸ h2.symm))
                  (eqHom C Z.obj (show n - s = n - r - q₂ from h2.symm ▸ by omega))))
                (C.assocHom (X.obj a) (Y.obj (s - a)) (Z.obj (n - s)))
            else 0 else 0))
            (distLeft C (intRange X.lo X.hi) (fun a => C.tensorObj (X.obj a) (Y.obj (s - a))) (Z.obj (n - s)))))
        (C.comp (distLeftInv C (intRange X.lo X.hi) (fun a => C.tensorObj (X.obj a) (Y.obj (s - a))) (Z.obj (n - s)))
          (C.comp (biprodMatrix C (intRange Y.lo Y.hi) (intRange X.lo X.hi) _ _
            (fun q₁ a => if h1 : a = p then if h2 : q₁ = s - p then
              C.comp (C.assocInv (X.obj a) (Y.obj (s - a)) (Z.obj (n - s)))
                (C.tensorHom (eqHom C X.obj h1.symm)
                  (C.tensorHom (eqHom C Y.obj (show q₁ = s - a from h1 ▸ h2))
                    (eqHom C Z.obj (show n - p - q₁ = n - s from h2 ▸ by omega))))
            else 0 else 0))
            (distRight C (intRange Y.lo Y.hi) (X.obj p) (fun q => C.tensorObj (Y.obj q) (Z.obj (n - p - q)))))) =
      C.comp (distRightInv C (intRange Y.lo Y.hi) (X.obj r) (fun q => C.tensorObj (Y.obj q) (Z.obj (n - r - q))))
        (C.comp (biprodMatrix C (intRange Y.lo Y.hi) (intRange Y.lo Y.hi) _ _
          (fun q₁ q₂ => listSum ((intRange X.lo X.hi).map fun a =>
            C.comp
              (if h1 : a = r then if h2 : q₂ = s - r then
                C.comp (C.tensorHom (eqHom C X.obj h1)
                  (C.tensorHom (eqHom C Y.obj (show s - a = q₂ from h1 ▸ h2.symm))
                    (eqHom C Z.obj (show n - s = n - r - q₂ from h2.symm ▸ by omega))))
                  (C.assocHom (X.obj a) (Y.obj (s - a)) (Z.obj (n - s)))
              else 0 else 0)
              (if h1 : a = p then if h2 : q₁ = s - p then
                C.comp (C.assocInv (X.obj a) (Y.obj (s - a)) (Z.obj (n - s)))
                  (C.tensorHom (eqHom C X.obj h1.symm)
                    (C.tensorHom (eqHom C Y.obj (show q₁ = s - a from h1 ▸ h2))
                      (eqHom C Z.obj (show n - p - q₁ = n - s from h2 ▸ by omega))))
              else 0 else 0))))
          (distRight C (intRange Y.lo Y.hi) (X.obj p) (fun q => C.tensorObj (Y.obj q) (Z.obj (n - p - q))))) := by
    intro s
    rw [← C.comp_assoc (distRightInv C _ _ _)]
    congr 1
    rw [← C.comp_assoc (biprodMatrix C (intRange X.lo X.hi) _ _ _ _),
        C.comp_assoc (distLeft C _ _ _), distLeft_hom_inv, C.id_comp,
        C.comp_assoc (biprodMatrix C (intRange X.lo X.hi) _ _ _ _), biprodMatrix_comp]
  rw [listSum_map_congr (intRange (X.lo + Y.lo) (X.hi + Y.hi)) _ _ (fun s _ => hinner s), hpull]
  by_cases hrp : r = p
  · subst r
    simp only [↓reduceDIte]
    have hmid : biprodMatrix C (intRange Y.lo Y.hi) (intRange Y.lo Y.hi)
        (fun q => C.tensorObj (X.obj p) (C.tensorObj (Y.obj q) (Z.obj (n - p - q))))
        (fun q => C.tensorObj (X.obj p) (C.tensorObj (Y.obj q) (Z.obj (n - p - q))))
        (fun q₁ q₂ => listSum ((intRange (X.lo + Y.lo) (X.hi + Y.hi)).map fun s =>
          listSum ((intRange X.lo X.hi).map fun a =>
            C.comp
              (if h1 : a = p then if h2 : q₂ = s - p then
                C.comp (C.tensorHom (eqHom C X.obj h1)
                  (C.tensorHom (eqHom C Y.obj (show s - a = q₂ from h1 ▸ h2.symm))
                    (eqHom C Z.obj (show n - s = n - p - q₂ from h2.symm ▸ by omega))))
                  (C.assocHom (X.obj a) (Y.obj (s - a)) (Z.obj (n - s)))
              else 0 else 0)
              (if h1 : a = p then if h2 : q₁ = s - p then
                C.comp (C.assocInv (X.obj a) (Y.obj (s - a)) (Z.obj (n - s)))
                  (C.tensorHom (eqHom C X.obj h1.symm)
                    (C.tensorHom (eqHom C Y.obj (show q₁ = s - a from h1 ▸ h2))
                      (eqHom C Z.obj (show n - p - q₁ = n - s from h2 ▸ by omega))))
              else 0 else 0)))) =
        C.id (finBiprod C (intRange Y.lo Y.hi) fun q =>
          C.tensorObj (X.obj p) (C.tensorObj (Y.obj q) (Z.obj (n - p - q)))) := by
      rw [← biprodMatrix_id C (intRange Y.lo Y.hi) hndY]
      apply biprodMatrix_congr C
      intro q₁ hq₁ q₂ _
      by_cases hq : q₂ = q₁
      · subst q₂
        have hs_mem : p + q₁ ∈ intRange (X.lo + Y.lo) (X.hi + Y.hi) := by
          rw [mem_intRange] at hp hq₁ ⊢; omega
        rw [listSum_map_single (intRange (X.lo + Y.lo) (X.hi + Y.hi)) hndS (p + q₁) hs_mem _ fun s _ hs => by
          apply listSum_map_zero (intRange X.lo X.hi)
          intro a _
          by_cases ha : a = p
          · have hne : q₁ ≠ s - p := by omega
            simp [ha, hne, comp_zero]
          · simp [ha, comp_zero]]
        rw [listSum_map_single (intRange X.lo X.hi) hndX p hp _ fun a _ ha => by
          simp [ha, comp_zero]]
        have heq : q₁ = p + q₁ - p := by omega
        simp only [↓reduceDIte, dif_pos heq, eqHom_rfl]
        rw [C.comp_assoc, ← C.comp_assoc (C.tensorHom _ _), C.assoc_hom_inv, C.comp_id,
            ← C.tensor_comp, C.id_comp, ← C.tensor_comp, eqHom_trans, eqHom_trans,
            eqHom_rfl, eqHom_rfl, C.tensor_id, C.tensor_id]
      · simp only [hq, ↓reduceDIte]
        apply listSum_map_zero (intRange (X.lo + Y.lo) (X.hi + Y.hi))
        intro s _
        apply listSum_map_zero (intRange X.lo X.hi)
        intro a _
        by_cases ha : a = p
        · by_cases h1 : q₁ = s - p
          · have h2 : q₂ ≠ s - p := by omega
            simp [ha, h2, zero_comp]
          · simp [ha, h1, comp_zero]
        · simp [ha, comp_zero]
    rw [hmid, C.id_comp, distRight_inv_hom]
  · simp only [hrp, ↓reduceDIte]
    rw [biprodMatrix_congr C _ _ _ _ _ (fun _ _ => 0) fun q₁ _ q₂ _ => by
      apply listSum_map_zero (intRange (X.lo + Y.lo) (X.hi + Y.hi))
      intro s _
      apply listSum_map_zero (intRange X.lo X.hi)
      intro a _
      by_cases ha : a = p
      · subst ha
        have hne : a ≠ r := fun h => hrp h.symm
        simp [hne, zero_comp]
      · simp [ha, comp_zero]]
    rw [biprodMatrix_zero, zero_comp, comp_zero]

private lemma assocDeg_comm {C : AddMonoidalCat} (X Y Z : BoundedComplex C) (n : ℤ) :
    C.comp (totalTensorDiff X (totalTensor Y Z) n) (assocDeg X Y Z n) =
    C.comp (assocDeg X Y Z (n + 1)) (totalTensorDiff (totalTensor X Y) Z n) := by
  change C.comp
    (biprodMatrix C (intRange X.lo X.hi) (intRange X.lo X.hi)
      (fun p => C.tensorObj (X.obj p) (finBiprod C (intRange Y.lo Y.hi) fun q => C.tensorObj (Y.obj q) (Z.obj (n - p - q))))
      (fun q => C.tensorObj (X.obj q) (finBiprod C (intRange Y.lo Y.hi) fun q' => C.tensorObj (Y.obj q') (Z.obj (n + 1 - q - q'))))
      (fun p q => totalTensorDiffEntry X (totalTensor Y Z) n p q))
    (biprodMatrix C (intRange (X.lo + Y.lo) (X.hi + Y.hi)) (intRange X.lo X.hi) _ _ _) =
    C.comp
    (biprodMatrix C (intRange (X.lo + Y.lo) (X.hi + Y.hi)) (intRange X.lo X.hi) _ _ _)
    (biprodMatrix C (intRange (X.lo + Y.lo) (X.hi + Y.hi)) (intRange (X.lo + Y.lo) (X.hi + Y.hi))
      (fun s => C.tensorObj (finBiprod C (intRange X.lo X.hi) fun a => C.tensorObj (X.obj a) (Y.obj (s - a))) (Z.obj (n - s)))
      (fun s => C.tensorObj (finBiprod C (intRange X.lo X.hi) fun a => C.tensorObj (X.obj a) (Y.obj (s - a))) (Z.obj (n + 1 - s)))
      (fun s t => totalTensorDiffEntry (totalTensor X Y) Z n s t))
  refine (biprodMatrix_comp C _ _ _ _ _ _ _ _).trans (Eq.trans ?_ (biprodMatrix_comp C _ _ _ _ _ _ _ _).symm)
  apply biprodMatrix_congr C
  intro s hs r hr
  have hndX := intRange_nodup X.lo X.hi
  have hndY := intRange_nodup Y.lo Y.hi
  have hndS := intRange_nodup (X.lo + Y.lo) (X.hi + Y.hi)
  have hpull : ∀ (L : List ℤ) (m : ℤ → ∀ a q, C.Hom
      (C.tensorObj (C.tensorObj (X.obj a) (Y.obj (s - a))) (Z.obj (n - s)))
      (C.tensorObj (X.obj r) (C.tensorObj (Y.obj q) (Z.obj (n + 1 - r - q))))),
      listSum (L.map fun p =>
        C.comp (distRightInv C (intRange Y.lo Y.hi) (X.obj r) (fun q => C.tensorObj (Y.obj q) (Z.obj (n + 1 - r - q))))
          (C.comp (biprodMatrix C (intRange X.lo X.hi) (intRange Y.lo Y.hi) _ _ (m p))
            (distLeft C (intRange X.lo X.hi) (fun a => C.tensorObj (X.obj a) (Y.obj (s - a))) (Z.obj (n - s))))) =
      C.comp (distRightInv C (intRange Y.lo Y.hi) (X.obj r) (fun q => C.tensorObj (Y.obj q) (Z.obj (n + 1 - r - q))))
        (C.comp (biprodMatrix C (intRange X.lo X.hi) (intRange Y.lo Y.hi) _ _
          (fun a q => listSum (L.map fun p => m p a q)))
          (distLeft C (intRange X.lo X.hi) (fun a => C.tensorObj (X.obj a) (Y.obj (s - a))) (Z.obj (n - s)))) := by
    intro L m
    induction L with
    | nil =>
      simp only [List.map_nil, listSum]
      rw [biprodMatrix_zero, zero_comp, comp_zero]
    | cons p ps ihL =>
      simp only [List.map_cons, listSum]
      rw [ihL, ← C.comp_add, ← C.add_comp, ← biprodMatrix_add]
  have hLHS_inner : ∀ p,
      C.comp (totalTensorDiffEntry X (totalTensor Y Z) n p r)
        (C.comp (distRightInv C (intRange Y.lo Y.hi) (X.obj p) (fun q => C.tensorObj (Y.obj q) (Z.obj (n - p - q))))
          (C.comp (biprodMatrix C (intRange X.lo X.hi) (intRange Y.lo Y.hi) _ _
            (fun a q => if h1 : a = p then if h2 : q = s - p then
              C.comp (C.tensorHom (eqHom C X.obj h1)
                (C.tensorHom (eqHom C Y.obj (show s - a = q from h1 ▸ h2.symm))
                  (eqHom C Z.obj (show n - s = n - p - q from h2.symm ▸ by omega))))
                (C.assocHom (X.obj a) (Y.obj (s - a)) (Z.obj (n - s)))
            else 0 else 0))
            (distLeft C (intRange X.lo X.hi) (fun a => C.tensorObj (X.obj a) (Y.obj (s - a))) (Z.obj (n - s))))) =
      C.comp (distRightInv C (intRange Y.lo Y.hi) (X.obj r) (fun q => C.tensorObj (Y.obj q) (Z.obj (n + 1 - r - q))))
        (C.comp (biprodMatrix C (intRange X.lo X.hi) (intRange Y.lo Y.hi) _ _
          (fun a q =>
            if hpr : r = p then
              if hap : a = p then
                if hqs : q = s - p then
                  signSmul s
                    (C.comp (C.tensorHom (eqHom C X.obj (hap.trans hpr.symm))
                      (C.tensorHom (eqHom C Y.obj (show s - a = q from hap ▸ hqs.symm))
                        (C.comp (eqHom C Z.obj (show n - s + 1 = n + 1 - r - q from hpr ▸ hqs ▸ by omega)) (Z.d (n - s)))))
                      (C.assocHom (X.obj a) (Y.obj (s - a)) (Z.obj (n - s))))
                else if hqs1 : q = s - p + 1 then
                  if s - p ∈ intRange Y.lo Y.hi then
                    signSmul p
                      (C.comp (C.tensorHom (eqHom C X.obj (hap.trans hpr.symm))
                        (C.tensorHom (C.comp (eqHom C Y.obj (show s - a + 1 = q from hap ▸ hqs1.symm)) (Y.d (s - a)))
                          (eqHom C Z.obj (show n - s = n + 1 - r - q from hpr ▸ hqs1 ▸ by omega))))
                        (C.assocHom (X.obj a) (Y.obj (s - a)) (Z.obj (n - s))))
                  else 0
                else 0
              else 0
            else if hpr1 : r = p + 1 then
              if hap : a = p then
                if hqs : q = s - p then
                  C.comp (C.tensorHom (C.comp (eqHom C X.obj (show a + 1 = r from hap ▸ hpr1.symm)) (X.d a))
                    (C.tensorHom (eqHom C Y.obj (show s - a = q from hap ▸ hqs.symm))
                      (eqHom C Z.obj (show n - s = n + 1 - r - q from hpr1 ▸ hqs ▸ by omega))))
                    (C.assocHom (X.obj a) (Y.obj (s - a)) (Z.obj (n - s)))
                else 0
              else 0
            else 0))
          (distLeft C (intRange X.lo X.hi) (fun a => C.tensorObj (X.obj a) (Y.obj (s - a))) (Z.obj (n - s)))) := by
    intro p
    unfold totalTensorDiffEntry
    by_cases hpr : r = p
    · subst p
      simp only [↓reduceDIte, eqHom_rfl]
      have hcomm_d : ∀ (m : ℤ) (hm : n - r + 1 = m),
          C.comp (distRight C (intRange Y.lo Y.hi) (X.obj r) (fun q => C.tensorObj (Y.obj q) (Z.obj (m - q))))
            (C.comp (C.tensorHom (C.id (X.obj r))
              (C.comp (eqHom C (totalTensorObj Y Z) hm) (signSmul r (totalTensorDiff Y Z (n - r)))))
              (distRightInv C (intRange Y.lo Y.hi) (X.obj r) (fun q => C.tensorObj (Y.obj q) (Z.obj (n - r - q))))) =
          biprodMatrix C (intRange Y.lo Y.hi) (intRange Y.lo Y.hi)
            (fun q₁ => C.tensorObj (X.obj r) (C.tensorObj (Y.obj q₁) (Z.obj (n - r - q₁))))
            (fun q₂ => C.tensorObj (X.obj r) (C.tensorObj (Y.obj q₂) (Z.obj (m - q₂))))
            (fun q₁ q₂ => signSmul r (C.tensorHom (C.id (X.obj r))
              (if h1 : q₂ = q₁ then
                C.tensorHom (eqHom C Y.obj h1.symm)
                  (C.comp (eqHom C Z.obj (show n - r - q₁ + 1 = m - q₂ from hm ▸ h1.symm ▸ by omega))
                    (signSmul q₁ (Z.d (n - r - q₁))))
              else if h2 : q₂ = q₁ + 1 then
                C.tensorHom (C.comp (eqHom C Y.obj h2.symm) (Y.d q₁))
                  (eqHom C Z.obj (show n - r - q₁ = m - q₂ from hm ▸ h2.symm ▸ by omega))
              else 0))) := by
        intro m hm
        subst hm
        rw [eqHom_rfl]
        dsimp only [totalTensorDiff, totalTensorObj]
        rw [C.id_comp]
        change C.comp (distRight C (intRange Y.lo Y.hi) (X.obj r) _)
          (C.comp (C.tensorHom (C.id (X.obj r)) (signSmul r (biprodMatrix C (intRange Y.lo Y.hi) (intRange Y.lo Y.hi)
            (fun q => C.tensorObj (Y.obj q) (Z.obj (n - r - q)))
            (fun q => C.tensorObj (Y.obj q) (Z.obj (n - r + 1 - q)))
            (totalTensorDiffEntry Y Z (n - r)))))
            (distRightInv C (intRange Y.lo Y.hi) (X.obj r) _)) = _
        rw [signSmul_tensor_right, signSmul_comp_left, signSmul_comp_right, distRight_tensor_biprodMatrix]
        unfold signSmul
        split
        · apply biprodMatrix_congr C; intro q₁ _ q₂ _; unfold totalTensorDiffEntry; rfl
        · rw [← biprodMatrix_neg]
          apply biprodMatrix_congr C; intro q₁ _ q₂ _; unfold totalTensorDiffEntry; rfl
      dsimp only [totalTensor]
      refine (C.id_comp _).symm.trans ?_
      refine (congrArg (fun f => C.comp f _) (distRight_inv_hom C (intRange Y.lo Y.hi) (X.obj r) _).symm).trans ?_
      refine (C.comp_assoc _ _ _).symm.trans ?_
      congr 1
      refine (congrArg (C.comp (distRight C _ _ _)) (C.comp_assoc _ _ _)).trans ?_
      refine (C.comp_assoc _ _ _).trans ?_
      refine (congrArg (fun f => C.comp f _) (hcomm_d (n + 1 - r) (by omega))).trans ?_
      rw [C.comp_assoc (biprodMatrix C _ _ _ _ _), biprodMatrix_comp]
      congr 1
      apply biprodMatrix_congr C
      intro a _ q _
      by_cases har : a = r
      · subst har
        by_cases hqs : q = s - a
        · subst hqs
          by_cases hmem : s - a ∈ intRange Y.lo Y.hi
          · rw [listSum_map_single (intRange Y.lo Y.hi) hndY (s - a) hmem _ fun q₁ _ hq₁ => by
              simp [hq₁, comp_zero]]
            simp only [↓reduceDIte, eqHom_rfl]
            rw [signSmul_comp_left, C.comp_assoc, ← C.tensor_comp, C.id_comp, ← C.tensor_comp, C.id_comp]
            rw [signSmul_comp_right, signSmul_comp_left, signSmul_tensor_right,
                signSmul_tensor_right, signSmul_comp_left]
            have hz : C.comp (eqHom C Z.obj (show n - a - (s - a) + 1 = n + 1 - a - (s - a) by omega))
                (C.comp (Z.d (n - a - (s - a))) (eqHom C Z.obj (show n - s = n - a - (s - a) by omega))) =
                C.comp (eqHom C Z.obj (show n - s + 1 = n + 1 - a - (s - a) by omega)) (Z.d (n - s)) := by
              have h1 : n - s = n - a - (s - a) := by omega
              rw [← eqHom_comp_d C Z h1, C.comp_assoc, eqHom_trans]
            rw [← C.comp_assoc (eqHom C Z.obj _), hz]
            unfold signSmul
            by_cases ha2 : a % 2 = 0 <;> by_cases hs2 : s % 2 = 0
            · have : (s - a) % 2 = 0 := by omega
              simp [ha2, hs2, this]
            · have : (s - a) % 2 ≠ 0 := by omega
              simp [ha2, hs2, this]
            · have : (s - a) % 2 ≠ 0 := by omega
              simp [ha2, hs2, this]
            · have : (s - a) % 2 = 0 := by omega
              simp [ha2, hs2, this]
          · rw [listSum_map_zero (intRange Y.lo Y.hi) _ fun q₁ hq₁ => by
              have hne : q₁ ≠ s - a := fun h => hmem (h ▸ hq₁)
              simp [hne, comp_zero]]
            simp only [↓reduceDIte, eqHom_rfl]
            rw [zero_of_id_zero_right C (tensor_id_zero_right C (tensor_id_zero_left C
              (Y.zero_outside (s - a) (outside_of_not_mem_intRange hmem))))
              (C.assocHom (X.obj a) (Y.obj (s - a)) (Z.obj (n - s))), comp_zero, signSmul_zero]
        · by_cases hqs1 : q = s - a + 1
          · subst hqs1
            simp only [↓reduceDIte, hqs]
            by_cases hmem : s - a ∈ intRange Y.lo Y.hi
            · simp only [hmem, ↓reduceIte]
              rw [listSum_map_single (intRange Y.lo Y.hi) hndY (s - a) hmem _ fun q₁ _ hq₁ => by
                simp [hq₁, comp_zero]]
              have hne : s - a + 1 ≠ s - a := by omega
              simp only [↓reduceDIte, hne, eqHom_rfl, C.id_comp]
              rw [signSmul_comp_left, C.comp_assoc, ← C.tensor_comp, C.id_comp, ← C.tensor_comp,
                  C.comp_id, eqHom_trans]
            · simp only [hmem, ↓reduceIte]
              apply listSum_map_zero (intRange Y.lo Y.hi)
              intro q₁ hq₁
              have hne : q₁ ≠ s - a := fun h => hmem (h ▸ hq₁)
              simp [hne, comp_zero]
          · simp only [↓reduceDIte, hqs, hqs1]
            apply listSum_map_zero (intRange Y.lo Y.hi)
            intro q₁ _
            by_cases hq₁ : q₁ = s - a
            · subst hq₁; simp [hqs, hqs1, tensor_zero_right, signSmul_zero, zero_comp]
            · simp [hq₁, comp_zero]
      · simp only [har, ↓reduceDIte]
        apply listSum_map_zero (intRange Y.lo Y.hi)
        intro q₁ _; simp [comp_zero]
    · by_cases hpr1 : r = p + 1
      · subst hpr1
        simp only [↓reduceDIte, hpr, eqHom_rfl, C.id_comp]
        have hcomm_d : ∀ (m : ℤ) (hm : n - p = m),
            C.comp (distRight C (intRange Y.lo Y.hi) (X.obj (p + 1)) (fun q => C.tensorObj (Y.obj q) (Z.obj (m - q))))
              (C.comp (C.tensorHom (X.d p) (eqHom C (totalTensorObj Y Z) hm))
                (distRightInv C (intRange Y.lo Y.hi) (X.obj p) (fun q => C.tensorObj (Y.obj q) (Z.obj (n - p - q))))) =
            biprodMatrix C (intRange Y.lo Y.hi) (intRange Y.lo Y.hi)
              (fun q₁ => C.tensorObj (X.obj p) (C.tensorObj (Y.obj q₁) (Z.obj (n - p - q₁))))
              (fun q₂ => C.tensorObj (X.obj (p + 1)) (C.tensorObj (Y.obj q₂) (Z.obj (m - q₂))))
              (fun q₁ q₂ => if h : q₂ = q₁ then
                C.tensorHom (X.d p) (C.tensorHom (eqHom C Y.obj h.symm)
                  (eqHom C Z.obj (show n - p - q₁ = m - q₂ from hm ▸ h.symm ▸ rfl)))
              else 0) := by
          intro m hm
          subst hm
          rw [eqHom_rfl]
          dsimp only [totalTensorObj]
          rw [← biprodMatrix_id C (intRange Y.lo Y.hi) hndY, distRight_tensor_biprodMatrix]
          apply biprodMatrix_congr C
          intro q₁ _ q₂ _
          by_cases hq : q₂ = q₁
          · subst q₂; simp [eqHom_rfl, C.tensor_id]
          · simp [hq, tensor_zero_right]
        dsimp only [totalTensor]
        refine (C.id_comp _).symm.trans ?_
        refine (congrArg (fun f => C.comp f _) (distRight_inv_hom C (intRange Y.lo Y.hi) (X.obj (p + 1)) _).symm).trans ?_
        refine (C.comp_assoc _ _ _).symm.trans ?_
        congr 1
        refine (congrArg (C.comp (distRight C _ _ _)) (C.comp_assoc _ _ _)).trans ?_
        refine (C.comp_assoc _ _ _).trans ?_
        refine (congrArg (fun f => C.comp f _) (hcomm_d (n + 1 - (p + 1)) (by omega))).trans ?_
        rw [C.comp_assoc (biprodMatrix C _ _ _ _ _), biprodMatrix_comp]
        congr 1
        apply biprodMatrix_congr C
        intro a _ q _
        by_cases hap : a = p
        · subst hap
          by_cases hqs : q = s - a
          · subst hqs
            by_cases hmem : s - a ∈ intRange Y.lo Y.hi
            · rw [listSum_map_single (intRange Y.lo Y.hi) hndY (s - a) hmem _ fun q₁ _ hq₁ => by
                simp [hq₁, comp_zero]]
              simp only [↓reduceDIte, eqHom_rfl, C.id_comp]
              rw [C.comp_assoc, ← C.tensor_comp, C.comp_id, ← C.tensor_comp, C.id_comp, eqHom_trans]
            · rw [listSum_map_zero (intRange Y.lo Y.hi) _ fun q₁ hq₁ => by
                have hne : q₁ ≠ s - a := fun h => hmem (h ▸ hq₁)
                simp [hne, comp_zero]]
              simp only [↓reduceDIte, eqHom_rfl]
              rw [zero_of_id_zero_right C (tensor_id_zero_right C (tensor_id_zero_left C
                (Y.zero_outside (s - a) (outside_of_not_mem_intRange hmem))))
                (C.assocHom (X.obj a) (Y.obj (s - a)) (Z.obj (n - s))), comp_zero]
          · simp only [↓reduceDIte, hqs]
            apply listSum_map_zero (intRange Y.lo Y.hi)
            intro q₁ _
            by_cases hq₁ : q₁ = s - a
            · subst hq₁; simp [hqs, zero_comp]
            · simp [hq₁, comp_zero]
        · simp only [hap, ↓reduceDIte]
          apply listSum_map_zero (intRange Y.lo Y.hi)
          intro q₁ _; simp [comp_zero]
      · simp only [hpr, hpr1, ↓reduceDIte, zero_comp, biprodMatrix_zero, comp_zero]; rfl
  have hRHS_inner : ∀ t,
      C.comp
        (C.comp (distRightInv C (intRange Y.lo Y.hi) (X.obj r) (fun q => C.tensorObj (Y.obj q) (Z.obj (n + 1 - r - q))))
          (C.comp (biprodMatrix C (intRange X.lo X.hi) (intRange Y.lo Y.hi) _ _
            (fun a q => if h1 : a = r then if h2 : q = t - r then
              C.comp (C.tensorHom (eqHom C X.obj h1)
                (C.tensorHom (eqHom C Y.obj (show t - a = q from h1 ▸ h2.symm))
                  (eqHom C Z.obj (show n + 1 - t = n + 1 - r - q from h2.symm ▸ by omega))))
                (C.assocHom (X.obj a) (Y.obj (t - a)) (Z.obj (n + 1 - t)))
            else 0 else 0))
            (distLeft C (intRange X.lo X.hi) (fun a => C.tensorObj (X.obj a) (Y.obj (t - a))) (Z.obj (n + 1 - t)))))
        (totalTensorDiffEntry (totalTensor X Y) Z n s t) =
      C.comp (distRightInv C (intRange Y.lo Y.hi) (X.obj r) (fun q => C.tensorObj (Y.obj q) (Z.obj (n + 1 - r - q))))
        (C.comp (biprodMatrix C (intRange X.lo X.hi) (intRange Y.lo Y.hi) _ _
          (fun a q =>
            if hts : t = s then
              if har : a = r then
                if hqs : q = s - r then
                  signSmul s
                    (C.comp (C.tensorHom (eqHom C X.obj har)
                      (C.tensorHom (eqHom C Y.obj (show s - a = q from har ▸ hqs.symm))
                        (C.comp (eqHom C Z.obj (show n - s + 1 = n + 1 - r - q from hqs ▸ by omega)) (Z.d (n - s)))))
                      (C.assocHom (X.obj a) (Y.obj (s - a)) (Z.obj (n - s))))
                else 0
              else 0
            else if hts1 : t = s + 1 then
              if har : a = r then
                if hqs1 : q = s - r + 1 then
                  signSmul r
                    (C.comp (C.tensorHom (eqHom C X.obj har)
                      (C.tensorHom (C.comp (eqHom C Y.obj (show s - a + 1 = q from har ▸ hqs1.symm)) (Y.d (s - a)))
                        (eqHom C Z.obj (show n - s = n + 1 - r - q from hqs1 ▸ by omega))))
                      (C.assocHom (X.obj a) (Y.obj (s - a)) (Z.obj (n - s))))
                else 0
              else if har1 : a + 1 = r then
                if hqs : q = s - a then
                  C.comp (C.tensorHom (C.comp (eqHom C X.obj har1) (X.d a))
                    (C.tensorHom (eqHom C Y.obj (show s - a = q from hqs.symm))
                      (eqHom C Z.obj (show n - s = n + 1 - r - q from har1 ▸ hqs ▸ by omega))))
                    (C.assocHom (X.obj a) (Y.obj (s - a)) (Z.obj (n - s)))
                else 0
              else 0
            else 0))
          (distLeft C (intRange X.lo X.hi) (fun a => C.tensorObj (X.obj a) (Y.obj (s - a))) (Z.obj (n - s)))) := by
    intro t
    unfold totalTensorDiffEntry
    by_cases hts : t = s
    · subst t
      simp only [↓reduceDIte, eqHom_rfl]
      dsimp only [totalTensor, totalTensorObj]
      rw [← C.comp_assoc (distRightInv C _ _ _)]
      congr 1
      rw [← C.comp_id (C.comp (C.comp (biprodMatrix C _ _ _ _ _) _) _),
          ← distLeft_inv_hom C (intRange X.lo X.hi) (fun a => C.tensorObj (X.obj a) (Y.obj (s - a))) (Z.obj (n - s)),
          C.comp_assoc]
      congr 1
      refine (C.comp_assoc (C.comp (biprodMatrix C _ _ _ _ _) _) _ _).symm.trans ?_
      refine (C.comp_assoc (biprodMatrix C _ _ _ _ _) _ _).symm.trans ?_
      have hDL := distLeft_tensor_biprodMatrix C (intRange X.lo X.hi) (intRange X.lo X.hi)
        (fun a => C.tensorObj (X.obj a) (Y.obj (s - a)))
        (fun b => C.tensorObj (X.obj b) (Y.obj (s - b)))
        (fun a b => if h : b = a then h ▸ C.id (C.tensorObj (X.obj a) (Y.obj (s - a))) else 0)
        (C.comp (eqHom C Z.obj (show n - s + 1 = n + 1 - s by omega)) (signSmul s (Z.d (n - s))))
      rw [biprodMatrix_id C (intRange X.lo X.hi) hndX (fun a => C.tensorObj (X.obj a) (Y.obj (s - a)))] at hDL
      refine (congrArg (C.comp (biprodMatrix C _ _ _ _ _)) hDL).trans ?_
      refine (biprodMatrix_comp C _ _ _ _ _ _ _ _).trans ?_
      apply biprodMatrix_congr C
      intro a ha q _
      by_cases har : a = r
      · subst har
        by_cases hqs : q = s - a
        · subst hqs
          rw [listSum_map_single (intRange X.lo X.hi) hndX a ha _ fun b _ hb => by
            simp [hb, tensor_zero_left, comp_zero]]
          simp only [↓reduceDIte, eqHom_rfl]
          rw [signSmul_comp_right, signSmul_tensor_right, signSmul_comp_right]
          congr 1
          rw [← C.comp_assoc, ← C.tensor_id (X.obj a) (Y.obj (s - a)), C.assoc_nat,
              C.comp_assoc, ← C.tensor_comp, C.id_comp, ← C.tensor_comp, C.id_comp,
              C.comp_assoc, eqHom_trans]
        · simp only [↓reduceDIte, hqs]
          apply listSum_map_zero (intRange X.lo X.hi)
          intro b _
          by_cases hb : b = a
          · subst hb; simp [zero_comp]
          · simp [hb, tensor_zero_left, comp_zero]
      · simp only [har, ↓reduceDIte]
        apply listSum_map_zero (intRange X.lo X.hi)
        intro b _
        by_cases hb : b = r
        · subst b
          have hne : r ≠ a := fun h => har h.symm
          simp only [hne, ↓reduceDIte, tensor_zero_left, comp_zero]
        · simp [hb, zero_comp]
    · by_cases hts1 : t = s + 1
      · subst hts1
        simp only [↓reduceDIte, hts, eqHom_rfl, C.id_comp]
        dsimp only [totalTensor, totalTensorObj, totalTensorDiff]
        rw [← C.comp_assoc (distRightInv C _ _ _)]
        congr 1
        rw [← C.comp_id (C.comp (C.comp (biprodMatrix C _ _ _ _ _) _) _),
            ← distLeft_inv_hom C (intRange X.lo X.hi) (fun a => C.tensorObj (X.obj a) (Y.obj (s - a))) (Z.obj (n - s)),
            C.comp_assoc]
        congr 1
        refine (C.comp_assoc (C.comp (biprodMatrix C _ _ _ _ _) _) _ _).symm.trans ?_
        refine (C.comp_assoc (biprodMatrix C _ _ _ _ _) _ _).symm.trans ?_
        have hDL := distLeft_tensor_biprodMatrix C (intRange X.lo X.hi) (intRange X.lo X.hi)
          (fun a => C.tensorObj (X.obj a) (Y.obj (s - a)))
          (fun b => C.tensorObj (X.obj b) (Y.obj (s + 1 - b)))
          (totalTensorDiffEntry X Y s)
          (eqHom C Z.obj (show n - s = n + 1 - (s + 1) by omega))
        refine (congrArg (C.comp (biprodMatrix C _ _ _ _ _)) hDL).trans ?_
        refine (biprodMatrix_comp C _ _ _ _ _ _ _ _).trans ?_
        apply biprodMatrix_congr C
        intro a _ q _
        rw [listSum_map_single (intRange X.lo X.hi) hndX r hr _ fun b _ hb => by
          simp [hb, zero_comp]]
        by_cases har : a = r
        · subst har
          by_cases hqs1 : q = s - a + 1
          · have hqs' : q = s + 1 - a := by omega
            simp only [↓reduceDIte, hqs1, eqHom_rfl]
            unfold totalTensorDiffEntry
            simp only [↓reduceDIte, eqHom_rfl]
            rw [signSmul_comp_right, signSmul_tensor_right, signSmul_tensor_left,
                signSmul_comp_right]
            congr 1
            have hdif : s - a + 1 = s + 1 - a := by omega
            rw [dif_pos hdif, ← C.comp_assoc, C.assoc_nat, C.comp_assoc, ← C.tensor_comp, C.id_comp,
                ← C.tensor_comp, C.comp_assoc, eqHom_trans, eqHom_trans]
          · have hqs' : q ≠ s + 1 - a := by omega
            simp [hqs1, hqs', zero_comp]
        · by_cases har1 : a + 1 = r
          · subst har1
            by_cases hqs : q = s - a
            · have hqs' : q = s + 1 - (a + 1) := by omega
              simp only [↓reduceDIte, har, hqs, eqHom_rfl]
              unfold totalTensorDiffEntry
              have hne : a + 1 ≠ a := by omega
              simp only [↓reduceDIte, hne, eqHom_rfl, C.id_comp]
              have hdif : s - a = s + 1 - (a + 1) := by omega
              rw [dif_pos hdif, ← C.comp_assoc, C.assoc_nat, C.comp_assoc, ← C.tensor_comp, C.id_comp,
                  ← C.tensor_comp, eqHom_trans, eqHom_trans]
            · have hqs' : q ≠ s + 1 - (a + 1) := by omega
              simp [har, hqs, hqs', zero_comp]
          · simp only [har, har1, ↓reduceDIte]
            unfold totalTensorDiffEntry
            have h1 : r ≠ a := fun h => har h.symm
            have h2 : r ≠ a + 1 := fun h => har1 h.symm
            simp [h1, h2, tensor_zero_left, comp_zero]
      · simp only [hts, hts1, ↓reduceDIte, biprodMatrix_zero, zero_comp, comp_zero]; exact comp_zero C _
  refine (listSum_map_congr (intRange X.lo X.hi) _ _ (fun p _ => hLHS_inner p)).trans ?_
  refine Eq.trans ?_ (listSum_map_congr (intRange (X.lo + Y.lo) (X.hi + Y.hi)) _ _ (fun t _ => hRHS_inner t)).symm
  refine (hpull _ _).trans ?_
  refine Eq.trans ?_ (hpull _ _).symm
  congr 2
  apply biprodMatrix_congr C
  intro a ha q hq
  by_cases har : a = r
  · subst har
    rw [listSum_map_single (intRange X.lo X.hi) hndX a ha _ fun p _ hp => by
      have hne : a ≠ p := fun h => hp h.symm
      by_cases h1 : a = p
      · exact (hne h1).elim
      · by_cases h2 : a = p + 1
        · rw [dif_neg h1, dif_pos h2, dif_neg h1]
        · rw [dif_neg h1, dif_neg h2]]
    by_cases hqs : q = s - a
    · subst hqs
      rw [listSum_map_single (intRange (X.lo + Y.lo) (X.hi + Y.hi)) hndS s hs _ fun t _ ht => by
        have hne : s - a ≠ s - a + 1 := by omega
        simp [ht, hne]]
      simp only [↓reduceDIte]
    · by_cases hqs1 : q = s - a + 1
      · subst hqs1
        by_cases hs1 : s + 1 ∈ intRange (X.lo + Y.lo) (X.hi + Y.hi)
        · rw [listSum_map_single (intRange (X.lo + Y.lo) (X.hi + Y.hi)) hndS (s + 1) hs1 _ fun t _ ht => by
            by_cases hts : t = s
            · simp [hts, hqs]
            · simp [hts, ht]]
          have hne : s + 1 ≠ s := by omega
          simp only [↓reduceDIte, hqs, hne]
          by_cases hmem : s - a ∈ intRange Y.lo Y.hi
          · simp [hmem]
          · simp only [hmem, ↓reduceIte]
            symm
            rw [zero_of_id_zero_right C (tensor_id_zero_right C (tensor_id_zero_left C
              (Y.zero_outside (s - a) (outside_of_not_mem_intRange hmem))))
              (C.assocHom (X.obj a) (Y.obj (s - a)) (Z.obj (n - s))), comp_zero, signSmul_zero]
        · rw [listSum_map_zero (intRange (X.lo + Y.lo) (X.hi + Y.hi)) _ fun t ht => by
            have hne : t ≠ s + 1 := fun h => hs1 (h ▸ ht)
            by_cases hts : t = s
            · simp [hts, hqs]
            · simp [hts, hne]]
          simp only [↓reduceDIte, hqs]
          have hmem_false : s - a ∉ intRange Y.lo Y.hi := by
            intro hmem
            rw [mem_intRange] at ha hq hmem
            exact hs1 (mem_intRange.mpr (by omega))
          simp [hmem_false]
      · simp only [↓reduceDIte, hqs, hqs1]
        symm
        apply listSum_map_zero (intRange (X.lo + Y.lo) (X.hi + Y.hi))
        intro t _
        by_cases hts : t = s
        · subst hts; rw [dif_pos rfl]
        · by_cases hts1 : t = s + 1
          · subst hts1; rw [dif_neg hts, dif_pos rfl]
          · rw [dif_neg hts, dif_neg hts1]
  · by_cases har1 : a + 1 = r
    · subst har1
      rw [listSum_map_single (intRange X.lo X.hi) hndX a ha _ fun p _ hp => by
        have hne : a ≠ p := fun h => hp h.symm
        split <;> simp [hne]]
      have hne : a + 1 ≠ a := by omega
      by_cases hqs : q = s - a
      · subst hqs
        have hs1 : s + 1 ∈ intRange (X.lo + Y.lo) (X.hi + Y.hi) := by
          rw [mem_intRange] at hr hq ⊢; omega
        rw [listSum_map_single (intRange (X.lo + Y.lo) (X.hi + Y.hi)) hndS (s + 1) hs1 _ fun t _ ht => by
          by_cases hts : t = s
          · simp [hts, har]
          · simp [hts, ht]]
        have hts : s + 1 ≠ s := by omega
        simp only [↓reduceDIte, hne, har, hts]
      · simp only [↓reduceDIte, hne, hqs]
        symm
        apply listSum_map_zero (intRange (X.lo + Y.lo) (X.hi + Y.hi))
        intro t _
        by_cases hts : t = s
        · subst hts; rw [dif_pos rfl, dif_neg har]
        · by_cases hts1 : t = s + 1
          · subst hts1; rw [dif_neg hts, dif_pos rfl, dif_neg har]
          · rw [dif_neg hts, dif_neg hts1]
    · refine (listSum_map_zero (intRange X.lo X.hi) _ fun p _ => by
        by_cases hap : a = p
        · subst hap
          have h1 : r ≠ a := fun h => har h.symm
          have h2 : r ≠ a + 1 := fun h => har1 h.symm
          simp [h1, h2]
        · by_cases hpr : r = p
          · rw [dif_pos hpr, dif_neg hap]
          · by_cases hpr1 : r = p + 1
            · rw [dif_neg hpr, dif_pos hpr1, dif_neg hap]
            · rw [dif_neg hpr, dif_neg hpr1]).trans ?_
      symm
      apply listSum_map_zero (intRange (X.lo + Y.lo) (X.hi + Y.hi))
      intro t _
      by_cases hts : t = s
      · rw [dif_pos hts, dif_neg har]
      · by_cases hts1 : t = s + 1
        · rw [dif_neg hts, dif_pos hts1, dif_neg har, dif_neg har1]
        · rw [dif_neg hts, dif_neg hts1]

private def assocIso {C : AddMonoidalCat} (X Y Z : BoundedComplex C) :
    ChainIso (totalTensor (totalTensor X Y) Z) (totalTensor X (totalTensor Y Z)) :=
  mkChainIso
    { f := assocDeg X Y Z, comm := assocDeg_comm X Y Z }
    (assocInvDeg X Y Z)
    (assocIso_inv_to X Y Z)
    (assocIso_to_inv X Y Z)

/-! ### Section 5: Shift isomorphisms & May's TC3 anti-commutativity -/

private def leftShiftIso {C : AddMonoidalCat} (X Y : BoundedComplex C) :
    ChainIso (totalTensor (shiftComplex X) Y) (shiftComplex (totalTensor X Y)) :=
  mkChainIso
    { f := fun n =>
        biprodMatrix C (intRange (X.lo - 1) (X.hi - 1)) (intRange X.lo X.hi)
          (fun p => C.tensorObj (X.obj (p + 1)) (Y.obj (n - p)))
          (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 - q)))
          (fun p q => if h : q = p + 1 then
            C.tensorHom (eqHom C X.obj h.symm)
              (eqHom C Y.obj (show n - p = n + 1 - q from h.symm ▸ by omega))
          else 0)
      comm := fun n => by
        change C.comp
          (-(biprodMatrix C (intRange X.lo X.hi) (intRange X.lo X.hi)
              (fun p => C.tensorObj (X.obj p) (Y.obj (n + 1 - p)))
              (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 + 1 - q)))
              (totalTensorDiffEntry X Y (n + 1)))) _ =
          C.comp _
            (biprodMatrix C (intRange (X.lo - 1) (X.hi - 1)) (intRange (X.lo - 1) (X.hi - 1))
              (fun p => C.tensorObj (X.obj (p + 1)) (Y.obj (n - p)))
              (fun q => C.tensorObj (X.obj (q + 1)) (Y.obj (n + 1 - q)))
              (fun p q => totalTensorDiffEntry (shiftComplex X) Y n p q))
        rw [← biprodMatrix_neg]
        refine (biprodMatrix_comp C _ _ _ _ _ _ _ _).trans (Eq.trans ?_ (biprodMatrix_comp C _ _ _ _ _ _ _ _).symm)
        apply biprodMatrix_congr C
        intro p hp r hr
        have hnd := intRange_nodup X.lo X.hi
        have hndS := intRange_nodup (X.lo - 1) (X.hi - 1)
        have hp1 : p + 1 ∈ intRange X.lo X.hi := by rw [mem_intRange] at hp ⊢; omega
        rw [listSum_map_single (intRange X.lo X.hi) hnd (p + 1) hp1 _ fun q _ hq => by
          simp [hq, comp_zero]]
        rw [listSum_map_single (intRange (X.lo - 1) (X.hi - 1)) hndS (r - 1)
          (by rw [mem_intRange] at hr ⊢; omega) _ fun q _ hq => by
          have hne : r ≠ q + 1 := by omega
          simp only [hne, ↓reduceDIte]; exact zero_comp C _]
        unfold totalTensorDiffEntry
        by_cases hrp : r = p + 1
        · subst hrp
          have hsub : p + 1 - 1 = p := by omega
          simp only [↓reduceDIte, hsub, eqHom_rfl, shiftComplex]
          rw [neg_comp, eqHom_shift, ← C.tensor_comp, ← C.tensor_comp, C.id_comp,
              eqHom_trans, eqHom_rfl]
          rw [signSmul_comp_right, signSmul_comp_left, signSmul_comp_right, signSmul_comp_right,
              signSmul_tensor_right, signSmul_tensor_right, signSmul_add_one, neg_neg]
          congr 2
          have h1 : n - p = n + 1 - (p + 1) := by omega
          rw [← C.comp_assoc (eqHom C Y.obj _), ← eqHom_comp_d C Y h1, C.comp_assoc, C.comp_assoc,
              eqHom_trans, eqHom_trans]
        · by_cases hrp2 : r = p + 2
          · subst hrp2
            have hne1 : p + 2 ≠ p + 1 := by omega
            have heq1 : p + 2 = p + 1 + 1 := by omega
            have hsub2 : p + 2 = p + 2 - 1 + 1 := by omega
            have hne2 : p + 2 - 1 ≠ p := by omega
            have heq2 : p + 2 - 1 = p + 1 := by omega
            rw [dif_neg hne1, dif_pos heq1, dif_pos (rfl : p + 1 = p + 1),
                dif_pos hsub2, dif_neg hne2, dif_pos heq2]
            dsimp only [shiftComplex]
            rw [neg_comp, eqHom_shift, ← C.tensor_comp, ← C.tensor_comp,
                eqHom_rfl, C.comp_id, eqHom_trans, comp_neg, comp_neg,
                tensor_neg_left, C.comp_assoc, eqHom_trans, eqHom_trans]
          · have h1 : r ≠ p + 1 := hrp
            have h2 : r ≠ p + 1 + 1 := by omega
            have h3 : r - 1 ≠ p := by omega
            have h4 : r - 1 ≠ p + 1 := by omega
            simp only [h1, h2, h3, h4, ↓reduceDIte, neg_zero', zero_comp]
            exact (comp_zero C _).symm }
    (fun n =>
      biprodMatrix C (intRange X.lo X.hi) (intRange (X.lo - 1) (X.hi - 1))
        (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 - q)))
        (fun p => C.tensorObj (X.obj (p + 1)) (Y.obj (n - p)))
        (fun q p => if h : q = p + 1 then
          C.tensorHom (eqHom C X.obj h)
            (eqHom C Y.obj (show n + 1 - q = n - p from h ▸ by omega))
        else 0))
    (fun n => by
      dsimp only [shiftComplex, totalTensor, totalTensorObj]
      rw [biprodMatrix_comp, ← biprodMatrix_id C (intRange (X.lo - 1) (X.hi - 1)) (intRange_nodup _ _)]
      apply biprodMatrix_congr C
      intro p hp r _
      have hp1 : p + 1 ∈ intRange X.lo X.hi := by rw [mem_intRange] at hp ⊢; omega
      rw [listSum_map_single (intRange X.lo X.hi) (intRange_nodup X.lo X.hi) (p + 1) hp1 _ fun q _ hq => by
        simp [hq, comp_zero]]
      by_cases hrp : r = p
      · subst r
        simp only [↓reduceDIte, eqHom_rfl]
        rw [← C.tensor_comp, C.id_comp, eqHom_trans, eqHom_rfl, C.tensor_id]
      · have hne : p + 1 ≠ r + 1 := by omega
        simp [hrp, hne, zero_comp])
    (fun n => by
      dsimp only [shiftComplex, totalTensor, totalTensorObj]
      rw [biprodMatrix_comp, ← biprodMatrix_id C (intRange X.lo X.hi) (intRange_nodup _ _)]
      apply biprodMatrix_congr C
      intro q hq r _
      have hq1 : q - 1 ∈ intRange (X.lo - 1) (X.hi - 1) := by rw [mem_intRange] at hq ⊢; omega
      rw [listSum_map_single (intRange (X.lo - 1) (X.hi - 1)) (intRange_nodup _ _) (q - 1) hq1 _ fun p _ hp => by
        have hne : q ≠ p + 1 := by omega
        simp [hne, comp_zero]]
      by_cases hrq : r = q
      · subst r
        have hadd : q = q - 1 + 1 := by omega
        simp only [↓reduceDIte, dif_pos hadd]
        rw [← C.tensor_comp, eqHom_trans, eqHom_trans, eqHom_rfl, eqHom_rfl, C.tensor_id]
      · simp [hrq, zero_comp])

private def rightShiftIso {C : AddMonoidalCat} (X Y : BoundedComplex C) :
    ChainIso (totalTensor X (shiftComplex Y)) (shiftComplex (totalTensor X Y)) :=
  mkChainIso
    { f := fun n =>
        biprodMatrix C (intRange X.lo X.hi) (intRange X.lo X.hi)
          (fun p => C.tensorObj (X.obj p) (Y.obj (n - p + 1)))
          (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 - q)))
          (fun p q => if h : q = p then
            signSmul p (C.tensorHom (eqHom C X.obj h.symm)
              (eqHom C Y.obj (show n - p + 1 = n + 1 - q from h.symm ▸ by omega)))
          else 0)
      comm := fun n => by
        change C.comp
          (-(biprodMatrix C (intRange X.lo X.hi) (intRange X.lo X.hi)
              (fun p => C.tensorObj (X.obj p) (Y.obj (n + 1 - p)))
              (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 + 1 - q)))
              (totalTensorDiffEntry X Y (n + 1)))) _ =
          C.comp _
            (biprodMatrix C (intRange X.lo X.hi) (intRange X.lo X.hi)
              (fun p => C.tensorObj (X.obj p) (Y.obj (n - p + 1)))
              (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 - q + 1)))
              (fun p q => totalTensorDiffEntry X (shiftComplex Y) n p q))
        rw [← biprodMatrix_neg]
        refine (biprodMatrix_comp C _ _ _ _ _ _ _ _).trans (Eq.trans ?_ (biprodMatrix_comp C _ _ _ _ _ _ _ _).symm)
        apply biprodMatrix_congr C
        intro p hp r hr
        have hnd := intRange_nodup X.lo X.hi
        rw [listSum_map_single (intRange X.lo X.hi) hnd p hp _ fun q _ hq => by
          simp [hq, comp_zero]]
        rw [listSum_map_single (intRange X.lo X.hi) hnd r hr _ fun q _ hq => by
          have hne : r ≠ q := fun h => hq h.symm
          simp only [hne, ↓reduceDIte]; exact zero_comp C _]
        unfold totalTensorDiffEntry
        by_cases hrp : r = p
        · subst r
          simp only [↓reduceDIte, eqHom_rfl, shiftComplex]
          rw [signSmul_comp_right, neg_comp, signSmul_comp_left, eqHom_shift,
              ← C.tensor_comp, ← C.tensor_comp, C.id_comp]
          rw [signSmul_comp_right, signSmul_comp_left]
          change signSmul p (-C.tensorHom (C.id (X.obj p))
              (signSmul p (C.comp (C.comp (eqHom C Y.obj _) (Y.d (n + 1 - p))) (eqHom C Y.obj _)))) =
            signSmul p (C.tensorHom (C.id (X.obj p))
              (C.comp (eqHom C Y.obj _) (C.comp (eqHom C Y.obj _) (signSmul p (-Y.d (n - p + 1))))))
          rw [signSmul_comp_right, signSmul_comp_right, signSmul_tensor_right, signSmul_tensor_right,
              signSmul_neg, signSmul_signSmul, signSmul_signSmul, comp_neg, comp_neg,
              tensor_neg_right]
          congr 2
          have h1 : n - p + 1 = n + 1 - p := by omega
          rw [← C.comp_assoc (eqHom C Y.obj _), ← eqHom_comp_d C Y h1, C.comp_assoc, eqHom_trans]
        · by_cases hrp1 : r = p + 1
          · subst hrp1
            have hne : p + 1 ≠ p := by omega
            simp only [↓reduceDIte, hne, eqHom_rfl, shiftComplex]
            rw [signSmul_comp_right, neg_comp, signSmul_comp_left, eqHom_shift,
                ← C.tensor_comp, ← C.tensor_comp, C.id_comp, C.comp_id, C.id_comp,
                eqHom_trans, eqHom_trans, signSmul_add_one, signSmul_neg]
          · simp only [hrp, hrp1, ↓reduceDIte, neg_zero', zero_comp]
            exact (comp_zero C _).symm }
    (fun n =>
      biprodMatrix C (intRange X.lo X.hi) (intRange X.lo X.hi)
        (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 - q)))
        (fun p => C.tensorObj (X.obj p) (Y.obj (n - p + 1)))
        (fun q p => if h : p = q then
          signSmul q (C.tensorHom (eqHom C X.obj h.symm)
            (eqHom C Y.obj (show n + 1 - q = n - p + 1 from h.symm ▸ by omega)))
        else 0))
    (fun n => by
      dsimp only [shiftComplex, totalTensor, totalTensorObj]
      rw [biprodMatrix_comp, ← biprodMatrix_id C (intRange X.lo X.hi) (intRange_nodup _ _)]
      apply biprodMatrix_congr C
      intro p hp r _
      rw [listSum_map_single (intRange X.lo X.hi) (intRange_nodup X.lo X.hi) p hp _ fun q _ hq => by
        simp [hq, comp_zero]]
      by_cases hrp : r = p
      · subst r
        simp only [↓reduceDIte, eqHom_rfl]
        rw [signSmul_comp_left, signSmul_comp_right, signSmul_signSmul, ← C.tensor_comp,
            C.id_comp, eqHom_trans, eqHom_rfl, C.tensor_id]
      · simp [hrp, zero_comp])
    (fun n => by
      dsimp only [shiftComplex, totalTensor, totalTensorObj]
      rw [biprodMatrix_comp, ← biprodMatrix_id C (intRange X.lo X.hi) (intRange_nodup _ _)]
      apply biprodMatrix_congr C
      intro q hq r _
      rw [listSum_map_single (intRange X.lo X.hi) (intRange_nodup X.lo X.hi) q hq _ fun p _ hp => by
        simp [hp, comp_zero]]
      by_cases hrq : r = q
      · subst r
        simp only [↓reduceDIte, eqHom_rfl]
        rw [signSmul_comp_left, signSmul_comp_right, signSmul_signSmul, ← C.tensor_comp,
            C.id_comp, eqHom_trans, eqHom_rfl, C.tensor_id]
      · simp [hrq, zero_comp])

private lemma shift_anticomm {C : AddMonoidalCat} (X Y : BoundedComplex C) (n : ℤ) :
    (compChainMap (shiftMap (rightShiftIso X Y).toFun) (leftShiftIso X (shiftComplex Y)).toFun).f n =
    (negChainMap (compChainMap (shiftMap (leftShiftIso X Y).toFun)
      (rightShiftIso (shiftComplex X) Y).toFun)).f n := by
  change C.comp
      (biprodMatrix C (intRange X.lo X.hi) (intRange X.lo X.hi)
        (fun p => C.tensorObj (X.obj p) (Y.obj (n + 1 - p + 1)))
        (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 + 1 - q)))
        (fun p q => if h : q = p then signSmul p (C.tensorHom (eqHom C X.obj h.symm)
          (eqHom C Y.obj (show n + 1 - p + 1 = n + 1 + 1 - q from h.symm ▸ by omega))) else 0))
      (biprodMatrix C (intRange (X.lo - 1) (X.hi - 1)) (intRange X.lo X.hi)
        (fun p => C.tensorObj (X.obj (p + 1)) (Y.obj (n - p + 1)))
        (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 - q + 1)))
        (fun p q => if h : q = p + 1 then C.tensorHom (eqHom C X.obj h.symm)
          (eqHom C (shiftComplex Y).obj (show n - p = n + 1 - q from h.symm ▸ by omega)) else 0)) =
    -(C.comp
      (biprodMatrix C (intRange (X.lo - 1) (X.hi - 1)) (intRange X.lo X.hi)
        (fun p => C.tensorObj (X.obj (p + 1)) (Y.obj (n + 1 - p)))
        (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 + 1 - q)))
        (fun p q => if h : q = p + 1 then C.tensorHom (eqHom C X.obj h.symm)
          (eqHom C Y.obj (show n + 1 - p = n + 1 + 1 - q from h.symm ▸ by omega)) else 0))
      (biprodMatrix C (intRange (X.lo - 1) (X.hi - 1)) (intRange (X.lo - 1) (X.hi - 1))
        (fun p => C.tensorObj (X.obj (p + 1)) (Y.obj (n - p + 1)))
        (fun q => C.tensorObj (X.obj (q + 1)) (Y.obj (n + 1 - q)))
        (fun p q => if h : q = p then signSmul p (C.tensorHom (eqHom C (shiftComplex X).obj h.symm)
          (eqHom C Y.obj (show n - p + 1 = n + 1 - q from h.symm ▸ by omega))) else 0)))
  rw [biprodMatrix_comp, biprodMatrix_comp, ← biprodMatrix_neg]
  apply biprodMatrix_congr C
  intro p hp r _
  have hnd := intRange_nodup X.lo X.hi
  have hndS := intRange_nodup (X.lo - 1) (X.hi - 1)
  have hp1 : p + 1 ∈ intRange X.lo X.hi := by rw [mem_intRange] at hp ⊢; omega
  rw [listSum_map_single (intRange X.lo X.hi) hnd (p + 1) hp1 _ fun q _ hq => by
    simp [hq, comp_zero]]
  rw [listSum_map_single (intRange (X.lo - 1) (X.hi - 1)) hndS p hp _ fun q _ hq => by
    simp [hq, comp_zero]]
  by_cases hrp : r = p + 1
  · subst hrp
    simp only [↓reduceDIte, eqHom_rfl]
    dsimp only [shiftComplex]
    rw [signSmul_comp_left, signSmul_comp_right, eqHom_shift, ← C.tensor_comp, ← C.tensor_comp,
        C.id_comp, eqHom_trans, eqHom_trans, signSmul_add_one]
  · simp only [hrp, ↓reduceDIte, zero_comp]
    exact neg_zero'.symm

/-! ### Section 6: Mapping cones and left/right tensor compatibility -/

private lemma fst_comp_inl_add_inr (C : AddMonoidalCat) {A X Y : C.Obj}
    (f : C.Hom A X) (g : C.Hom A Y) :
    C.comp C.fst (C.comp C.inl f + C.comp C.inr g) = f := by
  rw [C.comp_add, C.comp_assoc C.fst C.inl, C.fst_inl, C.id_comp,
      C.comp_assoc C.fst C.inr, C.fst_inr, zero_comp, add_zero]

private lemma inl_add_inr_comp (C : AddMonoidalCat) {A B X Y : C.Obj}
    (f : C.Hom B X) (g : C.Hom B Y) (h : C.Hom A B) :
    C.comp (C.comp C.inl f + C.comp C.inr g) h =
      C.comp C.inl (C.comp f h) + C.comp C.inr (C.comp g h) := by
  rw [C.add_comp, ← C.comp_assoc C.inl, ← C.comp_assoc C.inr]

private lemma cone_comm_lhs (C : AddMonoidalCat) {A X X' Y Y' : C.Obj}
    (dX : C.Hom X X') (phi : C.Hom X Y') (dY : C.Hom Y Y')
    (m1 : C.Hom A X) (m2 : C.Hom A Y) :
    C.comp (C.comp C.inl (C.comp (-dX) C.fst) + C.comp C.inr (C.comp phi C.fst + C.comp dY C.snd))
      (C.comp C.inl m1 + C.comp C.inr m2) =
    C.comp C.inl (C.comp (-dX) m1) + C.comp C.inr (C.comp phi m1 + C.comp dY m2) := by
  have h1 : C.comp (C.comp (C.inl : C.Hom X' (C.biprod X' Y')) (C.comp (-dX) (C.fst : C.Hom (C.biprod X Y) X)))
      (C.comp (C.inl : C.Hom X (C.biprod X Y)) m1) =
      C.comp (C.inl : C.Hom X' (C.biprod X' Y')) (C.comp (-dX) m1) := by
    rw [← C.comp_assoc, ← C.comp_assoc (-dX), C.comp_assoc C.fst, C.fst_inl, C.id_comp]
  have h2 : C.comp (C.comp (C.inl : C.Hom X' (C.biprod X' Y')) (C.comp (-dX) (C.fst : C.Hom (C.biprod X Y) X)))
      (C.comp (C.inr : C.Hom Y (C.biprod X Y)) m2) = 0 := by
    rw [← C.comp_assoc, ← C.comp_assoc (-dX), C.comp_assoc C.fst, C.fst_inr, zero_comp, comp_zero, comp_zero]
  have h3 : C.comp (C.comp (C.inr : C.Hom Y' (C.biprod X' Y')) (C.comp phi (C.fst : C.Hom (C.biprod X Y) X) + C.comp dY (C.snd : C.Hom (C.biprod X Y) Y)))
      (C.comp (C.inl : C.Hom X (C.biprod X Y)) m1) =
      C.comp (C.inr : C.Hom Y' (C.biprod X' Y')) (C.comp phi m1) := by
    rw [← C.comp_assoc, C.add_comp, ← C.comp_assoc phi, C.comp_assoc C.fst, C.fst_inl, C.id_comp,
        ← C.comp_assoc dY, C.comp_assoc C.snd, C.snd_inl, zero_comp, comp_zero, add_zero]
  have h4 : C.comp (C.comp (C.inr : C.Hom Y' (C.biprod X' Y')) (C.comp phi (C.fst : C.Hom (C.biprod X Y) X) + C.comp dY (C.snd : C.Hom (C.biprod X Y) Y)))
      (C.comp (C.inr : C.Hom Y (C.biprod X Y)) m2) =
      C.comp (C.inr : C.Hom Y' (C.biprod X' Y')) (C.comp dY m2) := by
    rw [← C.comp_assoc, C.add_comp, ← C.comp_assoc phi, C.comp_assoc C.fst, C.fst_inr, zero_comp, comp_zero, zero_add,
        ← C.comp_assoc dY, C.comp_assoc C.snd, C.snd_inr, C.id_comp]
  rw [C.comp_add, C.add_comp, C.add_comp, h1, h2, h3, h4, zero_add, add_assoc, ← C.comp_add]

private def coneComplex {C : AddMonoidalCat} {X Y : BoundedComplex C}
    (φ : ChainMap X Y) : BoundedComplex C where
  obj := fun n => C.biprod (X.obj (n + 1)) (Y.obj n)
  d := fun n =>
    C.comp C.inl (C.comp (-(X.d (n + 1))) C.fst) +
    C.comp C.inr (C.comp (φ.f (n + 1)) C.fst + C.comp (Y.d n) C.snd)
  d_sq := fun n => by
    show C.comp
      ((C.comp C.inl (C.comp (-(X.d (n + 1 + 1))) C.fst) +
        C.comp C.inr (C.comp (φ.f (n + 1 + 1)) C.fst + C.comp (Y.d (n + 1)) C.snd) :
        C.Hom (C.biprod (X.obj (n + 1 + 1)) (Y.obj (n + 1)))
              (C.biprod (X.obj (n + 1 + 1 + 1)) (Y.obj (n + 1 + 1)))))
      ((C.comp C.inl (C.comp (-(X.d (n + 1))) C.fst) +
        C.comp C.inr (C.comp (φ.f (n + 1)) C.fst + C.comp (Y.d n) C.snd) :
        C.Hom (C.biprod (X.obj (n + 1)) (Y.obj n))
              (C.biprod (X.obj (n + 1 + 1)) (Y.obj (n + 1))))) = 0
    rw [C.add_comp, C.comp_add, C.comp_add]
    rw [← C.comp_assoc C.inl, C.comp_assoc (C.comp (-(X.d (n + 1 + 1))) C.fst),
        ← C.comp_assoc (-(X.d (n + 1 + 1))), C.fst_inl, C.comp_id,
        C.comp_assoc (-(X.d (n + 1 + 1))), neg_comp, comp_neg, neg_neg, X.d_sq (n + 1),
        zero_comp, comp_zero, zero_add]
    rw [← C.comp_assoc C.inl, C.comp_add,
        C.comp_assoc (C.comp (-(X.d (n + 1 + 1))) C.fst),
        C.comp_assoc (C.comp (-(X.d (n + 1 + 1))) C.fst),
        ← C.comp_assoc (-(X.d (n + 1 + 1))), ← C.comp_assoc (-(X.d (n + 1 + 1))),
        C.fst_inr, comp_zero, zero_comp, comp_zero, zero_comp, add_zero, comp_zero, zero_add]
    rw [← C.comp_assoc C.inr, C.comp_add, C.add_comp, C.add_comp]
    rw [← C.comp_assoc (φ.f (n + 1 + 1)), C.comp_assoc C.fst C.inl, C.fst_inl, C.id_comp,
        ← C.comp_assoc (Y.d (n + 1)), C.comp_assoc C.snd C.inl, C.snd_inl, zero_comp, comp_zero, add_zero]
    rw [← C.comp_assoc (φ.f (n + 1 + 1)), C.comp_add C.fst, C.comp_assoc C.fst C.inr, C.comp_assoc C.fst C.inr,
        C.fst_inr, zero_comp, zero_comp, add_zero, comp_zero, zero_add,
        ← C.comp_assoc (Y.d (n + 1)), C.comp_add C.snd, C.comp_assoc C.snd C.inr, C.comp_assoc C.snd C.inr,
        C.snd_inr, C.id_comp, C.id_comp, C.comp_add (Y.d (n + 1)), C.comp_assoc (Y.d (n + 1)),
        C.comp_assoc (Y.d (n + 1)), Y.d_sq n, zero_comp, add_zero]
    rw [C.comp_assoc (φ.f (n + 1 + 1)), comp_neg, ← φ.comm (n + 1), neg_comp,
        neg_add_cancel, comp_zero]
  lo := min (X.lo - 1) Y.lo
  hi := max (X.hi - 1) Y.hi
  lo_le_hi := by have := X.lo_le_hi; have := Y.lo_le_hi; omega
  zero_outside := fun n hn => by
    apply biprod_id_zero C
    · exact X.zero_outside (n + 1) (by omega)
    · exact Y.zero_outside n (by omega)

private def coneInMap {C : AddMonoidalCat} {X Y : BoundedComplex C}
    (φ : ChainMap X Y) : ChainMap Y (coneComplex φ) where
  f := fun _ => C.inr
  comm := fun n => by
    dsimp only [coneComplex, coneDiff, coneObj]
    rw [C.add_comp, ← C.comp_assoc C.inl, ← C.comp_assoc (-(X.d (n + 1))), C.fst_inr,
        comp_zero, comp_zero, zero_add]
    rw [← C.comp_assoc C.inr, C.add_comp, ← C.comp_assoc (φ.f (n + 1)), C.fst_inr, comp_zero, zero_add,
        ← C.comp_assoc (Y.d n), C.snd_inr, C.comp_id]

private def coneOutMap {C : AddMonoidalCat} {X Y : BoundedComplex C}
    (φ : ChainMap X Y) : ChainMap (coneComplex φ) (shiftComplex X) where
  f := fun _ => C.fst
  comm := fun n => by
    dsimp only [coneComplex, coneDiff, coneObj, shiftComplex]
    rw [C.comp_add, C.comp_assoc C.fst C.inl, C.fst_inl, C.id_comp,
        C.comp_assoc C.fst C.inr, C.fst_inr, zero_comp, add_zero]

private def coneRightTensorIso {C : AddMonoidalCat} {X Y : BoundedComplex C}
    (φ : ChainMap X Y) (Z : BoundedComplex C) :
    ChainIso (totalTensor (coneComplex φ) Z) (coneComplex (totalTensorMap φ (idChainMap Z))) :=
  mkChainIso
    { f := fun n =>
        C.comp C.inl
          (biprodMatrix C (intRange (min (X.lo - 1) Y.lo) (max (X.hi - 1) Y.hi)) (intRange X.lo X.hi)
            (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n - p)))
            (fun q => C.tensorObj (X.obj q) (Z.obj (n + 1 - q)))
            (fun p q => if h : q = p + 1 then
              C.tensorHom (C.comp (eqHom C X.obj h.symm) C.fst)
                (eqHom C Z.obj (show n - p = n + 1 - q from h.symm ▸ by omega))
            else 0)) +
        C.comp C.inr
          (biprodMatrix C (intRange (min (X.lo - 1) Y.lo) (max (X.hi - 1) Y.hi)) (intRange Y.lo Y.hi)
            (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n - p)))
            (fun q => C.tensorObj (Y.obj q) (Z.obj (n - q)))
            (fun p q => if h : q = p then
              C.tensorHom (C.comp (eqHom C Y.obj h.symm) C.snd)
                (eqHom C Z.obj (show n - p = n - q from h.symm ▸ rfl))
            else 0))
      comm := fun n => by
        change C.comp (coneDiff (totalTensorMap φ (idChainMap Z)) n) _ =
          C.comp _ (totalTensorDiff (coneComplex φ) Z n)
        dsimp only [coneComplex, coneDiff, totalTensorDiff, totalTensorMap]
        refine (cone_comm_lhs C _ _ _ _ _).trans ?_
        refine Eq.trans ?_ (inl_add_inr_comp C _ _ _).symm
        congr 1
        · congr 1
          refine (neg_comp C _ _).trans ?_
          refine (congrArg Neg.neg (biprodMatrix_comp C _ _ _ _ _ _ _ _)).trans ?_
          refine (biprodMatrix_neg C _ _ _ _ _).symm.trans ?_
          refine Eq.trans ?_ (biprodMatrix_comp C _ _ _ _ _ _ _ _).symm
          apply biprodMatrix_congr C
          intro p _ r hr
          have hndX := intRange_nodup X.lo X.hi
          have hndC := intRange_nodup (min (X.lo - 1) Y.lo) (max (X.hi - 1) Y.hi)
          have hr1_mem : r - 1 ∈ intRange (min (X.lo - 1) Y.lo) (max (X.hi - 1) Y.hi) := by
            rw [mem_intRange] at hr ⊢; omega
          rw [listSum_map_single (intRange (min (X.lo - 1) Y.lo) (max (X.hi - 1) Y.hi)) hndC (r - 1) hr1_mem _ fun q _ hq => by
            have hne : r ≠ q + 1 := by omega
            simp [hne, zero_comp]]
          by_cases hp1 : p + 1 ∈ intRange X.lo X.hi
          · rw [listSum_map_single (intRange X.lo X.hi) hndX (p + 1) hp1 _ fun q _ hq => by
              simp [hq, comp_zero]]
            unfold totalTensorDiffEntry
            by_cases hrp : r = p + 1
            · subst hrp
              have hsub : p + 1 - 1 = p := by omega
              simp only [hsub, ↓reduceDIte, eqHom_rfl]
              have hfst_eq : ∀ (k : ℤ) (h1 : k + 1 = p + 1) (h2 : p = k),
                  C.comp (C.comp (eqHom C X.obj h1) C.fst)
                    (eqHom C (fun n => C.biprod (X.obj (n + 1)) (Y.obj n)) h2) = C.fst := by
                intro k h1 h2; subst h2; rw [eqHom_rfl, eqHom_rfl, C.id_comp, C.comp_id]
              rw [← C.tensor_comp, ← C.tensor_comp, C.id_comp, C.id_comp, hfst_eq (p + 1 - 1) _ _]
              rw [signSmul_comp_right, signSmul_comp_left, signSmul_comp_right, signSmul_comp_right,
                  signSmul_tensor_right, signSmul_tensor_right, signSmul_add_one, neg_neg]
              congr 2
              have h1 : n - p = n + 1 - (p + 1) := by omega
              rw [← C.comp_assoc (eqHom C Z.obj _), ← eqHom_comp_d C Z h1, C.comp_assoc, eqHom_trans,
                  C.comp_assoc, eqHom_trans]
            · by_cases hrp2 : r = p + 2
              · subst hrp2
                rw [dif_neg (show p + 2 ≠ p + 1 by omega),
                    dif_pos (show p + 2 = p + 1 + 1 by omega),
                    dif_pos (show p + 2 = p + 2 - 1 + 1 by omega),
                    dif_neg (show p + 2 - 1 ≠ p by omega),
                    dif_pos (show p + 2 - 1 = p + 1 by omega)]
                have hfst2 : ∀ (k : ℤ) (h1 : k + 1 = p + 2) (h2 : p + 1 = k)
                    (f : C.Hom (C.biprod (X.obj (p + 1)) (Y.obj p)) (C.biprod (X.obj (p + 1 + 1)) (Y.obj (p + 1)))),
                    C.comp (C.comp (eqHom C X.obj h1) C.fst)
                      (C.comp (eqHom C (fun n => C.biprod (X.obj (n + 1)) (Y.obj n)) h2) f) =
                    C.comp (eqHom C X.obj (show p + 1 + 1 = p + 2 by omega)) (C.comp C.fst f) := by
                  intro k h1 h2 f; subst h2; rw [eqHom_rfl, C.id_comp, ← C.comp_assoc]
                rw [dif_pos rfl]
                dsimp only
                rw [← C.tensor_comp, ← C.tensor_comp, eqHom_rfl, C.id_comp, eqHom_trans, hfst2 (p + 2 - 1) _ _ _]
                rw [C.comp_add, C.comp_assoc C.fst C.inl, C.fst_inl, C.id_comp,
                    C.comp_assoc C.fst C.inr, C.fst_inr, zero_comp, add_zero,
                    C.comp_assoc (eqHom C X.obj _),
                    comp_neg, neg_comp, tensor_neg_left, eqHom_trans]
              · have h1 : r ≠ p + 1 := hrp
                have h2 : r ≠ p + 1 + 1 := by omega
                have h3 : r - 1 ≠ p := by omega
                have h4 : r - 1 ≠ p + 1 := by omega
                simp [h1, h2, h3, h4, comp_zero, zero_comp, neg_zero']
          · rw [listSum_map_zero (intRange X.lo X.hi) _ fun q hq => by
              have hne : q ≠ p + 1 := fun h => hp1 (h ▸ hq)
              simp [hne, comp_zero]]
            unfold totalTensorDiffEntry
            by_cases h1 : r - 1 = p
            · have : r = p + 1 := by omega
              exact (hp1 (this ▸ hr)).elim
            · by_cases h2 : r - 1 = p + 1
              · have hr2 : r = p + 1 + 1 := by omega
                subst hr2
                rw [dif_pos (show p + 1 + 1 = p + 1 + 1 - 1 + 1 by omega),
                    dif_neg (show p + 1 + 1 - 1 ≠ p by omega),
                    dif_pos (show p + 1 + 1 - 1 = p + 1 by omega)]
                have hfst3 : ∀ (k : ℤ) (h1 : k + 1 = p + 1 + 1) (h2 : p + 1 = k)
                    (f : C.Hom (C.biprod (X.obj (p + 1)) (Y.obj p)) (C.biprod (X.obj (p + 1 + 1)) (Y.obj (p + 1)))),
                    C.comp (C.comp (eqHom C X.obj h1) C.fst)
                      (C.comp (eqHom C (fun n => C.biprod (X.obj (n + 1)) (Y.obj n)) h2) f) =
                    C.comp C.fst f := by
                  intro k h1 h2 f; subst h2; rw [eqHom_rfl, eqHom_rfl, C.id_comp, C.id_comp]
                rw [← C.tensor_comp, neg_zero', hfst3 (p + 1 + 1 - 1) _ _ _]
                rw [C.comp_add, C.comp_assoc C.fst C.inl, C.fst_inl, C.id_comp,
                    C.comp_assoc C.fst C.inr, C.fst_inr, zero_comp, add_zero,
                    zero_of_id_zero_left C (X.zero_outside (p + 1) (outside_of_not_mem_intRange hp1)) (-(X.d (p + 1))),
                    zero_comp, tensor_zero_left]
              · simp [h1, h2, comp_zero, neg_zero']
        · congr 1
          dsimp only [totalTensorMapDeg]
          refine (congrArg₂ (· + ·) (biprodMatrix_comp C _ _ _ _ _ _ _ _) (biprodMatrix_comp C _ _ _ _ _ _ _ _)).trans ?_
          refine (biprodMatrix_add C _ _ _ _ _ _).symm.trans ?_
          refine Eq.trans ?_ (biprodMatrix_comp C _ _ _ _ _ _ _ _).symm
          apply biprodMatrix_congr C
          intro p _ r hr
          have hndX := intRange_nodup X.lo X.hi
          have hndY := intRange_nodup Y.lo Y.hi
          have hndC := intRange_nodup (min (X.lo - 1) Y.lo) (max (X.hi - 1) Y.hi)
          have hr_mem : r ∈ intRange (min (X.lo - 1) Y.lo) (max (X.hi - 1) Y.hi) := by
            rw [mem_intRange] at hr ⊢; omega
          rw [listSum_map_single (intRange (min (X.lo - 1) Y.lo) (max (X.hi - 1) Y.hi)) hndC r hr_mem _ fun q _ hq => by
            have hne : r ≠ q := fun h => hq h.symm
            simp [hne, zero_comp]]
          by_cases hrp : r = p
          · subst r
            have hT1 : listSum ((intRange X.lo X.hi).map fun q =>
                C.comp (if h : p = q then
                    C.tensorHom (C.comp (eqHom C Y.obj h.symm) (φ.f q))
                      (C.comp (eqHom C Z.obj (congrArg (n + 1 - ·) h.symm)) ((idChainMap Z).f (n + 1 - q)))
                  else 0)
                  (if h : q = p + 1 then
                    C.tensorHom (C.comp (eqHom C X.obj h.symm) (C.fst : C.Hom (C.biprod (X.obj (p + 1)) (Y.obj p)) (X.obj (p + 1))))
                      (eqHom C Z.obj (show n - p = n + 1 - q from h.symm ▸ by omega))
                  else 0)) = 0 := by
              apply listSum_map_zero (intRange X.lo X.hi)
              intro q _
              by_cases h1 : p = q
              · have h2 : q ≠ p + 1 := by omega
                simp [h2, comp_zero]
              · simp [h1, zero_comp]
            rw [hT1, zero_add]
            rw [listSum_map_single (intRange Y.lo Y.hi) hndY p hr _ fun q _ hq => by
              simp [hq, comp_zero]]
            unfold totalTensorDiffEntry
            simp only [↓reduceDIte, eqHom_rfl, C.id_comp]
            rw [← C.tensor_comp, ← C.tensor_comp, C.comp_id, C.id_comp, C.comp_id, C.id_comp]
          · by_cases hrp1 : r = p + 1
            · subst hrp1
              have hT1 : listSum ((intRange X.lo X.hi).map fun q =>
                  C.comp (if h : p + 1 = q then
                      C.tensorHom (C.comp (eqHom C Y.obj h.symm) (φ.f q))
                        (C.comp (eqHom C Z.obj (congrArg (n + 1 - ·) h.symm)) ((idChainMap Z).f (n + 1 - q)))
                    else 0)
                    (if h : q = p + 1 then
                      C.tensorHom (C.comp (eqHom C X.obj h.symm) (C.fst : C.Hom (C.biprod (X.obj (p + 1)) (Y.obj p)) (X.obj (p + 1))))
                        (eqHom C Z.obj (show n - p = n + 1 - q from h.symm ▸ by omega))
                    else 0)) =
                  C.tensorHom (C.comp (φ.f (p + 1)) (C.fst : C.Hom (C.biprod (X.obj (p + 1)) (Y.obj p)) (X.obj (p + 1))))
                    (eqHom C Z.obj (show n - p = n + 1 - (p + 1) by omega)) := by
                by_cases hp1 : p + 1 ∈ intRange X.lo X.hi
                · rw [listSum_map_single (intRange X.lo X.hi) hndX (p + 1) hp1 _ fun q _ hq => by
                    simp [hq, comp_zero]]
                  simp only [↓reduceDIte, idChainMap, eqHom_rfl, C.id_comp, ← C.tensor_comp]
                · rw [listSum_map_zero (intRange X.lo X.hi) _ fun q hq => by
                    have hne : q ≠ p + 1 := fun h => hp1 (h ▸ hq); simp [hne, comp_zero]]
                  rw [zero_of_id_zero_left C (X.zero_outside (p + 1) (outside_of_not_mem_intRange hp1)) (φ.f (p + 1)),
                      zero_comp, tensor_zero_left]
              have hT2 : listSum ((intRange Y.lo Y.hi).map fun q =>
                  C.comp (totalTensorDiffEntry Y Z n q (p + 1))
                    (if h : q = p then
                      C.tensorHom (C.comp (eqHom C Y.obj h.symm) (C.snd : C.Hom (C.biprod (X.obj (p + 1)) (Y.obj p)) (Y.obj p)))
                        (eqHom C Z.obj (show n - p = n - q from h.symm ▸ rfl))
                    else 0)) =
                  C.tensorHom (C.comp (Y.d p) (C.snd : C.Hom (C.biprod (X.obj (p + 1)) (Y.obj p)) (Y.obj p)))
                    (eqHom C Z.obj (show n - p = n + 1 - (p + 1) by omega)) := by
                by_cases hpY : p ∈ intRange Y.lo Y.hi
                · rw [listSum_map_single (intRange Y.lo Y.hi) hndY p hpY _ fun q _ hq => by
                    simp [hq, comp_zero]]
                  unfold totalTensorDiffEntry
                  have hne : p + 1 ≠ p := by omega
                  simp only [↓reduceDIte, hne, eqHom_rfl, C.id_comp, ← C.tensor_comp, C.comp_id]
                · rw [listSum_map_zero (intRange Y.lo Y.hi) _ fun q hq => by
                    have hne : q ≠ p := fun h => hpY (h ▸ hq); simp [hne, comp_zero]]
                  rw [zero_of_id_zero_left C (Y.zero_outside p (outside_of_not_mem_intRange hpY)) (Y.d p),
                      zero_comp, tensor_zero_left]
              rw [hT1, hT2, ← C.tensor_add_left]
              unfold totalTensorDiffEntry
              have hne : p + 1 ≠ p := by omega
              simp only [↓reduceDIte, hne, eqHom_rfl, C.id_comp]
              rw [← C.tensor_comp, C.id_comp]
              rw [C.comp_add, C.comp_assoc C.snd C.inl, C.snd_inl, zero_comp, zero_add,
                  C.comp_assoc C.snd C.inr, C.snd_inr, C.id_comp]
            · have hT1 : listSum ((intRange X.lo X.hi).map fun q =>
                  C.comp (if h : r = q then
                      C.tensorHom (C.comp (eqHom C Y.obj h.symm) (φ.f q))
                        (C.comp (eqHom C Z.obj (congrArg (n + 1 - ·) h.symm)) ((idChainMap Z).f (n + 1 - q)))
                    else 0)
                    (if h : q = p + 1 then
                      C.tensorHom (C.comp (eqHom C X.obj h.symm) (C.fst : C.Hom (C.biprod (X.obj (p + 1)) (Y.obj p)) (X.obj (p + 1))))
                        (eqHom C Z.obj (show n - p = n + 1 - q from h.symm ▸ by omega))
                    else 0)) = 0 := by
                apply listSum_map_zero (intRange X.lo X.hi)
                intro q _
                by_cases h1 : q = p + 1
                · subst h1; simp [hrp1, zero_comp]
                · simp [h1, comp_zero]
              have hT2 : listSum ((intRange Y.lo Y.hi).map fun q =>
                  C.comp (totalTensorDiffEntry Y Z n q r)
                    (if h : q = p then
                      C.tensorHom (C.comp (eqHom C Y.obj h.symm) (C.snd : C.Hom (C.biprod (X.obj (p + 1)) (Y.obj p)) (Y.obj p)))
                        (eqHom C Z.obj (show n - p = n - q from h.symm ▸ rfl))
                    else 0)) = 0 := by
                apply listSum_map_zero (intRange Y.lo Y.hi)
                intro q _
                by_cases h1 : q = p
                · subst h1; unfold totalTensorDiffEntry; simp [hrp, hrp1, zero_comp]
                · simp [h1, comp_zero]
              rw [hT1, hT2, add_zero]
              unfold totalTensorDiffEntry
              simp [hrp, hrp1, comp_zero] }
    (fun n =>
      C.comp
        (biprodMatrix C (intRange X.lo X.hi) (intRange (min (X.lo - 1) Y.lo) (max (X.hi - 1) Y.hi))
          (fun q => C.tensorObj (X.obj q) (Z.obj (n + 1 - q)))
          (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n - p)))
          (fun q p => if h : q = p + 1 then
            C.tensorHom (C.comp C.inl (eqHom C X.obj h))
              (eqHom C Z.obj (show n + 1 - q = n - p from h ▸ by omega))
          else 0))
        C.fst +
      C.comp
        (biprodMatrix C (intRange Y.lo Y.hi) (intRange (min (X.lo - 1) Y.lo) (max (X.hi - 1) Y.hi))
          (fun q => C.tensorObj (Y.obj q) (Z.obj (n - q)))
          (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n - p)))
          (fun q p => if h : q = p then
            C.tensorHom (C.comp C.inr (eqHom C Y.obj h))
              (eqHom C Z.obj (show n - q = n - p from h ▸ rfl))
          else 0))
        C.snd)
    (fun n => by
      dsimp only [coneComplex, coneObj, totalTensor, totalTensorObj]
      rw [C.add_comp, C.comp_add, C.comp_add]
      rw [← C.comp_assoc (biprodMatrix C (intRange X.lo X.hi) _ _ _ _), C.comp_assoc C.fst C.inl, C.fst_inl, C.id_comp]
      rw [← C.comp_assoc (biprodMatrix C (intRange X.lo X.hi) _ _ _ _), C.comp_assoc C.fst C.inr, C.fst_inr,
          zero_comp, comp_zero, add_zero]
      rw [← C.comp_assoc (biprodMatrix C (intRange Y.lo Y.hi) _ _ _ _), C.comp_assoc C.snd C.inl, C.snd_inl,
          zero_comp, comp_zero, zero_add]
      rw [← C.comp_assoc (biprodMatrix C (intRange Y.lo Y.hi) _ _ _ _), C.comp_assoc C.snd C.inr, C.snd_inr, C.id_comp]
      rw [biprodMatrix_comp, biprodMatrix_comp, ← biprodMatrix_add]
      rw [← biprodMatrix_id C (intRange (min (X.lo - 1) Y.lo) (max (X.hi - 1) Y.hi)) (intRange_nodup _ _)]
      apply biprodMatrix_congr C
      intro p _ r _
      have hndX := intRange_nodup X.lo X.hi
      have hndY := intRange_nodup Y.lo Y.hi
      by_cases hrp : r = p
      · subst r
        simp only [↓reduceDIte]
        have hTX : listSum ((intRange X.lo X.hi).map fun q =>
            C.comp (if h : q = p + 1 then
                C.tensorHom (C.comp C.inl (eqHom C X.obj h))
                  (eqHom C Z.obj (show n + 1 - q = n - p from h ▸ by omega))
              else 0)
              (if h : q = p + 1 then
                C.tensorHom (C.comp (eqHom C X.obj h.symm) C.fst)
                  (eqHom C Z.obj (show n - p = n + 1 - q from h.symm ▸ by omega))
              else 0)) =
            C.tensorHom (C.comp (C.inl (Y := Y.obj p)) (C.fst (Y := Y.obj p))) (C.id (Z.obj (n - p))) := by
          by_cases hp1 : p + 1 ∈ intRange X.lo X.hi
          · rw [listSum_map_single (intRange X.lo X.hi) hndX (p + 1) hp1 _ fun q _ hq => by
              simp [hq, comp_zero]]
            simp only [↓reduceDIte, eqHom_rfl, C.comp_id, C.id_comp, ← C.tensor_comp, eqHom_trans]
          · rw [listSum_map_zero (intRange X.lo X.hi) _ fun q hq => by
              have hne : q ≠ p + 1 := fun h => hp1 (h ▸ hq); simp [hne, comp_zero]]
            rw [zero_of_id_zero_left C (X.zero_outside (p + 1) (outside_of_not_mem_intRange hp1)) C.inl,
                zero_comp, tensor_zero_left]
        have hTY : listSum ((intRange Y.lo Y.hi).map fun q =>
            C.comp (if h : q = p then
                C.tensorHom (C.comp C.inr (eqHom C Y.obj h))
                  (eqHom C Z.obj (show n - q = n - p from h ▸ rfl))
              else 0)
              (if h : q = p then
                C.tensorHom (C.comp (eqHom C Y.obj h.symm) C.snd)
                  (eqHom C Z.obj (show n - p = n - q from h.symm ▸ rfl))
              else 0)) =
            C.tensorHom (C.comp (C.inr (X := X.obj (p + 1))) (C.snd (X := X.obj (p + 1)))) (C.id (Z.obj (n - p))) := by
          by_cases hpY : p ∈ intRange Y.lo Y.hi
          · rw [listSum_map_single (intRange Y.lo Y.hi) hndY p hpY _ fun q _ hq => by
              simp [hq, comp_zero]]
            simp only [↓reduceDIte, eqHom_rfl, C.comp_id, C.id_comp, ← C.tensor_comp]
          · rw [listSum_map_zero (intRange Y.lo Y.hi) _ fun q hq => by
              have hne : q ≠ p := fun h => hpY (h ▸ hq); simp [hne, comp_zero]]
            rw [zero_of_id_zero_left C (Y.zero_outside p (outside_of_not_mem_intRange hpY)) C.inr,
                zero_comp, tensor_zero_left]
        rw [hTX, hTY, ← C.tensor_add_left, C.biprod_id, C.tensor_id]
      · simp only [hrp, ↓reduceDIte]
        have hTX : listSum ((intRange X.lo X.hi).map fun q =>
            C.comp (if h : q = r + 1 then
                C.tensorHom (C.comp (C.inl (Y := Y.obj r)) (eqHom C X.obj h))
                  (eqHom C Z.obj (show n + 1 - q = n - r from h ▸ by omega))
              else 0)
              (if h : q = p + 1 then
                C.tensorHom (C.comp (eqHom C X.obj h.symm) (C.fst (Y := Y.obj p)))
                  (eqHom C Z.obj (show n - p = n + 1 - q from h.symm ▸ by omega))
              else 0)) = 0 := by
          apply listSum_map_zero (intRange X.lo X.hi)
          intro q _
          by_cases h1 : q = p + 1
          · have h2 : q ≠ r + 1 := by omega
            simp [h2, zero_comp]
          · simp [h1, comp_zero]
        have hTY : listSum ((intRange Y.lo Y.hi).map fun q =>
            C.comp (if h : q = r then
                C.tensorHom (C.comp (C.inr (X := X.obj (r + 1))) (eqHom C Y.obj h))
                  (eqHom C Z.obj (show n - q = n - r from h ▸ rfl))
              else 0)
              (if h : q = p then
                C.tensorHom (C.comp (eqHom C Y.obj h.symm) (C.snd (X := X.obj (p + 1))))
                  (eqHom C Z.obj (show n - p = n - q from h.symm ▸ rfl))
              else 0)) = 0 := by
          apply listSum_map_zero (intRange Y.lo Y.hi)
          intro q _
          by_cases h1 : q = p
          · subst h1
            have h2 : q ≠ r := fun h => hrp h.symm
            simp [h2, zero_comp]
          · simp [h1, comp_zero]
        rw [hTX, hTY, add_zero])
    (fun n => by
      dsimp only [coneComplex, coneObj, totalTensor, totalTensorObj]
      rw [C.add_comp, C.comp_add, C.comp_add]
      rw [← C.comp_assoc C.inl, C.comp_assoc (biprodMatrix C _ (intRange X.lo X.hi) _ _ _), biprodMatrix_comp]
      rw [← C.comp_assoc C.inl, C.comp_assoc (biprodMatrix C _ (intRange X.lo X.hi) _ _ _), biprodMatrix_comp]
      rw [← C.comp_assoc C.inr, C.comp_assoc (biprodMatrix C _ (intRange Y.lo Y.hi) _ _ _), biprodMatrix_comp]
      rw [← C.comp_assoc C.inr, C.comp_assoc (biprodMatrix C _ (intRange Y.lo Y.hi) _ _ _), biprodMatrix_comp]
      have hndC := intRange_nodup (min (X.lo - 1) Y.lo) (max (X.hi - 1) Y.hi)
      have hXX : biprodMatrix C (intRange X.lo X.hi) (intRange X.lo X.hi)
          (fun q => C.tensorObj (X.obj q) (Z.obj (n + 1 - q)))
          (fun r => C.tensorObj (X.obj r) (Z.obj (n + 1 - r)))
          (fun q r => listSum ((intRange (min (X.lo - 1) Y.lo) (max (X.hi - 1) Y.hi)).map fun p =>
            C.comp
              (if h : r = p + 1 then
                C.tensorHom (C.comp (eqHom C X.obj h.symm) (C.fst (Y := Y.obj p)))
                  (eqHom C Z.obj (show n - p = n + 1 - r from h.symm ▸ by omega))
              else 0)
              (if h : q = p + 1 then
                C.tensorHom (C.comp (C.inl (Y := Y.obj p)) (eqHom C X.obj h))
                  (eqHom C Z.obj (show n + 1 - q = n - p from h ▸ by omega))
              else 0))) = C.id (finBiprod C (intRange X.lo X.hi) fun p => C.tensorObj (X.obj p) (Z.obj (n + 1 - p))) := by
        rw [← biprodMatrix_id C (intRange X.lo X.hi) (intRange_nodup X.lo X.hi)]
        apply biprodMatrix_congr C
        intro q hq r _
        have hq1 : q - 1 ∈ intRange (min (X.lo - 1) Y.lo) (max (X.hi - 1) Y.hi) := by
          rw [mem_intRange] at hq ⊢; omega
        rw [listSum_map_single _ hndC (q - 1) hq1 _ fun p _ hp => by
          have hne : q ≠ p + 1 := by omega
          simp [hne, comp_zero]]
        by_cases hrq : r = q
        · subst r
          have hadd : q = q - 1 + 1 := by omega
          rw [dif_pos hadd, dif_pos hadd]
          rw [← C.tensor_comp, ← C.comp_assoc (eqHom C X.obj _), C.comp_assoc C.fst C.inl,
              C.fst_inl, C.id_comp, eqHom_trans, eqHom_trans, eqHom_rfl, eqHom_rfl, C.tensor_id]
          simp only [↓reduceDIte]
        · have hne : r ≠ q - 1 + 1 := by omega
          simp only [hrq, hne, ↓reduceDIte, zero_comp]
      have hXY : biprodMatrix C (intRange Y.lo Y.hi) (intRange X.lo X.hi)
          (fun q => C.tensorObj (Y.obj q) (Z.obj (n - q)))
          (fun r => C.tensorObj (X.obj r) (Z.obj (n + 1 - r)))
          (fun q r => listSum ((intRange (min (X.lo - 1) Y.lo) (max (X.hi - 1) Y.hi)).map fun p =>
            C.comp
              (if h : r = p + 1 then
                C.tensorHom (C.comp (eqHom C X.obj h.symm) C.fst)
                  (eqHom C Z.obj (show n - p = n + 1 - r from h.symm ▸ by omega))
              else 0)
              (if h : q = p then
                C.tensorHom (C.comp C.inr (eqHom C Y.obj h))
                  (eqHom C Z.obj (show n - q = n - p from h ▸ rfl))
              else 0))) = 0 := by
        rw [biprodMatrix_congr C _ _ _ _ _ (fun _ _ => 0) fun q _ r _ => by
          apply listSum_map_zero _
          intro p _
          by_cases h1 : q = p
          · by_cases h2 : r = p + 1
            · simp only [h1, h2, ↓reduceDIte, ← C.tensor_comp]
              rw [← C.comp_assoc (eqHom C X.obj _), C.comp_assoc C.fst C.inr, C.fst_inr,
                  zero_comp, comp_zero, tensor_zero_left]
            · simp [h2, zero_comp]
          · simp [h1, comp_zero]]
        exact biprodMatrix_zero C _ _ _ _
      have hYX : biprodMatrix C (intRange X.lo X.hi) (intRange Y.lo Y.hi)
          (fun q => C.tensorObj (X.obj q) (Z.obj (n + 1 - q)))
          (fun r => C.tensorObj (Y.obj r) (Z.obj (n - r)))
          (fun q r => listSum ((intRange (min (X.lo - 1) Y.lo) (max (X.hi - 1) Y.hi)).map fun p =>
            C.comp
              (if h : r = p then
                C.tensorHom (C.comp (eqHom C Y.obj h.symm) C.snd)
                  (eqHom C Z.obj (show n - p = n - r from h.symm ▸ rfl))
              else 0)
              (if h : q = p + 1 then
                C.tensorHom (C.comp C.inl (eqHom C X.obj h))
                  (eqHom C Z.obj (show n + 1 - q = n - p from h ▸ by omega))
              else 0))) = 0 := by
        rw [biprodMatrix_congr C _ _ _ _ _ (fun _ _ => 0) fun q _ r _ => by
          apply listSum_map_zero _
          intro p _
          by_cases h1 : q = p + 1
          · by_cases h2 : r = p
            · simp only [h1, h2, ↓reduceDIte, ← C.tensor_comp]
              rw [← C.comp_assoc (eqHom C Y.obj _), C.comp_assoc C.snd C.inl, C.snd_inl,
                  zero_comp, comp_zero, tensor_zero_left]
            · simp [h2, zero_comp]
          · simp [h1, comp_zero]]
        exact biprodMatrix_zero C _ _ _ _
      have hYY : biprodMatrix C (intRange Y.lo Y.hi) (intRange Y.lo Y.hi)
          (fun q => C.tensorObj (Y.obj q) (Z.obj (n - q)))
          (fun r => C.tensorObj (Y.obj r) (Z.obj (n - r)))
          (fun q r => listSum ((intRange (min (X.lo - 1) Y.lo) (max (X.hi - 1) Y.hi)).map fun p =>
            C.comp
              (if h : r = p then
                C.tensorHom (C.comp (eqHom C Y.obj h.symm) (C.snd (X := X.obj (p + 1))))
                  (eqHom C Z.obj (show n - p = n - r from h.symm ▸ rfl))
              else 0)
              (if h : q = p then
                C.tensorHom (C.comp (C.inr (X := X.obj (p + 1))) (eqHom C Y.obj h))
                  (eqHom C Z.obj (show n - q = n - p from h ▸ rfl))
              else 0))) = C.id (finBiprod C (intRange Y.lo Y.hi) fun p => C.tensorObj (Y.obj p) (Z.obj (n - p))) := by
        rw [← biprodMatrix_id C (intRange Y.lo Y.hi) (intRange_nodup Y.lo Y.hi)]
        apply biprodMatrix_congr C
        intro q hq r _
        have hq_mem : q ∈ intRange (min (X.lo - 1) Y.lo) (max (X.hi - 1) Y.hi) := by
          rw [mem_intRange] at hq ⊢; omega
        rw [listSum_map_single _ hndC q hq_mem _ fun p _ hp => by
          have hne : q ≠ p := fun h => hp h.symm
          simp [hne, comp_zero]]
        by_cases hrq : r = q
        · subst r
          simp only [↓reduceDIte, eqHom_rfl, C.id_comp, C.comp_id, ← C.tensor_comp, C.snd_inr, C.tensor_id]
        · simp [hrq, zero_comp]
      rw [hXX, hXY, hYX, hYY, C.id_comp, C.id_comp, zero_comp, zero_comp, comp_zero, comp_zero,
          add_zero, zero_add, C.biprod_id])

private lemma coneRightTensorIso_compat {C : AddMonoidalCat} {X Y : BoundedComplex C}
    (φ : ChainMap X Y) (Z : BoundedComplex C) :
    (∀ n, (compChainMap (coneRightTensorIso φ Z).toFun (totalTensorMap (coneInMap φ) (idChainMap Z))).f n =
      (coneInMap (totalTensorMap φ (idChainMap Z))).f n) ∧
    (∀ n, (compChainMap (coneOutMap (totalTensorMap φ (idChainMap Z))) (coneRightTensorIso φ Z).toFun).f n =
      (compChainMap (leftShiftIso X Z).toFun (totalTensorMap (coneOutMap φ) (idChainMap Z))).f n) := by
  constructor
  · intro n
    dsimp only [compChainMap, coneRightTensorIso, mkChainIso, totalTensorMap, totalTensorMapDeg,
                coneInMap, idChainMap, coneComplex, coneObj, totalTensor, totalTensorObj]
    rw [inl_add_inr_comp,
        biprodMatrix_comp C (intRange Y.lo Y.hi) (intRange (min (X.lo - 1) Y.lo) (max (X.hi - 1) Y.hi)) (intRange X.lo X.hi)
          (fun p => C.tensorObj (Y.obj p) (Z.obj (n - p)))
          (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n - p)))
          (fun p => C.tensorObj (X.obj p) (Z.obj (n + 1 - p))),
        biprodMatrix_comp C (intRange Y.lo Y.hi) (intRange (min (X.lo - 1) Y.lo) (max (X.hi - 1) Y.hi)) (intRange Y.lo Y.hi)
          (fun p => C.tensorObj (Y.obj p) (Z.obj (n - p)))
          (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n - p)))
          (fun p => C.tensorObj (Y.obj p) (Z.obj (n - p)))]
    have hndC := intRange_nodup (min (X.lo - 1) Y.lo) (max (X.hi - 1) Y.hi)
    have hX0 : biprodMatrix C (intRange Y.lo Y.hi) (intRange X.lo X.hi)
        (fun p => C.tensorObj (Y.obj p) (Z.obj (n - p)))
        (fun r => C.tensorObj (X.obj r) (Z.obj (n + 1 - r)))
        (fun p r => listSum ((intRange (min (X.lo - 1) Y.lo) (max (X.hi - 1) Y.hi)).map fun q =>
          C.comp
            (if h : r = q + 1 then
              C.tensorHom (C.comp (eqHom C X.obj h.symm) C.fst)
                (eqHom C Z.obj (show n - q = n + 1 - r from h.symm ▸ by omega))
            else 0)
            (if h : q = p then
              C.tensorHom (C.comp (eqHom C (coneObj (X := X) (Y := Y)) h.symm) C.inr)
                (C.comp (eqHom C Z.obj (congrArg (n - ·) h.symm)) (C.id (Z.obj (n - p))))
            else 0))) = 0 := by
      rw [biprodMatrix_congr C _ _ _ _ _ (fun _ _ => 0) fun p _ r _ => by
        apply listSum_map_zero _
        intro q _
        by_cases h1 : q = p
        · subst h1
          by_cases h2 : r = q + 1
          · simp only [h2, ↓reduceDIte, eqHom_rfl]
            change C.comp (C.tensorHom (C.comp (eqHom C X.obj _) C.fst) (eqHom C Z.obj _))
              (C.tensorHom (C.comp (C.id (C.biprod (X.obj (q + 1)) (Y.obj q))) C.inr)
                (C.comp (C.id (Z.obj (n - q))) (C.id (Z.obj (n - q))))) = 0
            rw [C.id_comp, C.id_comp, ← C.tensor_comp, ← C.comp_assoc (eqHom C X.obj _), C.fst_inr,
                comp_zero, tensor_zero_left]
          · simp [h2, zero_comp]
        · simp [h1, comp_zero]]
      exact biprodMatrix_zero C _ _ _ _
    have hYid : biprodMatrix C (intRange Y.lo Y.hi) (intRange Y.lo Y.hi)
        (fun p => C.tensorObj (Y.obj p) (Z.obj (n - p)))
        (fun r => C.tensorObj (Y.obj r) (Z.obj (n - r)))
        (fun p r => listSum ((intRange (min (X.lo - 1) Y.lo) (max (X.hi - 1) Y.hi)).map fun q =>
          C.comp
            (if h : r = q then
              C.tensorHom (C.comp (eqHom C Y.obj h.symm) C.snd)
                (eqHom C Z.obj (show n - q = n - r from h.symm ▸ rfl))
            else 0)
            (if h : q = p then
              C.tensorHom (C.comp (eqHom C (coneObj (X := X) (Y := Y)) h.symm) C.inr)
                (C.comp (eqHom C Z.obj (congrArg (n - ·) h.symm)) (C.id (Z.obj (n - p))))
            else 0))) = C.id (finBiprod C (intRange Y.lo Y.hi) fun p => C.tensorObj (Y.obj p) (Z.obj (n - p))) := by
      rw [← biprodMatrix_id C (intRange Y.lo Y.hi) (intRange_nodup Y.lo Y.hi)]
      apply biprodMatrix_congr C
      intro p hp r _
      have hp_mem : p ∈ intRange (min (X.lo - 1) Y.lo) (max (X.hi - 1) Y.hi) := by
        rw [mem_intRange] at hp ⊢; omega
      rw [listSum_map_single _ hndC p hp_mem _ fun q _ hq => by simp [hq, comp_zero]]
      by_cases hrp : r = p
      · subst r
        simp only [↓reduceDIte, eqHom_rfl]
        change C.comp (C.tensorHom (C.comp (C.id (Y.obj p)) C.snd) (C.id (Z.obj (n - p))))
          (C.tensorHom (C.comp (C.id (C.biprod (X.obj (p + 1)) (Y.obj p))) C.inr)
            (C.comp (C.id (Z.obj (n - p))) (C.id (Z.obj (n - p))))) = _
        rw [C.id_comp, C.id_comp, C.id_comp, ← C.tensor_comp, C.snd_inr, C.id_comp, C.tensor_id]
      · simp [hrp, zero_comp]
    refine (congrArg₂ (· + ·) (congrArg (C.comp C.inl) hX0) (congrArg (C.comp C.inr) hYid)).trans ?_
    rw [comp_zero, zero_add, C.comp_id]
  · intro n
    dsimp only [compChainMap, coneRightTensorIso, leftShiftIso, mkChainIso, totalTensorMap,
                totalTensorMapDeg, coneOutMap, idChainMap, coneComplex, coneObj, shiftComplex,
                totalTensor, totalTensorObj]
    refine (fst_comp_inl_add_inr C _ _).trans ?_
    refine Eq.trans ?_ (biprodMatrix_comp C
      (intRange (min (X.lo - 1) Y.lo) (max (X.hi - 1) Y.hi))
      (intRange (X.lo - 1) (X.hi - 1))
      (intRange X.lo X.hi)
      (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n - p)))
      (fun p => C.tensorObj (X.obj (p + 1)) (Z.obj (n - p)))
      (fun p => C.tensorObj (X.obj p) (Z.obj (n + 1 - p))) _ _).symm
    apply biprodMatrix_congr C
    intro p hp r hr
    have hndS := intRange_nodup (X.lo - 1) (X.hi - 1)
    by_cases hrp : r = p + 1
    · subst hrp
      have hpS : p ∈ intRange (X.lo - 1) (X.hi - 1) := by rw [mem_intRange] at hr ⊢; omega
      rw [listSum_map_single (intRange (X.lo - 1) (X.hi - 1)) hndS p hpS _ fun q _ hq => by
        have hne : p + 1 ≠ q + 1 := by omega
        rw [dif_neg hne]; exact zero_comp C _]
      simp only [↓reduceDIte, eqHom_rfl]
      rw [← C.tensor_comp, C.id_comp, C.id_comp, C.comp_id, C.comp_id]
    · simp only [hrp, ↓reduceDIte]
      symm
      apply listSum_map_zero (intRange (X.lo - 1) (X.hi - 1))
      intro q _
      by_cases hq : q = p
      · subst hq; simp [hrp, zero_comp]
      · simp only [hq, ↓reduceDIte]; exact comp_zero C _

private def coneLeftTensorIso {C : AddMonoidalCat} {X Y : BoundedComplex C}
    (Z : BoundedComplex C) (φ : ChainMap X Y) :
    ChainIso (totalTensor Z (coneComplex φ)) (coneComplex (totalTensorMap (idChainMap Z) φ)) :=
  mkChainIso
    { f := fun n =>
        C.comp C.inl
          (biprodMatrix C (intRange Z.lo Z.hi) (intRange Z.lo Z.hi)
            (fun p => C.tensorObj (Z.obj p) (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p))))
            (fun q => C.tensorObj (Z.obj q) (X.obj (n + 1 - q)))
            (fun p q => if h : q = p then
              signSmul p (C.tensorHom (eqHom C Z.obj h.symm)
                (C.comp (eqHom C X.obj (show n - p + 1 = n + 1 - q from h.symm ▸ by omega)) C.fst))
            else 0)) +
        C.comp C.inr
          (biprodMatrix C (intRange Z.lo Z.hi) (intRange Z.lo Z.hi)
            (fun p => C.tensorObj (Z.obj p) (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p))))
            (fun q => C.tensorObj (Z.obj q) (Y.obj (n - q)))
            (fun p q => if h : q = p then
              C.tensorHom (eqHom C Z.obj h.symm)
                (C.comp (eqHom C Y.obj (show n - p = n - q from h.symm ▸ rfl)) C.snd)
            else 0))
      comm := fun n => by
        change C.comp (coneDiff (totalTensorMap (idChainMap Z) φ) n) _ =
          C.comp _ (totalTensorDiff Z (coneComplex φ) n)
        dsimp only [coneComplex, coneDiff, totalTensorDiff, totalTensorMap]
        refine (cone_comm_lhs C _ _ _ _ _).trans ?_
        refine Eq.trans ?_ (inl_add_inr_comp C _ _ _).symm
        have hndZ := intRange_nodup Z.lo Z.hi
        congr 1
        · congr 1
          refine (neg_comp C _ _).trans ?_
          refine (congrArg Neg.neg (biprodMatrix_comp C _ _ _ _ _ _ _ _)).trans ?_
          refine (biprodMatrix_neg C _ _ _ _ _).symm.trans ?_
          refine Eq.trans ?_ (biprodMatrix_comp C _ _ _ _ _ _ _ _).symm
          apply biprodMatrix_congr C
          intro p hp r hr
          rw [listSum_map_single (intRange Z.lo Z.hi) hndZ p hp _ fun q _ hq => by simp [hq, comp_zero]]
          rw [listSum_map_single (intRange Z.lo Z.hi) hndZ r hr _ fun q _ hq => by
            have hne : r ≠ q := fun h => hq h.symm; simp [hne, zero_comp]]
          unfold totalTensorDiffEntry
          by_cases hrp : r = p
          · subst r
            simp only [↓reduceDIte, eqHom_rfl]
            rw [signSmul_comp_right, signSmul_comp_left, ← C.tensor_comp, ← C.tensor_comp,
                C.id_comp]
            rw [signSmul_comp_right, signSmul_comp_left, signSmul_comp_right, signSmul_comp_right,
                signSmul_tensor_right, signSmul_tensor_right, signSmul_signSmul, signSmul_signSmul]
            have h1 : n - p + 1 = n + 1 - p := by omega
            have hcomm_fst : C.comp C.fst (eqHom C (fun k => C.biprod (X.obj (k + 1)) (Y.obj k)) h1) =
                C.comp (eqHom C X.obj (congrArg (· + 1) h1)) C.fst := by
              generalize hm : (n + 1 - p : ℤ) = m at h1 ⊢
              subst h1; rw [eqHom_rfl, eqHom_rfl, C.comp_id, C.id_comp]
            rw [← C.comp_assoc (eqHom C X.obj _) C.fst, C.comp_assoc C.fst, hcomm_fst,
                ← C.comp_assoc (eqHom C X.obj _) C.fst, C.comp_assoc (eqHom C X.obj _) (eqHom C X.obj _), eqHom_trans,
                C.comp_add, C.comp_assoc C.fst C.inl, C.fst_inl, C.id_comp,
                C.comp_assoc C.fst C.inr, C.fst_inr, zero_comp, add_zero,
                C.comp_assoc (eqHom C X.obj _), comp_neg, neg_comp, tensor_neg_right]
            congr 2
            rw [C.comp_assoc (C.comp (eqHom C X.obj _) (X.d (n + 1 - p))), ← C.comp_assoc (eqHom C X.obj _), ← eqHom_comp_d C X h1, C.comp_assoc (eqHom C X.obj _), eqHom_trans]
          · by_cases hrp1 : r = p + 1
            · subst hrp1
              have hne : p + 1 ≠ p := by omega
              simp only [↓reduceDIte, hne, eqHom_rfl]
              rw [signSmul_comp_right, signSmul_comp_left, ← C.tensor_comp, ← C.tensor_comp,
                  C.id_comp, C.comp_id, C.id_comp, signSmul_add_one]
              congr 2
              have h1 : n - p = n + 1 - (p + 1) := by omega
              have hcomm_fst : C.comp C.fst (eqHom C (fun k => C.biprod (X.obj (k + 1)) (Y.obj k)) h1) =
                  C.comp (eqHom C X.obj (congrArg (· + 1) h1)) C.fst := by
                generalize hm : (n + 1 - (p + 1) : ℤ) = m at h1 ⊢
                subst h1; rw [eqHom_rfl, eqHom_rfl, C.comp_id, C.id_comp]
              rw [← C.comp_assoc (eqHom C X.obj _), hcomm_fst, C.comp_assoc, eqHom_trans,
                  C.comp_assoc, eqHom_trans]
            · simp [hrp, hrp1, comp_zero, zero_comp, neg_zero']
        · congr 1
          dsimp only [totalTensorMapDeg]
          refine (congrArg₂ (· + ·) (biprodMatrix_comp C _ _ _ _ _ _ _ _) (biprodMatrix_comp C _ _ _ _ _ _ _ _)).trans ?_
          refine (biprodMatrix_add C _ _ _ _ _ _).symm.trans ?_
          refine Eq.trans ?_ (biprodMatrix_comp C _ _ _ _ _ _ _ _).symm
          apply biprodMatrix_congr C
          intro p hp r hr
          rw [listSum_map_single (intRange Z.lo Z.hi) hndZ p hp _ fun q _ hq => by simp [hq, comp_zero]]
          rw [listSum_map_single (intRange Z.lo Z.hi) hndZ p hp _ fun q _ hq => by simp [hq, comp_zero]]
          rw [listSum_map_single (intRange Z.lo Z.hi) hndZ r hr _ fun q _ hq => by
            have hne : r ≠ q := fun h => hq h.symm; simp [hne, zero_comp]]
          unfold totalTensorDiffEntry
          by_cases hrp : r = p
          · subst r
            simp only [↓reduceDIte, idChainMap, eqHom_rfl]
            rw [signSmul_comp_right, ← C.tensor_comp, ← C.tensor_comp, ← C.tensor_comp,
                C.id_comp, C.id_comp, C.id_comp, ← signSmul_tensor_right, ← C.tensor_add_right]
            congr 1
            have h1 : n - p + 1 = n + 1 - p := by omega
            have hcomm_snd : C.comp C.snd (eqHom C (fun k => C.biprod (X.obj (k + 1)) (Y.obj k)) h1) =
                C.comp (eqHom C Y.obj h1) C.snd := by
              generalize hm : (n + 1 - p : ℤ) = m at h1 ⊢
              subst h1; rw [eqHom_rfl, eqHom_rfl, C.comp_id, C.id_comp]
            rw [C.id_comp, C.id_comp, signSmul_comp_right, signSmul_comp_left,
                signSmul_comp_right, signSmul_comp_right, ← signSmul_add]
            congr 1
            rw [C.comp_assoc C.snd, hcomm_snd, ← C.comp_assoc (eqHom C Y.obj h1), ← C.comp_assoc (eqHom C Y.obj _)]
            rw [C.comp_add, C.comp_assoc C.snd C.inl, C.snd_inl, zero_comp, zero_add,
                C.comp_assoc C.snd C.inr, C.snd_inr, C.id_comp, C.comp_add, C.comp_assoc (eqHom C Y.obj _),
                C.comp_assoc (eqHom C Y.obj _), eqHom_comp_map C φ h1, ← C.comp_assoc (φ.f (n + 1 - p))]
          · by_cases hrp1 : r = p + 1
            · subst hrp1
              have hne : p + 1 ≠ p := by omega
              simp only [↓reduceDIte, hne, eqHom_rfl, zero_comp, zero_add]
              rw [← C.tensor_comp, ← C.tensor_comp, C.id_comp, C.comp_id, C.id_comp]
              congr 1
              · exact (C.id_comp _).symm
              · have h1 : n - p = n + 1 - (p + 1) := by omega
                have hcomm_snd : C.comp C.snd (eqHom C (fun k => C.biprod (X.obj (k + 1)) (Y.obj k)) h1) =
                    C.comp (eqHom C Y.obj h1) C.snd := by
                  generalize hm : (n + 1 - (p + 1) : ℤ) = m at h1 ⊢
                  subst h1; rw [eqHom_rfl, eqHom_rfl, C.comp_id, C.id_comp]
                rw [C.id_comp, hcomm_snd]
            · simp [hrp, hrp1, comp_zero, zero_comp, add_zero] }
    (fun n =>
      C.comp
        (biprodMatrix C (intRange Z.lo Z.hi) (intRange Z.lo Z.hi)
          (fun q => C.tensorObj (Z.obj q) (X.obj (n + 1 - q)))
          (fun p => C.tensorObj (Z.obj p) (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p))))
          (fun q p => if h : p = q then
            signSmul q (C.tensorHom (eqHom C Z.obj h.symm)
              (C.comp C.inl (eqHom C X.obj (show n + 1 - q = n - p + 1 from h.symm ▸ by omega))))
          else 0))
        C.fst +
      C.comp
        (biprodMatrix C (intRange Z.lo Z.hi) (intRange Z.lo Z.hi)
          (fun q => C.tensorObj (Z.obj q) (Y.obj (n - q)))
          (fun p => C.tensorObj (Z.obj p) (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p))))
          (fun q p => if h : p = q then
            C.tensorHom (eqHom C Z.obj h.symm)
              (C.comp C.inr (eqHom C Y.obj (show n - q = n - p from h.symm ▸ rfl)))
          else 0))
        C.snd)
    (fun n => by
      dsimp only [coneComplex, coneObj, totalTensor, totalTensorObj]
      rw [C.add_comp, C.comp_add, C.comp_add]
      rw [← C.comp_assoc (biprodMatrix C _ _ (fun q => C.tensorObj (Z.obj q) (X.obj (n + 1 - q))) _ _),
          C.comp_assoc C.fst C.inl, C.fst_inl, C.id_comp]
      rw [← C.comp_assoc (biprodMatrix C _ _ (fun q => C.tensorObj (Z.obj q) (X.obj (n + 1 - q))) _ _),
          C.comp_assoc C.fst C.inr, C.fst_inr, zero_comp, comp_zero, add_zero]
      rw [← C.comp_assoc (biprodMatrix C _ _ (fun q => C.tensorObj (Z.obj q) (Y.obj (n - q))) _ _),
          C.comp_assoc C.snd C.inl, C.snd_inl, zero_comp, comp_zero, zero_add]
      rw [← C.comp_assoc (biprodMatrix C _ _ (fun q => C.tensorObj (Z.obj q) (Y.obj (n - q))) _ _),
          C.comp_assoc C.snd C.inr, C.snd_inr, C.id_comp]
      rw [biprodMatrix_comp, biprodMatrix_comp, ← biprodMatrix_add]
      rw [← biprodMatrix_id C (intRange Z.lo Z.hi) (intRange_nodup _ _)]
      apply biprodMatrix_congr C
      intro p hp r _
      have hndZ := intRange_nodup Z.lo Z.hi
      rw [listSum_map_single (intRange Z.lo Z.hi) hndZ p hp _ fun q _ hq => by simp [hq, comp_zero]]
      rw [listSum_map_single (intRange Z.lo Z.hi) hndZ p hp _ fun q _ hq => by simp [hq, comp_zero]]
      by_cases hrp : r = p
      · subst r
        simp only [↓reduceDIte, eqHom_rfl]
        rw [signSmul_comp_left, signSmul_comp_right, signSmul_signSmul,
            ← C.tensor_comp, ← C.tensor_comp, C.id_comp, C.id_comp,
            ← C.comp_assoc C.inl, C.comp_assoc (eqHom C X.obj _), eqHom_trans, eqHom_rfl, C.id_comp,
            C.comp_id, ← C.tensor_add_right, C.biprod_id, C.tensor_id]
      · simp [hrp, zero_comp, add_zero])
    (fun n => by
      dsimp only [coneComplex, coneObj, totalTensor, totalTensorObj]
      rw [C.add_comp, C.comp_add, C.comp_add]
      rw [← C.comp_assoc C.inl, C.comp_assoc (biprodMatrix C _ _ _ (fun q => C.tensorObj (Z.obj q) (X.obj (n + 1 - q))) _), biprodMatrix_comp]
      rw [← C.comp_assoc C.inl, C.comp_assoc (biprodMatrix C _ _ _ (fun q => C.tensorObj (Z.obj q) (X.obj (n + 1 - q))) _), biprodMatrix_comp]
      rw [← C.comp_assoc C.inr, C.comp_assoc (biprodMatrix C _ _ _ (fun q => C.tensorObj (Z.obj q) (Y.obj (n - q))) _), biprodMatrix_comp]
      rw [← C.comp_assoc C.inr, C.comp_assoc (biprodMatrix C _ _ _ (fun q => C.tensorObj (Z.obj q) (Y.obj (n - q))) _), biprodMatrix_comp]
      have hndZ := intRange_nodup Z.lo Z.hi
      have hXX : biprodMatrix C (intRange Z.lo Z.hi) (intRange Z.lo Z.hi)
          (fun q => C.tensorObj (Z.obj q) (X.obj (n + 1 - q)))
          (fun r => C.tensorObj (Z.obj r) (X.obj (n + 1 - r)))
          (fun q r => listSum ((intRange Z.lo Z.hi).map fun p =>
            C.comp
              (if h : r = p then
                signSmul p (C.tensorHom (eqHom C Z.obj h.symm)
                  (C.comp (eqHom C X.obj (show n - p + 1 = n + 1 - r from h.symm ▸ by omega)) (C.fst (Y := Y.obj (n - p)))))
              else 0)
              (if h : p = q then
                signSmul q (C.tensorHom (eqHom C Z.obj h.symm)
                  (C.comp (C.inl (Y := Y.obj (n - p))) (eqHom C X.obj (show n + 1 - q = n - p + 1 from h.symm ▸ by omega))))
              else 0))) = C.id (finBiprod C (intRange Z.lo Z.hi) fun p => C.tensorObj (Z.obj p) (X.obj (n + 1 - p))) := by
        rw [← biprodMatrix_id C (intRange Z.lo Z.hi) hndZ]
        apply biprodMatrix_congr C
        intro q hq r _
        rw [listSum_map_single (intRange Z.lo Z.hi) hndZ q hq _ fun p _ hp => by simp [hp, comp_zero]]
        by_cases hrq : r = q
        · subst r
          simp only [↓reduceDIte, eqHom_rfl]
          rw [signSmul_comp_left, signSmul_comp_right, signSmul_signSmul, ← C.tensor_comp, C.id_comp,
              ← C.comp_assoc (eqHom C X.obj _), C.comp_assoc C.fst C.inl, C.fst_inl, C.id_comp,
              eqHom_trans, eqHom_rfl, C.tensor_id]
        · simp [hrq, zero_comp]
      have hXY : biprodMatrix C (intRange Z.lo Z.hi) (intRange Z.lo Z.hi)
          (fun q => C.tensorObj (Z.obj q) (Y.obj (n - q)))
          (fun r => C.tensorObj (Z.obj r) (X.obj (n + 1 - r)))
          (fun q r => listSum ((intRange Z.lo Z.hi).map fun p =>
            C.comp
              (if h : r = p then
                signSmul p (C.tensorHom (eqHom C Z.obj h.symm)
                  (C.comp (eqHom C X.obj (show n - p + 1 = n + 1 - r from h.symm ▸ by omega)) C.fst))
              else 0)
              (if h : p = q then
                C.tensorHom (eqHom C Z.obj h.symm)
                  (C.comp C.inr (eqHom C Y.obj (show n - q = n - p from h.symm ▸ rfl)))
              else 0))) = 0 := by
        rw [biprodMatrix_congr C _ _ _ _ _ (fun _ _ => 0) fun q hq r _ => by
          rw [listSum_map_single (intRange Z.lo Z.hi) hndZ q hq _ fun p _ hp => by simp [hp, comp_zero]]
          by_cases hrq : r = q
          · subst r
            simp only [↓reduceDIte, eqHom_rfl, signSmul_comp_left, ← C.tensor_comp,
                       ← C.comp_assoc (eqHom C X.obj _), C.comp_assoc C.fst C.inr, C.fst_inr,
                       zero_comp, comp_zero, tensor_zero_right, signSmul_zero]
          · simp [hrq, zero_comp]]
        exact biprodMatrix_zero C _ _ _ _
      have hYX : biprodMatrix C (intRange Z.lo Z.hi) (intRange Z.lo Z.hi)
          (fun q => C.tensorObj (Z.obj q) (X.obj (n + 1 - q)))
          (fun r => C.tensorObj (Z.obj r) (Y.obj (n - r)))
          (fun q r => listSum ((intRange Z.lo Z.hi).map fun p =>
            C.comp
              (if h : r = p then
                C.tensorHom (eqHom C Z.obj h.symm)
                  (C.comp (eqHom C Y.obj (show n - p = n - r from h.symm ▸ rfl)) C.snd)
              else 0)
              (if h : p = q then
                signSmul q (C.tensorHom (eqHom C Z.obj h.symm)
                  (C.comp C.inl (eqHom C X.obj (show n + 1 - q = n - p + 1 from h.symm ▸ by omega))))
              else 0))) = 0 := by
        rw [biprodMatrix_congr C _ _ _ _ _ (fun _ _ => 0) fun q hq r _ => by
          rw [listSum_map_single (intRange Z.lo Z.hi) hndZ q hq _ fun p _ hp => by simp [hp, comp_zero]]
          by_cases hrq : r = q
          · subst r
            simp only [↓reduceDIte, eqHom_rfl, C.id_comp, signSmul_comp_right, ← C.tensor_comp,
                       C.comp_assoc C.snd C.inl, C.snd_inl, zero_comp, tensor_zero_right, signSmul_zero]
          · simp [hrq, zero_comp]]
        exact biprodMatrix_zero C _ _ _ _
      have hYY : biprodMatrix C (intRange Z.lo Z.hi) (intRange Z.lo Z.hi)
          (fun q => C.tensorObj (Z.obj q) (Y.obj (n - q)))
          (fun r => C.tensorObj (Z.obj r) (Y.obj (n - r)))
          (fun q r => listSum ((intRange Z.lo Z.hi).map fun p =>
            C.comp
              (if h : r = p then
                C.tensorHom (eqHom C Z.obj h.symm)
                  (C.comp (eqHom C Y.obj (show n - p = n - r from h.symm ▸ rfl)) (C.snd (X := X.obj (n - p + 1))))
              else 0)
              (if h : p = q then
                C.tensorHom (eqHom C Z.obj h.symm)
                  (C.comp (C.inr (X := X.obj (n - p + 1))) (eqHom C Y.obj (show n - q = n - p from h.symm ▸ rfl)))
              else 0))) = C.id (finBiprod C (intRange Z.lo Z.hi) fun p => C.tensorObj (Z.obj p) (Y.obj (n - p))) := by
        rw [← biprodMatrix_id C (intRange Z.lo Z.hi) hndZ]
        apply biprodMatrix_congr C
        intro q hq r _
        rw [listSum_map_single (intRange Z.lo Z.hi) hndZ q hq _ fun p _ hp => by simp [hp, comp_zero]]
        by_cases hrq : r = q
        · subst r
          simp only [↓reduceDIte, eqHom_rfl, C.id_comp, C.comp_id, ← C.tensor_comp, C.snd_inr, C.tensor_id]
        · simp [hrq, zero_comp]
      rw [hXX, hXY, hYX, hYY, C.id_comp, C.id_comp, zero_comp, zero_comp, comp_zero, comp_zero,
          add_zero, zero_add, C.biprod_id])

private lemma coneLeftTensorIso_compat {C : AddMonoidalCat} {X Y : BoundedComplex C}
    (Z : BoundedComplex C) (φ : ChainMap X Y) :
    (∀ n, (compChainMap (coneLeftTensorIso Z φ).toFun (totalTensorMap (idChainMap Z) (coneInMap φ))).f n =
      (coneInMap (totalTensorMap (idChainMap Z) φ)).f n) ∧
    (∀ n, (compChainMap (coneOutMap (totalTensorMap (idChainMap Z) φ)) (coneLeftTensorIso Z φ).toFun).f n =
      (compChainMap (rightShiftIso Z X).toFun (totalTensorMap (idChainMap Z) (coneOutMap φ))).f n) := by
  have hndZ := intRange_nodup Z.lo Z.hi
  constructor
  · intro n
    dsimp only [compChainMap, coneLeftTensorIso, mkChainIso, totalTensorMap, totalTensorMapDeg,
                coneInMap, idChainMap, coneComplex, coneObj, totalTensor, totalTensorObj]
    rw [inl_add_inr_comp,
        biprodMatrix_comp C (intRange Z.lo Z.hi) (intRange Z.lo Z.hi) (intRange Z.lo Z.hi)
          (fun p => C.tensorObj (Z.obj p) (Y.obj (n - p)))
          (fun p => C.tensorObj (Z.obj p) (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p))))
          (fun p => C.tensorObj (Z.obj p) (X.obj (n + 1 - p))),
        biprodMatrix_comp C (intRange Z.lo Z.hi) (intRange Z.lo Z.hi) (intRange Z.lo Z.hi)
          (fun p => C.tensorObj (Z.obj p) (Y.obj (n - p)))
          (fun p => C.tensorObj (Z.obj p) (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p))))
          (fun p => C.tensorObj (Z.obj p) (Y.obj (n - p)))]
    have hX0 : biprodMatrix C (intRange Z.lo Z.hi) (intRange Z.lo Z.hi)
        (fun p => C.tensorObj (Z.obj p) (Y.obj (n - p)))
        (fun r => C.tensorObj (Z.obj r) (X.obj (n + 1 - r)))
        (fun p r => listSum ((intRange Z.lo Z.hi).map fun q =>
          C.comp
            (if h : r = q then
              signSmul q (C.tensorHom (eqHom C Z.obj h.symm)
                (C.comp (eqHom C X.obj (show n - q + 1 = n + 1 - r from h.symm ▸ by omega)) C.fst))
            else 0)
            (if h : q = p then
              C.tensorHom (C.comp (eqHom C Z.obj h.symm) (C.id (Z.obj p)))
                (C.comp (eqHom C (coneObj (X := X) (Y := Y)) (congrArg (n - ·) h.symm)) C.inr)
            else 0))) = 0 := by
      rw [biprodMatrix_congr C _ _ _ _ _ (fun _ _ => 0) fun p hp r _ => by
        rw [listSum_map_single (intRange Z.lo Z.hi) hndZ p hp _ fun q _ hq => by simp [hq, comp_zero]]
        by_cases hrp : r = p
        · subst r
          simp only [↓reduceDIte, eqHom_rfl]
          change C.comp (signSmul p (C.tensorHom (C.id (Z.obj p)) (C.comp (eqHom C X.obj _) C.fst)))
            (C.tensorHom (C.comp (C.id (Z.obj p)) (C.id (Z.obj p)))
              (C.comp (C.id (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p)))) C.inr)) = 0
          rw [C.id_comp, C.id_comp, signSmul_comp_left, ← C.tensor_comp,
              ← C.comp_assoc (eqHom C X.obj _), C.fst_inr, comp_zero, tensor_zero_right, signSmul_zero]
        · simp [hrp, zero_comp]]
      exact biprodMatrix_zero C _ _ _ _
    have hYid : biprodMatrix C (intRange Z.lo Z.hi) (intRange Z.lo Z.hi)
        (fun p => C.tensorObj (Z.obj p) (Y.obj (n - p)))
        (fun r => C.tensorObj (Z.obj r) (Y.obj (n - r)))
        (fun p r => listSum ((intRange Z.lo Z.hi).map fun q =>
          C.comp
            (if h : r = q then
              C.tensorHom (eqHom C Z.obj h.symm)
                (C.comp (eqHom C Y.obj (show n - q = n - r from h.symm ▸ rfl)) C.snd)
            else 0)
            (if h : q = p then
              C.tensorHom (C.comp (eqHom C Z.obj h.symm) (C.id (Z.obj p)))
                (C.comp (eqHom C (coneObj (X := X) (Y := Y)) (congrArg (n - ·) h.symm)) C.inr)
            else 0))) = C.id (finBiprod C (intRange Z.lo Z.hi) fun p => C.tensorObj (Z.obj p) (Y.obj (n - p))) := by
      rw [← biprodMatrix_id C (intRange Z.lo Z.hi) hndZ]
      apply biprodMatrix_congr C
      intro p hp r _
      rw [listSum_map_single (intRange Z.lo Z.hi) hndZ p hp _ fun q _ hq => by simp [hq, comp_zero]]
      by_cases hrp : r = p
      · subst r
        simp only [↓reduceDIte, eqHom_rfl]
        change C.comp (C.tensorHom (C.id (Z.obj p)) (C.comp (C.id (Y.obj (n - p))) C.snd))
          (C.tensorHom (C.comp (C.id (Z.obj p)) (C.id (Z.obj p)))
            (C.comp (C.id (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p)))) C.inr)) = _
        rw [C.id_comp, C.id_comp, C.id_comp, ← C.tensor_comp, C.id_comp, C.snd_inr, C.tensor_id]
      · simp [hrp, zero_comp]
    refine (congrArg₂ (· + ·) (congrArg (C.comp C.inl) hX0) (congrArg (C.comp C.inr) hYid)).trans ?_
    rw [comp_zero, zero_add, C.comp_id]
  · intro n
    dsimp only [compChainMap, coneLeftTensorIso, rightShiftIso, mkChainIso, totalTensorMap,
                totalTensorMapDeg, coneOutMap, idChainMap, coneComplex, coneObj, shiftComplex,
                totalTensor, totalTensorObj]
    refine (fst_comp_inl_add_inr C _ _).trans ?_
    refine Eq.trans ?_ (biprodMatrix_comp C
      (intRange Z.lo Z.hi)
      (intRange Z.lo Z.hi)
      (intRange Z.lo Z.hi)
      (fun p => C.tensorObj (Z.obj p) (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p))))
      (fun p => C.tensorObj (Z.obj p) (X.obj (n - p + 1)))
      (fun p => C.tensorObj (Z.obj p) (X.obj (n + 1 - p))) _ _).symm
    apply biprodMatrix_congr C
    intro p hp r _
    rw [listSum_map_single (intRange Z.lo Z.hi) hndZ p hp _ fun q _ hq => by
      simp only [hq, ↓reduceDIte]; exact comp_zero C _]
    by_cases hrp : r = p
    · subst r
      simp only [↓reduceDIte, eqHom_rfl, signSmul_comp_left, ← C.tensor_comp, C.id_comp]
    · simp [hrp, zero_comp]

/-! ### Section 7: Part 4a (K-flatness / SES acyclicity closure) & Part 4b (ℤ-counterexample) -/

private lemma abCast_p_comm {A B C : AbComplex} (S : ShortExactAbSeq A B C) {k m n : ℤ}
    (h : m = n) (hm : k + 1 = m) (x : B.obj k) :
    S.p n (h ▸ (hm ▸ B.d k x)) = (h ▸ (hm ▸ C.d k (S.p k x))) := by
  subst h; subst hm; exact (S.p_comm k x).symm

private lemma abCast_d_sq (B : AbComplex) {k m n : ℤ} (h : m = n) (hm : k + 1 = m)
    (b' : B.obj k) :
    B.d n (h ▸ (hm ▸ B.d k b')) = 0 := by
  subst h; subst hm; exact B.d_sq k b'

private lemma abCast_add (B : AbComplex) {m n : ℤ} (h : m = n) (u v : B.obj m) :
    (h ▸ (u + v) : B.obj n) = (h ▸ u) + (h ▸ v) := by
  subst h; rfl

private lemma abCast_i {A B C : AbComplex} (S : ShortExactAbSeq A B C) {m n : ℤ} (h : m = n)
    (u : A.obj m) :
    (h ▸ S.i m u : B.obj n) = S.i n (h ▸ u) := by
  subst h; rfl

private lemma ses_acyclic_middle (A B C : AbComplex) (S : ShortExactAbSeq A B C)
    (hA : IsAcyclic A) (hC : IsAcyclic C) : IsAcyclic B := by
  intro n b hb
  have h0_add : ∀ {M N : Type} [AddCommGroup M] [AddCommGroup N] (f : M → N),
      (∀ x y, f (x + y) = f x + f y) → f 0 = 0 := by
    intro M N _ _ f hf
    apply add_right_cancel (b := f 0)
    rw [← hf 0 0, add_zero, zero_add]
  have hneg_add : ∀ {M N : Type} [AddCommGroup M] [AddCommGroup N] (f : M → N),
      (∀ x y, f (x + y) = f x + f y) → ∀ x, f (-x) = -(f x) := by
    intro M N _ _ f hf x
    apply eq_neg_of_add_eq_zero_left
    rw [← hf, neg_add_cancel, h0_add f hf]
  have hsub_add : ∀ {M N : Type} [AddCommGroup M] [AddCommGroup N] (f : M → N),
      (∀ x y, f (x + y) = f x + f y) → ∀ x y, f (x - y) = f x - f y := by
    intro M N _ _ f hf x y
    rw [sub_eq_add_neg, hf, hneg_add f hf, ← sub_eq_add_neg]
  have hC0 : C.d n (S.p n b) = 0 := by
    rw [S.p_comm, hb, h0_add (S.p (n + 1)) (S.p_add (n + 1))]
  rcases hC n (S.p n b) hC0 with ⟨c', hc'⟩
  rcases S.p_surj (n - 1) c' with ⟨b', hb'⟩
  have hcomm_cast : S.p n (Int.sub_add_cancel n 1 ▸ B.d (n - 1) b') =
      (Int.sub_add_cancel n 1 ▸ C.d (n - 1) (S.p (n - 1) b')) :=
    abCast_p_comm S (Int.sub_add_cancel n 1) rfl b'
  have hp_diff : S.p n (b - (Int.sub_add_cancel n 1 ▸ B.d (n - 1) b')) = 0 := by
    rw [hsub_add (S.p n) (S.p_add n), hcomm_cast, hb', hc', sub_self]
  rcases (S.exact_mid n _).mp hp_diff with ⟨a, ha⟩
  have hB_d2 : B.d n (Int.sub_add_cancel n 1 ▸ B.d (n - 1) b') = 0 :=
    abCast_d_sq B (Int.sub_add_cancel n 1) rfl b'
  have hi_da : S.i (n + 1) (A.d n a) = S.i (n + 1) 0 := by
    rw [← S.i_comm, ha, hsub_add (B.d n) (B.d_add n), hb, hB_d2, sub_self,
        h0_add (S.i (n + 1)) (S.i_add (n + 1))]
  have hda : A.d n a = 0 := S.i_inj (n + 1) _ _ hi_da
  rcases hA n a hda with ⟨a', ha'⟩
  refine ⟨b' + S.i (n - 1) a', ?_⟩
  rw [B.d_add (n - 1), abCast_add B (Int.sub_add_cancel n 1), S.i_comm (n - 1),
      abCast_i S (Int.sub_add_cancel n 1), ha', ha]
  rw [add_comm, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]

private abbrev Z2 : Type := Bool

private def mod2 (a : ℤ) : Z2 := decide (a % 2 ≠ 0)

private lemma mod2_add (a b : ℤ) : mod2 (a + b) = xor (mod2 a) (mod2 b) := by
  unfold mod2
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · have : (a + b) % 2 = 0 := by omega
    simp [ha, hb, this]
  · have : (a + b) % 2 ≠ 0 := by omega
    simp [ha, hb, this]
  · have : (a + b) % 2 ≠ 0 := by omega
    simp [ha, hb, this]
  · have : (a + b) % 2 = 0 := by omega
    simp [ha, hb, this]

private abbrev zCounterObj : ℤ → Type
  | Int.negSucc 0 => ℤ
  | Int.ofNat 0 => ℤ
  | Int.ofNat 1 => Z2
  | _ => PUnit

private def zCounterD : ∀ n, zCounterObj n → zCounterObj (n + 1)
  | Int.negSucc 0 => fun (a : ℤ) => (2 * a : ℤ)
  | Int.ofNat 0 => fun (a : ℤ) => mod2 a
  | Int.ofNat 1 => fun _ => PUnit.unit
  | Int.ofNat (_ + 2) => fun _ => PUnit.unit
  | Int.negSucc 1 => fun _ => (0 : ℤ)
  | Int.negSucc (_ + 2) => fun _ => PUnit.unit

private def zCounterComplex : AbComplex where
  obj := zCounterObj
  grp := fun n => match n with
    | Int.negSucc 0 => inferInstanceAs (AddCommGroup ℤ)
    | Int.ofNat 0 => inferInstanceAs (AddCommGroup ℤ)
    | Int.ofNat 1 =>
      { add := xor
        zero := false
        neg := id
        nsmul := fun k x => if k % 2 = 0 then false else x
        zsmul := fun k x => if k % 2 = 0 then false else x
        add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
        zero_add := fun a => by cases a <;> rfl
        add_zero := fun a => by cases a <;> rfl
        add_comm := fun a b => by cases a <;> cases b <;> rfl
        neg_add_cancel := fun a => by cases a <;> rfl
        nsmul_zero := fun _ => rfl
        nsmul_succ := fun k x => by
          change (if (k + 1) % 2 = 0 then false else x) = xor (if k % 2 = 0 then false else x) x
          by_cases h : k % 2 = 0
          · have h1 : (k + 1) % 2 ≠ 0 := by omega
            cases x <;> simp [h, h1]
          · have h1 : (k + 1) % 2 = 0 := by omega
            cases x <;> simp [h, h1]
        zsmul_zero' := fun _ => rfl
        zsmul_succ' := fun k x => by
          change (if ((k + 1 : ℕ) : ℤ) % 2 = 0 then false else x) =
            xor (if (k : ℤ) % 2 = 0 then false else x) x
          by_cases h : (k : ℤ) % 2 = 0
          · have h1 : ((k + 1 : ℕ) : ℤ) % 2 ≠ 0 := by omega
            cases x <;> simp only [h, h1, ↓reduceIte] <;> rfl
          · have h1 : ((k + 1 : ℕ) : ℤ) % 2 = 0 := by omega
            cases x <;> simp only [h, h1, ↓reduceIte] <;> rfl
        zsmul_neg' := fun k x => by
          change (if (Int.negSucc k) % 2 = 0 then false else x) =
            id (if ((k + 1 : ℕ) : ℤ) % 2 = 0 then false else x)
          by_cases h : ((k + 1 : ℕ) : ℤ) % 2 = 0
          · have h1 : (Int.negSucc k) % 2 = 0 := by omega
            cases x <;> simp only [h, h1, ↓reduceIte] <;> rfl
          · have h1 : (Int.negSucc k) % 2 ≠ 0 := by omega
            cases x <;> simp only [h, h1, ↓reduceIte] <;> rfl }
    | Int.ofNat (_ + 2) =>
      { add := fun _ _ => PUnit.unit
        zero := PUnit.unit
        neg := fun _ => PUnit.unit
        nsmul := fun _ _ => PUnit.unit
        zsmul := fun _ _ => PUnit.unit
        add_assoc := fun _ _ _ => rfl
        zero_add := fun _ => rfl
        add_zero := fun _ => rfl
        add_comm := fun _ _ => rfl
        neg_add_cancel := fun _ => rfl
        nsmul_zero := fun _ => rfl
        nsmul_succ := fun _ _ => rfl
        zsmul_zero' := fun _ => rfl
        zsmul_succ' := fun _ _ => rfl
        zsmul_neg' := fun _ _ => rfl }
    | Int.negSucc (_ + 1) =>
      { add := fun _ _ => PUnit.unit
        zero := PUnit.unit
        neg := fun _ => PUnit.unit
        nsmul := fun _ _ => PUnit.unit
        zsmul := fun _ _ => PUnit.unit
        add_assoc := fun _ _ _ => rfl
        zero_add := fun _ => rfl
        add_zero := fun _ => rfl
        add_comm := fun _ _ => rfl
        neg_add_cancel := fun _ => rfl
        nsmul_zero := fun _ => rfl
        nsmul_succ := fun _ _ => rfl
        zsmul_zero' := fun _ => rfl
        zsmul_succ' := fun _ _ => rfl
        zsmul_neg' := fun _ _ => rfl }
  d := zCounterD
  d_add := fun n x y => by
    match n, x, y with
    | Int.negSucc 0, (x : ℤ), (y : ℤ) =>
      change (2 * (x + y) : ℤ) = 2 * x + 2 * y
      omega
    | Int.ofNat 0, (x : ℤ), (y : ℤ) => exact mod2_add x y
    | Int.ofNat 1, _, _ => rfl
    | Int.ofNat (_ + 2), _, _ => rfl
    | Int.negSucc 1, _, _ => rfl
    | Int.negSucc (_ + 2), _, _ => rfl
  d_sq := fun n x => by
    match n, x with
    | Int.negSucc 0, (x : ℤ) =>
      change decide ((2 * x) % 2 ≠ 0) = false
      have : (2 * x) % 2 = 0 := by omega
      simp [this]
    | Int.ofNat 0, _ => rfl
    | Int.ofNat 1, _ => rfl
    | Int.ofNat (_ + 2), _ => rfl
    | Int.negSucc 1, _ => rfl
    | Int.negSucc (k + 2), _ =>
      change zCounterD (Int.negSucc (k + 1)) PUnit.unit = _
      cases k <;> rfl
  lo := -1
  hi := 1
  lo_le_hi := by omega
  zero_outside := fun n hn x => by
    match n with
    | Int.negSucc 0 =>
      change (-1 : ℤ) < -1 ∨ 1 < (-1 : ℤ) at hn; omega
    | Int.ofNat 0 =>
      change (0 : ℤ) < -1 ∨ 1 < (0 : ℤ) at hn; omega
    | Int.ofNat 1 =>
      change (1 : ℤ) < -1 ∨ 1 < (1 : ℤ) at hn; omega
    | Int.ofNat (_ + 2) => cases x; rfl
    | Int.negSucc (_ + 1) => cases x; rfl

private lemma zCounterComplex_acyclic : IsAcyclic zCounterComplex := by
  intro n x hx
  match n, x, hx with
  | Int.negSucc 0, (x : ℤ), hx =>
    have h2x : (2 * x : ℤ) = 0 := hx
    have hx0 : x = 0 := by omega
    exact ⟨PUnit.unit, hx0.symm⟩
  | Int.ofNat 0, (x : ℤ), hx =>
    have hmod : decide (x % 2 ≠ 0) = false := hx
    have hdiv : x % 2 = 0 := by
      by_cases h : x % 2 = 0
      · exact h
      · simp [h] at hmod
    refine ⟨(x / 2 : ℤ), ?_⟩
    change (2 * (x / 2) : ℤ) = x
    omega
  | Int.ofNat 1, x, _ =>
    cases x
    · exact ⟨(0 : ℤ), rfl⟩
    · exact ⟨(1 : ℤ), rfl⟩
  | Int.ofNat (_ + 2), x, _ =>
    cases x
    exact ⟨0, rfl⟩
  | Int.negSucc (_ + 1), x, _ =>
    cases x
    exact ⟨PUnit.unit, rfl⟩

private def nMul {M : Type} [AddCommGroup M] : ℕ → M → M
  | 0, _ => 0
  | n + 1, m => nMul n m + m

private lemma nMul_add_right {M : Type} [AddCommGroup M] (n : ℕ) (m₁ m₂ : M) :
    nMul n (m₁ + m₂) = nMul n m₁ + nMul n m₂ := by
  induction n with
  | zero => exact (add_zero (0 : M)).symm
  | succ k ih =>
    change nMul k (m₁ + m₂) + (m₁ + m₂) = (nMul k m₁ + m₁) + (nMul k m₂ + m₂)
    rw [ih, add_add_add_comm']

private def zMul {M : Type} [AddCommGroup M] : ℤ → M → M
  | Int.ofNat n, m => nMul n m
  | Int.negSucc n, m => -(nMul (n + 1) m)

private lemma zMul_add_right {M : Type} [AddCommGroup M] (a : ℤ) (m₁ m₂ : M) :
    zMul a (m₁ + m₂) = zMul a m₁ + zMul a m₂ := by
  cases a with
  | ofNat n => exact nMul_add_right n m₁ m₂
  | negSucc n =>
    change -(nMul (n + 1) (m₁ + m₂)) = -(nMul (n + 1) m₁) + -(nMul (n + 1) m₂)
    rw [nMul_add_right, neg_add']

private lemma zMul_succ {M : Type} [AddCommGroup M] (a : ℤ) (m : M) :
    zMul (a + 1) m = zMul a m + m := by
  cases a with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero =>
      change (0 : M) = -(0 + m) + m
      rw [zero_add, neg_add_cancel]
    | succ k =>
      change -(nMul (k + 1) m) = -(nMul (k + 1) m + m) + m
      rw [neg_add', add_assoc, neg_add_cancel, add_zero]

private lemma zMul_pred {M : Type} [AddCommGroup M] (a : ℤ) (m : M) :
    zMul (a - 1) m = zMul a m + -m := by
  have h := zMul_succ (a - 1) m
  rw [Int.sub_add_cancel] at h
  apply add_right_cancel (b := m)
  rw [← h, add_assoc, neg_add_cancel, add_zero]

private lemma zMul_add_left {M : Type} [AddCommGroup M] (a₁ a₂ : ℤ) (m : M) :
    zMul (a₁ + a₂) m = zMul a₁ m + zMul a₂ m := by
  cases a₂ with
  | ofNat n =>
    induction n with
    | zero =>
      change zMul (a₁ + 0) m = zMul a₁ m + 0
      rw [Int.add_zero, add_zero]
    | succ k ih =>
      have h1 : a₁ + Int.ofNat (k + 1) = (a₁ + Int.ofNat k) + 1 := by
        change a₁ + (↑k + 1) = (a₁ + ↑k) + 1; omega
      rw [h1, zMul_succ, ih]
      change zMul a₁ m + nMul k m + m = zMul a₁ m + (nMul k m + m)
      rw [add_assoc]
  | negSucc n =>
    induction n with
    | zero =>
      have h1 : a₁ + Int.negSucc 0 = a₁ - 1 := by omega
      rw [h1, zMul_pred]
      change zMul a₁ m + -m = zMul a₁ m + -(0 + m)
      rw [zero_add]
    | succ k ih =>
      have h1 : a₁ + Int.negSucc (k + 1) = (a₁ + Int.negSucc k) - 1 := by omega
      rw [h1, zMul_pred, ih]
      change zMul a₁ m + -(nMul (k + 1) m) + -m = zMul a₁ m + -(nMul (k + 1) m + m)
      rw [neg_add', add_assoc]

private lemma tensor_counterexample (M : Type) [AddCommGroup M] (e : M)
    (h2 : e + e = 0) (hne : e ≠ 0) (T : Type) [AddCommGroup T] (t : ℤ → M → T)
    (ht : IsTensorProductℤ ℤ M T t) :
    t 1 e ≠ 0 ∧ t (2 : ℤ) e = 0 := by
  rcases ht with ⟨htL, htR, huniv⟩
  have h2zero : t (2 : ℤ) e = 0 := by
    have h0 : t 1 (0 : M) = 0 := by
      apply add_right_cancel (b := t 1 0)
      rw [← htR 1 0 0, add_zero, zero_add]
    have h11 : (2 : ℤ) = 1 + 1 := rfl
    rw [h11, htL 1 1 e, ← htR 1 e e, h2, h0]
  refine ⟨?_, h2zero⟩
  rcases huniv M zMul (fun a₁ a₂ m => zMul_add_left a₁ a₂ m) (fun a m₁ m₂ => zMul_add_right a m₁ m₂) with
    ⟨φ, ⟨hφadd, hφt⟩, _⟩
  intro hzero
  have hφ0 : φ 0 = 0 := by
    apply add_right_cancel (b := φ 0)
    rw [← hφadd 0 0, add_zero, zero_add]
  have he : e = 0 := by
    calc e = zMul 1 e := by change e = 0 + e; rw [zero_add]
      _ = φ (t 1 e) := (hφt 1 e).symm
      _ = φ 0 := by rw [hzero]
      _ = 0 := hφ0
  exact hne he

/-! ### Section 8: Assembling the full main theorem -/

private theorem main_proof :
    (∀ (C : AddMonoidalCat),
      ∃ (tens : BoundedComplex C → BoundedComplex C → BoundedComplex C)
        (tensMap : ∀ {X X' Y Y'}, ChainMap X X' → ChainMap Y Y' →
          ChainMap (tens X Y) (tens X' Y'))
        (cone : ∀ {X Y : BoundedComplex C}, ChainMap X Y → BoundedComplex C)
        (coneIn : ∀ {X Y : BoundedComplex C} (φ : ChainMap X Y), ChainMap Y (cone φ))
        (coneOut : ∀ {X Y : BoundedComplex C} (φ : ChainMap X Y),
          ChainMap (cone φ) (shiftComplex X))
        (leftShift : ∀ X Y, ChainIso (tens (shiftComplex X) Y) (shiftComplex (tens X Y)))
        (rightShift : ∀ X Y, ChainIso (tens X (shiftComplex Y)) (shiftComplex (tens X Y))),
        (∀ X Y n, ∃ (h1 : (tens X Y).obj n = totalTensorObj X Y n)
          (h2 : (tens X Y).obj (n + 1) = totalTensorObj X Y (n + 1)),
          (tens X Y).lo = X.lo + Y.lo ∧ (tens X Y).hi = X.hi + Y.hi ∧
          castHom C h1 h2 ((tens X Y).d n) = totalTensorDiff X Y n) ∧
        (∀ {X X' Y Y'} (φ : ChainMap X X') (ψ : ChainMap Y Y') (n : ℤ),
          ∃ (h1 : (tens X Y).obj n = totalTensorObj X Y n)
            (h2 : (tens X' Y').obj n = totalTensorObj X' Y' n),
            castHom C h1 h2 ((tensMap φ ψ).f n) = totalTensorMapDeg φ ψ n) ∧
        (∀ X Y n, (tensMap (idChainMap X) (idChainMap Y)).f n =
          C.id ((tens X Y).obj n)) ∧
        (∀ {X X' X'' Y Y' Y''} (f₂ : ChainMap X' X'') (f₁ : ChainMap X X')
          (g₂ : ChainMap Y' Y'') (g₁ : ChainMap Y Y') (n : ℤ),
          (tensMap (compChainMap f₂ f₁) (compChainMap g₂ g₁)).f n =
          (compChainMap (tensMap f₂ g₂) (tensMap f₁ g₁)).f n) ∧
        (∀ {X X' Y Y'} (f₁ f₂ : ChainMap X X') (g₁ g₂ : ChainMap Y Y'),
          ChainHomotopic f₁ f₂ → ChainHomotopic g₁ g₂ →
          ChainHomotopic (tensMap f₁ g₁) (tensMap f₂ g₂)) ∧
        (∀ X, Nonempty (ChainIso (tens (unitComplex C) X) X)) ∧
        (∀ X, Nonempty (ChainIso (tens X (unitComplex C)) X)) ∧
        (∀ X Y Z, Nonempty (ChainIso (tens (tens X Y) Z) (tens X (tens Y Z)))) ∧
        (∀ X Y n,
          (compChainMap (shiftMap (rightShift X Y).toFun) (leftShift X (shiftComplex Y)).toFun).f n =
          (negChainMap (compChainMap (shiftMap (leftShift X Y).toFun)
            (rightShift (shiftComplex X) Y).toFun)).f n) ∧
        (∀ {X Y : BoundedComplex C} (φ : ChainMap X Y) (Z : BoundedComplex C),
          (∀ n, ∃ (h1 : (cone φ).obj n = coneObj (X := X) (Y := Y) n)
            (h2 : (cone φ).obj (n + 1) = coneObj (X := X) (Y := Y) (n + 1)),
            castHom C h1 h2 ((cone φ).d n) = coneDiff φ n) ∧
          (∃ eR : ChainIso (tens (cone φ) Z) (cone (tensMap φ (idChainMap Z))),
            (∀ n, (compChainMap eR.toFun (tensMap (coneIn φ) (idChainMap Z))).f n =
              (coneIn (tensMap φ (idChainMap Z))).f n) ∧
            (∀ n, (compChainMap (coneOut (tensMap φ (idChainMap Z))) eR.toFun).f n =
              (compChainMap (leftShift X Z).toFun (tensMap (coneOut φ) (idChainMap Z))).f n)) ∧
          (∃ eL : ChainIso (tens Z (cone φ)) (cone (tensMap (idChainMap Z) φ)),
            (∀ n, (compChainMap eL.toFun (tensMap (idChainMap Z) (coneIn φ))).f n =
              (coneIn (tensMap (idChainMap Z) φ)).f n) ∧
            (∀ n, (compChainMap (coneOut (tensMap (idChainMap Z) φ)) eL.toFun).f n =
              (compChainMap (rightShift Z X).toFun (tensMap (idChainMap Z) (coneOut φ))).f n)))) ∧
    (∀ (A B C : AbComplex), ShortExactAbSeq A B C → IsAcyclic A → IsAcyclic C → IsAcyclic B) ∧
    (∃ (X : AbComplex), IsAcyclic X ∧
      ∀ (M : Type) [AddCommGroup M] (e : M) (_ : e + e = 0) (_ : e ≠ 0)
        (T : Type) [AddCommGroup T] (t : ℤ → M → T),
        IsTensorProductℤ ℤ M T t →
        t 1 e ≠ 0 ∧ t (2 : ℤ) e = 0) := by
  refine ⟨fun C => ?_, ses_acyclic_middle, ⟨zCounterComplex, zCounterComplex_acyclic, tensor_counterexample⟩⟩
  refine ⟨totalTensor, totalTensorMap, coneComplex, coneInMap, coneOutMap, leftShiftIso, rightShiftIso,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y n; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · intro X X' Y Y' φ ψ n; exact ⟨rfl, rfl, rfl⟩
  · exact totalTensorMap_id
  · intro X X' X'' Y Y' Y'' f₂ f₁ g₂ g₁ n; exact totalTensorMap_comp f₂ f₁ g₂ g₁ n
  · intro X X' Y Y' f₁ f₂ g₁ g₂ hf hg; exact totalTensorMap_homotopic f₁ f₂ g₁ g₂ hf hg
  · intro X; exact ⟨leftUnitorIso X⟩
  · intro X; exact ⟨rightUnitorIso X⟩
  · intro X Y Z; exact ⟨assocIso X Y Z⟩
  · exact shift_anticomm
  · intro X Y φ Z
    refine ⟨fun n => ⟨rfl, rfl, rfl⟩,
      ⟨coneRightTensorIso φ Z, coneRightTensorIso_compat φ Z⟩,
      ⟨coneLeftTensorIso Z φ, coneLeftTensorIso_compat Z φ⟩⟩

end OMA.S_mo_382082_Proof

theorem OMA.solution : type_of% @OMA.S_mo_382082.main :=
  OMA.S_mo_382082_Proof.main_proof
