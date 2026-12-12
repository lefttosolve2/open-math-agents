import OMAStatements.S_mo_10991

open OMA.S_mo_10991

namespace OMA.P_mo_10991

/-! ## Section 1: The field `Fin 7` and finite sums -/

def f7Inv (x : Fin 7) : Fin 7 :=
  if x = 0 then 0
  else if x = 1 then 1
  else if x = 2 then 4
  else if x = 3 then 5
  else if x = 4 then 2
  else if x = 5 then 3
  else 6

def f7 : FieldStruct where
  Carrier := Fin 7
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  inv := f7Inv
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  mul_inv_cancel := by decide
  zero_ne_one := by decide

def finSum : ∀ {n : Nat}, (Fin n → Fin 7) → Fin 7
  | 0, _ => 0
  | _ + 1, f => f 0 + finSum (fun i => f i.succ)

theorem finSum_congr {n : Nat} {f g : Fin n → Fin 7} (h : ∀ i, f i = g i) :
    finSum f = finSum g :=
  congrArg finSum (funext h)

theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => (0 : Fin 7)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih]

theorem finSum_add {n : Nat} (f g : Fin n → Fin 7) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, ih]
    have h : ∀ a b c d : Fin 7, (a + b) + (c + d) = (a + c) + (b + d) := by decide
    exact h _ _ _ _

theorem finSum_neg {n : Nat} (f : Fin n → Fin 7) :
    finSum (fun i => -f i) = -finSum f := by
  induction n with
  | zero =>
    simp only [finSum]
    decide
  | succ n ih =>
    simp only [finSum, ih]
    have h : ∀ a b : Fin 7, -a + -b = -(a + b) := by decide
    exact h _ _

theorem finSum_smul {n : Nat} (c : Fin 7) (f : Fin n → Fin 7) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero =>
    simp only [finSum]
    have h : ∀ x : Fin 7, x * 0 = 0 := by decide
    exact (h c).symm
  | succ n ih =>
    simp only [finSum, ih]
    have h : ∀ a b x : Fin 7, x * a + x * b = x * (a + b) := by decide
    exact h _ _ c

theorem finSum_mul_right {n : Nat} (f : Fin n → Fin 7) (c : Fin 7) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero =>
    simp only [finSum]
    have h : ∀ x : Fin 7, 0 * x = 0 := by decide
    exact (h c).symm
  | succ n ih =>
    simp only [finSum, ih]
    have h : ∀ a b x : Fin 7, a * x + b * x = (a + b) * x := by decide
    exact h _ _ c

theorem finSum_comm {n m : Nat} (f : Fin n → Fin m → Fin 7) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction n with
  | zero => simp [finSum, finSum_zero]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.succ j)]
    rw [← finSum_add]

theorem finSum_ite_eq {n : Nat} (j : Fin n) (f : Fin n → Fin 7) :
    finSum (fun i => if i = j then f i else 0) = f j := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    simp only [finSum]
    cases j using Fin.cases with
    | zero =>
      have h0 : finSum (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then f i.succ else 0) = 0 := by
        have : (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then f i.succ else 0) =
               (fun _ : Fin n => (0 : Fin 7)) := by
          funext i
          simp [Fin.succ_ne_zero]
        rw [this, finSum_zero]
      simp [h0]
    | succ j' =>
      have hne : ((0 : Fin (n + 1)) = j'.succ) = False :=
        eq_false (Fin.succ_ne_zero j').symm
      simp only [hne, ↓reduceIte]
      have hrec : (fun i : Fin n => if i.succ = j'.succ then f i.succ else 0) =
                  (fun i : Fin n => if i = j' then f i.succ else 0) := by
        funext i
        simp [Fin.succ_inj]
      rw [hrec, ih j' (fun i => f i.succ)]
      have hz : ∀ x : Fin 7, 0 + x = x := by decide
      exact hz _

theorem finSum_ite_eq' {n : Nat} (j : Fin n) (f : Fin n → Fin 7) :
    finSum (fun i => if j = i then f i else 0) = f j := by
  have : (fun i => if j = i then f i else 0) = (fun i => if i = j then f i else 0) := by
    funext i
    simp [eq_comm]
  rw [this]
  exact finSum_ite_eq j f

theorem finSum_cast {n m : Nat} (h : n = m) (f : Fin n → Fin 7) :
    finSum f = finSum (fun i : Fin m => f (i.cast h.symm)) := by
  subst h
  rfl

theorem finSum_append {m n : Nat} (f : Fin (m + n) → Fin 7) :
    finSum f = finSum (fun i : Fin m => f (Fin.castAdd n i)) +
      finSum (fun j : Fin n => f (Fin.natAdd m j)) := by
  induction m with
  | zero =>
    have h0 : finSum (fun i : Fin 0 => f (Fin.castAdd n i)) = 0 := rfl
    rw [h0]
    have hz : ∀ x : Fin 7, 0 + x = x := by decide
    rw [hz, finSum_cast (Nat.zero_add n)]
    apply finSum_congr; intro j
    congr 1; apply Fin.ext; simp
  | succ m ih =>
    have hsucc : m + 1 + n = (m + n) + 1 := Nat.succ_add m n
    rw [finSum_cast hsucc]
    simp only [finSum]
    have ih' := ih (fun i : Fin (m + n) => f (i.succ.cast hsucc.symm))
    have hassoc : ∀ a b c : Fin 7, a + (b + c) = (a + b) + c := by decide
    rw [ih', hassoc]
    have hL : (f (Fin.cast hsucc.symm 0) + finSum (fun i : Fin m => f (Fin.cast hsucc.symm (Fin.castAdd n i).succ))) =
              finSum (fun i : Fin (m + 1) => f (Fin.castAdd n i)) := by
      have h0 : f (Fin.cast hsucc.symm 0) = f (Fin.castAdd n 0) := congrArg f (Fin.ext rfl)
      have h1 : finSum (fun i : Fin m => f (Fin.cast hsucc.symm (Fin.castAdd n i).succ)) =
                finSum (fun i : Fin m => f (Fin.castAdd n i.succ)) :=
        finSum_congr (fun i => congrArg f (Fin.ext rfl))
      rw [h0, h1]
      rfl
    have hR : finSum (fun j : Fin n => f (Fin.cast hsucc.symm (Fin.natAdd m j).succ)) =
              finSum (fun j : Fin n => f (Fin.natAdd (m + 1) j)) := by
      apply finSum_congr; intro j; congr 1; apply Fin.ext
      simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_succ]; omega
    rw [hL, hR]; rfl

def prodEquiv (m n : Nat) : Fin m × Fin n ≃ Fin (m * n) where
  toFun p := ⟨p.1.val * n + p.2.val, by
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    calc p.1.val * n + p.2.val
      _ < p.1.val * n + n := Nat.add_lt_add_left h2 _
      _ = (p.1.val + 1) * n := (Nat.succ_mul _ _).symm
      _ ≤ m * n := Nat.mul_le_mul_right n h1⟩
  invFun k :=
    have hn : 0 < n := by
      by_contra h
      have h0 : n = 0 := Nat.eq_zero_of_not_pos h
      subst h0
      simp at k
      exact k.elim0
    (⟨k.val / n, (Nat.div_lt_iff_lt_mul hn).mpr k.isLt⟩,
     ⟨k.val % n, Nat.mod_lt _ hn⟩)
  left_inv p := by
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) p.2.isLt
    apply Prod.ext
    · apply Fin.ext
      dsimp only
      rw [Nat.add_comm (p.1.val * n), Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt p.2.isLt, Nat.zero_add]
    · apply Fin.ext
      dsimp only
      rw [Nat.add_comm (p.1.val * n), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]
  right_inv k := by
    apply Fin.ext
    exact Nat.div_add_mod' k.val n

theorem finSum_prodEquiv {m n : Nat} (f : Fin (m * n) → Fin 7) :
    finSum f = finSum (fun i : Fin m => finSum (fun j : Fin n => f (prodEquiv m n (i, j)))) := by
  induction m with
  | zero =>
    rw [finSum_cast (Nat.zero_mul n)]
    rfl
  | succ m ih =>
    have hmul : (m + 1) * n = n + m * n := by rw [Nat.succ_mul, Nat.add_comm]
    rw [finSum_cast hmul, finSum_append]
    simp only [finSum]
    rw [ih (fun k : Fin (m * n) => f ((Fin.natAdd n k).cast hmul.symm))]
    congr 1
    · apply finSum_congr; intro j; congr 1; apply Fin.ext; simp [prodEquiv]
    · apply finSum_congr; intro i; apply finSum_congr; intro j; congr 1; apply Fin.ext
      simp [prodEquiv, Nat.succ_mul]
      omega

theorem length_flatMap_map {α β : Type} (X : List α) (Y : List β) (g : α → β → β) :
    (X.flatMap (fun x => Y.map (fun y => g x y))).length = X.length * Y.length := by
  induction X with
  | nil => simp
  | cons x xs ih =>
    simp [List.flatMap_cons, List.length_append, List.length_map, ih, Nat.succ_mul, Nat.add_comm]

theorem get_flatMap_map {α β : Type} (X : List α) (Y : List β) (g : α → β → β)
    (i : Fin X.length) (j : Fin Y.length) :
    (X.flatMap (fun x => Y.map (fun y => g x y))).get
      ⟨(prodEquiv X.length Y.length (i, j)).val,
        by rw [length_flatMap_map]; exact (prodEquiv X.length Y.length (i, j)).isLt⟩ =
      g (X.get i) (Y.get j) := by
  induction X with
  | nil => exact i.elim0
  | cons x xs ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [List.flatMap_cons, List.get_eq_getElem, List.length_cons, prodEquiv,
        Equiv.coe_fn_mk, Fin.val_zero, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem_append_left (by simp [j.isLt])]
      simp
    | succ i' =>
      simp only [List.flatMap_cons, List.get_eq_getElem, List.length_cons, prodEquiv,
        Equiv.coe_fn_mk, Fin.val_succ, Nat.succ_mul, List.getElem_cons_succ]
      have hlen : (List.map (fun y => g x y) Y).length = Y.length := List.length_map _
      have hle : Y.length ≤ i'.val * Y.length + Y.length + j.val := by omega
      rw [List.getElem_append_right (by rw [hlen]; exact hle)]
      have ih' := ih i'
      simp only [List.get_eq_getElem, prodEquiv, Equiv.coe_fn_mk] at ih'
      have hidx : i'.val * Y.length + Y.length + j.val - (List.map (fun y => g x y) Y).length =
                  i'.val * Y.length + j.val := by rw [hlen]; omega
      simp_rw [hidx]
      exact ih'

/-! ## Section 2: Generic `gradedVec` ribbon category -/

structure GradedData where
  G : Type 0
  decEq : DecidableEq G
  zeroG : G
  addG : G → G → G
  negG : G → G
  add_assoc : ∀ x y z, addG (addG x y) z = addG x (addG y z)
  add_comm : ∀ x y, addG x y = addG y x
  zero_add : ∀ x, addG zeroG x = x
  add_zero : ∀ x, addG x zeroG = x
  add_left_neg : ∀ x, addG (negG x) x = zeroG
  add_right_neg : ∀ x, addG x (negG x) = zeroG
  c : G → G → Fin 7
  c_zero_left : ∀ x, c zeroG x = 1
  c_zero_right : ∀ x, c x zeroG = 1
  c_add_left : ∀ x y z, c (addG x y) z = c x z * c y z
  c_add_right : ∀ x y z, c x (addG y z) = c x y * c x z
  c_ne_zero : ∀ x y, c x y ≠ 0
  θ : G → Fin 7
  θ_zero : θ zeroG = 1
  θ_add : ∀ x y, θ (addG x y) = θ x * θ y * c y x * c x y
  θ_neg : ∀ x, θ (negG x) = θ x
  θ_ne_zero : ∀ x, θ x ≠ 0

instance instDecEqGradedData (gd : GradedData) : DecidableEq gd.G := gd.decEq

namespace GradedVec

abbrev Hom (gd : GradedData) (X Y : List gd.G) : Type 0 :=
  { f : Fin Y.length → Fin X.length → Fin 7 // ∀ j i, X.get i ≠ Y.get j → f j i = 0 }

theorem Hom.ext {gd : GradedData} {X Y : List gd.G} {f g : Hom gd X Y}
    (h : ∀ j i, f.1 j i = g.1 j i) : f = g :=
  Subtype.ext (funext fun j => funext fun i => h j i)

def id (gd : GradedData) (X : List gd.G) : Hom gd X X :=
  ⟨fun j i => if i = j then 1 else 0, fun j i hne => by
    dsimp only
    split
    · next h => exact absurd (congrArg X.get h) hne
    · rfl⟩

def comp (gd : GradedData) {X Y Z : List gd.G} (g : Hom gd Y Z) (f : Hom gd X Y) : Hom gd X Z :=
  ⟨fun k i => finSum (fun j => g.1 k j * f.1 j i), fun k i hne => by
    dsimp only
    have hz : (fun j => g.1 k j * f.1 j i) = fun _ => (0 : Fin 7) := by
      funext j
      by_cases h1 : X.get i = Y.get j
      · have h2 : Y.get j ≠ Z.get k := fun h => hne (h1.trans h)
        rw [g.2 k j h2]
        have hm : ∀ x : Fin 7, 0 * x = 0 := by decide
        exact hm _
      · rw [f.2 j i h1]
        have hm : ∀ x : Fin 7, x * 0 = 0 := by decide
        exact hm _
    rw [hz, finSum_zero]⟩

def zero (gd : GradedData) (X Y : List gd.G) : Hom gd X Y :=
  ⟨fun _ _ => 0, fun _ _ _ => rfl⟩

def add (gd : GradedData) {X Y : List gd.G} (f g : Hom gd X Y) : Hom gd X Y :=
  ⟨fun j i => f.1 j i + g.1 j i, fun j i hne => by
    dsimp only
    rw [f.2 j i hne, g.2 j i hne]
    rfl⟩

def neg (gd : GradedData) {X Y : List gd.G} (f : Hom gd X Y) : Hom gd X Y :=
  ⟨fun j i => -f.1 j i, fun j i hne => by
    dsimp only
    rw [f.2 j i hne]
    rfl⟩

def smul (gd : GradedData) {X Y : List gd.G} (a : Fin 7) (f : Hom gd X Y) : Hom gd X Y :=
  ⟨fun j i => a * f.1 j i, fun j i hne => by
    dsimp only
    rw [f.2 j i hne]
    have hm : ∀ x : Fin 7, x * 0 = 0 := by decide
    exact hm _⟩

abbrev kLinCat (gd : GradedData) : KLinCat f7 where
  Obj := List gd.G
  Hom := Hom gd
  id := id gd
  comp := comp gd
  id_comp f := by
    apply Hom.ext; intro k i
    simp only [comp, id]
    have h : (fun j => (if j = k then (1 : Fin 7) else 0) * f.1 j i) =
             (fun j => if j = k then f.1 j i else 0) := by
      funext j
      split
      · have h1 : ∀ x : Fin 7, 1 * x = x := by decide
        exact h1 _
      · have h0 : ∀ x : Fin 7, 0 * x = 0 := by decide
        exact h0 _
    rw [h, finSum_ite_eq]
  comp_id f := by
    apply Hom.ext; intro k i
    simp only [comp, id]
    have h : (fun j => f.1 k j * (if i = j then (1 : Fin 7) else 0)) =
             (fun j => if i = j then f.1 k j else 0) := by
      funext j
      split
      · have h1 : ∀ x : Fin 7, x * 1 = x := by decide
        exact h1 _
      · have h0 : ∀ x : Fin 7, x * 0 = 0 := by decide
        exact h0 _
    rw [h, finSum_ite_eq']
  assoc h g f := by
    apply Hom.ext; intro l i
    simp only [comp]
    have h1 : finSum (fun k => finSum (fun j => h.1 l j * g.1 j k) * f.1 k i) =
              finSum (fun k => finSum (fun j => (h.1 l j * g.1 j k) * f.1 k i)) :=
      finSum_congr (fun k => (finSum_mul_right _ _).symm)
    have h2 : finSum (fun j => h.1 l j * finSum (fun k => g.1 j k * f.1 k i)) =
              finSum (fun j => finSum (fun k => h.1 l j * (g.1 j k * f.1 k i))) :=
      finSum_congr (fun j => (finSum_smul _ _).symm)
    rw [h1, h2, finSum_comm]
    apply finSum_congr; intro j
    apply finSum_congr; intro k
    exact f7.mul_assoc _ _ _
  zero := zero gd
  add := add gd
  neg := neg gd
  smul := smul gd
  add_assoc f g h := by apply Hom.ext; intro j i; exact f7.add_assoc _ _ _
  add_comm f g := by apply Hom.ext; intro j i; exact f7.add_comm _ _
  zero_add f := by apply Hom.ext; intro j i; exact f7.zero_add _
  add_left_neg f := by apply Hom.ext; intro j i; exact f7.add_left_neg _
  smul_add c f g := by apply Hom.ext; intro j i; exact f7.left_distrib _ _ _
  add_smul c d f := by
    apply Hom.ext; intro j i
    simp only [smul, add]
    have h : ∀ x y z : Fin 7, (x + y) * z = x * z + y * z := by decide
    exact h _ _ _
  smul_smul c d f := by apply Hom.ext; intro j i; exact f7.mul_assoc _ _ _
  one_smul f := by apply Hom.ext; intro j i; exact f7.one_mul _
  zero_smul f := by
    apply Hom.ext; intro j i
    simp only [smul, zero]
    have h : ∀ x : Fin 7, 0 * x = 0 := by decide
    exact h _
  comp_add g f₁ f₂ := by
    apply Hom.ext; intro k i
    simp only [comp, add]
    rw [← finSum_add]
    apply finSum_congr; intro j
    exact f7.left_distrib _ _ _
  add_comp g₁ g₂ f := by
    apply Hom.ext; intro k i
    simp only [comp, add]
    rw [← finSum_add]
    apply finSum_congr; intro j
    have h : ∀ x y z : Fin 7, (x + y) * z = x * z + y * z := by decide
    exact h _ _ _
  comp_smul c g f := by
    apply Hom.ext; intro k i
    simp only [comp, smul]
    let c' : Fin 7 := c
    change (finSum fun j => g.1 k j * (c' * f.1 j i)) = c' * finSum fun j => g.1 k j * f.1 j i
    rw [← finSum_smul c']
    apply finSum_congr; intro j
    have h : ∀ a b x : Fin 7, a * (x * b) = x * (a * b) := by decide
    exact h _ _ _
  smul_comp c g f := by
    apply Hom.ext; intro k i
    simp only [comp, smul]
    let c' : Fin 7 := c
    change (finSum fun j => (c' * g.1 k j) * f.1 j i) = c' * finSum fun j => g.1 k j * f.1 j i
    rw [← finSum_smul c']
    apply finSum_congr; intro j
    exact f7.mul_assoc _ _ _

def tensorObj (gd : GradedData) (X Y : List gd.G) : List gd.G :=
  X.flatMap (fun x => Y.map (fun y => gd.addG x y))

def tensorEquiv (gd : GradedData) (X Y : List gd.G) :
    Fin X.length × Fin Y.length ≃ Fin (tensorObj gd X Y).length :=
  (prodEquiv X.length Y.length).trans (Equiv.cast (by rw [tensorObj, length_flatMap_map]))

theorem tensorEquiv_apply (gd : GradedData) (X Y : List gd.G) (p : Fin X.length × Fin Y.length) :
    tensorEquiv gd X Y p = (prodEquiv X.length Y.length p).cast (length_flatMap_map _ _ _).symm := by
  apply Fin.ext
  dsimp [tensorEquiv]
  have hcast : ∀ {n m : Nat} (h : n = m) (x : Fin n), (Equiv.cast (congrArg Fin h) x).val = x.val := by
    rintro n m rfl x; rfl
  exact hcast (by rw [tensorObj, length_flatMap_map]) _

theorem finSum_tensor (gd : GradedData) (X Y : List gd.G) (f : Fin (tensorObj gd X Y).length → Fin 7) :
    finSum f = finSum (fun i => finSum (fun j => f (tensorEquiv gd X Y (i, j)))) := by
  erw [finSum_cast (length_flatMap_map _ _ _), finSum_prodEquiv]
  apply finSum_congr; intro i; apply finSum_congr; intro j
  erw [← tensorEquiv_apply]

theorem ite_mul_ite (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then (1 : Fin 7) else 0) * (if Q then 1 else 0) = if P ∧ Q then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

theorem tensorObj_get (gd : GradedData) (X Y : List gd.G)
    (i : Fin X.length) (j : Fin Y.length) :
    (tensorObj gd X Y).get (tensorEquiv gd X Y (i, j)) = gd.addG (X.get i) (Y.get j) := by
  have h := get_flatMap_map X Y gd.addG i j
  rw [← h]
  congr 1
  apply Fin.ext
  have hcast : ∀ {a b : Nat} (heq : a = b) (x : Fin a), (cast (congrArg Fin heq) x).val = x.val := by
    rintro a _ rfl x; rfl
  exact hcast (length_flatMap_map X Y gd.addG).symm _

def tensorHom (gd : GradedData) {X₁ Y₁ X₂ Y₂ : List gd.G}
    (f : Hom gd X₁ Y₁) (g : Hom gd X₂ Y₂) : Hom gd (tensorObj gd X₁ X₂) (tensorObj gd Y₁ Y₂) where
  val k l :=
    let (j₁, j₂) := (tensorEquiv gd Y₁ Y₂).symm k
    let (i₁, i₂) := (tensorEquiv gd X₁ X₂).symm l
    f.1 j₁ i₁ * g.1 j₂ i₂
  property k l hne := by
    dsimp only
    rcases hjk : (tensorEquiv gd Y₁ Y₂).symm k with ⟨j₁, j₂⟩
    rcases hil : (tensorEquiv gd X₁ X₂).symm l with ⟨i₁, i₂⟩
    have hk : k = tensorEquiv gd Y₁ Y₂ (j₁, j₂) := (Equiv.symm_apply_eq _).mp hjk
    have hl : l = tensorEquiv gd X₁ X₂ (i₁, i₂) := (Equiv.symm_apply_eq _).mp hil
    rw [hk, hl, tensorObj_get, tensorObj_get] at hne
    by_cases h1 : X₁.get i₁ = Y₁.get j₁
    · have h2 : X₂.get i₂ ≠ Y₂.get j₂ := fun h => hne (by rw [h1, h])
      rw [g.2 j₂ i₂ h2]
      have hm : ∀ x : Fin 7, x * 0 = 0 := by decide
      exact hm _
    · rw [f.2 j₁ i₁ h1]
      have hm : ∀ x : Fin 7, 0 * x = 0 := by decide
      exact hm _

theorem tensorHom_apply (gd : GradedData) {X₁ Y₁ X₂ Y₂ : List gd.G}
    (f : Hom gd X₁ Y₁) (g : Hom gd X₂ Y₂)
    (j₁ : Fin Y₁.length) (j₂ : Fin Y₂.length) (i₁ : Fin X₁.length) (i₂ : Fin X₂.length) :
    (tensorHom gd f g).1 (tensorEquiv gd Y₁ Y₂ (j₁, j₂)) (tensorEquiv gd X₁ X₂ (i₁, i₂)) =
      f.1 j₁ i₁ * g.1 j₂ i₂ := by
  simp only [tensorHom, Equiv.symm_apply_apply]

def scaledPermHom (gd : GradedData) {X Y : List gd.G}
    (e : Fin X.length ≃ Fin Y.length) (w : Fin X.length → Fin 7)
    (hgrade : ∀ i, Y.get (e i) = X.get i) : Hom gd X Y where
  val j i := if e i = j then w i else 0
  property j i hne := by
    dsimp only
    split
    · next h => exact absurd (by rw [← h, hgrade]) hne
    · rfl

theorem comp_scaledPermHom (gd : GradedData) {X Y Z : List gd.G}
    (f : Hom gd Y Z) (e : Fin X.length ≃ Fin Y.length) (w : Fin X.length → Fin 7)
    (hgrade : ∀ i, Y.get (e i) = X.get i) :
    ∀ k i, (comp gd f (scaledPermHom gd e w hgrade)).1 k i = f.1 k (e i) * w i := by
  intro k i
  simp only [comp, scaledPermHom]
  have h : (fun j => f.1 k j * (if e i = j then w i else 0)) =
           (fun j => if e i = j then f.1 k j * w i else 0) := by
    funext j
    split
    · rfl
    · have hm : ∀ x : Fin 7, x * 0 = 0 := by decide
      exact hm _
  rw [h, finSum_ite_eq']

theorem scaledPermHom_comp (gd : GradedData) {X Y Z : List gd.G}
    (e : Fin Y.length ≃ Fin Z.length) (w : Fin Y.length → Fin 7)
    (hgrade : ∀ j, Z.get (e j) = Y.get j) (f : Hom gd X Y) :
    ∀ k i, (comp gd (scaledPermHom gd e w hgrade) f).1 k i = w (e.symm k) * f.1 (e.symm k) i := by
  intro k i
  simp only [comp, scaledPermHom]
  have h : (fun j => (if e j = k then w j else 0) * f.1 j i) =
           (fun j => if j = e.symm k then w j * f.1 j i else 0) := by
    funext j
    by_cases h1 : e j = k
    · have h2 : j = e.symm k := (Equiv.eq_symm_apply e).mpr h1
      simp [h2]
    · have h2 : j ≠ e.symm k := fun h => h1 ((Equiv.eq_symm_apply e).mp h)
      simp only [h1, h2, ↓reduceIte]
      have hm : ∀ x : Fin 7, 0 * x = 0 := by decide
      exact hm _
  rw [h, finSum_ite_eq]

theorem comp_scaledPermHom_scaledPermHom (gd : GradedData) {X Y Z : List gd.G}
    (e₂ : Fin Y.length ≃ Fin Z.length) (w₂ : Fin Y.length → Fin 7) (h₂ : ∀ j, Z.get (e₂ j) = Y.get j)
    (e₁ : Fin X.length ≃ Fin Y.length) (w₁ : Fin X.length → Fin 7) (h₁ : ∀ i, Y.get (e₁ i) = X.get i) :
    ∀ k i, (comp gd (scaledPermHom gd e₂ w₂ h₂) (scaledPermHom gd e₁ w₁ h₁)).1 k i =
      if e₂ (e₁ i) = k then w₂ (e₁ i) * w₁ i else 0 := by
  intro k i
  rw [comp_scaledPermHom]
  simp only [scaledPermHom]
  split
  · rfl
  · have hm : ∀ x : Fin 7, 0 * x = 0 := by decide
    exact hm _

theorem comp_scaledPermHom_scaledPermHom_hom (gd : GradedData) {X Y Z : List gd.G}
    (e₂ : Fin Y.length ≃ Fin Z.length) (w₂ : Fin Y.length → Fin 7) (h₂ : ∀ i, Z.get (e₂ i) = Y.get i)
    (e₁ : Fin X.length ≃ Fin Y.length) (w₁ : Fin X.length → Fin 7) (h₁ : ∀ i, Y.get (e₁ i) = X.get i) :
    comp gd (scaledPermHom gd e₂ w₂ h₂) (scaledPermHom gd e₁ w₁ h₁) =
      scaledPermHom gd (e₁.trans e₂) (fun i => w₂ (e₁ i) * w₁ i) (fun i => by rw [Equiv.trans_apply, h₂, h₁]) := by
  apply Hom.ext; intro k i; exact comp_scaledPermHom_scaledPermHom gd e₂ w₂ h₂ e₁ w₁ h₁ k i

def prodCongr {α₁ β₁ α₂ β₂ : Type} (e₁ : α₁ ≃ β₁) (e₂ : α₂ ≃ β₂) : α₁ × α₂ ≃ β₁ × β₂ where
  toFun p := (e₁ p.1, e₂ p.2)
  invFun q := (e₁.symm q.1, e₂.symm q.2)
  left_inv p := by simp
  right_inv q := by simp

def prodAssoc (α β γ : Type) : (α × β) × γ ≃ α × (β × γ) where
  toFun p := (p.1.1, (p.1.2, p.2))
  invFun q := ((q.1, q.2.1), q.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem prodCongr_apply {α₁ β₁ α₂ β₂ : Type} (e₁ : α₁ ≃ β₁) (e₂ : α₂ ≃ β₂) (p : α₁ × α₂) :
    prodCongr e₁ e₂ p = (e₁ p.1, e₂ p.2) := rfl

@[simp] theorem prodCongr_symm_apply {α₁ β₁ α₂ β₂ : Type} (e₁ : α₁ ≃ β₁) (e₂ : α₂ ≃ β₂) (q : β₁ × β₂) :
    (prodCongr e₁ e₂).symm q = (e₁.symm q.1, e₂.symm q.2) := rfl

@[simp] theorem prodAssoc_apply (α β γ : Type) (p : (α × β) × γ) :
    prodAssoc α β γ p = (p.1.1, (p.1.2, p.2)) := rfl

@[simp] theorem prodAssoc_symm_apply (α β γ : Type) (q : α × (β × γ)) :
    (prodAssoc α β γ).symm q = ((q.1, q.2.1), q.2.2) := rfl

def prodComm (α β : Type) : α × β ≃ β × α where
  toFun p := (p.2, p.1)
  invFun q := (q.2, q.1)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem prodComm_apply (α β : Type) (p : α × β) :
    prodComm α β p = (p.2, p.1) := rfl

@[simp] theorem prodComm_symm_apply (α β : Type) (q : β × α) :
    (prodComm α β).symm q = (q.2, q.1) := rfl

def assocEquiv (gd : GradedData) (X Y Z : List gd.G) :
    Fin (tensorObj gd (tensorObj gd X Y) Z).length ≃
    Fin (tensorObj gd X (tensorObj gd Y Z)).length :=
  (tensorEquiv gd (tensorObj gd X Y) Z).symm.trans
    ((prodCongr (tensorEquiv gd X Y).symm (Equiv.refl _)).trans
      ((prodAssoc _ _ _).trans
        ((prodCongr (Equiv.refl _) (tensorEquiv gd Y Z)).trans
          (tensorEquiv gd X (tensorObj gd Y Z)))))

theorem assocEquiv_apply (gd : GradedData) (X Y Z : List gd.G)
    (i : Fin X.length) (j : Fin Y.length) (k : Fin Z.length) :
    assocEquiv gd X Y Z (tensorEquiv gd (tensorObj gd X Y) Z (tensorEquiv gd X Y (i, j), k)) =
      tensorEquiv gd X (tensorObj gd Y Z) (i, tensorEquiv gd Y Z (j, k)) := by
  simp [assocEquiv, prodCongr, prodAssoc]

def finOneProdEquiv (n : Nat) : Fin 1 × Fin n ≃ Fin n where
  toFun p := p.2
  invFun i := (0, i)
  left_inv p := by apply Prod.ext; exact Fin.ext (by omega); rfl
  right_inv _ := rfl

def prodFinOneEquiv (n : Nat) : Fin n × Fin 1 ≃ Fin n where
  toFun p := p.1
  invFun i := (i, 0)
  left_inv p := by apply Prod.ext; rfl; exact Fin.ext (by omega)
  right_inv _ := rfl

def leftUnitEquiv (gd : GradedData) (X : List gd.G) :
    Fin (tensorObj gd [gd.zeroG] X).length ≃ Fin X.length :=
  (tensorEquiv gd [gd.zeroG] X).symm.trans (finOneProdEquiv X.length)

def rightUnitEquiv (gd : GradedData) (X : List gd.G) :
    Fin (tensorObj gd X [gd.zeroG]).length ≃ Fin X.length :=
  (tensorEquiv gd X [gd.zeroG]).symm.trans (prodFinOneEquiv X.length)

def braidEquiv (gd : GradedData) (X Y : List gd.G) :
    Fin (tensorObj gd X Y).length ≃ Fin (tensorObj gd Y X).length :=
  (tensorEquiv gd X Y).symm.trans ((prodComm _ _).trans (tensorEquiv gd Y X))

def dual (gd : GradedData) (X : List gd.G) : List gd.G :=
  X.map gd.negG

theorem dual_get (gd : GradedData) (X : List gd.G) (i : Fin (dual gd X).length) :
    (dual gd X).get i = gd.negG (X.get (i.cast (List.length_map _))) := by
  exact Eq.trans (@List.get_eq_getElem _ (dual gd X) i) (Eq.trans (List.getElem_map gd.negG) (congrArg gd.negG (@List.get_eq_getElem _ X (i.cast (List.length_map _))).symm))

def assocIso (gd : GradedData) (X Y Z : List gd.G) :
    Iso (kLinCat gd) (tensorObj gd (tensorObj gd X Y) Z) (tensorObj gd X (tensorObj gd Y Z)) where
  hom := scaledPermHom gd (assocEquiv gd X Y Z) (fun _ => 1) (fun l => by
    rcases hl : (tensorEquiv gd (tensorObj gd X Y) Z).symm l with ⟨ij, k⟩
    rcases hij : (tensorEquiv gd X Y).symm ij with ⟨i, j⟩
    have hl' : l = tensorEquiv gd (tensorObj gd X Y) Z (tensorEquiv gd X Y (i, j), k) := by
      rw [← (Equiv.symm_apply_eq _).mp hij, ← (Equiv.symm_apply_eq _).mp hl]
    rw [hl', assocEquiv_apply, tensorObj_get, tensorObj_get, tensorObj_get, tensorObj_get, gd.add_assoc])
  inv := scaledPermHom gd (assocEquiv gd X Y Z).symm (fun _ => 1) (fun l => by
    rcases hl : (tensorEquiv gd X (tensorObj gd Y Z)).symm l with ⟨i, jk⟩
    rcases hjk : (tensorEquiv gd Y Z).symm jk with ⟨j, k⟩
    have hl' : l = tensorEquiv gd X (tensorObj gd Y Z) (i, tensorEquiv gd Y Z (j, k)) := by
      rw [← (Equiv.symm_apply_eq _).mp hjk, ← (Equiv.symm_apply_eq _).mp hl]
    have hk' := assocEquiv_apply gd X Y Z i j k
    have hinv : (assocEquiv gd X Y Z).symm (tensorEquiv gd X (tensorObj gd Y Z) (i, tensorEquiv gd Y Z (j, k))) =
                tensorEquiv gd (tensorObj gd X Y) Z (tensorEquiv gd X Y (i, j), k) :=
      (Equiv.symm_apply_eq _).mpr hk'.symm
    rw [hl', hinv, tensorObj_get, tensorObj_get, tensorObj_get, tensorObj_get, gd.add_assoc])
  hom_inv := by
    apply Hom.ext; intro k i
    dsimp only [kLinCat]
    rw [comp_scaledPermHom_scaledPermHom]
    simp only [Equiv.symm_apply_apply, id]
    by_cases h : i = k
    · subst h; simp
    · simp [h]
  inv_hom := by
    apply Hom.ext; intro k i
    dsimp only [kLinCat]
    rw [comp_scaledPermHom_scaledPermHom]
    simp only [Equiv.apply_symm_apply, id]
    by_cases h : i = k
    · subst h; simp
    · simp [h]

def leftUnitor (gd : GradedData) (X : List gd.G) :
    Iso (kLinCat gd) (tensorObj gd [gd.zeroG] X) X where
  hom := scaledPermHom gd (leftUnitEquiv gd X) (fun _ => 1) (fun l => by
    rcases hl : (tensorEquiv gd [gd.zeroG] X).symm l with ⟨z, i⟩
    have hz : z = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ z.isLt))
    subst hz
    have hl' : l = tensorEquiv gd [gd.zeroG] X (0, i) := (Equiv.symm_apply_eq _).mp hl
    rw [hl', tensorObj_get]
    simp only [leftUnitEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, finOneProdEquiv, Equiv.coe_fn_mk, List.get_eq_getElem]; simp [gd.zero_add])
  inv := scaledPermHom gd (leftUnitEquiv gd X).symm (fun _ => 1) (fun i => by
    simp only [leftUnitEquiv, Equiv.symm_trans_apply, finOneProdEquiv, Equiv.coe_fn_symm_mk, Equiv.symm_symm]; rw [tensorObj_get]; simp [gd.zero_add])
  hom_inv := by
    apply Hom.ext; intro k i
    dsimp only [kLinCat]
    rw [comp_scaledPermHom_scaledPermHom]
    simp only [Equiv.symm_apply_apply, id]
    by_cases h : i = k
    · subst h; simp
    · simp [h]
  inv_hom := by
    apply Hom.ext; intro k i
    dsimp only [kLinCat]
    rw [comp_scaledPermHom_scaledPermHom]
    simp only [Equiv.apply_symm_apply, id]
    by_cases h : i = k
    · subst h; simp
    · simp [h]

def rightUnitor (gd : GradedData) (X : List gd.G) :
    Iso (kLinCat gd) (tensorObj gd X [gd.zeroG]) X where
  hom := scaledPermHom gd (rightUnitEquiv gd X) (fun _ => 1) (fun l => by
    rcases hl : (tensorEquiv gd X [gd.zeroG]).symm l with ⟨i, z⟩
    have hz : z = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ z.isLt))
    subst hz
    have hl' : l = tensorEquiv gd X [gd.zeroG] (i, 0) := (Equiv.symm_apply_eq _).mp hl
    rw [hl', tensorObj_get]
    simp only [rightUnitEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, prodFinOneEquiv, Equiv.coe_fn_mk, List.get_eq_getElem]; simp [gd.add_zero])
  inv := scaledPermHom gd (rightUnitEquiv gd X).symm (fun _ => 1) (fun i => by
    simp only [rightUnitEquiv, Equiv.symm_trans_apply, prodFinOneEquiv, Equiv.coe_fn_symm_mk, Equiv.symm_symm]; rw [tensorObj_get]; simp [gd.add_zero])
  hom_inv := by
    apply Hom.ext; intro k i
    dsimp only [kLinCat]
    rw [comp_scaledPermHom_scaledPermHom]
    simp only [Equiv.symm_apply_apply, id]
    by_cases h : i = k
    · subst h; simp
    · simp [h]
  inv_hom := by
    apply Hom.ext; intro k i
    dsimp only [kLinCat]
    rw [comp_scaledPermHom_scaledPermHom]
    simp only [Equiv.apply_symm_apply, id]
    by_cases h : i = k
    · subst h; simp
    · simp [h]


def braid (gd : GradedData) (X Y : List gd.G) :
    Iso (kLinCat gd) (tensorObj gd X Y) (tensorObj gd Y X) where
  hom := scaledPermHom gd (braidEquiv gd X Y)
    (fun l => let (i, j) := (tensorEquiv gd X Y).symm l; gd.c (X.get i) (Y.get j))
    (fun l => by
      rcases hl : (tensorEquiv gd X Y).symm l with ⟨i, j⟩
      have hl' : l = tensorEquiv gd X Y (i, j) := (Equiv.symm_apply_eq _).mp hl
      rw [hl', braidEquiv, Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
      simp only [prodComm, Equiv.coe_fn_mk]
      rw [tensorObj_get, tensorObj_get, gd.add_comm])
  inv := scaledPermHom gd (braidEquiv gd X Y).symm
    (fun l => let (j, i) := (tensorEquiv gd Y X).symm l; f7Inv (gd.c (X.get i) (Y.get j)))
    (fun l => by
      rcases hl : (tensorEquiv gd Y X).symm l with ⟨j, i⟩
      have hl' : l = tensorEquiv gd Y X (j, i) := (Equiv.symm_apply_eq _).mp hl
      rw [hl', braidEquiv, Equiv.symm_trans_apply, Equiv.symm_trans_apply, Equiv.symm_apply_apply]
      simp only [prodComm, Equiv.coe_fn_symm_mk, Equiv.symm_symm]
      rw [tensorObj_get, tensorObj_get, gd.add_comm])
  hom_inv := by
    apply Hom.ext; intro k l
    dsimp only [kLinCat]
    rw [comp_scaledPermHom_scaledPermHom]
    simp only [Equiv.symm_apply_apply, id]
    by_cases h : l = k
    · subst h
      rcases hl : (tensorEquiv gd X Y).symm l with ⟨i, j⟩
      have hl' : l = tensorEquiv gd X Y (i, j) := (Equiv.symm_apply_eq _).mp hl
      simp only [hl', braidEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, prodComm,
        Equiv.coe_fn_mk, ↓reduceIte]
      have hne := gd.c_ne_zero (X.get i) (Y.get j)
      have hmul : ∀ x : Fin 7, x ≠ 0 → f7Inv x * x = 1 := by decide
      exact hmul _ hne
    · simp [h]
  inv_hom := by
    apply Hom.ext; intro k l
    dsimp only [kLinCat]
    rw [comp_scaledPermHom_scaledPermHom]
    simp only [Equiv.apply_symm_apply, id]
    by_cases h : l = k
    · subst h
      rcases hl : (tensorEquiv gd Y X).symm l with ⟨j, i⟩
      have hl' : l = tensorEquiv gd Y X (j, i) := (Equiv.symm_apply_eq _).mp hl
      simp only [hl', braidEquiv, Equiv.symm_trans_apply, Equiv.symm_apply_apply, prodComm,
        Equiv.coe_fn_symm_mk, Equiv.symm_symm, ↓reduceIte]
      have hne := gd.c_ne_zero (X.get i) (Y.get j)
      have hmul : ∀ x : Fin 7, x ≠ 0 → x * f7Inv x = 1 := by decide
      exact hmul _ hne
    · simp [h]

def ev (gd : GradedData) (X : List gd.G) : Hom gd (tensorObj gd (dual gd X) X) [gd.zeroG] where
  val _ k :=
    let (i, j) := (tensorEquiv gd (dual gd X) X).symm k
    if i.val = j.val then 1 else 0
  property z k hne := by
    dsimp only
    rcases hk : (tensorEquiv gd (dual gd X) X).symm k with ⟨i, j⟩
    have hk' : k = tensorEquiv gd (dual gd X) X (i, j) := (Equiv.symm_apply_eq _).mp hk
    rw [hk', tensorObj_get, dual_get] at hne
    have hz : z = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ z.isLt))
    subst hz
    split
    · next heq =>
      have hi : i.cast (List.length_map gd.negG) = j := Fin.ext heq
      rw [hi, gd.add_left_neg] at hne
      exact absurd rfl hne
    · rfl

def coev (gd : GradedData) (X : List gd.G) : Hom gd [gd.zeroG] (tensorObj gd X (dual gd X)) where
  val k _ :=
    let (i, j) := (tensorEquiv gd X (dual gd X)).symm k
    if i.val = j.val then 1 else 0
  property k z hne := by
    dsimp only
    rcases hk : (tensorEquiv gd X (dual gd X)).symm k with ⟨i, j⟩
    have hk' : k = tensorEquiv gd X (dual gd X) (i, j) := (Equiv.symm_apply_eq _).mp hk
    rw [hk', tensorObj_get, dual_get] at hne
    have hz : z = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ z.isLt))
    subst hz
    split
    · next heq =>
      have hj : j.cast (List.length_map gd.negG) = i := Fin.ext heq.symm
      rw [hj, gd.add_right_neg] at hne
      exact absurd rfl hne
    · rfl

def twist (gd : GradedData) (X : List gd.G) : Iso (kLinCat gd) X X where
  hom := scaledPermHom gd (Equiv.refl _) (fun i => gd.θ (X.get i)) (fun _ => rfl)
  inv := scaledPermHom gd (Equiv.refl _) (fun i => f7Inv (gd.θ (X.get i))) (fun _ => rfl)
  hom_inv := by
    apply Hom.ext; intro k i
    dsimp only [kLinCat]
    erw [comp_scaledPermHom_scaledPermHom]
    simp only [Equiv.refl_apply, id]
    by_cases h : i = k
    · subst h; simp only [↓reduceIte]
      have hmul : ∀ x : Fin 7, x ≠ 0 → f7Inv x * x = 1 := by decide
      exact hmul _ (gd.θ_ne_zero _)
    · simp [h]
  inv_hom := by
    apply Hom.ext; intro k i
    dsimp only [kLinCat]
    erw [comp_scaledPermHom_scaledPermHom]
    simp only [Equiv.refl_apply, id]
    by_cases h : i = k
    · subst h; simp only [↓reduceIte]
      have hmul : ∀ x : Fin 7, x ≠ 0 → x * f7Inv x = 1 := by decide
      exact hmul _ (gd.θ_ne_zero _)
    · simp [h]

def tensorLeftEquiv (gd : GradedData) {X₁ Y₁ : List gd.G} (Z : List gd.G)
    (e : Fin X₁.length ≃ Fin Y₁.length) :
    Fin (tensorObj gd X₁ Z).length ≃ Fin (tensorObj gd Y₁ Z).length :=
  (tensorEquiv gd X₁ Z).symm.trans ((prodCongr e (Equiv.refl _)).trans (tensorEquiv gd Y₁ Z))

theorem tensorHom_scaledPermHom_id (gd : GradedData) {X₁ Y₁ : List gd.G} (Z : List gd.G)
    (e : Fin X₁.length ≃ Fin Y₁.length) (w : Fin X₁.length → Fin 7)
    (hgrade : ∀ i, Y₁.get (e i) = X₁.get i) :
    tensorHom gd (scaledPermHom gd e w hgrade) (id gd Z) =
      scaledPermHom gd (tensorLeftEquiv gd Z e)
        (fun l => w ((tensorEquiv gd X₁ Z).symm l).1)
        (fun l => by
          rcases hl : (tensorEquiv gd X₁ Z).symm l with ⟨i, k⟩
          have hl' : l = tensorEquiv gd X₁ Z (i, k) := (Equiv.symm_apply_eq _).mp hl
          rw [hl', tensorLeftEquiv, Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
          simp only [prodCongr, Equiv.refl_apply, Equiv.coe_fn_mk]
          rw [tensorObj_get, tensorObj_get, hgrade]) := by
  apply Hom.ext; intro k l
  rcases hk : (tensorEquiv gd Y₁ Z).symm k with ⟨j₁, j₂⟩
  rcases hl : (tensorEquiv gd X₁ Z).symm l with ⟨i₁, i₂⟩
  have hk' : k = tensorEquiv gd Y₁ Z (j₁, j₂) := (Equiv.symm_apply_eq _).mp hk
  have hl' : l = tensorEquiv gd X₁ Z (i₁, i₂) := (Equiv.symm_apply_eq _).mp hl
  rw [hk', hl', tensorHom_apply]
  simp only [scaledPermHom, tensorLeftEquiv, Equiv.trans_apply, Equiv.symm_apply_apply,
    prodCongr, Equiv.refl_apply, Equiv.coe_fn_mk, Equiv.apply_eq_iff_eq, id]
  by_cases h1 : e i₁ = j₁ <;> by_cases h2 : i₂ = j₂
  · subst h1; subst h2; simp only [↓reduceIte]
    have hx : ∀ x : Fin 7, x * 1 = x := by decide
    exact hx _
  · simp only [Prod.mk.injEq, h1, h2, and_false, ↓reduceIte]
    have h0 : ∀ x : Fin 7, x * 0 = 0 := by decide
    exact h0 _
  · simp only [Prod.mk.injEq, h1, h2, false_and, ↓reduceIte]
    have h0 : ∀ x : Fin 7, 0 * x = 0 := by decide
    exact h0 _
  · simp [h1, h2]

def tensorRightEquiv (gd : GradedData) (W : List gd.G) {X₂ Y₂ : List gd.G}
    (e : Fin X₂.length ≃ Fin Y₂.length) :
    Fin (tensorObj gd W X₂).length ≃ Fin (tensorObj gd W Y₂).length :=
  (tensorEquiv gd W X₂).symm.trans ((prodCongr (Equiv.refl _) e).trans (tensorEquiv gd W Y₂))

theorem tensorHom_id_scaledPermHom (gd : GradedData) (W : List gd.G) {X₂ Y₂ : List gd.G}
    (e : Fin X₂.length ≃ Fin Y₂.length) (w : Fin X₂.length → Fin 7)
    (hgrade : ∀ i, Y₂.get (e i) = X₂.get i) :
    tensorHom gd (id gd W) (scaledPermHom gd e w hgrade) =
      scaledPermHom gd (tensorRightEquiv gd W e)
        (fun l => w ((tensorEquiv gd W X₂).symm l).2)
        (fun l => by
          rcases hl : (tensorEquiv gd W X₂).symm l with ⟨k, i⟩
          have hl' : l = tensorEquiv gd W X₂ (k, i) := (Equiv.symm_apply_eq _).mp hl
          rw [hl', tensorRightEquiv, Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
          simp only [prodCongr, Equiv.refl_apply, Equiv.coe_fn_mk]
          rw [tensorObj_get, tensorObj_get, hgrade]) := by
  apply Hom.ext; intro k l
  rcases hk : (tensorEquiv gd W Y₂).symm k with ⟨j₁, j₂⟩
  rcases hl : (tensorEquiv gd W X₂).symm l with ⟨i₁, i₂⟩
  have hk' : k = tensorEquiv gd W Y₂ (j₁, j₂) := (Equiv.symm_apply_eq _).mp hk
  have hl' : l = tensorEquiv gd W X₂ (i₁, i₂) := (Equiv.symm_apply_eq _).mp hl
  rw [hk', hl', tensorHom_apply]
  simp only [scaledPermHom, tensorRightEquiv, Equiv.trans_apply, Equiv.symm_apply_apply,
    prodCongr, Equiv.refl_apply, Equiv.coe_fn_mk, Equiv.apply_eq_iff_eq, id]
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : e i₂ = j₂
  · subst h1; subst h2; simp only [↓reduceIte]
    have hx : ∀ x : Fin 7, 1 * x = x := by decide
    exact hx _
  · simp only [Prod.mk.injEq, h1, h2, and_false, ↓reduceIte]
    have h0 : ∀ x : Fin 7, x * 0 = 0 := by decide
    exact h0 _
  · simp only [Prod.mk.injEq, h1, h2, false_and, ↓reduceIte]
    have h0 : ∀ x : Fin 7, 0 * x = 0 := by decide
    exact h0 _
  · simp [h1, h2]

def ribbonKLinCat (gd : GradedData) : RibbonKLinCat f7 where
  toKLinCat := kLinCat gd
  unit := [gd.zeroG]
  tensorObj := tensorObj gd
  tensorHom := tensorHom gd
  tensor_id X Y := by
    apply Hom.ext; intro k l
    rcases hk : (tensorEquiv gd X Y).symm k with ⟨j₁, j₂⟩
    rcases hl : (tensorEquiv gd X Y).symm l with ⟨i₁, i₂⟩
    have hk' : k = tensorEquiv gd X Y (j₁, j₂) := (Equiv.symm_apply_eq _).mp hk
    have hl' : l = tensorEquiv gd X Y (i₁, i₂) := (Equiv.symm_apply_eq _).mp hl
    rw [hk', hl']
    change (tensorHom gd (id gd X) (id gd Y)).1 _ _ = (id gd (tensorObj gd X Y)).1 _ _
    rw [tensorHom_apply]
    simp only [id, Equiv.apply_eq_iff_eq]
    by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]
  tensor_comp g₁ f₁ g₂ f₂ := by
    apply Hom.ext; intro k l
    rcases hk : (tensorEquiv gd _ _).symm k with ⟨k₁, k₂⟩
    rcases hl : (tensorEquiv gd _ _).symm l with ⟨i₁, i₂⟩
    have hk' : k = tensorEquiv gd _ _ (k₁, k₂) := (Equiv.symm_apply_eq _).mp hk
    have hl' : l = tensorEquiv gd _ _ (i₁, i₂) := (Equiv.symm_apply_eq _).mp hl
    rw [hk', hl']
    change (tensorHom gd (comp gd g₁ f₁) (comp gd g₂ f₂)).1 _ _ =
           (comp gd (tensorHom gd g₁ g₂) (tensorHom gd f₁ f₂)).1 _ _
    rw [tensorHom_apply]
    simp only [comp]
    have hprod : finSum (fun m₁ => g₁.1 k₁ m₁ * f₁.1 m₁ i₁) * finSum (fun m₂ => g₂.1 k₂ m₂ * f₂.1 m₂ i₂) =
      finSum (fun m₁ => finSum (fun m₂ => (g₁.1 k₁ m₁ * f₁.1 m₁ i₁) * (g₂.1 k₂ m₂ * f₂.1 m₂ i₂))) := by
      rw [← finSum_mul_right]
      apply finSum_congr; intro m₁
      rw [← finSum_smul]
    rw [hprod]
    symm
    erw [finSum_cast (length_flatMap_map _ _ _), finSum_prodEquiv]
    apply finSum_congr; intro m₁; apply finSum_congr; intro m₂
    erw [← tensorEquiv_apply, tensorHom_apply, tensorHom_apply]
    have hm : ∀ a b c d : Fin 7, (a * b) * (c * d) = (a * c) * (b * d) := by decide
    exact hm _ _ _ _
  tensor_add_left f₁ g₁ f₂ := by
    apply Hom.ext; intro k l
    change (tensorHom gd (add gd f₁ g₁) f₂).1 k l = (add gd (tensorHom gd f₁ f₂) (tensorHom gd g₁ f₂)).1 k l
    simp only [tensorHom, add]
    have h : ∀ a b c : Fin 7, (a + b) * c = a * c + b * c := by decide
    exact h _ _ _
  tensor_add_right f₁ f₂ g₂ := by
    apply Hom.ext; intro k l
    change (tensorHom gd f₁ (add gd f₂ g₂)).1 k l = (add gd (tensorHom gd f₁ f₂) (tensorHom gd f₁ g₂)).1 k l
    simp only [tensorHom, add]
    exact f7.left_distrib _ _ _
  tensor_smul_left c f₁ f₂ := by
    apply Hom.ext; intro k l
    change (tensorHom gd (smul gd c f₁) f₂).1 k l = (smul gd c (tensorHom gd f₁ f₂)).1 k l
    simp only [tensorHom, smul]
    exact f7.mul_assoc _ _ _
  tensor_smul_right c f₁ f₂ := by
    apply Hom.ext; intro k l
    change (tensorHom gd f₁ (smul gd c f₂)).1 k l = (smul gd c (tensorHom gd f₁ f₂)).1 k l
    simp only [tensorHom, smul]
    have h : ∀ a b x : Fin 7, a * (x * b) = x * (a * b) := by decide
    exact h _ _ _
  assocIso := assocIso gd
  leftUnitor := leftUnitor gd
  rightUnitor := rightUnitor gd
  assoc_natural f₁ f₂ f₃ := by
    apply Hom.ext; intro k l
    rcases hl : (tensorEquiv gd _ _).symm l with ⟨ij, i₃⟩
    rcases hij : (tensorEquiv gd _ _).symm ij with ⟨i₁, i₂⟩
    have hl' : l = tensorEquiv gd _ _ (tensorEquiv gd _ _ (i₁, i₂), i₃) := by
      rw [← (Equiv.symm_apply_eq _).mp hij, ← (Equiv.symm_apply_eq _).mp hl]
    rcases hk : (tensorEquiv gd _ _).symm k with ⟨j₁, jk⟩
    rcases hjk : (tensorEquiv gd _ _).symm jk with ⟨j₂, j₃⟩
    have hk' : k = tensorEquiv gd _ _ (j₁, tensorEquiv gd _ _ (j₂, j₃)) := by
      rw [← (Equiv.symm_apply_eq _).mp hjk, ← (Equiv.symm_apply_eq _).mp hk]
    rw [hl', hk']
    change (comp gd (assocIso gd _ _ _).hom (tensorHom gd (tensorHom gd f₁ f₂) f₃)).1 _ _ =
           (comp gd (tensorHom gd f₁ (tensorHom gd f₂ f₃)) (assocIso gd _ _ _).hom).1 _ _
    dsimp only [assocIso]
    rw [scaledPermHom_comp, comp_scaledPermHom]
    have hsymm : (assocEquiv gd _ _ _).symm (tensorEquiv gd _ _ (j₁, tensorEquiv gd _ _ (j₂, j₃))) =
                 tensorEquiv gd _ _ (tensorEquiv gd _ _ (j₁, j₂), j₃) :=
      (Equiv.symm_apply_eq _).mpr (assocEquiv_apply gd _ _ _ j₁ j₂ j₃).symm
    rw [hsymm, assocEquiv_apply, tensorHom_apply, tensorHom_apply, tensorHom_apply, tensorHom_apply]
    have h1 : ∀ x : Fin 7, 1 * x = x := by decide
    have h2 : ∀ x : Fin 7, x * 1 = x := by decide
    rw [h1, h2]
    have hm : ∀ a b c : Fin 7, (a * b) * c = a * (b * c) := by decide
    exact hm _ _ _
  leftUnitor_natural f := by
    apply Hom.ext; intro k l
    rcases hl : (tensorEquiv gd [gd.zeroG] _).symm l with ⟨z, i⟩
    have hz : z = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ z.isLt))
    subst hz
    have hl' : l = tensorEquiv gd [gd.zeroG] _ (0, i) := (Equiv.symm_apply_eq _).mp hl
    rw [hl']
    change (comp gd (leftUnitor gd _).hom (tensorHom gd (id gd [gd.zeroG]) f)).1 _ _ =
           (comp gd f (leftUnitor gd _).hom).1 _ _
    dsimp only [leftUnitor]
    rw [scaledPermHom_comp, comp_scaledPermHom]
    have hleft1 : (leftUnitEquiv gd _).symm k = tensorEquiv gd [gd.zeroG] _ (0, k) := rfl
    have hleft2 : leftUnitEquiv gd _ (tensorEquiv gd [gd.zeroG] _ (0, i)) = i := by
      simp [leftUnitEquiv, finOneProdEquiv]
    rw [hleft1, hleft2, tensorHom_apply]
    have hid : (id gd [gd.zeroG]).1 0 0 = 1 := rfl
    rw [hid]
    have h1 : ∀ x : Fin 7, 1 * (1 * x) = x * 1 := by decide
    exact h1 _
  rightUnitor_natural f := by
    apply Hom.ext; intro k l
    rcases hl : (tensorEquiv gd _ [gd.zeroG]).symm l with ⟨i, z⟩
    have hz : z = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ z.isLt))
    subst hz
    have hl' : l = tensorEquiv gd _ [gd.zeroG] (i, 0) := (Equiv.symm_apply_eq _).mp hl
    rw [hl']
    change (comp gd (rightUnitor gd _).hom (tensorHom gd f (id gd [gd.zeroG]))).1 _ _ =
           (comp gd f (rightUnitor gd _).hom).1 _ _
    dsimp only [rightUnitor]
    rw [scaledPermHom_comp, comp_scaledPermHom]
    have hright1 : (rightUnitEquiv gd _).symm k = tensorEquiv gd _ [gd.zeroG] (k, 0) := rfl
    have hright2 : rightUnitEquiv gd _ (tensorEquiv gd _ [gd.zeroG] (i, 0)) = i := by
      simp [rightUnitEquiv, prodFinOneEquiv]
    rw [hright1, hright2, tensorHom_apply]
    have hid : (id gd [gd.zeroG]).1 0 0 = 1 := rfl
    rw [hid]
    have h1 : ∀ x : Fin 7, 1 * (x * 1) = x * 1 := by decide
    exact h1 _
  pentagon W X Y Z := by
    apply Hom.ext; intro k l
    rcases hl : (tensorEquiv gd _ Z).symm l with ⟨wxy, i₄⟩
    rcases hwxy : (tensorEquiv gd _ Y).symm wxy with ⟨wx, i₃⟩
    rcases hwx : (tensorEquiv gd W X).symm wx with ⟨i₁, i₂⟩
    have hl' : l = tensorEquiv gd _ Z (tensorEquiv gd _ Y (tensorEquiv gd W X (i₁, i₂), i₃), i₄) := by
      rw [← (Equiv.symm_apply_eq _).mp hwx, ← (Equiv.symm_apply_eq _).mp hwxy, ← (Equiv.symm_apply_eq _).mp hl]
    rw [hl']
    dsimp only [kLinCat, assocIso]
    erw [tensorHom_id_scaledPermHom, tensorHom_scaledPermHom_id,
        comp_scaledPermHom_scaledPermHom_hom, comp_scaledPermHom_scaledPermHom_hom,
        comp_scaledPermHom_scaledPermHom_hom]
    dsimp only [scaledPermHom]
    simp only [tensorRightEquiv, tensorLeftEquiv, assocEquiv, Equiv.trans_apply,
      Equiv.symm_apply_apply, prodCongr_apply, prodAssoc_apply, Equiv.refl_apply]
    split <;> rfl
  triangle X Y := by
    apply Hom.ext; intro k l
    rcases hl : (tensorEquiv gd _ Y).symm l with ⟨xz, i₂⟩
    rcases hxz : (tensorEquiv gd X [gd.zeroG]).symm xz with ⟨i₁, z⟩
    have hz : z = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ z.isLt))
    subst hz
    have hl' : l = tensorEquiv gd _ Y (tensorEquiv gd X [gd.zeroG] (i₁, 0), i₂) := by
      rw [← (Equiv.symm_apply_eq _).mp hxz, ← (Equiv.symm_apply_eq _).mp hl]
    rw [hl']
    dsimp only [kLinCat, leftUnitor, rightUnitor, assocIso]
    rw [tensorHom_id_scaledPermHom, tensorHom_scaledPermHom_id, comp_scaledPermHom_scaledPermHom]
    simp only [scaledPermHom, tensorRightEquiv, tensorLeftEquiv, assocEquiv, leftUnitEquiv,
      rightUnitEquiv, finOneProdEquiv, prodFinOneEquiv, Equiv.trans_apply, Equiv.symm_apply_apply,
      prodCongr, prodAssoc, Equiv.refl_apply, Equiv.coe_fn_mk]
    have h1 : (1 : Fin 7) * 1 = 1 := rfl
    rw [h1]
  braid := braid gd
  braid_natural := fun {X₁ Y₁ X₂ Y₂} f g => by
    apply Hom.ext; intro k l
    rcases hk : (tensorEquiv gd _ _).symm k with ⟨j₂, j₁⟩
    rcases hl : (tensorEquiv gd _ _).symm l with ⟨i₁, i₂⟩
    have hk' : k = tensorEquiv gd _ _ (j₂, j₁) := (Equiv.symm_apply_eq _).mp hk
    have hl' : l = tensorEquiv gd _ _ (i₁, i₂) := (Equiv.symm_apply_eq _).mp hl
    rw [hk', hl']
    dsimp only [kLinCat, braid]
    rw [scaledPermHom_comp, comp_scaledPermHom]
    have hsymm : (braidEquiv gd _ _).symm (tensorEquiv gd _ _ (j₂, j₁)) = tensorEquiv gd _ _ (j₁, j₂) := by
      simp [braidEquiv, prodComm]
    have happ : braidEquiv gd _ _ (tensorEquiv gd _ _ (i₁, i₂)) = tensorEquiv gd _ _ (i₂, i₁) := by
      simp [braidEquiv, prodComm]
    rw [hsymm, happ, Equiv.symm_apply_apply, Equiv.symm_apply_apply, tensorHom_apply, tensorHom_apply]
    by_cases h1 : X₁.get i₁ = Y₁.get j₁
    · by_cases h2 : X₂.get i₂ = Y₂.get j₂
      · simp only [h1, h2]
        have hm : ∀ a b c : Fin 7, c * (a * b) = b * a * c := by decide
        exact hm _ _ _
      · rw [g.2 j₂ i₂ h2]
        have hm : ∀ a b c : Fin 7, c * (a * 0) = 0 * a * b := by decide
        exact hm _ _ _
    · rw [f.2 j₁ i₁ h1]
      have hm : ∀ a b c : Fin 7, c * (0 * a) = a * 0 * b := by decide
      exact hm _ _ _
  hexagon_left X Y Z := by
    apply Hom.ext; intro k l
    rcases hl : (tensorEquiv gd _ Z).symm l with ⟨xy, i₃⟩
    rcases hxy : (tensorEquiv gd X Y).symm xy with ⟨i₁, i₂⟩
    have hl' : l = tensorEquiv gd _ Z (tensorEquiv gd X Y (i₁, i₂), i₃) := by
      rw [← (Equiv.symm_apply_eq _).mp hxy, ← (Equiv.symm_apply_eq _).mp hl]
    rw [hl']
    dsimp only [kLinCat, braid, assocIso]
    erw [tensorHom_id_scaledPermHom, tensorHom_scaledPermHom_id,
        comp_scaledPermHom_scaledPermHom_hom, comp_scaledPermHom_scaledPermHom_hom,
        comp_scaledPermHom_scaledPermHom_hom, comp_scaledPermHom_scaledPermHom_hom]
    dsimp only [scaledPermHom]
    simp only [tensorRightEquiv, tensorLeftEquiv, assocEquiv, braidEquiv, Equiv.trans_apply,
      Equiv.symm_apply_apply, prodCongr, prodAssoc, prodComm, Equiv.refl_apply, Equiv.coe_fn_mk]
    split
    · rw [tensorObj_get, gd.c_add_right]
      have hm : ∀ a b : Fin 7, 1 * (a * b * 1) = b * (1 * a) := by decide
      exact hm _ _
    · rfl
  hexagon_right X Y Z := by
    apply Hom.ext; intro k l
    rcases hl : (tensorEquiv gd X _).symm l with ⟨i₁, yz⟩
    rcases hyz : (tensorEquiv gd Y Z).symm yz with ⟨i₂, i₃⟩
    have hl' : l = tensorEquiv gd X _ (i₁, tensorEquiv gd Y Z (i₂, i₃)) := by
      rw [← (Equiv.symm_apply_eq _).mp hyz, ← (Equiv.symm_apply_eq _).mp hl]
    rw [hl']
    dsimp only [kLinCat, braid, assocIso]
    erw [tensorHom_scaledPermHom_id, tensorHom_id_scaledPermHom,
        comp_scaledPermHom_scaledPermHom_hom, comp_scaledPermHom_scaledPermHom_hom,
        comp_scaledPermHom_scaledPermHom_hom, comp_scaledPermHom_scaledPermHom_hom]
    dsimp only [scaledPermHom]
    simp only [tensorRightEquiv, tensorLeftEquiv, assocEquiv, braidEquiv, Equiv.trans_apply,
      Equiv.symm_trans_apply, Equiv.symm_apply_apply, prodCongr_apply, prodCongr_symm_apply, prodAssoc_symm_apply,
      prodComm_apply, Equiv.refl_symm, Equiv.symm_symm]
    simp only [Equiv.refl_apply]
    by_cases h : (tensorEquiv gd (tensorObj gd Z X) Y) ((tensorEquiv gd Z X) (i₃, i₁), i₂) = k
    · erw [if_pos h, if_pos h]; rw [tensorObj_get, gd.c_add_left]
      have hm : ∀ a b : Fin 7, 1 * (a * b * 1) = a * (1 * b) := by decide
      exact hm _ _
    · erw [if_neg h, if_neg h]
  dual := dual gd
  ev := ev gd
  coev := coev gd
  snake_left X := by
    apply Hom.ext; intro k i
    rw [← (kLinCat gd).assoc (leftUnitor gd (dual gd X)).hom]
    dsimp only [kLinCat]
    have h1 : ∀ a b c, (comp gd (tensorHom gd (id gd (dual gd X)) (coev gd X)) (rightUnitor gd (dual gd X)).inv).1
        (tensorEquiv gd (dual gd X) (tensorObj gd X (dual gd X)) (a, tensorEquiv gd X (dual gd X) (b, c))) i =
        if a = i ∧ b.val = c.val then 1 else 0 := by
      intro a b c
      dsimp only [rightUnitor]
      rw [comp_scaledPermHom]
      have hr : (rightUnitEquiv gd (dual gd X)).symm i = tensorEquiv gd (dual gd X) [gd.zeroG] (i, 0) := rfl
      rw [hr, tensorHom_apply]
      simp only [id, coev, Equiv.symm_apply_apply]
      by_cases ha : i = a <;> by_cases hbc : b.val = c.val <;> simp [ha, hbc, eq_comm]
    have h2 : ∀ a b c, (comp gd (leftUnitor gd (dual gd X)).hom (tensorHom gd (ev gd X) (id gd (dual gd X)))).1 k
        (tensorEquiv gd (tensorObj gd (dual gd X) X) (dual gd X) (tensorEquiv gd (dual gd X) X (a, b), c)) =
        if a.val = b.val ∧ c = k then 1 else 0 := by
      intro a b c
      dsimp only [leftUnitor]
      rw [scaledPermHom_comp]
      have hl : (leftUnitEquiv gd (dual gd X)).symm k = tensorEquiv gd [gd.zeroG] (dual gd X) (0, k) := rfl
      rw [hl, tensorHom_apply]
      simp only [ev, id, Equiv.symm_apply_apply]
      by_cases hab : a.val = b.val <;> by_cases hc : c = k <;> simp [hab, hc]
    have hinner : ∀ a b c,
        (comp gd (assocIso gd (dual gd X) X (dual gd X)).inv
          (comp gd (tensorHom gd (id gd (dual gd X)) (coev gd X)) (rightUnitor gd (dual gd X)).inv)).1
          (tensorEquiv gd (tensorObj gd (dual gd X) X) (dual gd X) (tensorEquiv gd (dual gd X) X (a, b), c)) i =
        if a = i ∧ b.val = c.val then 1 else 0 := by
      intro a b c
      let ab := tensorEquiv gd (tensorObj gd (dual gd X) X) (dual gd X) (tensorEquiv gd (dual gd X) X (a, b), c)
      change finSum (fun j => (assocIso gd (dual gd X) X (dual gd X)).inv.1 ab j *
        (comp gd (tensorHom gd (id gd (dual gd X)) (coev gd X)) (rightUnitor gd (dual gd X)).inv).1 j i) = _
      dsimp only [assocIso, scaledPermHom]
      have hite : ∀ j, ((if (assocEquiv gd (dual gd X) X (dual gd X)).symm j = ab then (1 : Fin 7) else 0) *
          (comp gd (tensorHom gd (id gd (dual gd X)) (coev gd X)) (rightUnitor gd (dual gd X)).inv).1 j i) =
          if j = assocEquiv gd (dual gd X) X (dual gd X) ab then
            (comp gd (tensorHom gd (id gd (dual gd X)) (coev gd X)) (rightUnitor gd (dual gd X)).inv).1 j i else 0 := by
        intro j
        by_cases hj : (assocEquiv gd (dual gd X) X (dual gd X)).symm j = ab
        · have hj' : j = assocEquiv gd (dual gd X) X (dual gd X) ab := (Equiv.symm_apply_eq _).mp hj
          rw [if_pos hj, if_pos hj', hj']
          have h1' : ∀ x : Fin 7, 1 * x = x := by decide
          exact h1' _
        · have hj' : j ≠ assocEquiv gd (dual gd X) X (dual gd X) ab := fun h => hj ((Equiv.symm_apply_eq _).mpr h)
          rw [if_neg hj, if_neg hj']
          have h0 : ∀ x : Fin 7, 0 * x = 0 := by decide
          exact h0 _
      rw [finSum_congr hite, finSum_ite_eq]
      change (comp gd (tensorHom gd (id gd (dual gd X)) (coev gd X)) (rightUnitor gd (dual gd X)).inv).1
        (assocEquiv gd (dual gd X) X (dual gd X)
          (tensorEquiv gd (tensorObj gd (dual gd X) X) (dual gd X) (tensorEquiv gd (dual gd X) X (a, b), c))) i = _
      rw [assocEquiv_apply, h1 a b c]
    change finSum (fun ab =>
      (comp gd (leftUnitor gd (dual gd X)).hom (tensorHom gd (ev gd X) (id gd (dual gd X)))).1 k ab *
      (comp gd (assocIso gd (dual gd X) X (dual gd X)).inv
        (comp gd (tensorHom gd (id gd (dual gd X)) (coev gd X)) (rightUnitor gd (dual gd X)).inv)).1 ab i) =
      (id gd (dual gd X)).1 k i
    rw [finSum_tensor]
    have hsum : ∀ ab' : Fin (tensorObj gd (dual gd X) X).length,
        finSum (fun c : Fin (dual gd X).length =>
          (comp gd (leftUnitor gd (dual gd X)).hom (tensorHom gd (ev gd X) (id gd (dual gd X)))).1 k
            (tensorEquiv gd (tensorObj gd (dual gd X) X) (dual gd X) (ab', c)) *
          (comp gd (assocIso gd (dual gd X) X (dual gd X)).inv
            (comp gd (tensorHom gd (id gd (dual gd X)) (coev gd X)) (rightUnitor gd (dual gd X)).inv)).1
            (tensorEquiv gd (tensorObj gd (dual gd X) X) (dual gd X) (ab', c)) i) =
        let (a, b) := (tensorEquiv gd (dual gd X) X).symm ab'
        if a = i ∧ b.val = k.val ∧ a.val = k.val then 1 else 0 := by
      intro ab'
      rcases hab' : (tensorEquiv gd (dual gd X) X).symm ab' with ⟨a, b⟩
      have hab'_eq : ab' = tensorEquiv gd (dual gd X) X (a, b) := (Equiv.symm_apply_eq _).mp hab'
      rw [hab'_eq]
      have hc : ∀ c : Fin (dual gd X).length,
          ((comp gd (leftUnitor gd (dual gd X)).hom (tensorHom gd (ev gd X) (id gd (dual gd X)))).1 k
            (tensorEquiv gd (tensorObj gd (dual gd X) X) (dual gd X) (tensorEquiv gd (dual gd X) X (a, b), c)) *
          (comp gd (assocIso gd (dual gd X) X (dual gd X)).inv
            (comp gd (tensorHom gd (id gd (dual gd X)) (coev gd X)) (rightUnitor gd (dual gd X)).inv)).1
            (tensorEquiv gd (tensorObj gd (dual gd X) X) (dual gd X) (tensorEquiv gd (dual gd X) X (a, b), c)) i) =
          if c = k then (if a = i ∧ b.val = k.val ∧ a.val = k.val then 1 else 0) else 0 := by
        intro c
        rw [h2 a b c, hinner a b c, ite_mul_ite]
        by_cases hck : c = k
        · subst hck; rw [if_pos rfl]
          congr 1; exact propext ⟨fun ⟨⟨hab, _⟩, hai, hbc⟩ => ⟨hai, hbc, by omega⟩, fun ⟨hai, hbc, hak⟩ => ⟨⟨by omega, rfl⟩, hai, hbc⟩⟩
        · rw [if_neg hck, if_neg (fun h => hck h.1.2)]
      rw [finSum_congr hc, finSum_ite_eq]
    rw [finSum_congr hsum, finSum_tensor]
    have hsum2 : ∀ a : Fin (dual gd X).length,
        finSum (fun b : Fin X.length =>
          let p := (tensorEquiv gd (dual gd X) X).symm (tensorEquiv gd (dual gd X) X (a, b))
          if p.1 = i ∧ p.2.val = k.val ∧ p.1.val = k.val then (1 : Fin 7) else 0) =
        if a = i then (if a.val = k.val then 1 else 0) else 0 := by
      intro a
      have hb : ∀ b : Fin X.length,
          (let p := (tensorEquiv gd (dual gd X) X).symm (tensorEquiv gd (dual gd X) X (a, b))
           if p.1 = i ∧ p.2.val = k.val ∧ p.1.val = k.val then (1 : Fin 7) else 0) =
          if b = (k.cast (List.length_map gd.negG) : Fin X.length) then
            (if a = i ∧ a.val = k.val then 1 else 0) else 0 := by
        intro b
        rw [Equiv.symm_apply_apply]
        dsimp only
        by_cases hbk : b = (k.cast (List.length_map gd.negG) : Fin X.length)
        · subst hbk
          have hkv : (k.cast (List.length_map gd.negG) : Fin X.length).val = k.val := rfl
          rw [hkv]
          by_cases hai : a = i <;> by_cases hak : a.val = k.val <;> simp [hai, hak]
        · have hbv : b.val ≠ k.val := fun h => hbk (Fin.ext h)
          simp [hbk, hbv]
      rw [finSum_congr hb, finSum_ite_eq]
      by_cases hai : a = i <;> by_cases hak : a.val = k.val <;> simp [hai, hak]
    rw [finSum_congr hsum2, finSum_ite_eq]
    by_cases hik : i = k
    · subst hik; simp [id]
    · have hiv : i.val ≠ k.val := fun h => hik (Fin.ext h)
      simp [hik, hiv, id]
  snake_right X := by
    apply Hom.ext; intro k i
    rw [← (kLinCat gd).assoc (rightUnitor gd X).hom]
    dsimp only [kLinCat]
    have h1 : ∀ a b c, (comp gd (tensorHom gd (coev gd X) (id gd X)) (leftUnitor gd X).inv).1
        (tensorEquiv gd (tensorObj gd X (dual gd X)) X (tensorEquiv gd X (dual gd X) (a, b), c)) i =
        if a.val = b.val ∧ c = i then 1 else 0 := by
      intro a b c
      dsimp only [leftUnitor]
      rw [comp_scaledPermHom]
      have hl : (leftUnitEquiv gd X).symm i = tensorEquiv gd [gd.zeroG] X (0, i) := rfl
      rw [hl, tensorHom_apply]
      simp only [coev, id, Equiv.symm_apply_apply]
      by_cases hab : a.val = b.val <;> by_cases hci : i = c <;> simp [hab, hci, eq_comm]
    have h2 : ∀ a b c, (comp gd (rightUnitor gd X).hom (tensorHom gd (id gd X) (ev gd X))).1 k
        (tensorEquiv gd X (tensorObj gd (dual gd X) X) (a, tensorEquiv gd (dual gd X) X (b, c))) =
        if a = k ∧ b.val = c.val then 1 else 0 := by
      intro a b c
      dsimp only [rightUnitor]
      rw [scaledPermHom_comp]
      have hr : (rightUnitEquiv gd X).symm k = tensorEquiv gd X [gd.zeroG] (k, 0) := rfl
      rw [hr, tensorHom_apply]
      simp only [id, ev, Equiv.symm_apply_apply]
      by_cases hak : a = k <;> by_cases hbc : b.val = c.val <;> simp [hak, hbc]
    have hinner : ∀ a b c,
        (comp gd (assocIso gd X (dual gd X) X).hom
          (comp gd (tensorHom gd (coev gd X) (id gd X)) (leftUnitor gd X).inv)).1
          (tensorEquiv gd X (tensorObj gd (dual gd X) X) (a, tensorEquiv gd (dual gd X) X (b, c))) i =
        if a.val = b.val ∧ c = i then 1 else 0 := by
      intro a b c
      let abc := tensorEquiv gd X (tensorObj gd (dual gd X) X) (a, tensorEquiv gd (dual gd X) X (b, c))
      change finSum (fun j => (assocIso gd X (dual gd X) X).hom.1 abc j *
        (comp gd (tensorHom gd (coev gd X) (id gd X)) (leftUnitor gd X).inv).1 j i) = _
      dsimp only [assocIso, scaledPermHom]
      have hite : ∀ j, ((if assocEquiv gd X (dual gd X) X j = abc then (1 : Fin 7) else 0) *
          (comp gd (tensorHom gd (coev gd X) (id gd X)) (leftUnitor gd X).inv).1 j i) =
          if j = (assocEquiv gd X (dual gd X) X).symm abc then
            (comp gd (tensorHom gd (coev gd X) (id gd X)) (leftUnitor gd X).inv).1 j i else 0 := by
        intro j
        by_cases hj : assocEquiv gd X (dual gd X) X j = abc
        · have hj' : j = (assocEquiv gd X (dual gd X) X).symm abc := (Equiv.eq_symm_apply _).mpr hj
          rw [if_pos hj, if_pos hj', hj']
          have h1' : ∀ x : Fin 7, 1 * x = x := by decide
          exact h1' _
        · have hj' : j ≠ (assocEquiv gd X (dual gd X) X).symm abc := fun h => hj ((Equiv.eq_symm_apply _).mp h)
          rw [if_neg hj, if_neg hj']
          have h0 : ∀ x : Fin 7, 0 * x = 0 := by decide
          exact h0 _
      rw [finSum_congr hite, finSum_ite_eq]
      have hsymm : (assocEquiv gd X (dual gd X) X).symm abc =
          tensorEquiv gd (tensorObj gd X (dual gd X)) X (tensorEquiv gd X (dual gd X) (a, b), c) :=
        (Equiv.symm_apply_eq _).mpr (assocEquiv_apply gd X (dual gd X) X a b c).symm
      rw [hsymm, h1 a b c]
    change finSum (fun abc =>
      (comp gd (rightUnitor gd X).hom (tensorHom gd (id gd X) (ev gd X))).1 k abc *
      (comp gd (assocIso gd X (dual gd X) X).hom
        (comp gd (tensorHom gd (coev gd X) (id gd X)) (leftUnitor gd X).inv)).1 abc i) =
      (id gd X).1 k i
    rw [finSum_tensor]
    have hsum : ∀ a : Fin X.length,
        finSum (fun bc : Fin (tensorObj gd (dual gd X) X).length =>
          (comp gd (rightUnitor gd X).hom (tensorHom gd (id gd X) (ev gd X))).1 k
            (tensorEquiv gd X (tensorObj gd (dual gd X) X) (a, bc)) *
          (comp gd (assocIso gd X (dual gd X) X).hom
            (comp gd (tensorHom gd (coev gd X) (id gd X)) (leftUnitor gd X).inv)).1
            (tensorEquiv gd X (tensorObj gd (dual gd X) X) (a, bc)) i) =
        if a = k then (if a.val = i.val then 1 else 0) else 0 := by
      intro a
      rw [finSum_tensor]
      have hb : ∀ b : Fin (dual gd X).length,
          finSum (fun c : Fin X.length =>
            (comp gd (rightUnitor gd X).hom (tensorHom gd (id gd X) (ev gd X))).1 k
              (tensorEquiv gd X (tensorObj gd (dual gd X) X) (a, tensorEquiv gd (dual gd X) X (b, c))) *
            (comp gd (assocIso gd X (dual gd X) X).hom
              (comp gd (tensorHom gd (coev gd X) (id gd X)) (leftUnitor gd X).inv)).1
              (tensorEquiv gd X (tensorObj gd (dual gd X) X) (a, tensorEquiv gd (dual gd X) X (b, c))) i) =
          if b = (a.cast (List.length_map gd.negG).symm : Fin (dual gd X).length) then
            (if a = k ∧ a.val = i.val then 1 else 0) else 0 := by
        intro b
        have hc : ∀ c : Fin X.length,
            ((comp gd (rightUnitor gd X).hom (tensorHom gd (id gd X) (ev gd X))).1 k
              (tensorEquiv gd X (tensorObj gd (dual gd X) X) (a, tensorEquiv gd (dual gd X) X (b, c))) *
            (comp gd (assocIso gd X (dual gd X) X).hom
              (comp gd (tensorHom gd (coev gd X) (id gd X)) (leftUnitor gd X).inv)).1
              (tensorEquiv gd X (tensorObj gd (dual gd X) X) (a, tensorEquiv gd (dual gd X) X (b, c))) i) =
            if c = i then (if b = (a.cast (List.length_map gd.negG).symm : Fin (dual gd X).length) ∧ a = k ∧ a.val = i.val then 1 else 0) else 0 := by
          intro c
          rw [h2 a b c, hinner a b c, ite_mul_ite]
          by_cases hci : c = i
          · subst hci; rw [if_pos rfl]
            congr 1; exact propext
              ⟨fun ⟨⟨hak, hbc⟩, hab, _⟩ => ⟨Fin.ext hab.symm, hak, by omega⟩,
               fun ⟨hba, hak, hai⟩ => ⟨⟨hak, by have h : b.val = a.val := congrArg Fin.val hba; omega⟩, (congrArg Fin.val hba).symm, rfl⟩⟩
          · rw [if_neg hci, if_neg (fun h => hci h.2.2)]
        rw [finSum_congr hc, finSum_ite_eq]
        by_cases hba : b = (a.cast (List.length_map gd.negG).symm : Fin (dual gd X).length)
        · by_cases hak : a = k <;> by_cases hai : a.val = i.val <;> simp [hba, hak, hai]
        · simp [hba]
      rw [finSum_congr hb, finSum_ite_eq]
      by_cases hak : a = k <;> by_cases hai : a.val = i.val <;> simp [hak, hai]
    rw [finSum_congr hsum, finSum_ite_eq]
    by_cases hki : k = i
    · subst hki; simp [id]
    · have hkv : k.val ≠ i.val := fun h => hki (Fin.ext h)
      simp [hkv, id]
      exact fun h => hki h.symm
  twist := twist gd
  twist_natural := fun {X Y} f => by
    apply Hom.ext; intro k i
    dsimp only [kLinCat, twist]
    erw [scaledPermHom_comp, comp_scaledPermHom]
    simp only [Equiv.refl_symm, Equiv.refl_apply]
    by_cases h : X.get i = Y.get k
    · rw [h]; exact f7.mul_comm _ _
    · rw [f.2 k i h]
      have hm : ∀ a b : Fin 7, a * 0 = 0 * b := by decide
      exact hm _ _
  twist_unit := by
    apply Hom.ext; intro k i
    have hk : k = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ k.isLt))
    have hi : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
    subst hk; subst hi
    dsimp only [kLinCat, twist, scaledPermHom, id]
    simp [gd.θ_zero]
  twist_tensor X Y := by
    apply Hom.ext; intro k l
    rcases hk : (tensorEquiv gd X Y).symm k with ⟨j₁, j₂⟩
    rcases hl : (tensorEquiv gd X Y).symm l with ⟨i₁, i₂⟩
    have hk' : k = tensorEquiv gd X Y (j₁, j₂) := (Equiv.symm_apply_eq _).mp hk
    have hl' : l = tensorEquiv gd X Y (i₁, i₂) := (Equiv.symm_apply_eq _).mp hl
    rw [hk', hl']
    dsimp only [kLinCat, twist, braid]
    erw [comp_scaledPermHom_scaledPermHom_hom]
    have hbr : ∀ x, braidEquiv gd Y X (braidEquiv gd X Y x) = x := by
      intro x
      rcases hx : (tensorEquiv gd X Y).symm x with ⟨a, b⟩
      have hx' : x = tensorEquiv gd X Y (a, b) := (Equiv.symm_apply_eq _).mp hx
      rw [hx']
      simp [braidEquiv, prodComm]
    erw [comp_scaledPermHom, hbr, tensorHom_apply]
    simp only [scaledPermHom, Equiv.refl_apply, braidEquiv, Equiv.trans_apply, Equiv.symm_apply_apply,
      prodComm, Equiv.coe_fn_mk, Equiv.apply_eq_iff_eq]
    by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂
    · subst h1; subst h2
      simp only [↓reduceIte, tensorObj_get, gd.θ_add]
      have hm : ∀ a b c d : Fin 7, a * b * c * d = a * b * (c * d) := by decide
      exact hm _ _ _ _
    · simp only [Prod.mk.injEq, h1, h2, and_false, ↓reduceIte]
      have h0 : ∀ x y : Fin 7, 0 = x * 0 * y := by decide
      exact h0 _ _
    · simp only [Prod.mk.injEq, h1, h2, false_and, ↓reduceIte]
      have h0 : ∀ x y : Fin 7, 0 = 0 * x * y := by decide
      exact h0 _ _
    · simp only [Prod.mk.injEq, h1, h2, and_self, ↓reduceIte]
      have h0 : ∀ x : Fin 7, 0 = 0 * 0 * x := by decide
      exact h0 _
  twist_dual X := by
    apply Hom.ext; intro z l
    have hz : z = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ z.isLt))
    subst hz
    rcases hl : (tensorEquiv gd (dual gd X) X).symm l with ⟨i, j⟩
    have hl' : l = tensorEquiv gd (dual gd X) X (i, j) := (Equiv.symm_apply_eq _).mp hl
    rw [hl']
    dsimp only [kLinCat, twist]
    erw [tensorHom_scaledPermHom_id, tensorHom_id_scaledPermHom, comp_scaledPermHom, comp_scaledPermHom]
    simp only [tensorLeftEquiv, tensorRightEquiv, Equiv.trans_apply, Equiv.symm_apply_apply,
      prodCongr, Equiv.refl_apply, Equiv.coe_fn_mk, ev]
    by_cases hij : i.val = j.val
    · have hij' : i.cast (List.length_map gd.negG) = j := Fin.ext hij
      rw [dual_get, hij', gd.θ_neg]
    · simp [hij]
      have h0 : ∀ a b : Fin 7, 0 * a = 0 * b := by decide
      exact h0 _ _

end GradedVec


namespace GradedVecMTC

open GradedVec

theorem isZeroObj_nil (gd : GradedData) : IsZeroObj (kLinCat gd) [] := by
  intro X
  constructor
  · intro f; apply Hom.ext; intro k i; exact i.elim0
  · intro g; apply Hom.ext; intro k i; exact k.elim0

def directSum (gd : GradedData) (X Y : List gd.G) : DirectSum (kLinCat gd) X Y where
  sum := X ++ Y
  inl :=
    { val := fun k i => if k.val = i.val then 1 else 0
      property := fun k i hne => by
        dsimp only
        split
        · next heq =>
          have hk : k = ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by rw [List.length_append]; omega)⟩ := Fin.ext heq
          have hget : (X ++ Y).get k = X.get i := by
            rw [hk, List.get_eq_getElem, List.get_eq_getElem, List.getElem_append_left i.isLt]
          exact absurd hget.symm hne
        · rfl }
  inr :=
    { val := fun k j => if k.val = X.length + j.val then 1 else 0
      property := fun k j hne => by
        dsimp only
        split
        · next heq =>
          have hk : k = ⟨X.length + j.val, by rw [List.length_append]; exact Nat.add_lt_add_left j.isLt _⟩ := Fin.ext heq
          have hget : (X ++ Y).get k = Y.get j := by
            rw [hk, List.get_eq_getElem, List.get_eq_getElem, List.getElem_append_right (Nat.le_add_right _ _)]
            simp [Nat.add_sub_cancel_left]
          exact absurd hget.symm hne
        · rfl }
  fst :=
    { val := fun i k => if i.val = k.val then 1 else 0
      property := fun i k hne => by
        dsimp only
        split
        · next heq =>
          have hk : k = ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by rw [List.length_append]; omega)⟩ := Fin.ext heq.symm
          have hget : (X ++ Y).get k = X.get i := by
            rw [hk, List.get_eq_getElem, List.get_eq_getElem, List.getElem_append_left i.isLt]
          exact absurd hget hne
        · rfl }
  snd :=
    { val := fun j k => if X.length + j.val = k.val then 1 else 0
      property := fun j k hne => by
        dsimp only
        split
        · next heq =>
          have hk : k = ⟨X.length + j.val, by rw [List.length_append]; exact Nat.add_lt_add_left j.isLt _⟩ := Fin.ext heq.symm
          have hget : (X ++ Y).get k = Y.get j := by
            rw [hk, List.get_eq_getElem, List.get_eq_getElem, List.getElem_append_right (Nat.le_add_right _ _)]
            simp [Nat.add_sub_cancel_left]
          exact absurd hget hne
        · rfl }
  fst_inl := by
    apply Hom.ext; intro i₁ i₂
    dsimp only [kLinCat, comp, GradedVec.id]
    rw [finSum_cast (List.length_append)]
    rw [finSum_append]
    simp only [Fin.val_cast]
    have hL : finSum (fun m : Fin X.length =>
        (if i₁.val = (Fin.castAdd Y.length m).val then (1 : Fin 7) else 0) *
        (if (Fin.castAdd Y.length m).val = i₂.val then 1 else 0)) =
        if i₁ = i₂ then 1 else 0 := by
      have hm : ∀ m : Fin X.length,
          ((if i₁.val = (Fin.castAdd Y.length m).val then (1 : Fin 7) else 0) *
           (if (Fin.castAdd Y.length m).val = i₂.val then 1 else 0)) =
          if m = i₂ then (if i₁ = i₂ then 1 else 0) else 0 := by
        intro m
        by_cases hmi : m = i₂
        · subst hmi
          by_cases hii : i₁ = m
          · subst hii; simp
          · have hiv : i₁.val ≠ m.val := fun h => hii (Fin.ext h)
            simp [hii, hiv]
        · have hmv : m.val ≠ i₂.val := fun h => hmi (Fin.ext h)
          simp [hmi, hmv]
          have h0 : ∀ x : Fin 7, x * 0 = 0 := by decide
          exact h0 _
      rw [finSum_congr hm, finSum_ite_eq]
    have hR : finSum (fun m : Fin Y.length =>
        (if i₁.val = (Fin.natAdd X.length m).val then (1 : Fin 7) else 0) *
        (if (Fin.natAdd X.length m).val = i₂.val then 1 else 0)) = 0 := by
      have hm : ∀ m : Fin Y.length,
          ((if i₁.val = (Fin.natAdd X.length m).val then (1 : Fin 7) else 0) *
           (if (Fin.natAdd X.length m).val = i₂.val then 1 else 0)) = 0 := by
        intro m
        have hne : i₁.val ≠ (Fin.natAdd X.length m).val := by
          simp only [Fin.val_natAdd]; omega
        rw [if_neg hne]
        have h0 : ∀ x : Fin 7, 0 * x = 0 := by decide
        exact h0 _
      rw [finSum_congr hm, finSum_zero]
    erw [hL, hR]
    by_cases h : i₁ = i₂ <;> simp [h, Ne.symm]
  snd_inr := by
    apply Hom.ext; intro j₁ j₂
    dsimp only [kLinCat, comp, GradedVec.id]
    rw [finSum_cast (List.length_append)]
    rw [finSum_append]
    simp only [Fin.val_cast]
    have hL : finSum (fun m : Fin X.length =>
        (if X.length + j₁.val = (Fin.castAdd Y.length m).val then (1 : Fin 7) else 0) *
        (if (Fin.castAdd Y.length m).val = X.length + j₂.val then 1 else 0)) = 0 := by
      have hm : ∀ m : Fin X.length,
          ((if X.length + j₁.val = (Fin.castAdd Y.length m).val then (1 : Fin 7) else 0) *
           (if (Fin.castAdd Y.length m).val = X.length + j₂.val then 1 else 0)) = 0 := by
        intro m
        have hne : X.length + j₁.val ≠ (Fin.castAdd Y.length m).val := by
          simp only [Fin.val_castAdd]; omega
        rw [if_neg hne]
        have h0 : ∀ x : Fin 7, 0 * x = 0 := by decide
        exact h0 _
      rw [finSum_congr hm, finSum_zero]
    have hR : finSum (fun m : Fin Y.length =>
        (if X.length + j₁.val = (Fin.natAdd X.length m).val then (1 : Fin 7) else 0) *
        (if (Fin.natAdd X.length m).val = X.length + j₂.val then 1 else 0)) =
        if j₁ = j₂ then 1 else 0 := by
      have hm : ∀ m : Fin Y.length,
          ((if X.length + j₁.val = (Fin.natAdd X.length m).val then (1 : Fin 7) else 0) *
           (if (Fin.natAdd X.length m).val = X.length + j₂.val then 1 else 0)) =
          if m = j₂ then (if j₁ = j₂ then 1 else 0) else 0 := by
        intro m
        simp only [Fin.val_natAdd]
        by_cases hmj : m = j₂
        · subst hmj
          by_cases hjj : j₁ = m
          · subst hjj; simp
          · have hjv : j₁.val ≠ m.val := fun h => hjj (Fin.ext h)
            simp [hjj, hjv]
        · have hmv : X.length + m.val ≠ X.length + j₂.val := fun h => hmj (Fin.ext (by omega))
          rw [if_neg hmv, if_neg hmj]
          have h0 : ∀ x : Fin 7, x * 0 = 0 := by decide
          exact h0 _
      rw [finSum_congr hm, finSum_ite_eq]
    erw [hL, hR]
    by_cases h : j₁ = j₂ <;> simp [h, eq_comm]
  fst_inr := by
    apply Hom.ext; intro i j
    dsimp only [kLinCat, comp, zero]
    have hm : ∀ m : Fin (X ++ Y).length,
        ((if i.val = m.val then (1 : Fin 7) else 0) *
         (if m.val = X.length + j.val then 1 else 0)) = 0 := by
      intro m
      by_cases him : i.val = m.val
      · have hne : m.val ≠ X.length + j.val := by omega
        rw [if_neg hne]
        have h0 : ∀ x : Fin 7, x * 0 = 0 := by decide
        exact h0 _
      · rw [if_neg him]
        have h0 : ∀ x : Fin 7, 0 * x = 0 := by decide
        exact h0 _
    rw [finSum_congr hm, finSum_zero]
  snd_inl := by
    apply Hom.ext; intro j i
    dsimp only [kLinCat, comp, zero]
    have hm : ∀ m : Fin (X ++ Y).length,
        ((if X.length + j.val = m.val then (1 : Fin 7) else 0) *
         (if m.val = i.val then 1 else 0)) = 0 := by
      intro m
      by_cases him : m.val = i.val
      · have hne : X.length + j.val ≠ m.val := by omega
        rw [if_neg hne]
        have h0 : ∀ x : Fin 7, 0 * x = 0 := by decide
        exact h0 _
      · rw [if_neg him]
        have h0 : ∀ x : Fin 7, x * 0 = 0 := by decide
        exact h0 _
    rw [finSum_congr hm, finSum_zero]
  inl_fst_add_inr_snd := by
    apply Hom.ext; intro k₁ k₂
    dsimp only [kLinCat, add, comp, GradedVec.id]
    have hL : finSum (fun i : Fin X.length =>
        (if k₁.val = i.val then (1 : Fin 7) else 0) *
        (if i.val = k₂.val then 1 else 0)) =
        if k₁ = k₂ ∧ k₂.val < X.length then 1 else 0 := by
      by_cases hlt : k₂.val < X.length
      · have hi : ∀ i : Fin X.length,
            ((if k₁.val = i.val then (1 : Fin 7) else 0) *
             (if i.val = k₂.val then 1 else 0)) =
            if i = ⟨k₂.val, hlt⟩ then (if k₁ = k₂ then 1 else 0) else 0 := by
          intro i
          by_cases hik : i = ⟨k₂.val, hlt⟩
          · subst hik
            by_cases hk : k₁ = k₂
            · subst hk; simp
            · have hkv : k₁.val ≠ k₂.val := fun h => hk (Fin.ext h)
              simp [hk, hkv]
          · have hiv : i.val ≠ k₂.val := fun h => hik (Fin.ext h)
            rw [if_neg hiv, if_neg hik]
            have h0 : ∀ x : Fin 7, x * 0 = 0 := by decide
            exact h0 _
        rw [finSum_congr hi, finSum_ite_eq]
        by_cases hk : k₁ = k₂ <;> simp [hk, hlt]
      · have hi : ∀ i : Fin X.length,
            ((if k₁.val = i.val then (1 : Fin 7) else 0) *
             (if i.val = k₂.val then 1 else 0)) = 0 := by
          intro i
          have hne : i.val ≠ k₂.val := by omega
          rw [if_neg hne]
          have h0 : ∀ x : Fin 7, x * 0 = 0 := by decide
          exact h0 _
        rw [finSum_congr hi, finSum_zero]
        simp [hlt]
    have hR : finSum (fun j : Fin Y.length =>
        (if k₁.val = X.length + j.val then (1 : Fin 7) else 0) *
        (if X.length + j.val = k₂.val then 1 else 0)) =
        if k₁ = k₂ ∧ X.length ≤ k₂.val then 1 else 0 := by
      by_cases hge : X.length ≤ k₂.val
      · have hk2 : k₂.val < X.length + Y.length := by
          rw [← List.length_append]; exact k₂.isLt
        have hlt : k₂.val - X.length < Y.length := by omega
        have hj : ∀ j : Fin Y.length,
            ((if k₁.val = X.length + j.val then (1 : Fin 7) else 0) *
             (if X.length + j.val = k₂.val then 1 else 0)) =
            if j = ⟨k₂.val - X.length, hlt⟩ then (if k₁ = k₂ then 1 else 0) else 0 := by
          intro j
          by_cases hjk : j = ⟨k₂.val - X.length, hlt⟩
          · subst hjk
            have heq : X.length + (k₂.val - X.length) = k₂.val := by omega
            rw [heq]
            by_cases hk : k₁ = k₂
            · subst hk; simp
            · have hkv : k₁.val ≠ k₂.val := fun h => hk (Fin.ext h)
              simp [hk, hkv]
          · have hjv : X.length + j.val ≠ k₂.val := by
              intro h
              apply hjk; apply Fin.ext; dsimp only; omega
            rw [if_neg hjv, if_neg hjk]
            have h0 : ∀ x : Fin 7, x * 0 = 0 := by decide
            exact h0 _
        rw [finSum_congr hj, finSum_ite_eq]
        by_cases hk : k₁ = k₂ <;> simp [hk, hge]
      · have hj : ∀ j : Fin Y.length,
            ((if k₁.val = X.length + j.val then (1 : Fin 7) else 0) *
             (if X.length + j.val = k₂.val then 1 else 0)) = 0 := by
          intro j
          have hne : X.length + j.val ≠ k₂.val := by omega
          rw [if_neg hne]
          have h0 : ∀ x : Fin 7, x * 0 = 0 := by decide
          exact h0 _
        rw [finSum_congr hj, finSum_zero]
        simp [hge]
    rw [hL, hR]
    by_cases hk : k₁ = k₂
    · subst hk
      by_cases hlt : k₁.val < X.length
      · have hge : ¬ X.length ≤ k₁.val := by omega
        simp [hlt, hge]
      · have hge : X.length ≤ k₁.val := by omega
        simp [hlt, hge]
    · simp [hk, Ne.symm hk]

theorem isSimple_singleton (gd : GradedData) (g : gd.G) : IsSimple (kLinCat gd) [g] := by
  constructor
  · intro h
    have h0 := congrArg (fun f => f.1 0 0) h
    have hne : (1 : Fin 7) ≠ 0 := by decide
    exact hne h0
  · intro f
    refine ⟨f.1 0 0, ?_⟩
    apply Hom.ext; intro k i
    have hk : k = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ k.isLt))
    have hi : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
    subst hk; subst hi
    dsimp only [kLinCat, smul, GradedVec.id]
    have h1 : ∀ x : Fin 7, x = x * 1 := by decide
    exact h1 _

theorem simple_length_one (gd : GradedData) (S : List gd.G) (hS : IsSimple (kLinCat gd) S) :
    S.length = 1 := by
  rcases hS with ⟨hne, hEnd⟩
  cases S with
  | nil =>
    exfalso; apply hne
    apply Hom.ext; intro k; exact k.elim0
  | cons g rest =>
    cases rest with
    | nil => rfl
    | cons g₂ rest₂ =>
      exfalso
      let e : Hom gd (g :: g₂ :: rest₂) (g :: g₂ :: rest₂) :=
        { val := fun k i => if k.val = 0 ∧ i.val = 0 then 1 else 0
          property := fun k i hne' => by
            dsimp only
            split
            · next heq =>
              have hk : k = 0 := Fin.ext heq.1
              have hi : i = 0 := Fin.ext heq.2
              subst hk; subst hi
              exact absurd rfl hne'
            · rfl }
      rcases hEnd e with ⟨c, hc⟩
      have h0 := congrArg (fun f => f.1 0 0) hc
      have h1 := congrArg (fun f => f.1 1 1) hc
      dsimp only [e, kLinCat, smul, GradedVec.id, f7] at h0 h1
      simp only [Fin.val_zero, and_self, ↓reduceIte, Fin.val_one, Nat.one_ne_zero] at h0 h1
      have hc1 : c = (1 : Fin 7) := by
        have hm : ∀ x : Fin 7, (1 : Fin 7) = x * 1 → x = 1 := by decide
        exact hm c h0
      rw [hc1] at h1
      have h01 : (0 : Fin 7) ≠ (1 : Fin 7) * 1 := by decide
      exact h01 h1

theorem finiteSumFrom_of_mem (gd : GradedData) (simples : List (List gd.G))
    (hmem : ∀ g : gd.G, [g] ∈ simples) :
    ∀ X : List gd.G, FiniteSumFrom (kLinCat gd) simples X := by
  intro X
  induction X with
  | nil => exact @FiniteSumFrom.zero _ (kLinCat gd) simples [] (isZeroObj_nil gd)
  | cons g Xs ih =>
    have hds : (directSum gd [g] Xs).sum = g :: Xs := rfl
    rw [← hds]
    exact @FiniteSumFrom.sum _ (kLinCat gd) simples [g] Xs (directSum gd [g] Xs)
      (@FiniteSumFrom.single _ (kLinCat gd) simples [g] (hmem g)) ih

theorem not_iso_singletons (gd : GradedData) {g₁ g₂ : gd.G} (hne : g₁ ≠ g₂) :
    ¬ Nonempty (Iso (kLinCat gd) [g₁] [g₂]) := by
  rintro ⟨iso⟩
  have h0 : iso.hom.1 0 0 = 0 := iso.hom.2 0 0 (fun h => hne h)
  have hcomp := congrArg (fun f => f.1 0 0) iso.hom_inv
  dsimp only [kLinCat, comp, GradedVec.id] at hcomp
  have hsum : finSum (fun j : Fin [g₂].length => iso.inv.1 0 j * iso.hom.1 j 0) = 0 := by
    have hf : ∀ j : Fin [g₂].length, iso.inv.1 0 j * iso.hom.1 j 0 = 0 := by
      intro j
      have hj : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
      subst hj; rw [h0]
      have hm : ∀ x : Fin 7, x * 0 = 0 := by decide
      exact hm _
    rw [finSum_congr hf, finSum_zero]
  rw [hsum] at hcomp
  have h01 : (0 : Fin 7) ≠ (if (0 : Fin [g₁].length) = 0 then 1 else 0) := by simp
  exact h01 hcomp

end GradedVecMTC

abbrev gd₁ : GradedData where
  G := Unit
  decEq := inferInstance
  zeroG := ()
  addG _ _ := ()
  negG _ := ()
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  add_comm _ _ := rfl
  add_left_neg _ := rfl
  add_right_neg _ := rfl
  c _ _ := 1
  c_zero_left _ := rfl
  c_zero_right _ := rfl
  c_ne_zero _ _ := by decide
  c_add_left _ _ _ := by decide
  c_add_right _ _ _ := by decide
  θ _ := 1
  θ_ne_zero _ := by decide
  θ_zero := rfl
  θ_neg _ := rfl
  θ_add _ _ := by decide

def isoRefl {k : FieldStruct} (C : KLinCat k) (X : C.Obj) : Iso C X X where
  hom := C.id X
  inv := C.id X
  hom_inv := C.id_comp _
  inv_hom := C.id_comp _

abbrev D₁ : RibbonKLinCat f7 := GradedVec.ribbonKLinCat gd₁

theorem D₁_mtc : IsModularTensorCategory D₁ where
  has_zero := ⟨[], GradedVecMTC.isZeroObj_nil gd₁⟩
  has_sum X Y := ⟨GradedVecMTC.directSum gd₁ X Y⟩
  simple_unit := GradedVecMTC.isSimple_singleton gd₁ ()
  has_simples := by
    refine ⟨[[()]], ?_, ?_, ?_⟩
    · intro S hS
      have hS' : S = [()] := by
        cases hS with | head => rfl | tail _ h => cases h
      rw [hS']; exact GradedVecMTC.isSimple_singleton gd₁ ()
    · intro i j hij
      have hi : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
      have hj : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
      exact absurd (hi.trans hj.symm) hij
    · exact GradedVecMTC.finiteSumFrom_of_mem gd₁ [[()]] (fun () => List.Mem.head _)
  nondegenerate_braiding S hS _ := by
    have hlen := GradedVecMTC.simple_length_one gd₁ S hS
    cases S with
    | nil => cases hlen
    | cons x rest =>
      cases rest with
      | nil =>
        have hx : x = () := rfl
        subst hx
        exact ⟨isoRefl _ _⟩
      | cons _ _ => cases hlen

abbrev gd₂ : GradedData where
  G := Fin 3
  decEq := inferInstance
  zeroG := 0
  addG x y := x + y
  negG x := -x
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  add_left_neg := by decide
  add_right_neg := by decide
  c x y := (2 : Fin 7) ^ (x.val * y.val)
  c_zero_left x := by decide +revert
  c_zero_right x := by decide +revert
  c_ne_zero := by decide
  c_add_left := by decide
  c_add_right := by decide
  θ x := (2 : Fin 7) ^ (x.val * x.val)
  θ_ne_zero := by decide
  θ_zero := by decide
  θ_neg := by decide
  θ_add := by decide

abbrev D₂ : RibbonKLinCat f7 := GradedVec.ribbonKLinCat gd₂

theorem D₂_mtc : IsModularTensorCategory D₂ where
  has_zero := ⟨[], GradedVecMTC.isZeroObj_nil gd₂⟩
  has_sum X Y := ⟨GradedVecMTC.directSum gd₂ X Y⟩
  simple_unit := GradedVecMTC.isSimple_singleton gd₂ 0
  has_simples := by
    refine ⟨([[(0 : Fin 3)], [(1 : Fin 3)], [(2 : Fin 3)]] : List (List gd₂.G)), ?_, ?_, ?_⟩
    · intro S hS
      rcases List.mem_cons.mp hS with rfl | hS1
      · exact GradedVecMTC.isSimple_singleton gd₂ 0
      · rcases List.mem_cons.mp hS1 with rfl | hS2
        · exact GradedVecMTC.isSimple_singleton gd₂ 1
        · rcases List.mem_cons.mp hS2 with rfl | hS3
          · exact GradedVecMTC.isSimple_singleton gd₂ 2
          · cases hS3
    · intro i j hij
      have hlist : ∀ (a b : Fin 3), a ≠ b →
          ¬ Nonempty (Iso (GradedVec.kLinCat gd₂) (([[(0 : Fin 3)], [1], [2]] : List (List (Fin 3))).get a)
            (([[(0 : Fin 3)], [1], [2]] : List (List (Fin 3))).get b)) := by
        intro a b hab
        have hget : ∀ u v : Fin 3, u ≠ v → ([0, 1, 2] : List (Fin 3)).get u ≠ ([0, 1, 2] : List (Fin 3)).get v := by decide
        have hne : ([[(0 : Fin 3)], [1], [2]] : List (List (Fin 3))).get a = [([0, 1, 2] : List (Fin 3)).get a] := by
          rcases a with ⟨_ | _ | _ | k, hk⟩; rfl; rfl; rfl; omega
        have hne2 : ([[(0 : Fin 3)], [1], [2]] : List (List (Fin 3))).get b = [([0, 1, 2] : List (Fin 3)).get b] := by
          rcases b with ⟨_ | _ | _ | k, hk⟩; rfl; rfl; rfl; omega
        rw [hne, hne2]
        exact GradedVecMTC.not_iso_singletons gd₂ (hget a b hab)
      exact hlist i j hij
    · exact GradedVecMTC.finiteSumFrom_of_mem gd₂ ([[(0 : Fin 3)], [(1 : Fin 3)], [(2 : Fin 3)]] : List (List gd₂.G)) (fun g => by
        rcases g with ⟨_ | _ | _ | k, hk⟩
        · exact List.Mem.head _
        · exact List.Mem.tail _ (List.Mem.head _)
        · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
        · omega)
  nondegenerate_braiding S hS htriv := by
    have hlen := GradedVecMTC.simple_length_one gd₂ S hS
    cases S with
    | nil => cases hlen
    | cons x rest =>
      cases rest with
      | nil =>
        rcases x with ⟨_ | _ | _ | k, hk⟩
        · have hx : (⟨0, hk⟩ : Fin 3) = 0 := rfl
          rw [hx]; exact ⟨isoRefl _ _⟩
        · exfalso
          have hx : (⟨1, hk⟩ : Fin 3) = 1 := rfl
          rw [hx] at htriv
          have htr := htriv [(1 : Fin 3)]
          dsimp only [D₂, GradedVec.ribbonKLinCat, GradedVec.kLinCat, GradedVec.braid] at htr
          rw [GradedVec.comp_scaledPermHom_scaledPermHom_hom] at htr
          have h0 := congrArg (fun f => f.1 ⟨0, by decide⟩ ⟨0, by decide⟩) htr
          dsimp only [GradedVec.scaledPermHom, GradedVec.id, GradedVec.braidEquiv, GradedVec.tensorEquiv,
            GradedVec.prodComm, prodEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.coe_fn_mk] at h0
          exact absurd h0 (by decide)
        · exfalso
          have hx : (⟨2, hk⟩ : Fin 3) = 2 := rfl
          rw [hx] at htriv
          have htr := htriv [(1 : Fin 3)]
          dsimp only [D₂, GradedVec.ribbonKLinCat, GradedVec.kLinCat, GradedVec.braid] at htr
          rw [GradedVec.comp_scaledPermHom_scaledPermHom_hom] at htr
          have h0 := congrArg (fun f => f.1 ⟨0, by decide⟩ ⟨0, by decide⟩) htr
          dsimp only [GradedVec.scaledPermHom, GradedVec.id, GradedVec.braidEquiv, GradedVec.tensorEquiv,
            GradedVec.prodComm, prodEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.coe_fn_mk] at h0
          exact absurd h0 (by decide)
        · omega
      | cons _ _ => cases hlen

/-! ## Section 5: Free k-linear ribbon category C on one generator -/

inductive CObj : Type 0
  | unit : CObj
  | gen : CObj
  | dual : CObj → CObj
  | tensor : CObj → CObj → CObj

inductive PreHom : CObj → CObj → Type 0
  | id (X : CObj) : PreHom X X
  | comp {X Y Z : CObj} : PreHom Y Z → PreHom X Y → PreHom X Z
  | zero (X Y : CObj) : PreHom X Y
  | add {X Y : CObj} : PreHom X Y → PreHom X Y → PreHom X Y
  | neg {X Y : CObj} : PreHom X Y → PreHom X Y
  | smul {X Y : CObj} : Fin 7 → PreHom X Y → PreHom X Y
  | tensorHom {X₁ Y₁ X₂ Y₂ : CObj} : PreHom X₁ Y₁ → PreHom X₂ Y₂ → PreHom (CObj.tensor X₁ X₂) (CObj.tensor Y₁ Y₂)
  | assocHom (X Y Z : CObj) : PreHom (CObj.tensor (CObj.tensor X Y) Z) (CObj.tensor X (CObj.tensor Y Z))
  | assocInv (X Y Z : CObj) : PreHom (CObj.tensor X (CObj.tensor Y Z)) (CObj.tensor (CObj.tensor X Y) Z)
  | leftUnitorHom (X : CObj) : PreHom (CObj.tensor CObj.unit X) X
  | leftUnitorInv (X : CObj) : PreHom X (CObj.tensor CObj.unit X)
  | rightUnitorHom (X : CObj) : PreHom (CObj.tensor X CObj.unit) X
  | rightUnitorInv (X : CObj) : PreHom X (CObj.tensor X CObj.unit)
  | braidHom (X Y : CObj) : PreHom (CObj.tensor X Y) (CObj.tensor Y X)
  | braidInv (X Y : CObj) : PreHom (CObj.tensor Y X) (CObj.tensor X Y)
  | ev (X : CObj) : PreHom (CObj.tensor (CObj.dual X) X) CObj.unit
  | coev (X : CObj) : PreHom CObj.unit (CObj.tensor X (CObj.dual X))
  | twistHom (X : CObj) : PreHom X X
  | twistInv (X : CObj) : PreHom X X

def evalObj {D : RibbonKLinCat f7} (X : D.Obj) : CObj → D.Obj
  | CObj.unit => D.unit
  | CObj.gen => X
  | CObj.dual A => D.dual (evalObj X A)
  | CObj.tensor A B => D.tensorObj (evalObj X A) (evalObj X B)

def evalPreHom {D : RibbonKLinCat f7} (X : D.Obj) :
    ∀ {A B : CObj}, PreHom A B → D.Hom (evalObj X A) (evalObj X B)
  | _, _, PreHom.id A => D.id (evalObj X A)
  | _, _, PreHom.comp g f => D.comp (evalPreHom X g) (evalPreHom X f)
  | _, _, PreHom.zero A B => D.zero (evalObj X A) (evalObj X B)
  | _, _, PreHom.add f g => D.add (evalPreHom X f) (evalPreHom X g)
  | _, _, PreHom.neg f => D.neg (evalPreHom X f)
  | _, _, PreHom.smul c f => D.smul c (evalPreHom X f)
  | _, _, PreHom.tensorHom f g => D.tensorHom (evalPreHom X f) (evalPreHom X g)
  | _, _, PreHom.assocHom A B C => (D.assocIso (evalObj X A) (evalObj X B) (evalObj X C)).hom
  | _, _, PreHom.assocInv A B C => (D.assocIso (evalObj X A) (evalObj X B) (evalObj X C)).inv
  | _, _, PreHom.leftUnitorHom A => (D.leftUnitor (evalObj X A)).hom
  | _, _, PreHom.leftUnitorInv A => (D.leftUnitor (evalObj X A)).inv
  | _, _, PreHom.rightUnitorHom A => (D.rightUnitor (evalObj X A)).hom
  | _, _, PreHom.rightUnitorInv A => (D.rightUnitor (evalObj X A)).inv
  | _, _, PreHom.braidHom A B => (D.braid (evalObj X A) (evalObj X B)).hom
  | _, _, PreHom.braidInv A B => (D.braid (evalObj X A) (evalObj X B)).inv
  | _, _, PreHom.ev A => D.ev (evalObj X A)
  | _, _, PreHom.coev A => D.coev (evalObj X A)
  | _, _, PreHom.twistHom A => (D.twist (evalObj X A)).hom
  | _, _, PreHom.twistInv A => (D.twist (evalObj X A)).inv

def Rel {A B : CObj} (f g : PreHom A B) : Prop :=
  ∀ (D : RibbonKLinCat f7) (X : D.Obj), evalPreHom X f = evalPreHom X g

abbrev CHom (A B : CObj) : Type 0 := Quot (@Rel A B)

abbrev C : RibbonKLinCat f7 where
  Obj := CObj
  Hom := CHom
  id X := Quot.mk _ (PreHom.id X)
  comp := Quot.lift₂ (fun g f => Quot.mk _ (PreHom.comp g f))
    (fun g f₁ f₂ h => Quot.sound (fun D X => by dsimp only [evalPreHom]; rw [h D X]))
    (fun g₁ g₂ f h => Quot.sound (fun D X => by dsimp only [evalPreHom]; rw [h D X]))
  id_comp := Quot.ind (fun f => Quot.sound (fun D X => D.id_comp (evalPreHom X f)))
  comp_id := Quot.ind (fun f => Quot.sound (fun D X => D.comp_id (evalPreHom X f)))
  assoc := Quot.ind (fun h => Quot.ind (fun g => Quot.ind (fun f =>
    Quot.sound (fun D X => D.assoc (evalPreHom X h) (evalPreHom X g) (evalPreHom X f)))))
  zero A B := Quot.mk _ (PreHom.zero A B)
  add := Quot.lift₂ (fun f g => Quot.mk _ (PreHom.add f g))
    (fun f g₁ g₂ h => Quot.sound (fun D X => by dsimp only [evalPreHom]; rw [h D X]))
    (fun f₁ f₂ g h => Quot.sound (fun D X => by dsimp only [evalPreHom]; rw [h D X]))
  neg := Quot.lift (fun f => Quot.mk _ (PreHom.neg f))
    (fun f₁ f₂ h => Quot.sound (fun D X => by dsimp only [evalPreHom]; rw [h D X]))
  smul c := Quot.lift (fun f => Quot.mk _ (PreHom.smul c f))
    (fun f₁ f₂ h => Quot.sound (fun D X => by dsimp only [evalPreHom]; rw [h D X]))
  add_assoc := Quot.ind (fun f => Quot.ind (fun g => Quot.ind (fun h =>
    Quot.sound (fun D X => D.add_assoc (evalPreHom X f) (evalPreHom X g) (evalPreHom X h)))))
  add_comm := Quot.ind (fun f => Quot.ind (fun g =>
    Quot.sound (fun D X => D.add_comm (evalPreHom X f) (evalPreHom X g))))
  zero_add := Quot.ind (fun f => Quot.sound (fun D X => D.zero_add (evalPreHom X f)))
  add_left_neg := Quot.ind (fun f => Quot.sound (fun D X => D.add_left_neg (evalPreHom X f)))
  smul_add c := Quot.ind (fun f => Quot.ind (fun g =>
    Quot.sound (fun D X => D.smul_add c (evalPreHom X f) (evalPreHom X g))))
  add_smul c d := Quot.ind (fun f =>
    Quot.sound (fun D X => D.add_smul c d (evalPreHom X f)))
  smul_smul c d := Quot.ind (fun f =>
    Quot.sound (fun D X => D.smul_smul c d (evalPreHom X f)))
  one_smul := Quot.ind (fun f => Quot.sound (fun D X => D.one_smul (evalPreHom X f)))
  zero_smul := Quot.ind (fun f => Quot.sound (fun D X => D.zero_smul (evalPreHom X f)))
  comp_add := Quot.ind (fun g => Quot.ind (fun f₁ => Quot.ind (fun f₂ =>
    Quot.sound (fun D X => D.comp_add (evalPreHom X g) (evalPreHom X f₁) (evalPreHom X f₂)))))
  add_comp := Quot.ind (fun g₁ => Quot.ind (fun g₂ => Quot.ind (fun f =>
    Quot.sound (fun D X => D.add_comp (evalPreHom X g₁) (evalPreHom X g₂) (evalPreHom X f)))))
  comp_smul c := Quot.ind (fun g => Quot.ind (fun f =>
    Quot.sound (fun D X => D.comp_smul c (evalPreHom X g) (evalPreHom X f))))
  smul_comp c := Quot.ind (fun g => Quot.ind (fun f =>
    Quot.sound (fun D X => D.smul_comp c (evalPreHom X g) (evalPreHom X f))))
  unit := CObj.unit
  tensorObj := CObj.tensor
  tensorHom := Quot.lift₂ (fun f g => Quot.mk _ (PreHom.tensorHom f g))
    (fun f g₁ g₂ h => Quot.sound (fun D X => by dsimp only [evalPreHom]; rw [h D X]))
    (fun f₁ f₂ g h => Quot.sound (fun D X => by dsimp only [evalPreHom]; rw [h D X]))
  tensor_id A B := Quot.sound (fun D X => D.tensor_id (evalObj X A) (evalObj X B))
  tensor_comp := Quot.ind (fun g₁ => Quot.ind (fun f₁ => Quot.ind (fun g₂ => Quot.ind (fun f₂ =>
    Quot.sound (fun D X => D.tensor_comp (evalPreHom X g₁) (evalPreHom X f₁) (evalPreHom X g₂) (evalPreHom X f₂))))))
  tensor_add_left := Quot.ind (fun f₁ => Quot.ind (fun g₁ => Quot.ind (fun f₂ =>
    Quot.sound (fun D X => D.tensor_add_left (evalPreHom X f₁) (evalPreHom X g₁) (evalPreHom X f₂)))))
  tensor_add_right := Quot.ind (fun f₁ => Quot.ind (fun f₂ => Quot.ind (fun g₂ =>
    Quot.sound (fun D X => D.tensor_add_right (evalPreHom X f₁) (evalPreHom X f₂) (evalPreHom X g₂)))))
  tensor_smul_left c := Quot.ind (fun f₁ => Quot.ind (fun f₂ =>
    Quot.sound (fun D X => D.tensor_smul_left c (evalPreHom X f₁) (evalPreHom X f₂))))
  tensor_smul_right c := Quot.ind (fun f₁ => Quot.ind (fun f₂ =>
    Quot.sound (fun D X => D.tensor_smul_right c (evalPreHom X f₁) (evalPreHom X f₂))))
  assocIso A B Z :=
    { hom := Quot.mk _ (PreHom.assocHom A B Z)
      inv := Quot.mk _ (PreHom.assocInv A B Z)
      hom_inv := Quot.sound (fun D X => (D.assocIso (evalObj X A) (evalObj X B) (evalObj X Z)).hom_inv)
      inv_hom := Quot.sound (fun D X => (D.assocIso (evalObj X A) (evalObj X B) (evalObj X Z)).inv_hom) }
  leftUnitor A :=
    { hom := Quot.mk _ (PreHom.leftUnitorHom A)
      inv := Quot.mk _ (PreHom.leftUnitorInv A)
      hom_inv := Quot.sound (fun D X => (D.leftUnitor (evalObj X A)).hom_inv)
      inv_hom := Quot.sound (fun D X => (D.leftUnitor (evalObj X A)).inv_hom) }
  rightUnitor A :=
    { hom := Quot.mk _ (PreHom.rightUnitorHom A)
      inv := Quot.mk _ (PreHom.rightUnitorInv A)
      hom_inv := Quot.sound (fun D X => (D.rightUnitor (evalObj X A)).hom_inv)
      inv_hom := Quot.sound (fun D X => (D.rightUnitor (evalObj X A)).inv_hom) }
  assoc_natural := Quot.ind (fun f₁ => Quot.ind (fun f₂ => Quot.ind (fun f₃ =>
    Quot.sound (fun D X => D.assoc_natural (evalPreHom X f₁) (evalPreHom X f₂) (evalPreHom X f₃)))))
  leftUnitor_natural := Quot.ind (fun f =>
    Quot.sound (fun D X => D.leftUnitor_natural (evalPreHom X f)))
  rightUnitor_natural := Quot.ind (fun f =>
    Quot.sound (fun D X => D.rightUnitor_natural (evalPreHom X f)))
  pentagon W A B Z := Quot.sound (fun D X => D.pentagon (evalObj X W) (evalObj X A) (evalObj X B) (evalObj X Z))
  triangle A B := Quot.sound (fun D X => D.triangle (evalObj X A) (evalObj X B))
  braid A B :=
    { hom := Quot.mk _ (PreHom.braidHom A B)
      inv := Quot.mk _ (PreHom.braidInv A B)
      hom_inv := Quot.sound (fun D X => (D.braid (evalObj X A) (evalObj X B)).hom_inv)
      inv_hom := Quot.sound (fun D X => (D.braid (evalObj X A) (evalObj X B)).inv_hom) }
  braid_natural := Quot.ind (fun f => Quot.ind (fun g =>
    Quot.sound (fun D X => D.braid_natural (evalPreHom X f) (evalPreHom X g))))
  hexagon_left A B Z := Quot.sound (fun D X => D.hexagon_left (evalObj X A) (evalObj X B) (evalObj X Z))
  hexagon_right A B Z := Quot.sound (fun D X => D.hexagon_right (evalObj X A) (evalObj X B) (evalObj X Z))
  dual := CObj.dual
  ev A := Quot.mk _ (PreHom.ev A)
  coev A := Quot.mk _ (PreHom.coev A)
  snake_left A := Quot.sound (fun D X => D.snake_left (evalObj X A))
  snake_right A := Quot.sound (fun D X => D.snake_right (evalObj X A))
  twist A :=
    { hom := Quot.mk _ (PreHom.twistHom A)
      inv := Quot.mk _ (PreHom.twistInv A)
      hom_inv := Quot.sound (fun D X => (D.twist (evalObj X A)).hom_inv)
      inv_hom := Quot.sound (fun D X => (D.twist (evalObj X A)).inv_hom) }
  twist_natural := Quot.ind (fun f =>
    Quot.sound (fun D X => D.twist_natural (evalPreHom X f)))
  twist_unit := Quot.sound (fun D _ => D.twist_unit)
  twist_tensor A B := Quot.sound (fun D X => D.twist_tensor (evalObj X A) (evalObj X B))
  twist_dual A := Quot.sound (fun D X => D.twist_dual (evalObj X A))

def evalFunctor (D : RibbonKLinCat f7) (X : D.Obj) : RibbonFunctor C D where
  obj := evalObj X
  map := Quot.lift (evalPreHom X) (fun _ _ h => h D X)
  map_id _ := rfl
  map_comp := Quot.ind (fun _ => Quot.ind (fun _ => rfl))
  map_add := Quot.ind (fun _ => Quot.ind (fun _ => rfl))
  map_smul _ := Quot.ind (fun _ => rfl)
  muUnit := isoRefl D.toKLinCat D.unit
  mu A B := isoRefl D.toKLinCat (D.tensorObj (evalObj X A) (evalObj X B))
  mu_natural := Quot.ind (fun f => Quot.ind (fun g => by
    dsimp only [isoRefl, evalObj, evalPreHom]
    rw [D.id_comp, D.comp_id]; rfl))
  mu_assoc A B Z := by
    dsimp only [isoRefl, evalObj, evalPreHom]
    rw [D.tensor_id, D.id_comp, D.comp_id, D.tensor_id, D.id_comp, D.id_comp]
  mu_leftUnitor A := by
    dsimp only [isoRefl, evalObj, evalPreHom]
    rw [D.tensor_id, D.id_comp, D.comp_id]
  mu_rightUnitor A := by
    dsimp only [isoRefl, evalObj, evalPreHom]
    rw [D.tensor_id, D.id_comp, D.comp_id]
  map_braid A B := by
    dsimp only [isoRefl, evalObj, evalPreHom]
    rw [D.comp_id, D.id_comp]
  map_twist _ := rfl

/-! ## Section 6: Dominance of F₁ and F₂, and non-equivalence of D₁ and D₂ -/

def cGenPow : Nat → CObj
  | 0 => CObj.unit
  | n + 1 => CObj.tensor CObj.gen (cGenPow n)

def F₁ : RibbonFunctor C D₁ := evalFunctor D₁ [(), ()]
def F₂ : RibbonFunctor C D₂ := evalFunctor D₂ [(0 : Fin 3), 1, 2]

theorem F₁_obj_len (n : Nat) : (F₁.obj (cGenPow n)).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (GradedVec.tensorObj gd₁ [(), ()] (F₁.obj (cGenPow n))).length = 2 ^ (n + 1)
    dsimp only [GradedVec.tensorObj]
    erw [length_flatMap_map, ih]
    simp [Nat.pow_succ, Nat.mul_comm]

theorem F₂_obj_len (n : Nat) : (F₂.obj (cGenPow n)).length = 3 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (GradedVec.tensorObj gd₂ [(0 : Fin 3), 1, 2] (F₂.obj (cGenPow n))).length = 3 ^ (n + 1)
    dsimp only [GradedVec.tensorObj]
    erw [length_flatMap_map, ih]
    simp [Nat.pow_succ, Nat.mul_comm]

theorem le_two_pow (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    rw [Nat.pow_succ]; omega

theorem le_three_pow (n : Nat) : n + 1 ≤ 3 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]; omega

theorem D₁_retract_of_le (X Y : D₁.Obj) (hle : X.length ≤ Y.length) :
    IsRetract D₁.toKLinCat X Y := by
  refine ⟨⟨fun k i => if k.val = i.val then 1 else 0, fun _ _ hne => absurd rfl hne⟩,
    ⟨fun i k => if i.val = k.val then 1 else 0, fun _ _ hne => absurd rfl hne⟩, ?_⟩
  apply GradedVec.Hom.ext; intro i₁ i₂
  dsimp only [D₁, GradedVec.ribbonKLinCat, GradedVec.kLinCat, GradedVec.comp, GradedVec.id]
  have hm : ∀ k : Fin Y.length,
      (if i₁.val = k.val then (1 : Fin 7) else 0) * (if k.val = i₂.val then 1 else 0) =
      if k = ⟨i₂.val, Nat.lt_of_lt_of_le i₂.isLt hle⟩ then (if i₁ = i₂ then 1 else 0) else 0 := by
    intro k
    by_cases hk : k = ⟨i₂.val, Nat.lt_of_lt_of_le i₂.isLt hle⟩
    · subst hk
      by_cases hii : i₁ = i₂
      · subst hii; simp
      · have hiv : i₁.val ≠ i₂.val := fun h => hii (Fin.ext h)
        simp [hii, hiv]
    · have hkv : k.val ≠ i₂.val := fun h => hk (Fin.ext h)
      rw [if_neg hkv, if_neg hk]
      have h0 : ∀ x : Fin 7, x * 0 = 0 := by decide
      exact h0 _
  rw [finSum_congr hm, finSum_ite_eq]
  by_cases h : i₁ = i₂ <;> simp [h, Ne.symm]

theorem F₁_dominant : IsDominant F₁ := by
  intro Y
  refine ⟨cGenPow Y.length, D₁_retract_of_le Y _ ?_⟩
  rw [F₁_obj_len]; exact le_two_pow Y.length

theorem F₂_dominant : IsDominant F₂ := by
  intro Y
  cases Y with
  | nil =>
    refine ⟨CObj.unit, ⟨⟨fun _ j => j.elim0, fun _ j => j.elim0⟩,
      ⟨fun i _ => i.elim0, fun i _ => i.elim0⟩, ?_⟩⟩
    apply GradedVec.Hom.ext; intro i; exact i.elim0
  | cons g Y' =>
    let Y : List (Fin 3) := g :: Y'
    let n : Nat := Y'.length
    let U : List (Fin 3) := F₂.obj (cGenPow n)
    refine ⟨cGenPow (n + 1), ?_⟩
    change IsRetract (GradedVec.kLinCat gd₂) Y (GradedVec.tensorObj gd₂ [(0 : Fin 3), 1, 2] U)
    have hlen : Y.length ≤ U.length := by
      change Y'.length + 1 ≤ (F₂.obj (cGenPow n)).length
      rw [F₂_obj_len]; exact le_three_pow n
    let idx : Fin Y.length → Fin (GradedVec.tensorObj gd₂ [(0 : Fin 3), 1, 2] U).length :=
      fun j =>
        let diff : Fin 3 := Y.get j - U.get (j.castLE hlen)
        GradedVec.tensorEquiv gd₂ [(0 : Fin 3), 1, 2] U (diff, j.castLE hlen)
    have hgrade : ∀ j : Fin Y.length,
        (GradedVec.tensorObj gd₂ [(0 : Fin 3), 1, 2] U).get (idx j) = Y.get j := by
      intro j
      dsimp only [idx]
      rw [GradedVec.tensorObj_get]
      have hget : ([(0 : Fin 3), 1, 2] : List (Fin 3)).get (Y.get j - U.get (j.castLE hlen)) =
          Y.get j - U.get (j.castLE hlen) := by
        rcases h : Y.get j - U.get (j.castLE hlen) with ⟨_ | _ | _ | k, hk⟩
        · rfl
        · rfl
        · rfl
        · omega
      rw [hget]
      have hsub : ∀ a b : Fin 3, (a - b) + b = a := by decide
      exact hsub _ _
    have hinj : ∀ j₁ j₂ : Fin Y.length, idx j₁ = idx j₂ → j₁ = j₂ := by
      intro j₁ j₂ h
      have h' := congrArg (GradedVec.tensorEquiv gd₂ [(0 : Fin 3), 1, 2] U).symm h
      simp only [idx, Equiv.symm_apply_apply, Prod.mk.injEq] at h'
      have hv : j₁.val = j₂.val := congrArg (fun x : Fin U.length => x.val) h'.2
      exact Fin.ext hv
    refine ⟨⟨fun k j => if k = idx j then 1 else 0, fun k j hne => by
        dsimp only; split
        · next heq => subst heq; exact absurd (hgrade j).symm hne
        · rfl⟩,
      ⟨fun j k => if k = idx j then 1 else 0, fun j k hne => by
        dsimp only; split
        · next heq => subst heq; exact absurd (hgrade j) hne
        · rfl⟩, ?_⟩
    dsimp only [GradedVec.kLinCat]
    apply GradedVec.Hom.ext; intro j₁ j₂
    dsimp only [GradedVec.comp, GradedVec.id]
    have hm : ∀ k : Fin (GradedVec.tensorObj gd₂ [(0 : Fin 3), 1, 2] U).length,
        (if k = idx j₁ then (1 : Fin 7) else 0) * (if k = idx j₂ then 1 else 0) =
        if k = idx j₂ then (if j₁ = j₂ then 1 else 0) else 0 := by
      intro k
      by_cases hk : k = idx j₂
      · subst hk
        by_cases hj : j₁ = j₂
        · subst hj; simp
        · have hij : idx j₂ ≠ idx j₁ := fun h => hj (hinj j₁ j₂ h.symm)
          simp [hj, hij]
      · simp only [if_neg hk]
        have h0 : ∀ x : Fin 7, x * 0 = 0 := by decide
        exact h0 _
    rw [finSum_congr hm, finSum_ite_eq]
    by_cases h : j₁ = j₂ <;> simp [h, Ne.symm]

theorem retract_transfer (E : CatEquiv D₁ D₂) (X Y : D₂.Obj)
    (h : IsRetract D₁.toKLinCat (E.invFun X) (E.invFun Y)) :
    IsRetract D₂.toKLinCat X Y := by
  rcases h with ⟨i, p, hpi⟩
  refine ⟨D₂.comp (E.counitIso Y).hom (D₂.comp (E.map i) (E.counitIso X).inv),
    D₂.comp (E.counitIso X).hom (D₂.comp (E.map p) (E.counitIso Y).inv), ?_⟩
  rw [D₂.assoc, D₂.assoc (E.map p), ← D₂.assoc (E.counitIso Y).inv, (E.counitIso Y).hom_inv,
    D₂.id_comp, ← D₂.assoc (E.map p), ← E.map_comp, hpi, E.map_id, D₂.id_comp, (E.counitIso X).inv_hom]

theorem D₂_not_retract_singletons {g₁ g₂ : Fin 3} (hne : g₁ ≠ g₂) :
    ¬ IsRetract D₂.toKLinCat [g₁] [g₂] := by
  rintro ⟨i, p, hpi⟩
  have h0 : i.1 0 0 = 0 := i.2 0 0 (fun h => hne h)
  have hcomp := congrArg (fun f => f.1 0 0) hpi
  dsimp only [D₂, GradedVec.ribbonKLinCat, GradedVec.kLinCat, GradedVec.comp, GradedVec.id] at hcomp
  have hf : ∀ j : Fin [g₂].length, p.1 0 j * i.1 j 0 = 0 := by
    intro j
    have hj : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
    subst hj; rw [h0]
    have hm : ∀ x : Fin 7, x * 0 = 0 := by decide
    exact hm _
  rw [finSum_congr hf, finSum_zero] at hcomp
  have h01 : (0 : Fin 7) ≠ (if (0 : Fin [g₁].length) = 0 then 1 else 0) := by simp
  exact h01 hcomp

theorem D₁_D₂_not_equiv : IsEmpty (CatEquiv D₁ D₂) := by
  refine ⟨fun E => ?_⟩
  cases Nat.le_total (E.invFun [(0 : Fin 3)]).length (E.invFun [(1 : Fin 3)]).length with
  | inl hle =>
    exact D₂_not_retract_singletons (by decide : (0 : Fin 3) ≠ 1)
      (retract_transfer E _ _ (D₁_retract_of_le _ _ hle))
  | inr hle =>
    exact D₂_not_retract_singletons (by decide : (1 : Fin 3) ≠ 0)
      (retract_transfer E _ _ (D₁_retract_of_le _ _ hle))

end OMA.P_mo_10991

theorem OMA.solution : type_of% @OMA.S_mo_10991.main :=
  ⟨OMA.P_mo_10991.f7, OMA.P_mo_10991.C, OMA.P_mo_10991.D₁, OMA.P_mo_10991.D₂,
   OMA.P_mo_10991.F₁, OMA.P_mo_10991.F₂,
   OMA.P_mo_10991.D₁_mtc, OMA.P_mo_10991.D₂_mtc,
   OMA.P_mo_10991.F₁_dominant, OMA.P_mo_10991.F₂_dominant,
   OMA.P_mo_10991.D₁_D₂_not_equiv⟩
