import OMAStatements.S_mo_504364

namespace OMA.P_mo_504364

open OMA.S_mo_504364

/-! ## Algebraic lemmas for Z[phi] and finite sums -/

private theorem zphi_ext {x y : ZPhi} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; cases hre; cases him; rfl

private theorem zphi_add_zero (x : ZPhi) : ZPhi.add x ZPhi.zero = x := by
  apply zphi_ext <;> exact Int.add_zero _

private theorem zphi_zero_add (x : ZPhi) : ZPhi.add ZPhi.zero x = x := by
  apply zphi_ext <;> exact Int.zero_add _

private theorem zphi_add_comm (x y : ZPhi) : ZPhi.add x y = ZPhi.add y x := by
  apply zphi_ext <;> exact Int.add_comm _ _

private theorem zphi_add_assoc (x y z : ZPhi) :
    ZPhi.add (ZPhi.add x y) z = ZPhi.add x (ZPhi.add y z) := by
  apply zphi_ext <;> exact Int.add_assoc _ _ _

private theorem zphi_sub_self (x : ZPhi) : ZPhi.sub x x = ZPhi.zero := by
  apply zphi_ext <;> exact Int.sub_self _

private theorem zphi_sub_zero (x : ZPhi) : ZPhi.sub x ZPhi.zero = x := by
  apply zphi_ext <;> exact Int.sub_zero _

private theorem zphi_sub_sub_self (x y : ZPhi) : ZPhi.sub x (ZPhi.sub x y) = y := by
  apply zphi_ext
  · change x.re - (x.re - y.re) = y.re
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg,
        ← Int.add_assoc, Int.add_right_neg, Int.zero_add]
  · change x.im - (x.im - y.im) = y.im
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg,
        ← Int.add_assoc, Int.add_right_neg, Int.zero_add]

private theorem zphi_add_left_cancel {a b c : ZPhi} (h : ZPhi.add a b = ZPhi.add a c) : b = c := by
  have h1 : a.re + b.re = a.re + c.re := congrArg ZPhi.re h
  have h2 : a.im + b.im = a.im + c.im := congrArg ZPhi.im h
  exact zphi_ext (Int.add_left_cancel h1) (Int.add_left_cancel h2)

private theorem zphi_mul_zero (x : ZPhi) : ZPhi.mul x ZPhi.zero = ZPhi.zero := by
  apply zphi_ext <;> simp [ZPhi.mul, ZPhi.zero]

private theorem zphi_zero_mul (x : ZPhi) : ZPhi.mul ZPhi.zero x = ZPhi.zero := by
  apply zphi_ext <;> simp [ZPhi.mul, ZPhi.zero]

private theorem zphi_mul_one (x : ZPhi) : ZPhi.mul x ZPhi.one = x := by
  apply zphi_ext <;> simp [ZPhi.mul, ZPhi.one]

private theorem zphi_one_mul (x : ZPhi) : ZPhi.mul ZPhi.one x = x := by
  apply zphi_ext <;> simp [ZPhi.mul, ZPhi.one]

private theorem zphi_mul_comm (x y : ZPhi) : ZPhi.mul x y = ZPhi.mul y x := by
  apply zphi_ext
  · change x.re * y.re + x.im * y.im = y.re * x.re + y.im * x.im
    rw [Int.mul_comm x.re y.re, Int.mul_comm x.im y.im]
  · change x.re * y.im + x.im * y.re + x.im * y.im = y.re * x.im + y.im * x.re + y.im * x.im
    rw [Int.mul_comm x.re y.im, Int.mul_comm x.im y.re, Int.mul_comm x.im y.im,
        Int.add_comm (y.im * x.re) (y.re * x.im)]

private theorem zphi_mul_add (x y z : ZPhi) :
    ZPhi.mul x (ZPhi.add y z) = ZPhi.add (ZPhi.mul x y) (ZPhi.mul x z) := by
  apply zphi_ext
  · change x.re * (y.re + z.re) + x.im * (y.im + z.im) =
      (x.re * y.re + x.im * y.im) + (x.re * z.re + x.im * z.im)
    rw [Int.mul_add, Int.mul_add, Int.add_assoc, Int.add_left_comm (x.re * z.re) (x.im * y.im),
        ← Int.add_assoc]
  · change x.re * (y.im + z.im) + x.im * (y.re + z.re) + x.im * (y.im + z.im) =
      (x.re * y.im + x.im * y.re + x.im * y.im) + (x.re * z.im + x.im * z.re + x.im * z.im)
    rw [Int.mul_add, Int.mul_add, Int.mul_add]
    ac_rfl

private theorem zphi_add_mul (x y z : ZPhi) :
    ZPhi.mul (ZPhi.add x y) z = ZPhi.add (ZPhi.mul x z) (ZPhi.mul y z) := by
  rw [zphi_mul_comm, zphi_mul_add, zphi_mul_comm z x, zphi_mul_comm z y]

private theorem zphi_mul_neg (x y : ZPhi) :
    ZPhi.mul x (ZPhi.neg y) = ZPhi.neg (ZPhi.mul x y) := by
  apply zphi_ext
  · change x.re * (-y.re) + x.im * (-y.im) = -(x.re * y.re + x.im * y.im)
    rw [Int.mul_neg, Int.mul_neg, Int.neg_add]
  · change x.re * (-y.im) + x.im * (-y.re) + x.im * (-y.im) =
      -(x.re * y.im + x.im * y.re + x.im * y.im)
    rw [Int.mul_neg, Int.mul_neg, Int.mul_neg, Int.neg_add, Int.neg_add]

private theorem zphi_sub_eq_add_neg (x y : ZPhi) :
    ZPhi.sub x y = ZPhi.add x (ZPhi.neg y) := by
  apply zphi_ext <;> exact Int.sub_eq_add_neg

private theorem zphi_mul_sub (x y z : ZPhi) :
    ZPhi.mul x (ZPhi.sub y z) = ZPhi.sub (ZPhi.mul x y) (ZPhi.mul x z) := by
  rw [zphi_sub_eq_add_neg, zphi_mul_add, zphi_mul_neg, ← zphi_sub_eq_add_neg]

private theorem zphi_sub_mul (x y z : ZPhi) :
    ZPhi.mul (ZPhi.sub x y) z = ZPhi.sub (ZPhi.mul x z) (ZPhi.mul y z) := by
  rw [zphi_mul_comm, zphi_mul_sub, zphi_mul_comm z x, zphi_mul_comm z y]

private theorem zphi_mul_assoc (x y z : ZPhi) :
    ZPhi.mul (ZPhi.mul x y) z = ZPhi.mul x (ZPhi.mul y z) := by
  apply zphi_ext
  · change (x.re * y.re + x.im * y.im) * z.re + (x.re * y.im + x.im * y.re + x.im * y.im) * z.im =
      x.re * (y.re * z.re + y.im * z.im) + x.im * (y.re * z.im + y.im * z.re + y.im * z.im)
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.add_assoc]
    rw [Int.add_left_comm (x.im * (y.im * z.re)) (x.re * (y.im * z.im))]
    rw [Int.add_left_comm (x.im * (y.im * z.re)) (x.im * (y.re * z.im))]
  · change (x.re * y.re + x.im * y.im) * z.im + (x.re * y.im + x.im * y.re + x.im * y.im) * z.re +
      (x.re * y.im + x.im * y.re + x.im * y.im) * z.im =
      x.re * (y.re * z.im + y.im * z.re + y.im * z.im) +
      x.im * (y.re * z.re + y.im * z.im) +
      x.im * (y.re * z.im + y.im * z.re + y.im * z.im)
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    ac_rfl

private theorem zphi_smulNat_zero (k : Nat) : ZPhi.smulNat k ZPhi.zero = ZPhi.zero := by
  apply zphi_ext <;> exact Int.mul_zero _

private theorem zphi_smulNat_add (k : Nat) (x y : ZPhi) :
    ZPhi.smulNat k (ZPhi.add x y) = ZPhi.add (ZPhi.smulNat k x) (ZPhi.smulNat k y) := by
  apply zphi_ext <;> exact Int.mul_add _ _ _

private theorem zphi_smulNat_sub (k : Nat) (x y : ZPhi) :
    ZPhi.smulNat k (ZPhi.sub x y) = ZPhi.sub (ZPhi.smulNat k x) (ZPhi.smulNat k y) := by
  apply zphi_ext <;> exact Int.mul_sub _ _ _

private theorem zphi_smulNat_mul_left (k : Nat) (x y : ZPhi) :
    ZPhi.mul (ZPhi.smulNat k x) y = ZPhi.smulNat k (ZPhi.mul x y) := by
  apply zphi_ext
  · change ((k : Int) * x.re) * y.re + ((k : Int) * x.im) * y.im =
      (k : Int) * (x.re * y.re + x.im * y.im)
    rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc]
  · change ((k : Int) * x.re) * y.im + ((k : Int) * x.im) * y.re + ((k : Int) * x.im) * y.im =
      (k : Int) * (x.re * y.im + x.im * y.re + x.im * y.im)
    rw [Int.mul_add, Int.mul_add, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]

private theorem zphi_smulNat_mul_right (k : Nat) (x y : ZPhi) :
    ZPhi.mul x (ZPhi.smulNat k y) = ZPhi.smulNat k (ZPhi.mul x y) := by
  rw [zphi_mul_comm, zphi_smulNat_mul_left, zphi_mul_comm]

private theorem zphi_smulNat_smulNat (a b : Nat) (x : ZPhi) :
    ZPhi.smulNat a (ZPhi.smulNat b x) = ZPhi.smulNat (a * b) x := by
  apply zphi_ext
  · change (a : Int) * ((b : Int) * x.re) = ((a * b : Nat) : Int) * x.re
    rw [Int.natCast_mul, Int.mul_assoc]
  · change (a : Int) * ((b : Int) * x.im) = ((a * b : Nat) : Int) * x.im
    rw [Int.natCast_mul, Int.mul_assoc]

private theorem zphi_smulNat_one (x : ZPhi) : ZPhi.smulNat 1 x = x := by
  apply zphi_ext <;> exact Int.one_mul _

private theorem zphi_ofNat_mul (k : Nat) (x : ZPhi) :
    ZPhi.mul (ZPhi.ofNat k) x = ZPhi.smulNat k x := by
  apply zphi_ext <;> simp [ZPhi.mul, ZPhi.ofNat, ZPhi.smulNat]

private theorem zphi_ofNat_eq_smulNat_one (k : Nat) :
    ZPhi.ofNat k = ZPhi.smulNat k ZPhi.one := by
  apply zphi_ext <;> simp [ZPhi.ofNat, ZPhi.smulNat, ZPhi.one]

private theorem sumFin_congr {n : Nat} {f g : Fin n → ZPhi} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

private theorem sumFin_zero {n : Nat} : sumFin (fun _ : Fin n => ZPhi.zero) = ZPhi.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih, zphi_add_zero]

private theorem sumFin_add {n : Nat} (f g : Fin n → ZPhi) :
    sumFin (fun i => ZPhi.add (f i) (g i)) = ZPhi.add (sumFin f) (sumFin g) := by
  induction n with
  | zero => exact (zphi_add_zero ZPhi.zero).symm
  | succ n ih =>
    simp only [sumFin]
    rw [ih]
    apply zphi_ext <;> (simp only [ZPhi.add]; ac_rfl)

private theorem sumFin_sub {n : Nat} (f g : Fin n → ZPhi) :
    sumFin (fun i => ZPhi.sub (f i) (g i)) = ZPhi.sub (sumFin f) (sumFin g) := by
  induction n with
  | zero => exact (zphi_sub_self ZPhi.zero).symm
  | succ n ih =>
    simp only [sumFin]
    rw [ih]
    apply zphi_ext
    · change (sumFin (fun i : Fin n => f i.castSucc)).re -
          (sumFin (fun i : Fin n => g i.castSucc)).re +
          ((f (Fin.last n)).re - (g (Fin.last n)).re) =
        ((sumFin (fun i : Fin n => f i.castSucc)).re + (f (Fin.last n)).re) -
          ((sumFin (fun i : Fin n => g i.castSucc)).re + (g (Fin.last n)).re)
      simp only [Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc]
      rw [Int.add_left_comm (-(sumFin (fun i : Fin n => g i.castSucc)).re) (f (Fin.last n)).re]
    · change (sumFin (fun i : Fin n => f i.castSucc)).im -
          (sumFin (fun i : Fin n => g i.castSucc)).im +
          ((f (Fin.last n)).im - (g (Fin.last n)).im) =
        ((sumFin (fun i : Fin n => f i.castSucc)).im + (f (Fin.last n)).im) -
          ((sumFin (fun i : Fin n => g i.castSucc)).im + (g (Fin.last n)).im)
      simp only [Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc]
      rw [Int.add_left_comm (-(sumFin (fun i : Fin n => g i.castSucc)).im) (f (Fin.last n)).im]

private theorem sumFin_smulNat {n : Nat} (k : Nat) (f : Fin n → ZPhi) :
    sumFin (fun i => ZPhi.smulNat k (f i)) = ZPhi.smulNat k (sumFin f) := by
  induction n with
  | zero => exact (zphi_smulNat_zero k).symm
  | succ n ih =>
    simp only [sumFin]
    rw [ih, zphi_smulNat_add]

private theorem sumFin_mul_left {n : Nat} (a : ZPhi) (f : Fin n → ZPhi) :
    sumFin (fun i => ZPhi.mul a (f i)) = ZPhi.mul a (sumFin f) := by
  induction n with
  | zero => exact (zphi_mul_zero a).symm
  | succ n ih =>
    simp only [sumFin]
    rw [ih, zphi_mul_add]

private theorem sumFin_mul_right {n : Nat} (f : Fin n → ZPhi) (a : ZPhi) :
    sumFin (fun i => ZPhi.mul (f i) a) = ZPhi.mul (sumFin f) a := by
  induction n with
  | zero => exact (zphi_zero_mul a).symm
  | succ n ih =>
    simp only [sumFin]
    rw [ih, zphi_add_mul]

private theorem sumFin_swap {m n : Nat} (f : Fin m → Fin n → ZPhi) :
    sumFin (fun i => sumFin (fun j => f i j)) =
    sumFin (fun j => sumFin (fun i => f i j)) := by
  induction m with
  | zero => exact sumFin_zero.symm
  | succ m ih =>
    simp only [sumFin]
    rw [ih, ← sumFin_add]

private theorem sumFin_ite_eq {n : Nat} (i : Fin n) (a : ZPhi) :
    sumFin (fun j : Fin n => if j = i then a else ZPhi.zero) = a := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [sumFin]
    cases i using Fin.lastCases with
    | last =>
      have h0 : sumFin (fun j : Fin n =>
          if j.castSucc = Fin.last n then a else ZPhi.zero) = ZPhi.zero := by
        rw [sumFin_congr (g := fun _ => ZPhi.zero) (fun j => by
          have hne : j.castSucc ≠ Fin.last n := fun heq => Nat.ne_of_lt j.isLt (congrArg Fin.val heq)
          simp [hne])]
        exact sumFin_zero
      rw [h0, zphi_zero_add]
      simp
    | cast i' =>
      have hne : Fin.last n ≠ i'.castSucc := fun heq => Nat.ne_of_lt i'.isLt (congrArg Fin.val heq).symm
      rw [if_neg hne, zphi_add_zero]
      rw [sumFin_congr (g := fun j => if j = i' then a else ZPhi.zero) (fun j => by
        by_cases h : j = i'
        · subst h; simp
        · have h' : j.castSucc ≠ i'.castSucc := fun heq => h (Fin.castSucc_inj.mp heq)
          simp [h, h'])]
      exact ih i'

/-! ## Positive-definiteness and bilinearity of scaledIP -/

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases a with
  | ofNat n =>
    change 0 ≤ ((n * n : Nat) : Int)
    exact Int.natCast_nonneg _
  | negSucc n =>
    rw [Int.negSucc_mul_negSucc]
    exact Int.natCast_nonneg _

private theorem int_sq_eq_zero {a : Int} (h : a * a = 0) : a = 0 := by
  cases Int.mul_eq_zero.mp h with
  | inl h1 => exact h1
  | inr h2 => exact h2

private theorem int_add_eq_zero_of_nonneg {a b : Int}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 0) : a = 0 ∧ b = 0 := by
  have h1 : a ≤ 0 := by
    have := Int.add_le_add_left hb a
    rw [Int.add_zero, hab] at this
    exact this
  have ha0 : a = 0 := Int.le_antisymm h1 ha
  rw [ha0, Int.zero_add] at hab
  exact ⟨ha0, hab⟩

private theorem zphi_sq_re_nonneg (z : ZPhi) : 0 ≤ (ZPhi.mul z z).re :=
  Int.add_nonneg (int_sq_nonneg z.re) (int_sq_nonneg z.im)

private theorem zphi_sq_re_eq_zero {z : ZPhi} (h : (ZPhi.mul z z).re = 0) : z = ZPhi.zero := by
  have ⟨hre, him⟩ := int_add_eq_zero_of_nonneg (int_sq_nonneg z.re) (int_sq_nonneg z.im) h
  exact zphi_ext (int_sq_eq_zero hre) (int_sq_eq_zero him)

private theorem scaledIP_sq_re_nonneg {n : Nat} (w : Fin n → Nat) (f : Fin n → ZPhi) :
    0 ≤ (scaledIP w f f).re := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    change 0 ≤ (scaledIP (fun i : Fin n => w i.castSucc) (fun i => f i.castSucc)
        (fun i => f i.castSucc)).re +
      ((w (Fin.last n) : Int) * (ZPhi.mul (f (Fin.last n)) (f (Fin.last n))).re)
    exact Int.add_nonneg (ih _ _) (Int.mul_nonneg (Int.natCast_nonneg _) (zphi_sq_re_nonneg _))

private theorem scaledIP_sq_eq_zero {n : Nat} (w : Fin n → Nat) (hw : ∀ c, 0 < w c)
    (f : Fin n → ZPhi) (h : scaledIP w f f = ZPhi.zero) : ∀ c, f c = ZPhi.zero := by
  induction n with
  | zero => intro c; exact Fin.elim0 c
  | succ n ih =>
    have hre : (scaledIP (fun i : Fin n => w i.castSucc) (fun i => f i.castSucc)
        (fun i => f i.castSucc)).re +
        ((w (Fin.last n) : Int) * (ZPhi.mul (f (Fin.last n)) (f (Fin.last n))).re) = 0 :=
      congrArg ZPhi.re h
    have ⟨hinit, hlast⟩ := int_add_eq_zero_of_nonneg
      (scaledIP_sq_re_nonneg _ _)
      (Int.mul_nonneg (Int.natCast_nonneg _) (zphi_sq_re_nonneg _))
      hre
    have hw_ne : ((w (Fin.last n) : Nat) : Int) ≠ 0 := by
      intro h0
      have hnat : w (Fin.last n) = 0 := Int.ofNat.inj h0
      have hpos := hw (Fin.last n)
      rw [hnat] at hpos
      exact Nat.lt_irrefl 0 hpos
    have hlast_sq : (ZPhi.mul (f (Fin.last n)) (f (Fin.last n))).re = 0 := by
      cases Int.mul_eq_zero.mp hlast with
      | inl h0 => exact False.elim (hw_ne h0)
      | inr h0 => exact h0
    have hflast : f (Fin.last n) = ZPhi.zero := zphi_sq_re_eq_zero hlast_sq
    have hinit_full : scaledIP (fun i : Fin n => w i.castSucc) (fun i => f i.castSucc)
        (fun i => f i.castSucc) = ZPhi.zero := by
      have hstep : scaledIP w f f = ZPhi.add
          (scaledIP (fun i : Fin n => w i.castSucc) (fun i => f i.castSucc)
            (fun i => f i.castSucc))
          (ZPhi.smulNat (w (Fin.last n)) (ZPhi.mul (f (Fin.last n)) (f (Fin.last n)))) := rfl
      rw [hstep, hflast, zphi_mul_zero, zphi_smulNat_zero, zphi_add_zero] at h
      exact h
    have hprev := ih (fun i => w i.castSucc) (fun i => hw i.castSucc) (fun i => f i.castSucc)
      hinit_full
    intro c
    cases c using Fin.lastCases with
    | last => exact hflast
    | cast c' => exact hprev c'

private theorem scaledIP_comm {n : Nat} (w : Fin n → Nat) (f g : Fin n → ZPhi) :
    scaledIP w f g = scaledIP w g f := by
  apply sumFin_congr
  intro c
  rw [zphi_mul_comm]

private theorem scaledIP_sub_left {n : Nat} (w : Fin n → Nat) (f g h : Fin n → ZPhi) :
    scaledIP w (cfSub f g) h = ZPhi.sub (scaledIP w f h) (scaledIP w g h) := by
  simp only [scaledIP]
  rw [← sumFin_sub]
  apply sumFin_congr
  intro c
  simp only [cfSub, zphi_sub_mul, zphi_smulNat_sub]

private theorem scaledIP_sub_right {n : Nat} (w : Fin n → Nat) (f g h : Fin n → ZPhi) :
    scaledIP w f (cfSub g h) = ZPhi.sub (scaledIP w f g) (scaledIP w f h) := by
  rw [scaledIP_comm, scaledIP_sub_left, scaledIP_comm w g f, scaledIP_comm w h f]

private theorem scaledIP_evalChar {k n : Nat} (w : Fin n → Nat) (ord : Nat)
    (B : Fin k → Fin n → ZPhi)
    (horth : ∀ i j : Fin k, scaledIP w (B i) (B j) =
      if i = j then ZPhi.ofNat ord else ZPhi.zero)
    (α β : Fin k → ZPhi) :
    scaledIP w (evalChar B α) (evalChar B β) =
    ZPhi.smulNat ord (sumFin (fun i => ZPhi.mul (α i) (β i))) := by
  have h1 : scaledIP w (evalChar B α) (evalChar B β) =
      sumFin (fun c => sumFin (fun i => sumFin (fun j =>
        ZPhi.mul (ZPhi.mul (α i) (β j)) (ZPhi.smulNat (w c) (ZPhi.mul (B i c) (B j c)))))) := by
    apply sumFin_congr
    intro c
    simp only [evalChar]
    rw [← sumFin_mul_right, ← sumFin_smulNat]
    apply sumFin_congr
    intro i
    rw [← sumFin_mul_left, ← sumFin_smulNat]
    apply sumFin_congr
    intro j
    rw [zphi_smulNat_mul_right]
    congr 1
    rw [zphi_mul_assoc, zphi_mul_comm (B i c) (ZPhi.mul (β j) (B j c)),
        ← zphi_mul_assoc, ← zphi_mul_assoc (α i) (β j) (B j c),
        zphi_mul_assoc (ZPhi.mul (α i) (β j)) (B j c) (B i c),
        zphi_mul_comm (B j c) (B i c)]
  rw [h1, sumFin_swap]
  rw [← sumFin_smulNat]
  apply sumFin_congr
  intro i
  rw [sumFin_swap]
  have hinner : sumFin (fun j => sumFin (fun c =>
      ZPhi.mul (ZPhi.mul (α i) (β j)) (ZPhi.smulNat (w c) (ZPhi.mul (B i c) (B j c))))) =
      sumFin (fun j => if j = i then ZPhi.smulNat ord (ZPhi.mul (α i) (β i)) else ZPhi.zero) := by
    apply sumFin_congr
    intro j
    rw [sumFin_mul_left]
    change ZPhi.mul (ZPhi.mul (α i) (β j)) (scaledIP w (B i) (B j)) = _
    rw [horth i j]
    by_cases hij : j = i
    · subst hij
      simp only [if_true]
      rw [zphi_mul_comm, zphi_ofNat_mul]
    · have hji : i ≠ j := fun h => hij h.symm
      simp only [hij, hji, if_false]
      exact zphi_mul_zero _
  rw [hinner, sumFin_ite_eq]

/-! ## Part 1: Character-table orthogonality and Frobenius reciprocity -/

private theorem a5_orth :
    ∀ i j : Fin 5, scaledIP a5ClassSize (a5Char i) (a5Char j) =
      if i = j then ZPhi.ofNat 60 else ZPhi.zero := by
  intro ⟨i, hi⟩ ⟨j, hj⟩
  match i, hi, j, hj with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _
  | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _ | 2, _, 4, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ | 3, _, 4, _
  | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 4, _ => rfl

private theorem s3_orth :
    ∀ i j : Fin 3, scaledIP s3ClassSize (s3Char i) (s3Char j) =
      if i = j then ZPhi.ofNat 6 else ZPhi.zero := by
  intro ⟨i, hi⟩ ⟨j, hj⟩
  match i, hi, j, hj with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _
  | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ => rfl

private theorem d10_orth :
    ∀ i j : Fin 4, scaledIP d10ClassSize (d10Char i) (d10Char j) =
      if i = j then ZPhi.ofNat 10 else ZPhi.zero := by
  intro ⟨i, hi⟩ ⟨j, hj⟩
  match i, hi, j, hj with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
  | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ => rfl

private theorem frob_s3 (α : Fin 3 → ZPhi) (β : Fin 5 → ZPhi) :
    scaledIP a5ClassSize (indS3 α) β =
    ZPhi.smulNat 10 (scaledIP s3ClassSize α (resS3 β)) := by
  simp only [scaledIP, sumFin, indS3, resS3, a5ClassSize, s3ClassSize,
    Fin.last, Fin.castSucc, Fin.castAdd, Fin.castLE,
    zphi_zero_mul, zphi_smulNat_zero, zphi_add_zero, zphi_zero_add,
    zphi_smulNat_mul_left, zphi_smulNat_smulNat, zphi_smulNat_add]

private theorem frob_d10 (α : Fin 4 → ZPhi) (β : Fin 5 → ZPhi) :
    scaledIP a5ClassSize (indD10 α) β =
    ZPhi.smulNat 6 (scaledIP d10ClassSize α (resD10 β)) := by
  simp only [scaledIP, sumFin, indD10, resD10, a5ClassSize, d10ClassSize,
    Fin.last, Fin.castSucc, Fin.castAdd, Fin.castLE,
    zphi_zero_mul, zphi_smulNat_zero, zphi_add_zero, zphi_zero_add,
    zphi_smulNat_mul_left, zphi_smulNat_smulNat, zphi_smulNat_add]

private theorem prove_character_table_laws : CharacterTableLaws :=
  ⟨a5_orth, s3_orth, d10_orth, frob_s3, frob_d10⟩

/-! ## Part 2: General Green-correspondence character shadow theorem -/

private theorem prove_green_isometry_extends_induction : GreenIsometryExtendsInduction := by
  intro m n idx H G Ind g _hidx hIndReg hIndIso hgIso hDiffSing θ hθ
  let Δ := cfSub (Ind θ) (g θ)
  have hg_eq : g θ = cfSub (Ind θ) Δ := by
    funext c
    exact (zphi_sub_sub_self (Ind θ c) (g θ c)).symm
  have horth : scaledIP G.classSize (Ind θ) Δ = ZPhi.zero := by
    rw [← sumFin_zero (n := n)]
    apply sumFin_congr
    intro c
    cases hreg : G.isPReg c with
    | true =>
      have h0 := hIndReg θ hθ c hreg
      rw [h0, zphi_zero_mul, zphi_smulNat_zero]
    | false =>
      have h0 := hDiffSing θ hθ c hreg
      change ZPhi.smulNat (G.classSize c) (ZPhi.mul (Ind θ c) (cfSub (Ind θ) (g θ) c)) = ZPhi.zero
      rw [h0, zphi_mul_zero, zphi_smulNat_zero]
  have hexpand : scaledIP G.classSize (g θ) (g θ) =
      ZPhi.add (scaledIP G.classSize (Ind θ) (Ind θ)) (scaledIP G.classSize Δ Δ) := by
    rw [hg_eq, scaledIP_sub_left, scaledIP_sub_right G.classSize (Ind θ) (Ind θ) Δ, scaledIP_sub_right G.classSize Δ (Ind θ) Δ]
    rw [horth, scaledIP_comm G.classSize Δ (Ind θ), horth, zphi_sub_zero]
    apply zphi_ext
    · change (scaledIP G.classSize (Ind θ) (Ind θ)).re -
          (0 - (scaledIP G.classSize Δ Δ).re) =
        (scaledIP G.classSize (Ind θ) (Ind θ)).re + (scaledIP G.classSize Δ Δ).re
      rw [Int.zero_sub, Int.sub_neg]
    · change (scaledIP G.classSize (Ind θ) (Ind θ)).im -
          (0 - (scaledIP G.classSize Δ Δ).im) =
        (scaledIP G.classSize (Ind θ) (Ind θ)).im + (scaledIP G.classSize Δ Δ).im
      rw [Int.zero_sub, Int.sub_neg]
  have hsame : scaledIP G.classSize (g θ) (g θ) = scaledIP G.classSize (Ind θ) (Ind θ) := by
    rw [hgIso θ θ, hIndIso θ hθ]
  have hzero : scaledIP G.classSize Δ Δ = ZPhi.zero := by
    have heq : ZPhi.add (scaledIP G.classSize (Ind θ) (Ind θ)) (scaledIP G.classSize Δ Δ) =
        ZPhi.add (scaledIP G.classSize (Ind θ) (Ind θ)) ZPhi.zero := by
      rw [← hexpand, hsame, zphi_add_zero]
    exact zphi_add_left_cancel heq
  have hΔ0 := scaledIP_sq_eq_zero G.classSize G.classSize_pos Δ hzero
  funext c
  rw [hg_eq]
  change ZPhi.sub (Ind θ c) (Δ c) = Ind θ c
  rw [hΔ0 c, zphi_sub_zero]

/-! ## Part 3: Positive witness for G = A_5, p = 3, H = S_3 -/

private def g3Map (α : Fin 3 → ZPhi) : Fin 5 → ZPhi
  | ⟨0, _⟩ => α ⟨0, by decide⟩
  | ⟨1, _⟩ => ZPhi.zero
  | ⟨2, _⟩ => ZPhi.zero
  | ⟨3, _⟩ => α ⟨1, by decide⟩
  | ⟨4, _⟩ => α ⟨2, by decide⟩

private def sigma3 : Fin 3 → Fin 5
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨3, by decide⟩
  | ⟨2, _⟩ => ⟨4, by decide⟩

private theorem evalChar_stdBasis {k n : Nat} (B : Fin k → Fin n → ZPhi) (i : Fin k) :
    evalChar B (stdBasis i) = B i := by
  funext c
  simp only [evalChar, stdBasis]
  have hcongr : sumFin (fun j : Fin k => ZPhi.mul (if j = i then ZPhi.one else ZPhi.zero) (B j c)) =
      sumFin (fun j : Fin k => if j = i then B i c else ZPhi.zero) := by
    apply sumFin_congr
    intro j
    by_cases h : j = i
    · subst h; simp only [if_true]; exact zphi_one_mul _
    · simp only [h, if_false]; exact zphi_zero_mul _
  rw [hcongr, sumFin_ite_eq]

private theorem int_mul_two (x : Int) : x * 2 = x + x := by
  change x * (1 + 1) = x + x
  rw [Int.mul_add, Int.mul_one]

private theorem int_two_mul (x : Int) : 2 * x = x + x := by
  rw [Int.mul_comm]; exact int_mul_two x

private theorem int_eq_neg_of_add_eq_zero_right {x y : Int} (h : x + y = 0) : y = -x := by
  have := congrArg (fun t => -x + t) h
  rw [← Int.add_assoc, Int.add_left_neg, Int.zero_add, Int.add_zero] at this
  exact this

private theorem int_eq_neg_of_add_eq_zero_left {x y : Int} (h : x + y = 0) : x = -y := by
  rw [Int.add_comm] at h
  exact int_eq_neg_of_add_eq_zero_right h

private theorem int_d10_deg_zero (x y : Int) :
    -(x + y) + -y * 3 + -x * 3 + (x + y) * 4 =
    6 * (-(x + y) + -(x + y) + x * 2 + y * 2) := by
  have h4 : ∀ t : Int, -(t + t * 3) + t * 4 = 0 := by
    intro t
    have h13 : t + t * 3 = t * 4 := by
      have : t * (1 + 3) = t * 1 + t * 3 := Int.mul_add t 1 3
      rw [Int.mul_one] at this
      exact this.symm
    rw [h13, Int.add_left_neg]
  have hL : -(x + y) + -y * 3 + -x * 3 + (x + y) * 4 = 0 := by
    rw [Int.neg_add, Int.neg_mul, Int.neg_mul, Int.add_mul]
    have hrearr : -x + -y + -(y * 3) + -(x * 3) + (x * 4 + y * 4) =
        (-(x + x * 3) + x * 4) + (-(y + y * 3) + y * 4) := by
      rw [Int.neg_add, Int.neg_add]; ac_rfl
    rw [hrearr, h4 x, h4 y, Int.add_zero]
  have hR : -(x + y) + -(x + y) + x * 2 + y * 2 = 0 := by
    rw [Int.neg_add, int_mul_two x, int_mul_two y]
    have hrearr : -x + -y + (-x + -y) + (x + x) + (y + y) =
        (-x + x) + (-x + x) + ((-y + y) + (-y + y)) := by ac_rfl
    rw [hrearr, Int.add_left_neg, Int.add_left_neg, Int.add_zero, Int.add_zero]
  rw [hL, hR, Int.mul_zero]

private theorem int_d10_cls1_zero (x y : Int) :
    -(x + y) + y + x = 0 := by
  rw [Int.neg_add]
  have hrearr : -x + -y + y + x = (-x + x) + (-y + y) := by ac_rfl
  rw [hrearr, Int.add_left_neg, Int.add_left_neg, Int.add_zero]

private theorem int_s3_deg_zero (x : Int) :
    x + x * 4 + -x * 5 = 10 * (x + x + -x * 2) := by
  have hL : x + x * 4 + -x * 5 = 0 := by
    have h14 : x + x * 4 = x * 5 := by
      have : x * (1 + 4) = x * 1 + x * 4 := Int.mul_add x 1 4
      rw [Int.mul_one] at this
      exact this.symm
    rw [h14, Int.neg_mul, Int.add_right_neg]
  have hR : x + x + -x * 2 = 0 := by
    rw [Int.neg_mul, ← int_mul_two x, Int.add_right_neg]
  rw [hL, hR, Int.mul_zero]

private theorem zphi_double_eq_zero {x : ZPhi} (h : ZPhi.add x x = ZPhi.zero) : x = ZPhi.zero := by
  have hre : x.re + x.re = 0 := congrArg ZPhi.re h
  have him : x.im + x.im = 0 := congrArg ZPhi.im h
  have h2re : (2 : Int) * x.re = 0 := by rw [int_two_mul]; exact hre
  have h2im : (2 : Int) * x.im = 0 := by rw [int_two_mul]; exact him
  have hxre : x.re = 0 := by
    cases Int.mul_eq_zero.mp h2re with
    | inl h0 => exact False.elim ((by decide : (2 : Int) ≠ 0) h0)
    | inr h0 => exact h0
  have hxim : x.im = 0 := by
    cases Int.mul_eq_zero.mp h2im with
    | inl h0 => exact False.elim ((by decide : (2 : Int) ≠ 0) h0)
    | inr h0 => exact h0
  exact zphi_ext hxre hxim

private theorem prove_a5_p3_positive : A5_P3_PositiveIsometry := by
  refine ⟨g3Map, sigma3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- IsZPhiLinear g3Map
    constructor
    · intro f g; funext ⟨j, hj⟩
      match j, hj with
      | 0, _ | 3, _ | 4, _ => rfl
      | 1, _ | 2, _ => exact (zphi_add_zero ZPhi.zero).symm
    · intro a f; funext ⟨j, hj⟩
      match j, hj with
      | 0, _ | 3, _ | 4, _ => rfl
      | 1, _ | 2, _ => exact (zphi_mul_zero a).symm
  · -- Isometry
    intro α β
    simp only [evalA5, evalS3]
    rw [scaledIP_evalChar a5ClassSize 60 a5Char a5_orth,
        scaledIP_evalChar s3ClassSize 6 s3Char s3_orth, zphi_smulNat_smulNat]
    congr 1
    simp only [sumFin, g3Map, Fin.last, Fin.castSucc, Fin.castAdd, Fin.castLE,
      zphi_zero_mul, zphi_add_zero, zphi_zero_add]
  · -- Maps irreducibles to irreducibles
    intro ⟨i, hi⟩
    match i, hi with
    | 0, _ | 1, _ | 2, _ =>
      funext ⟨c, hc⟩
      match c, hc with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
  · -- Extends induction on cf(S_3)^0
    intro θ hθ
    have h0 : evalS3 θ ⟨0, by decide⟩ = ZPhi.zero := hθ ⟨0, by decide⟩ rfl
    have h1 : evalS3 θ ⟨1, by decide⟩ = ZPhi.zero := hθ ⟨1, by decide⟩ rfl
    simp only [evalS3, evalChar, sumFin, s3Char, Fin.last, Fin.castSucc, Fin.castAdd,
      Fin.castLE, zphi_zero_add, zphi_add_zero, zphi_mul_one, zphi_mul_zero] at h0 h1
    -- From h1: θ 0 + θ 1 * (-1) = 0, so θ 1 = θ 0
    have hθ1 : θ ⟨1, by decide⟩ = θ ⟨0, by decide⟩ := by
      have hr := congrArg ZPhi.re h1
      have hi := congrArg ZPhi.im h1
      simp only [ZPhi.add, ZPhi.mul, ZPhi.ofInt, ZPhi.zero, Int.mul_zero, Int.add_zero,
        Int.zero_add, Int.mul_neg_one] at hr hi
      apply zphi_ext
      · rw [← Int.sub_eq_add_neg] at hr; exact (Int.sub_eq_zero.mp hr).symm
      · rw [← Int.sub_eq_add_neg] at hi; exact (Int.sub_eq_zero.mp hi).symm
    -- From h0: θ 0 + θ 1 + θ 2 * 2 = 0, so θ 2 = -θ 0
    have hθ2 : θ ⟨2, by decide⟩ = ZPhi.neg (θ ⟨0, by decide⟩) := by
      rw [hθ1] at h0
      have hsum : ZPhi.add (ZPhi.add (θ ⟨0, by decide⟩) (θ ⟨2, by decide⟩))
          (ZPhi.add (θ ⟨0, by decide⟩) (θ ⟨2, by decide⟩)) = ZPhi.zero := by
        apply zphi_ext
        · have hr := congrArg ZPhi.re h0
          simp only [ZPhi.add, ZPhi.mul, ZPhi.ofInt, ZPhi.zero, Int.mul_zero, Int.zero_add,
            Int.add_zero, int_mul_two] at hr ⊢
          rw [← hr]; ac_rfl
        · have hi := congrArg ZPhi.im h0
          simp only [ZPhi.add, ZPhi.mul, ZPhi.ofInt, ZPhi.zero, Int.mul_zero, Int.zero_add,
            Int.add_zero, int_mul_two] at hi ⊢
          rw [← hi]; ac_rfl
      have h02 := zphi_double_eq_zero hsum
      apply zphi_ext
      · exact int_eq_neg_of_add_eq_zero_right (congrArg ZPhi.re h02)
      · exact int_eq_neg_of_add_eq_zero_right (congrArg ZPhi.im h02)
    funext ⟨c, hc⟩
    match c, hc with
    | 0, _ =>
      simp only [evalA5, evalS3, evalChar, indS3, g3Map, sumFin, a5Char, s3Char,
        Fin.last, Fin.castSucc, Fin.castAdd, Fin.castLE, hθ1, hθ2]
      apply zphi_ext <;>
        (simp [ZPhi.add, ZPhi.mul, ZPhi.neg, ZPhi.zero, ZPhi.one, ZPhi.ofInt, ZPhi.smulNat];
         exact int_s3_deg_zero _)
    | 1, _ =>
      simp only [evalA5, evalS3, evalChar, indS3, g3Map, sumFin, a5Char, s3Char,
        Fin.last, Fin.castSucc, Fin.castAdd, Fin.castLE, hθ1, hθ2]
      apply zphi_ext
      · change 0 + ((θ ⟨0, by decide⟩).re * 1 + (θ ⟨0, by decide⟩).im * 0) + 0 + 0 +
          ((θ ⟨0, by decide⟩).re * 0 + (θ ⟨0, by decide⟩).im * 0) +
          (-(θ ⟨0, by decide⟩).re * 1 + -(θ ⟨0, by decide⟩).im * 0) =
          2 * (0 + ((θ ⟨0, by decide⟩).re * 1 + (θ ⟨0, by decide⟩).im * 0) +
          ((θ ⟨0, by decide⟩).re * (-1) + (θ ⟨0, by decide⟩).im * 0) +
          (-(θ ⟨0, by decide⟩).re * 0 + -(θ ⟨0, by decide⟩).im * 0))
        simp only [Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one, Int.mul_neg_one,
          Int.add_right_neg]
      · change 0 + ((θ ⟨0, by decide⟩).re * 0 + (θ ⟨0, by decide⟩).im * 1 + (θ ⟨0, by decide⟩).im * 0) + 0 + 0 +
          ((θ ⟨0, by decide⟩).re * 0 + (θ ⟨0, by decide⟩).im * 0 + (θ ⟨0, by decide⟩).im * 0) +
          (-(θ ⟨0, by decide⟩).re * 0 + -(θ ⟨0, by decide⟩).im * 1 + -(θ ⟨0, by decide⟩).im * 0) =
          2 * (0 + ((θ ⟨0, by decide⟩).re * 0 + (θ ⟨0, by decide⟩).im * 1 + (θ ⟨0, by decide⟩).im * 0) +
          ((θ ⟨0, by decide⟩).re * 0 + (θ ⟨0, by decide⟩).im * (-1) + (θ ⟨0, by decide⟩).im * 0) +
          (-(θ ⟨0, by decide⟩).re * 0 + -(θ ⟨0, by decide⟩).im * 0 + -(θ ⟨0, by decide⟩).im * 0))
        simp only [Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one, Int.mul_neg_one,
          Int.add_right_neg]
    | 2, _ =>
      simp only [evalA5, evalS3, evalChar, indS3, g3Map, sumFin, a5Char, s3Char,
        Fin.last, Fin.castSucc, Fin.castAdd, Fin.castLE, hθ1, hθ2]
      apply zphi_ext <;> simp [ZPhi.add, ZPhi.mul, ZPhi.neg, ZPhi.zero, ZPhi.one, ZPhi.ofInt]
    | 3, _ =>
      simp only [evalA5, evalChar, indS3, g3Map, sumFin, a5Char,
        Fin.last, Fin.castSucc, Fin.castAdd, Fin.castLE, hθ1, hθ2]
      apply zphi_ext <;>
        (simp [ZPhi.add, ZPhi.mul, ZPhi.neg, ZPhi.zero, ZPhi.one, ZPhi.ofInt];
         exact Int.add_right_neg _)
    | 4, _ =>
      simp only [evalA5, evalChar, indS3, g3Map, sumFin, a5Char,
        Fin.last, Fin.castSucc, Fin.castAdd, Fin.castLE, hθ1, hθ2]
      apply zphi_ext <;>
        (simp [ZPhi.add, ZPhi.mul, ZPhi.neg, ZPhi.zero, ZPhi.one, ZPhi.ofInt];
         exact Int.add_right_neg _)
  · -- Green correspondence: indS3 (s3Char i) = g (s3Char i) + Phi
    intro ⟨i, hi⟩
    match i, hi with
    | 0, _ =>
      refine ⟨natLinComb (fun k : Fin 4 => match k with | ⟨1, _⟩ => 1 | _ => 0) a5PIM3,
        ⟨_, rfl⟩, ?_, ?_⟩
      · intro ⟨c, hc⟩ hreg; match c, hc, hreg with | 2, _, _ => rfl
      · funext ⟨c, hc⟩; match c, hc with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
    | 1, _ =>
      refine ⟨natLinComb (fun k : Fin 4 => match k with | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 1 | _ => 0) a5PIM3,
        ⟨_, rfl⟩, ?_, ?_⟩
      · intro ⟨c, hc⟩ hreg; match c, hc, hreg with | 2, _, _ => rfl
      · funext ⟨c, hc⟩; match c, hc with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
    | 2, _ =>
      refine ⟨natLinComb (fun k : Fin 4 => match k with | ⟨0, _⟩ => 0 | _ => 1) a5PIM3,
        ⟨_, rfl⟩, ?_, ?_⟩
      · intro ⟨c, hc⟩ hreg; match c, hc, hreg with | 2, _, _ => rfl
      · funext ⟨c, hc⟩; match c, hc with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
  · -- Green correspondence: resS3 (g (s3Char i)) = s3Char i + Gamma
    intro ⟨i, hi⟩
    match i, hi with
    | 0, _ =>
      refine ⟨natLinComb (fun _ : Fin 2 => 0) s3PIM3, ⟨_, rfl⟩, ?_, ?_⟩
      · intro ⟨c, hc⟩ hreg; match c, hc, hreg with | 2, _, _ => rfl
      · funext ⟨c, hc⟩; match c, hc with | 0, _ | 1, _ | 2, _ => rfl
    | 1, _ =>
      refine ⟨natLinComb (fun k : Fin 2 => match k with | ⟨0, _⟩ => 1 | _ => 0) s3PIM3,
        ⟨_, rfl⟩, ?_, ?_⟩
      · intro ⟨c, hc⟩ hreg; match c, hc, hreg with | 2, _, _ => rfl
      · funext ⟨c, hc⟩; match c, hc with | 0, _ | 1, _ | 2, _ => rfl
    | 2, _ =>
      refine ⟨natLinComb (fun k : Fin 2 => match k with | ⟨0, _⟩ => 1 | _ => 0) s3PIM3,
        ⟨_, rfl⟩, ?_, ?_⟩
      · intro ⟨c, hc⟩ hreg; match c, hc, hreg with | 2, _, _ => rfl
      · funext ⟨c, hc⟩; match c, hc with | 0, _ | 1, _ | 2, _ => rfl
  · -- Broue perfect isometry: separation + 3-local integrality
    intro ⟨x, hx⟩ ⟨y, hy⟩
    match x, hx, y, hy with
    | 0, _, 0, _ => exact ⟨fun h => False.elim (h rfl), fun _ => ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩⟩
    | 0, _, 1, _ => exact ⟨fun h => False.elim (h rfl), fun _ => ⟨⟨-1, rfl⟩, ⟨0, rfl⟩⟩⟩
    | 0, _, 2, _ => exact ⟨fun _ => rfl, fun _ => ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩⟩
    | 1, _, 0, _ => exact ⟨fun h => False.elim (h rfl), fun _ => ⟨⟨1, rfl⟩, ⟨0, rfl⟩⟩⟩
    | 1, _, 1, _ => exact ⟨fun h => False.elim (h rfl), fun h => by
        cases h with
        | inl h3 => exact False.elim ((by decide : ¬ (3 ∣ 4)) h3)
        | inr h3 => exact False.elim ((by decide : ¬ (3 ∣ 2)) h3)⟩
    | 1, _, 2, _ => exact ⟨fun _ => rfl, fun _ => ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩⟩
    | 2, _, 0, _ => exact ⟨fun _ => rfl, fun _ => ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩⟩
    | 2, _, 1, _ => exact ⟨fun _ => rfl, fun _ => ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩⟩
    | 2, _, 2, _ => exact ⟨fun h => False.elim (h rfl), fun _ => ⟨⟨1, rfl⟩, ⟨0, rfl⟩⟩⟩
    | 3, _, 0, _ => exact ⟨fun h => False.elim (h rfl), fun _ => ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩⟩
    | 3, _, 1, _ => exact ⟨fun h => False.elim (h rfl), fun h => by
        cases h with
        | inl h3 => exact False.elim ((by decide : ¬ (3 ∣ 5)) h3)
        | inr h3 => exact False.elim ((by decide : ¬ (3 ∣ 2)) h3)⟩
    | 3, _, 2, _ => exact ⟨fun _ => rfl, fun _ => ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩⟩
    | 4, _, 0, _ => exact ⟨fun h => False.elim (h rfl), fun _ => ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩⟩
    | 4, _, 1, _ => exact ⟨fun h => False.elim (h rfl), fun h => by
        cases h with
        | inl h3 => exact False.elim ((by decide : ¬ (3 ∣ 5)) h3)
        | inr h3 => exact False.elim ((by decide : ¬ (3 ∣ 2)) h3)⟩
    | 4, _, 2, _ => exact ⟨fun _ => rfl, fun _ => ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩⟩

/-! ## Part 4: General phenomenon (p = 5, H = D_{10} signed Broue perfect isometry) -/

private def i5Map (α : Fin 4 → ZPhi) : Fin 5 → ZPhi
  | ⟨0, _⟩ => α ⟨0, by decide⟩
  | ⟨1, _⟩ => ZPhi.neg (α ⟨3, by decide⟩)
  | ⟨2, _⟩ => ZPhi.neg (α ⟨2, by decide⟩)
  | ⟨3, _⟩ => ZPhi.neg (α ⟨1, by decide⟩)
  | ⟨4, _⟩ => ZPhi.zero

private def eps5 : Fin 4 → Int
  | ⟨0, _⟩ => 1
  | _ => -1

private def tau5 : Fin 4 → Fin 5
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨3, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨1, by decide⟩

private theorem zphi_neg_mul_neg (x y : ZPhi) :
    ZPhi.mul (ZPhi.neg x) (ZPhi.neg y) = ZPhi.mul x y := by
  rw [zphi_mul_neg, zphi_mul_comm, zphi_mul_neg, zphi_mul_comm]
  apply zphi_ext <;> exact Int.neg_neg _

private theorem prove_a5_p5_signed : A5_P5_SignedPerfectIsometry := by
  refine ⟨i5Map, eps5, tau5, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- IsZPhiLinear i5Map
    constructor
    · intro f g; funext ⟨j, hj⟩
      match j, hj with
      | 0, _ => rfl
      | 1, _ | 2, _ | 3, _ =>
        apply zphi_ext <;> exact Int.neg_add
      | 4, _ => exact (zphi_add_zero ZPhi.zero).symm
    · intro a f; funext ⟨j, hj⟩
      match j, hj with
      | 0, _ => rfl
      | 1, _ | 2, _ | 3, _ => exact (zphi_mul_neg a _).symm
      | 4, _ => exact (zphi_mul_zero a).symm
  · -- Signs in {1, -1}
    intro ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact Or.inl rfl
    | 1, _ | 2, _ | 3, _ => exact Or.inr rfl
  · -- Isometry
    intro α β
    simp only [evalA5, evalD10]
    rw [scaledIP_evalChar a5ClassSize 60 a5Char a5_orth,
        scaledIP_evalChar d10ClassSize 10 d10Char d10_orth, zphi_smulNat_smulNat]
    congr 1
    simp only [sumFin, i5Map, Fin.last, Fin.castSucc, Fin.castAdd, Fin.castLE,
      zphi_zero_mul, zphi_add_zero, zphi_zero_add, zphi_neg_mul_neg]
    -- Reorder a0 + a3 + a2 + a1 = a0 + a1 + a2 + a3
    rw [zphi_add_assoc (ZPhi.mul (α ⟨0, by decide⟩) (β ⟨0, by decide⟩))]
    rw [zphi_add_assoc (ZPhi.mul (α ⟨0, by decide⟩) (β ⟨0, by decide⟩))]
    rw [zphi_add_assoc (ZPhi.mul (α ⟨0, by decide⟩) (β ⟨0, by decide⟩))]
    rw [zphi_add_assoc (ZPhi.mul (α ⟨0, by decide⟩) (β ⟨0, by decide⟩))]
    congr 1
    rw [zphi_add_comm (ZPhi.mul (α ⟨3, by decide⟩) (β ⟨3, by decide⟩))]
    rw [zphi_add_assoc]
    rw [zphi_add_comm (ZPhi.mul (α ⟨3, by decide⟩) (β ⟨3, by decide⟩))]
    rw [← zphi_add_assoc]
    rw [zphi_add_comm (ZPhi.mul (α ⟨2, by decide⟩) (β ⟨2, by decide⟩))]
  · -- Maps irreducibles to +/- irreducibles
    intro ⟨i, hi⟩
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      funext ⟨c, hc⟩
      match c, hc with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
  · -- Extends induction on cf(D_{10})^0
    intro θ hθ
    have h0 : evalD10 θ ⟨0, by decide⟩ = ZPhi.zero := hθ ⟨0, by decide⟩ rfl
    have h1 : evalD10 θ ⟨1, by decide⟩ = ZPhi.zero := hθ ⟨1, by decide⟩ rfl
    simp only [evalD10, evalChar, sumFin, d10Char, Fin.last, Fin.castSucc, Fin.castAdd,
      Fin.castLE, zphi_zero_add, zphi_add_zero, zphi_mul_one, zphi_mul_zero] at h0 h1
    have hθ1 : θ ⟨1, by decide⟩ = θ ⟨0, by decide⟩ := by
      have hr := congrArg ZPhi.re h1
      have hi := congrArg ZPhi.im h1
      simp only [ZPhi.add, ZPhi.mul, ZPhi.ofInt, ZPhi.zero, Int.mul_zero, Int.add_zero,
        Int.zero_add, Int.mul_neg_one] at hr hi
      apply zphi_ext
      · rw [← Int.sub_eq_add_neg] at hr; exact (Int.sub_eq_zero.mp hr).symm
      · rw [← Int.sub_eq_add_neg] at hi; exact (Int.sub_eq_zero.mp hi).symm
    have hθ0 : θ ⟨0, by decide⟩ = ZPhi.neg (ZPhi.add (θ ⟨2, by decide⟩) (θ ⟨3, by decide⟩)) := by
      rw [hθ1] at h0
      have hsum : ZPhi.add
          (ZPhi.add (θ ⟨0, by decide⟩) (ZPhi.add (θ ⟨2, by decide⟩) (θ ⟨3, by decide⟩)))
          (ZPhi.add (θ ⟨0, by decide⟩) (ZPhi.add (θ ⟨2, by decide⟩) (θ ⟨3, by decide⟩))) =
          ZPhi.zero := by
        apply zphi_ext
        · have hr := congrArg ZPhi.re h0
          simp only [ZPhi.add, ZPhi.mul, ZPhi.ofInt, ZPhi.zero, Int.mul_zero, Int.zero_add,
            Int.add_zero, int_mul_two] at hr ⊢
          rw [← hr]; ac_rfl
        · have hi := congrArg ZPhi.im h0
          simp only [ZPhi.add, ZPhi.mul, ZPhi.ofInt, ZPhi.zero, Int.mul_zero, Int.zero_add,
            Int.add_zero, int_mul_two] at hi ⊢
          rw [← hi]; ac_rfl
      have h023 := zphi_double_eq_zero hsum
      apply zphi_ext
      · exact int_eq_neg_of_add_eq_zero_left (congrArg ZPhi.re h023)
      · exact int_eq_neg_of_add_eq_zero_left (congrArg ZPhi.im h023)
    have hθ1' : θ ⟨1, by decide⟩ = ZPhi.neg (ZPhi.add (θ ⟨2, by decide⟩) (θ ⟨3, by decide⟩)) := by
      rw [hθ1, hθ0]
    -- Let a = θ 2, b = θ 3
    generalize ha : θ ⟨2, by decide⟩ = a at hθ0 hθ1'
    generalize hb : θ ⟨3, by decide⟩ = b at hθ0 hθ1'
    funext ⟨c, hc⟩
    match c, hc with
    | 0, _ =>
      simp only [evalA5, evalD10, evalChar, indD10, i5Map, sumFin, a5Char, d10Char,
        Fin.last, Fin.castSucc, Fin.castAdd, Fin.castLE, hθ0, hθ1', ha, hb]
      apply zphi_ext <;>
        (simp [ZPhi.add, ZPhi.mul, ZPhi.neg, ZPhi.zero, ZPhi.one, ZPhi.ofInt, ZPhi.smulNat];
         exact int_d10_deg_zero _ _)
    | 1, _ =>
      simp only [evalA5, evalD10, evalChar, indD10, i5Map, sumFin, a5Char, d10Char,
        Fin.last, Fin.castSucc, Fin.castAdd, Fin.castLE, hθ0, hθ1', ha, hb]
      apply zphi_ext <;>
        (simp [ZPhi.add, ZPhi.mul, ZPhi.neg, ZPhi.zero, ZPhi.one, ZPhi.ofInt, ZPhi.smulNat];
         rw [int_d10_cls1_zero, Int.add_left_neg, Int.mul_zero])
    | 2, _ =>
      simp only [evalA5, evalChar, indD10, i5Map, sumFin, a5Char,
        Fin.last, Fin.castSucc, Fin.castAdd, Fin.castLE, hθ0, hθ1', ha, hb]
      apply zphi_ext <;>
        (simp [ZPhi.add, ZPhi.mul, ZPhi.neg, ZPhi.zero, ZPhi.one, ZPhi.ofInt];
         exact Int.add_left_neg _)
    | 3, _ =>
      simp only [evalA5, evalD10, evalChar, indD10, i5Map, sumFin, a5Char, d10Char,
        Fin.last, Fin.castSucc, Fin.castAdd, Fin.castLE, hθ0, hθ1', ha, hb]
      apply zphi_ext <;>
        (simp [ZPhi.add, ZPhi.mul, ZPhi.neg, ZPhi.sub, ZPhi.zero, ZPhi.one, ZPhi.ofInt,
           ZPhi.phi, ZPhi.phiBar];
         rw [Int.neg_add]; ac_rfl)
    | 4, _ =>
      simp only [evalA5, evalD10, evalChar, indD10, i5Map, sumFin, a5Char, d10Char,
        Fin.last, Fin.castSucc, Fin.castAdd, Fin.castLE, hθ0, hθ1', ha, hb]
      apply zphi_ext <;>
        (simp [ZPhi.add, ZPhi.mul, ZPhi.neg, ZPhi.sub, ZPhi.zero, ZPhi.one, ZPhi.ofInt,
           ZPhi.phi, ZPhi.phiBar];
         rw [Int.neg_add]; ac_rfl)
  · -- Broue perfect isometry: separation + 5-local integrality
    intro ⟨x, hx⟩ ⟨y, hy⟩
    match x, hx, y, hy with
    | 0, _, 0, _ => exact ⟨fun h => False.elim (h rfl), fun _ => ⟨⟨-3, rfl⟩, ⟨0, rfl⟩⟩⟩
    | 0, _, 1, _ => exact ⟨fun h => False.elim (h rfl), fun _ => ⟨⟨1, rfl⟩, ⟨0, rfl⟩⟩⟩
    | 0, _, 2, _ => exact ⟨fun _ => rfl, fun _ => ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩⟩
    | 0, _, 3, _ => exact ⟨fun _ => rfl, fun _ => ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩⟩
    | 1, _, 0, _ => exact ⟨fun h => False.elim (h rfl), fun _ => ⟨⟨1, rfl⟩, ⟨0, rfl⟩⟩⟩
    | 1, _, 1, _ => exact ⟨fun h => False.elim (h rfl), fun h => by
        cases h with
        | inl h5 => exact False.elim ((by decide : ¬ (5 ∣ 4)) h5)
        | inr h5 => exact False.elim ((by decide : ¬ (5 ∣ 2)) h5)⟩
    | 1, _, 2, _ => exact ⟨fun _ => rfl, fun _ => ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩⟩
    | 1, _, 3, _ => exact ⟨fun _ => rfl, fun _ => ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩⟩
    | 2, _, 0, _ => exact ⟨fun h => False.elim (h rfl), fun _ => ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩⟩
    | 2, _, 1, _ => exact ⟨fun h => False.elim (h rfl), fun h => by
        cases h with
        | inl h5 => exact False.elim ((by decide : ¬ (5 ∣ 3)) h5)
        | inr h5 => exact False.elim ((by decide : ¬ (5 ∣ 2)) h5)⟩
    | 2, _, 2, _ => exact ⟨fun _ => rfl, fun _ => ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩⟩
    | 2, _, 3, _ => exact ⟨fun _ => rfl, fun _ => ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩⟩
    | 3, _, 0, _ => exact ⟨fun _ => rfl, fun _ => ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩⟩
    | 3, _, 1, _ => exact ⟨fun _ => rfl, fun _ => ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩⟩
    | 3, _, 2, _ => exact ⟨fun h => False.elim (h rfl), fun _ => ⟨⟨1, rfl⟩, ⟨0, rfl⟩⟩⟩
    | 3, _, 3, _ => exact ⟨fun h => False.elim (h rfl), fun _ => ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩⟩
    | 4, _, 0, _ => exact ⟨fun _ => rfl, fun _ => ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩⟩
    | 4, _, 1, _ => exact ⟨fun _ => rfl, fun _ => ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩⟩
    | 4, _, 2, _ => exact ⟨fun h => False.elim (h rfl), fun _ => ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩⟩
    | 4, _, 3, _ => exact ⟨fun h => False.elim (h rfl), fun _ => ⟨⟨1, rfl⟩, ⟨0, rfl⟩⟩⟩

/-! ## Part 5: Contrast witness (no genuine-character isometry for p = 5, H = D_{10}) -/

private theorem nat_sum5_sq_eq_one {a b c d e : Nat}
    (h : a * a + b * b + c * c + d * d + e * e = 1) :
    (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0) ∨
    (a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 0 ∧ e = 0) ∨
    (a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 0 ∧ e = 0) ∨
    (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 1 ∧ e = 0) ∨
    (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 1) := by
  have hle : ∀ x y : Nat, x + y = 1 → (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) := by
    intro x y hxy
    cases x with
    | zero => exact Or.inr ⟨rfl, by simpa using hxy⟩
    | succ x' =>
      cases x' with
      | zero =>
        cases y with
        | zero => exact Or.inl ⟨rfl, rfl⟩
        | succ y' =>
          have : 1 + Nat.succ y' = Nat.succ (Nat.succ y') := Nat.add_comm 1 (Nat.succ y')
          rw [this] at hxy
          exact False.elim (Nat.noConfusion (Nat.succ.inj hxy))
      | succ x'' =>
        have hge : Nat.succ (Nat.succ x'') + y ≥ 2 :=
          Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le x''))) (Nat.le_add_right _ _)
        rw [hxy] at hge
        exact False.elim ((by decide : ¬ (2 ≤ 1)) hge)
  have hsq1 : ∀ x : Nat, x * x = 1 → x = 1 := by
    intro x hx
    cases x with
    | zero => exact False.elim (Nat.noConfusion hx)
    | succ x' =>
      cases x' with
      | zero => rfl
      | succ x'' =>
        have hge : Nat.succ (Nat.succ x'') * Nat.succ (Nat.succ x'') ≥ 4 :=
          Nat.mul_le_mul (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le x'')))
                         (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le x'')))
        rw [hx] at hge
        exact False.elim ((by decide : ¬ (4 ≤ 1)) hge)
  have hsq0 : ∀ x : Nat, x * x = 0 → x = 0 := by
    intro x hx
    cases Nat.mul_eq_zero.mp hx with
    | inl h0 => exact h0
    | inr h0 => exact h0
  have hadd0 : ∀ x y : Nat, x + y = 0 → x = 0 ∧ y = 0 := fun x y h0 =>
    Nat.add_eq_zero_iff.mp h0
  cases hle _ _ h with
  | inr he1 =>
    have ⟨h4, he⟩ := he1
    have ⟨h3, hd0⟩ := hadd0 _ _ h4
    have ⟨h2, hc0⟩ := hadd0 _ _ h3
    have ⟨ha0, hb0⟩ := hadd0 _ _ h2
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hsq0 _ ha0, hsq0 _ hb0, hsq0 _ hc0, hsq0 _ hd0, hsq1 _ he⟩)))
  | inl h41 =>
    have ⟨h4, he0⟩ := h41
    cases hle _ _ h4 with
    | inr hd1 =>
      have ⟨h3, hd⟩ := hd1
      have ⟨h2, hc0⟩ := hadd0 _ _ h3
      have ⟨ha0, hb0⟩ := hadd0 _ _ h2
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hsq0 _ ha0, hsq0 _ hb0, hsq0 _ hc0, hsq1 _ hd, hsq0 _ he0⟩)))
    | inl h31 =>
      have ⟨h3, hd0⟩ := h31
      cases hle _ _ h3 with
      | inr hc1 =>
        have ⟨h2, hc⟩ := hc1
        have ⟨ha0, hb0⟩ := hadd0 _ _ h2
        exact Or.inr (Or.inr (Or.inl ⟨hsq0 _ ha0, hsq0 _ hb0, hsq1 _ hc, hsq0 _ hd0, hsq0 _ he0⟩))
      | inl h21 =>
        have ⟨h2, hc0⟩ := h21
        cases hle _ _ h2 with
        | inr hb1 =>
          exact Or.inr (Or.inl ⟨hsq0 _ hb1.1, hsq1 _ hb1.2, hsq0 _ hc0, hsq0 _ hd0, hsq0 _ he0⟩)
        | inl ha1 =>
          exact Or.inl ⟨hsq1 _ ha1.1, hsq0 _ ha1.2, hsq0 _ hc0, hsq0 _ hd0, hsq0 _ he0⟩

private theorem genuine_norm_one_is_irred {f : Fin 5 → ZPhi}
    (hgen : IsGenuineA5Char f) (hnorm : scaledIP a5ClassSize f f = ZPhi.ofNat 60) :
    ∃ k : Fin 5, f = a5Char k := by
  rcases hgen with ⟨m, rfl⟩
  have heval : natLinComb m a5Char = evalA5 (fun j => ZPhi.ofNat (m j)) := by
    funext c
    simp only [natLinComb, evalA5, evalChar]
    apply sumFin_congr
    intro j
    exact (zphi_ofNat_mul (m j) (a5Char j c)).symm
  rw [heval, evalA5, scaledIP_evalChar a5ClassSize 60 a5Char a5_orth] at hnorm
  have hre := congrArg ZPhi.re hnorm
  simp only [sumFin, ZPhi.smulNat, ZPhi.mul, ZPhi.add, ZPhi.ofNat, ZPhi.zero,
    Fin.last, Fin.castSucc, Fin.castAdd, Fin.castLE, Int.mul_zero, Int.add_zero,
    Int.zero_add] at hre
  have hnat : m ⟨0, by decide⟩ * m ⟨0, by decide⟩ +
      m ⟨1, by decide⟩ * m ⟨1, by decide⟩ +
      m ⟨2, by decide⟩ * m ⟨2, by decide⟩ +
      m ⟨3, by decide⟩ * m ⟨3, by decide⟩ +
      m ⟨4, by decide⟩ * m ⟨4, by decide⟩ = 1 := by
    have h60 : (60 : Int) * ((m ⟨0, by decide⟩ * m ⟨0, by decide⟩ +
        m ⟨1, by decide⟩ * m ⟨1, by decide⟩ +
        m ⟨2, by decide⟩ * m ⟨2, by decide⟩ +
        m ⟨3, by decide⟩ * m ⟨3, by decide⟩ +
        m ⟨4, by decide⟩ * m ⟨4, by decide⟩ : Nat) : Int) = (60 : Int) * (1 : Int) := by
      simp only [Int.natCast_add, Int.natCast_mul]
      rw [Int.mul_one]
      exact hre
    have h1 := Int.eq_of_mul_eq_mul_left (by decide : (60 : Int) ≠ 0) h60
    exact Int.ofNat.inj h1
  have hcases := nat_sum5_sq_eq_one hnat
  have hmk : ∀ (k : Fin 5), (∀ j : Fin 5, m j = if j = k then 1 else 0) →
      natLinComb m a5Char = a5Char k := by
    intro k hk
    rw [heval]
    have hcoeff : (fun j : Fin 5 => ZPhi.ofNat (m j)) = stdBasis k := by
      funext j
      rw [hk j]
      by_cases h : j = k
      · subst h; simp [stdBasis, ZPhi.ofNat, ZPhi.one]
      · simp [h, stdBasis, ZPhi.ofNat, ZPhi.zero]
    rw [hcoeff]
    exact evalChar_stdBasis a5Char k
  rcases hcases with ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ |
    ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩
  · refine ⟨⟨0, by decide⟩, hmk ⟨0, by decide⟩ fun ⟨j, hj⟩ => ?_⟩
    match j, hj with | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3 | 4, _ => exact h4
  · refine ⟨⟨1, by decide⟩, hmk ⟨1, by decide⟩ fun ⟨j, hj⟩ => ?_⟩
    match j, hj with | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3 | 4, _ => exact h4
  · refine ⟨⟨2, by decide⟩, hmk ⟨2, by decide⟩ fun ⟨j, hj⟩ => ?_⟩
    match j, hj with | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3 | 4, _ => exact h4
  · refine ⟨⟨3, by decide⟩, hmk ⟨3, by decide⟩ fun ⟨j, hj⟩ => ?_⟩
    match j, hj with | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3 | 4, _ => exact h4
  · refine ⟨⟨4, by decide⟩, hmk ⟨4, by decide⟩ fun ⟨j, hj⟩ => ?_⟩
    match j, hj with | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3 | 4, _ => exact h4

private theorem evalA5_add (u v : Fin 5 → ZPhi) :
    evalA5 (cfAdd u v) = cfAdd (evalA5 u) (evalA5 v) := by
  funext c
  simp only [evalA5, evalChar, cfAdd]
  rw [← sumFin_add]
  apply sumFin_congr
  intro j
  exact zphi_add_mul _ _ _

private theorem evalA5_smul (a : ZPhi) (u : Fin 5 → ZPhi) :
    evalA5 (cfSmul a u) = cfSmul a (evalA5 u) := by
  funext c
  simp only [evalA5, evalChar, cfSmul]
  rw [← sumFin_mul_left]
  apply sumFin_congr
  intro j
  exact zphi_mul_assoc _ _ _

private theorem prove_a5_p5_no_positive : A5_P5_NoPositiveIsometry := by
  rintro ⟨g, ⟨hgAdd, hgSmul⟩, hgIso, hgGen, hgInd⟩
  -- Each g(stdBasis i) is an irreducible character a5Char (k i)
  have hirr : ∀ i : Fin 4, ∃ k : Fin 5, evalA5 (g (stdBasis i)) = a5Char k := by
    intro i
    apply genuine_norm_one_is_irred (hgGen i)
    rw [hgIso (stdBasis i) (stdBasis i), evalD10, evalChar_stdBasis, d10_orth i i]
    simp only [if_true]
    rfl
  rcases hirr ⟨0, by decide⟩ with ⟨k0, hk0⟩
  rcases hirr ⟨1, by decide⟩ with ⟨k1, hk1⟩
  rcases hirr ⟨2, by decide⟩ with ⟨k2, hk2⟩
  rcases hirr ⟨3, by decide⟩ with ⟨k3, hk3⟩
  -- Distinctness of k0, k1, k2, k3 by orthogonality
  have hne : ∀ {i j : Fin 4} {ki kj : Fin 5},
      i ≠ j → evalA5 (g (stdBasis i)) = a5Char ki →
      evalA5 (g (stdBasis j)) = a5Char kj → ki ≠ kj := by
    intro i j ki kj hij hki hkj heq
    subst heq
    have h60 : scaledIP a5ClassSize (a5Char ki) (a5Char ki) = ZPhi.ofNat 60 := by
      rw [a5_orth]; simp
    have h0 : scaledIP a5ClassSize (evalA5 (g (stdBasis i))) (evalA5 (g (stdBasis j))) = ZPhi.zero := by
      rw [hgIso (stdBasis i) (stdBasis j), evalD10, evalD10, evalChar_stdBasis,
          evalChar_stdBasis, d10_orth i j]
      simp [hij, ZPhi.smulNat, ZPhi.zero]
    rw [hki, hkj] at h0
    rw [h0] at h60
    exact (by decide : ZPhi.zero ≠ ZPhi.ofNat 60) h60
  have h01 : k0 ≠ k1 := hne (by decide) hk0 hk1
  have h02 : k0 ≠ k2 := hne (by decide) hk0 hk2
  have h03 : k0 ≠ k3 := hne (by decide) hk0 hk3
  have h12 : k1 ≠ k2 := hne (by decide) hk1 hk2
  have h13 : k1 ≠ k3 := hne (by decide) hk1 hk3
  have h23 : k2 ≠ k3 := hne (by decide) hk2 hk3
  -- Test vectors θ1 = e0 + e1 - e2 and θ2 = e0 + e1 - e3 in cf(D_{10})^0
  let θ1 : Fin 4 → ZPhi := cfAdd (cfAdd (stdBasis ⟨0, by decide⟩) (stdBasis ⟨1, by decide⟩))
    (cfSmul (ZPhi.ofInt (-1)) (stdBasis ⟨2, by decide⟩))
  let θ2 : Fin 4 → ZPhi := cfAdd (cfAdd (stdBasis ⟨0, by decide⟩) (stdBasis ⟨1, by decide⟩))
    (cfSmul (ZPhi.ofInt (-1)) (stdBasis ⟨3, by decide⟩))
  have hθ1_reg : VanishesOnPReg d10Space5 (evalD10 θ1) := by
    intro ⟨c, hc⟩ hreg
    match c, hc, hreg with
    | 0, _, _ => rfl
    | 1, _, _ => rfl
    | 2, _, h | 3, _, h => exact False.elim (Bool.noConfusion h)
  have hθ2_reg : VanishesOnPReg d10Space5 (evalD10 θ2) := by
    intro ⟨c, hc⟩ hreg
    match c, hc, hreg with
    | 0, _, _ => rfl
    | 1, _, _ => rfl
    | 2, _, h | 3, _, h => exact False.elim (Bool.noConfusion h)
  have hdeg1 : (a5Char k0 ⟨0, by decide⟩).re + (a5Char k1 ⟨0, by decide⟩).re =
      (a5Char k2 ⟨0, by decide⟩).re := by
    have hval := congrArg (fun f => (f ⟨0, by decide⟩).re) (hgInd θ1 hθ1_reg)
    have hzero : (indD10 (evalD10 θ1) ⟨0, by decide⟩).re = 0 := rfl
    rw [hzero] at hval
    have hlin : evalA5 (g θ1) = cfAdd (cfAdd (a5Char k0) (a5Char k1))
        (cfSmul (ZPhi.ofInt (-1)) (a5Char k2)) := by
      simp only [θ1, hgAdd, hgSmul, evalA5_add, evalA5_smul, hk0, hk1, hk2]
    rw [hlin] at hval
    change ((a5Char k0 ⟨0, by decide⟩).re + (a5Char k1 ⟨0, by decide⟩).re) +
      ((-1) * (a5Char k2 ⟨0, by decide⟩).re + 0 * (a5Char k2 ⟨0, by decide⟩).im) = 0 at hval
    rw [Int.zero_mul, Int.add_zero, Int.neg_one_mul, ← Int.sub_eq_add_neg] at hval
    exact Int.sub_eq_zero.mp hval
  have hdeg2 : (a5Char k0 ⟨0, by decide⟩).re + (a5Char k1 ⟨0, by decide⟩).re =
      (a5Char k3 ⟨0, by decide⟩).re := by
    have hval := congrArg (fun f => (f ⟨0, by decide⟩).re) (hgInd θ2 hθ2_reg)
    have hzero : (indD10 (evalD10 θ2) ⟨0, by decide⟩).re = 0 := rfl
    rw [hzero] at hval
    have hlin : evalA5 (g θ2) = cfAdd (cfAdd (a5Char k0) (a5Char k1))
        (cfSmul (ZPhi.ofInt (-1)) (a5Char k3)) := by
      simp only [θ2, hgAdd, hgSmul, evalA5_add, evalA5_smul, hk0, hk1, hk3]
    rw [hlin] at hval
    change ((a5Char k0 ⟨0, by decide⟩).re + (a5Char k1 ⟨0, by decide⟩).re) +
      ((-1) * (a5Char k3 ⟨0, by decide⟩).re + 0 * (a5Char k3 ⟨0, by decide⟩).im) = 0 at hval
    rw [Int.zero_mul, Int.add_zero, Int.neg_one_mul, ← Int.sub_eq_add_neg] at hval
    exact Int.sub_eq_zero.mp hval
  -- So deg(k2) = deg(k3) with k2 != k3, forcing {k2, k3} = {1, 2} (deg 3),
  -- leaving k0, k1 in {0, 3, 4} (degs 1, 4, 5), none of which pair to sum to 3.
  have hdeg23 : (a5Char k2 ⟨0, by decide⟩).re = (a5Char k3 ⟨0, by decide⟩).re :=
    hdeg1.symm.trans hdeg2
  rcases k2 with ⟨v2, hv2⟩
  rcases k3 with ⟨v3, hv3⟩
  have hv23_cases : (v2 = 1 ∧ v3 = 2) ∨ (v2 = 2 ∧ v3 = 1) := by
    match v2, hv2, v3, hv3 with
    | 1, _, 2, _ => exact Or.inl ⟨rfl, rfl⟩
    | 2, _, 1, _ => exact Or.inr ⟨rfl, rfl⟩
    | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ | 4, _, 4, _ =>
      exact False.elim (h23 rfl)
    | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _
    | 1, _, 0, _ | 1, _, 3, _ | 1, _, 4, _
    | 2, _, 0, _ | 2, _, 3, _ | 2, _, 4, _
    | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 4, _
    | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ =>
      dsimp [a5Char, ZPhi.ofInt, ZPhi.one] at hdeg23; exact False.elim (by revert hdeg23; decide)
  have hsum3 : (a5Char k0 ⟨0, by decide⟩).re + (a5Char k1 ⟨0, by decide⟩).re = 3 := by
    cases hv23_cases with
    | inl h => rcases h with ⟨rfl, rfl⟩; exact hdeg1
    | inr h => rcases h with ⟨rfl, rfl⟩; exact hdeg1
  rcases k0 with ⟨v0, hv0⟩
  rcases k1 with ⟨v1, hv1⟩
  have hk0_ne12 : v0 ≠ 1 ∧ v0 ≠ 2 := by
    cases hv23_cases with
    | inl h =>
      rcases h with ⟨rfl, rfl⟩
      exact ⟨fun heq => h02 (Fin.ext heq), fun heq => h03 (Fin.ext heq)⟩
    | inr h =>
      rcases h with ⟨rfl, rfl⟩
      exact ⟨fun heq => h03 (Fin.ext heq), fun heq => h02 (Fin.ext heq)⟩
  have hk1_ne12 : v1 ≠ 1 ∧ v1 ≠ 2 := by
    cases hv23_cases with
    | inl h =>
      rcases h with ⟨rfl, rfl⟩
      exact ⟨fun heq => h12 (Fin.ext heq), fun heq => h13 (Fin.ext heq)⟩
    | inr h =>
      rcases h with ⟨rfl, rfl⟩
      exact ⟨fun heq => h13 (Fin.ext heq), fun heq => h12 (Fin.ext heq)⟩
  match v0, hv0, v1, hv1 with
  | 1, _, _, _ => exact hk0_ne12.1 rfl
  | 2, _, _, _ => exact hk0_ne12.2 rfl
  | 0, _, 1, _ | 3, _, 1, _ | 4, _, 1, _ => exact hk1_ne12.1 rfl
  | 0, _, 2, _ | 3, _, 2, _ | 4, _, 2, _ => exact hk1_ne12.2 rfl
  | 0, _, 0, _ | 3, _, 3, _ | 4, _, 4, _ => exact h01 rfl
  | 0, _, 3, _ | 0, _, 4, _
  | 3, _, 0, _ | 3, _, 4, _
  | 4, _, 0, _ | 4, _, 3, _ => dsimp [a5Char, ZPhi.ofInt, ZPhi.one] at hsum3; exact False.elim (by revert hsum3; decide)

end OMA.P_mo_504364

theorem OMA.solution : type_of% @OMA.S_mo_504364.main :=
  ⟨OMA.P_mo_504364.prove_character_table_laws,
   OMA.P_mo_504364.prove_green_isometry_extends_induction,
   OMA.P_mo_504364.prove_a5_p3_positive,
   OMA.P_mo_504364.prove_a5_p5_signed,
   OMA.P_mo_504364.prove_a5_p5_no_positive⟩
