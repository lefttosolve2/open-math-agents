import OMAStatements.S_mo_378897

/-!
# Proof of MathOverflow 378897: Push forward of Chern character and index theorem
-/

namespace OMA.P_mo_378897

open OMA.S_mo_378897

/-! ### Section 1: Elementary `AbGrp`, `RingData`, `negPow`, `natMul`, and `finSum` lemmas -/

private theorem g_add_zero {A : Type} (g : AbGrp A) (x : A) : g.add x g.zero = x := by
  rw [g.add_comm, g.zero_add]

private theorem g_neg_add {A : Type} (g : AbGrp A) (x : A) : g.add (g.neg x) x = g.zero := by
  rw [g.add_comm, g.add_neg]

private theorem g_add_left_cancel {A : Type} (g : AbGrp A) (a b c : A)
    (h : g.add a b = g.add a c) : b = c := by
  have h1 := congrArg (fun x => g.add (g.neg a) x) h
  rw [← g.add_assoc, ← g.add_assoc, g_neg_add, g.zero_add, g.zero_add] at h1
  exact h1

private theorem g_neg_zero {A : Type} (g : AbGrp A) : g.neg g.zero = g.zero := by
  apply g_add_left_cancel g g.zero
  rw [g.add_neg, g.zero_add]

private theorem g_neg_add_distrib {A : Type} (g : AbGrp A) (x y : A) :
    g.neg (g.add x y) = g.add (g.neg x) (g.neg y) := by
  apply g_add_left_cancel g (g.add x y)
  rw [g.add_neg, g.add_assoc, ← g.add_assoc y (g.neg x) (g.neg y),
      g.add_comm y (g.neg x), g.add_assoc (g.neg x) y (g.neg y),
      g.add_neg, g_add_zero, g.add_neg]

private theorem r_add_zero {A : Type} (R : RingData A) (x : A) : R.add x R.zero = x := by
  rw [R.add_comm, R.zero_add]

private theorem r_neg_add {A : Type} (R : RingData A) (x : A) : R.add (R.neg x) x = R.zero := by
  rw [R.add_comm, R.add_neg]

private theorem r_add_left_cancel {A : Type} (R : RingData A) (a b c : A)
    (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (fun x => R.add (R.neg a) x) h
  rw [← R.add_assoc, ← R.add_assoc, r_neg_add, R.zero_add, R.zero_add] at h1
  exact h1

private theorem r_neg_zero {A : Type} (R : RingData A) : R.neg R.zero = R.zero := by
  apply r_add_left_cancel R R.zero
  rw [R.add_neg, R.zero_add]

private theorem r_neg_neg {A : Type} (R : RingData A) (x : A) : R.neg (R.neg x) = x := by
  apply r_add_left_cancel R (R.neg x)
  rw [R.add_neg, r_neg_add]

private theorem r_neg_add_distrib {A : Type} (R : RingData A) (x y : A) :
    R.neg (R.add x y) = R.add (R.neg x) (R.neg y) := by
  apply r_add_left_cancel R (R.add x y)
  rw [R.add_neg, R.add_assoc, ← R.add_assoc y (R.neg x) (R.neg y),
      R.add_comm y (R.neg x), R.add_assoc (R.neg x) y (R.neg y),
      R.add_neg, r_add_zero, R.add_neg]

private theorem r_zero_mul {A : Type} (R : RingData A) (x : A) : R.mul R.zero x = R.zero := by
  apply r_add_left_cancel R (R.mul R.zero x)
  rw [← R.right_distrib, R.zero_add, r_add_zero]

private theorem r_mul_zero {A : Type} (R : RingData A) (x : A) : R.mul x R.zero = R.zero := by
  apply r_add_left_cancel R (R.mul x R.zero)
  rw [← R.left_distrib, R.zero_add, r_add_zero]

private theorem r_neg_mul {A : Type} (R : RingData A) (x y : A) :
    R.mul (R.neg x) y = R.neg (R.mul x y) := by
  apply r_add_left_cancel R (R.mul x y)
  rw [← R.right_distrib, R.add_neg, r_zero_mul, R.add_neg]

private theorem r_mul_neg {A : Type} (R : RingData A) (x y : A) :
    R.mul x (R.neg y) = R.neg (R.mul x y) := by
  apply r_add_left_cancel R (R.mul x y)
  rw [← R.left_distrib, R.add_neg, r_mul_zero, R.add_neg]

private theorem rSub_zero {A : Type} (R : RingData A) (x : A) : rSub R x R.zero = x := by
  dsimp [rSub]; rw [r_neg_zero, r_add_zero]

private theorem zero_rSub {A : Type} (R : RingData A) (x : A) : rSub R R.zero x = R.neg x := by
  dsimp [rSub]; rw [R.zero_add]

private theorem rSub_self {A : Type} (R : RingData A) (x : A) : rSub R x x = R.zero :=
  R.add_neg x

private theorem negPow_zero {A : Type} (R : RingData A) (x : A) : negPow R 0 x = x := rfl

private theorem negPow_succ {A : Type} (R : RingData A) (n : Nat) (x : A) :
    negPow R (n + 1) x = R.neg (negPow R n x) := by
  dsimp [negPow]
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    rw [if_pos h, if_neg h1]
  · have h1 : (n + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h1, r_neg_neg]

private theorem negPow_mod_eq {A : Type} (R : RingData A) {m n : Nat} (h : m % 2 = n % 2) (x : A) :
    negPow R m x = negPow R n x := by
  dsimp [negPow]; rw [h]

private theorem negPow_add {A : Type} (R : RingData A) (m n : Nat) (x : A) :
    negPow R (m + n) x = negPow R m (negPow R n x) := by
  induction m with
  | zero => simp only [Nat.zero_add, negPow_zero]
  | succ m ih =>
    rw [Nat.succ_add, negPow_succ, negPow_succ, ih]

private theorem negPow_neg {A : Type} (R : RingData A) (n : Nat) (x : A) :
    negPow R n (R.neg x) = R.neg (negPow R n x) := by
  dsimp [negPow]
  split <;> rfl

private theorem negPow_zero_val {A : Type} (R : RingData A) (n : Nat) :
    negPow R n R.zero = R.zero := by
  dsimp [negPow]
  split
  · rfl
  · exact r_neg_zero R

private theorem negPow_add_distrib {A : Type} (R : RingData A) (n : Nat) (x y : A) :
    negPow R n (R.add x y) = R.add (negPow R n x) (negPow R n y) := by
  dsimp [negPow]
  split
  · rfl
  · exact r_neg_add_distrib R x y

private theorem negPow_mul_left {A : Type} (R : RingData A) (n : Nat) (x y : A) :
    R.mul (negPow R n x) y = negPow R n (R.mul x y) := by
  dsimp [negPow]
  split
  · rfl
  · exact r_neg_mul R x y

private theorem negPow_mul_right {A : Type} (R : RingData A) (n : Nat) (x y : A) :
    R.mul x (negPow R n y) = negPow R n (R.mul x y) := by
  dsimp [negPow]
  split
  · rfl
  · exact r_mul_neg R x y

private theorem natMul_add {A : Type} (R : RingData A) (m n : Nat) (x : A) :
    natMul R (m + n) x = R.add (natMul R m x) (natMul R n x) := by
  induction m with
  | zero => simp only [Nat.zero_add, natMul, R.zero_add]
  | succ m ih =>
    rw [Nat.succ_add, natMul, natMul, ih, R.add_assoc]

private theorem natMul_mul {A : Type} (R : RingData A) (m n : Nat) (x : A) :
    natMul R (m * n) x = natMul R m (natMul R n x) := by
  induction m with
  | zero => simp only [Nat.zero_mul, natMul]
  | succ m ih =>
    rw [Nat.succ_mul, Nat.add_comm, natMul_add, natMul, ih]

private theorem natMul_add_distrib {A : Type} (R : RingData A) (n : Nat) (x y : A) :
    natMul R n (R.add x y) = R.add (natMul R n x) (natMul R n y) := by
  induction n with
  | zero => simp only [natMul, R.zero_add]
  | succ n ih =>
    dsimp [natMul]
    rw [ih]
    have : Std.Associative R.add := ⟨R.add_assoc⟩
    have : Std.Commutative R.add := ⟨R.add_comm⟩
    ac_rfl

private theorem natMul_neg {A : Type} (R : RingData A) (n : Nat) (x : A) :
    natMul R n (R.neg x) = R.neg (natMul R n x) := by
  induction n with
  | zero => exact (r_neg_zero R).symm
  | succ n ih =>
    dsimp [natMul]
    rw [ih, r_neg_add_distrib]

private theorem natMul_negPow {A : Type} (R : RingData A) (k n : Nat) (x : A) :
    negPow R k (natMul R n x) = natMul R n (negPow R k x) := by
  dsimp [negPow]
  split
  · rfl
  · exact (natMul_neg R n x).symm

private theorem mul_natMul {A : Type} (R : RingData A) (n : Nat) (x y : A) :
    R.mul x (natMul R n y) = natMul R n (R.mul x y) := by
  induction n with
  | zero => exact r_mul_zero R x
  | succ n ih =>
    dsimp [natMul]
    rw [R.left_distrib, ih]

private theorem finSum_congr {A : Type} (R : RingData A) {n : Nat} {f g : Fin n → A}
    (h : ∀ i, f i = g i) : finSum R f = finSum R g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [finSum]
    rw [h 0, ih (fun i => h i.succ)]

private theorem finSum_zero {A : Type} (R : RingData A) (n : Nat) :
    finSum R (fun _ : Fin n => R.zero) = R.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [finSum]
    rw [R.zero_add, ih]

private theorem finSum_add {A : Type} (R : RingData A) {n : Nat} (f g : Fin n → A) :
    finSum R (fun i => R.add (f i) (g i)) = R.add (finSum R f) (finSum R g) := by
  induction n with
  | zero => exact (R.zero_add R.zero).symm
  | succ n ih =>
    dsimp [finSum]
    rw [ih]
    have : Std.Associative R.add := ⟨R.add_assoc⟩
    have : Std.Commutative R.add := ⟨R.add_comm⟩
    ac_rfl

private theorem finSum_neg {A : Type} (R : RingData A) {n : Nat} (f : Fin n → A) :
    finSum R (fun i => R.neg (f i)) = R.neg (finSum R f) := by
  induction n with
  | zero => exact (r_neg_zero R).symm
  | succ n ih =>
    dsimp [finSum]
    rw [ih, r_neg_add_distrib]

private theorem finSum_negPow {A : Type} (R : RingData A) {n : Nat} (k : Nat) (f : Fin n → A) :
    finSum R (fun i => negPow R k (f i)) = negPow R k (finSum R f) := by
  dsimp [negPow]
  split
  · rfl
  · exact finSum_neg R f

private theorem finSum_natMul {A : Type} (R : RingData A) {n : Nat} (k : Nat) (f : Fin n → A) :
    finSum R (fun i => natMul R k (f i)) = natMul R k (finSum R f) := by
  induction n with
  | zero =>
    induction k with
    | zero => rfl
    | succ k ihk => dsimp [finSum, natMul]; rw [R.zero_add]; exact ihk
  | succ n ih =>
    dsimp [finSum]
    rw [ih, natMul_add_distrib]

private theorem finSum_const {A : Type} (R : RingData A) (n : Nat) (x : A) :
    finSum R (fun _ : Fin n => x) = natMul R n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [finSum, natMul]
    rw [ih]

private theorem finSum_comm {A : Type} (R : RingData A) {m n : Nat} (f : Fin m → Fin n → A) :
    finSum R (fun i => finSum R (fun j => f i j)) =
      finSum R (fun j => finSum R (fun i => f i j)) := by
  induction m with
  | zero =>
    dsimp [finSum]
    exact (finSum_zero R n).symm
  | succ m ih =>
    dsimp [finSum]
    rw [ih, ← finSum_add]

private theorem finSum_swapAdj {A : Type} (R : RingData A) {n : Nat} (p : Fin n)
    (f : Fin (n + 1) → A) :
    finSum R (fun i => f (swapAdj p (fun j => j) i)) = finSum R f := by
  induction n with
  | zero => exact Fin.elim0 p
  | succ n ih =>
    cases p with | mk pv hpv =>
    cases pv with
    | zero =>
      dsimp [finSum]
      have h0 : swapAdj (0 : Fin (n + 1)) (fun j : Fin (n + 2) => j) 0 = 1 := rfl
      have h1 : swapAdj (0 : Fin (n + 1)) (fun j : Fin (n + 2) => j) 1 = 0 := rfl
      rw [h0, h1]
      have hrest : finSum R (fun i : Fin n => f (swapAdj (0 : Fin (n + 1)) (fun j => j) i.succ.succ)) =
          finSum R (fun i : Fin n => f i.succ.succ) := by
        apply finSum_congr; intro i; rfl
      rw [hrest, ← R.add_assoc, R.add_comm (f 1) (f 0), R.add_assoc]
    | succ pv' =>
      change R.add (f (swapAdj ⟨pv' + 1, hpv⟩ (fun j => j) 0))
          (finSum R (fun i : Fin (n + 1) => f (swapAdj ⟨pv' + 1, hpv⟩ (fun j => j) i.succ))) =
        R.add (f 0) (finSum R (fun i : Fin (n + 1) => f i.succ))
      have h0 : swapAdj ⟨pv' + 1, hpv⟩ (fun j : Fin (n + 2) => j) 0 = 0 := rfl
      rw [h0]
      congr 1
      have hsub : (fun i : Fin (n + 1) => f (swapAdj ⟨pv' + 1, hpv⟩ (fun j => j) i.succ)) =
          (fun i : Fin (n + 1) => f (Fin.succ (swapAdj ⟨pv', Nat.lt_of_succ_lt_succ hpv⟩ (fun j => j) i))) := by
        funext i
        dsimp [swapAdj, Fin.succ]
        by_cases h1 : i.1 = pv'
        · have h1' : i.1 + 1 = pv' + 1 := by omega
          rw [if_pos h1', if_pos h1]
        · have h1' : ¬ (i.1 + 1 = pv' + 1) := by omega
          rw [if_neg h1', if_neg h1]
          by_cases h2 : i.1 = pv' + 1
          · have h2' : i.1 + 1 = pv' + 1 + 1 := by omega
            rw [if_pos h2', if_pos h2]
          · have h2' : ¬ (i.1 + 1 = pv' + 1 + 1) := by omega
            rw [if_neg h2', if_neg h2]
      rw [hsub]
      exact ih ⟨pv', Nat.lt_of_succ_lt_succ hpv⟩ (fun i => f i.succ)

private theorem finSum_even_odd {A : Type} (R : RingData A) {k : Nat} (f : Fin (2 * k) → A) :
    finSum R f =
      R.add
        (finSum R (fun i : Fin k => f ⟨2 * i.1, by omega⟩))
        (finSum R (fun i : Fin k => f ⟨2 * i.1 + 1, by omega⟩)) := by
  induction k with
  | zero => exact (R.zero_add R.zero).symm
  | succ k ih =>
    change R.add (f 0) (R.add (f 1) (finSum R (fun i : Fin (2 * k) => f i.succ.succ))) =
      R.add
        (R.add (f 0) (finSum R (fun i : Fin k => f ⟨2 * (i.1 + 1), by omega⟩)))
        (R.add (f 1) (finSum R (fun i : Fin k => f ⟨2 * (i.1 + 1) + 1, by omega⟩)))
    have hstep := ih (fun t : Fin (2 * k) => f ⟨t.1 + 2, by omega⟩)
    have heq : finSum R (fun i : Fin (2 * k) => f i.succ.succ) =
        finSum R (fun t : Fin (2 * k) => f ⟨t.1 + 2, by omega⟩) := by
      apply finSum_congr; intro t; rfl
    rw [heq, hstep]
    have hE : finSum R (fun i : Fin k => f ⟨2 * i.1 + 2, by omega⟩) =
        finSum R (fun i : Fin k => f ⟨2 * (i.1 + 1), by omega⟩) := by
      apply finSum_congr; intro i; rfl
    have hO : finSum R (fun i : Fin k => f ⟨2 * i.1 + 1 + 2, by omega⟩) =
        finSum R (fun i : Fin k => f ⟨2 * (i.1 + 1) + 1, by omega⟩) := by
      apply finSum_congr; intro i; rfl
    rw [hE, hO]
    have : Std.Associative R.add := ⟨R.add_assoc⟩
    have : Std.Commutative R.add := ⟨R.add_comm⟩
    ac_rfl

private theorem finSum_single_update {A : Type} (R : RingData A) {n : Nat}
    (f : Fin n → A) (idx : Fin n) (val : A) :
    R.add (finSum R (fun i => if i = idx then val else f i)) (f idx) =
      R.add (finSum R f) val := by
  induction n with
  | zero => exact Fin.elim0 idx
  | succ n ih =>
    cases idx with | mk iv hiv =>
    cases iv with
    | zero =>
      have hzero : (⟨0, hiv⟩ : Fin (n + 1)) = 0 := rfl
      rw [hzero]
      dsimp [finSum]
      have hrest : finSum R (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then val else f i.succ) =
          finSum R (fun i : Fin n => f i.succ) := by
        apply finSum_congr
        intro i
        have hne : i.succ ≠ 0 := by
          intro h; have := congrArg Fin.val h; dsimp [Fin.succ] at this; omega
        rw [if_neg hne]
      rw [hrest]
      have : Std.Associative R.add := ⟨R.add_assoc⟩
      have : Std.Commutative R.add := ⟨R.add_comm⟩
      ac_rfl
    | succ iv' =>
      dsimp [finSum]
      have hsub : finSum R (fun i : Fin n => if i.succ = ⟨iv' + 1, hiv⟩ then val else f i.succ) =
          finSum R (fun i : Fin n => if i = ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ then val else f i.succ) := by
        apply finSum_congr
        intro i
        have hiff : (i.succ = ⟨iv' + 1, hiv⟩) ↔ (i = ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩) := by
          constructor
          · intro h; apply Fin.ext; have := congrArg Fin.val h; dsimp [Fin.succ] at this; dsimp; omega
          · intro h; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; dsimp [Fin.succ]; omega
        by_cases h : i = ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩
        · rw [if_pos (hiff.mpr h), if_pos h]
        · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
      have hidx : (⟨iv' + 1, hiv⟩ : Fin (n + 1)) = (⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ : Fin n).succ := rfl
      rw [hsub, R.add_assoc, hidx, ih (fun i => f i.succ) ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩, ← R.add_assoc]

private theorem finSum2_swap_entries {A : Type} (R : RingData A) {n : Nat}
    (f : Fin n → Fin n → A) (p q : Fin n) (hpq : p ≠ q) :
    finSum R (fun a => finSum R (fun b =>
      if a = p ∧ b = q then f q p
      else if a = q ∧ b = p then f p q
      else f a b)) =
    finSum R (fun a => finSum R (fun b => f a b)) := by
  let g1 : Fin n → Fin n → A := fun a b =>
    if a = p ∧ b = q then f q p else f a b
  let g2 : Fin n → Fin n → A := fun a b =>
    if a = q ∧ b = p then f p q else g1 a b
  have hfg2 : (fun a b =>
      if a = p ∧ b = q then f q p
      else if a = q ∧ b = p then f p q
      else f a b) = g2 := by
    funext a b
    dsimp [g2, g1]
    by_cases h1 : a = p ∧ b = q
    · have h2 : ¬ (a = q ∧ b = p) := fun h => hpq (h1.1.symm.trans h.1)
      rw [if_pos h1, if_neg h2, if_pos h1]
    · rw [if_neg h1]
      by_cases h2 : a = q ∧ b = p
      · rw [if_pos h2, if_pos h2]
      · rw [if_neg h2, if_neg h2, if_neg h1]
  have hfg2_sum : finSum R (fun a => finSum R (fun b =>
      if a = p ∧ b = q then f q p else if a = q ∧ b = p then f p q else f a b)) =
      finSum R (fun a => finSum R (fun b => g2 a b)) := by
    apply finSum_congr; intro a; apply finSum_congr; intro b
    exact congrFun (congrFun hfg2 a) b
  rw [hfg2_sum]
  have step1 : R.add (finSum R (fun a => finSum R (fun b => g1 a b))) (f p q) =
      R.add (finSum R (fun a => finSum R (fun b => f a b))) (f q p) := by
    have hrow : ∀ a : Fin n, finSum R (fun b => g1 a b) =
        if a = p then finSum R (fun b => if b = q then f q p else f p b)
        else finSum R (fun b => f a b) := by
      intro a
      by_cases ha : a = p
      · subst ha
        rw [if_pos rfl]
        apply finSum_congr; intro b; dsimp [g1]
        by_cases hb : b = q
        · rw [if_pos ⟨rfl, hb⟩, if_pos hb]
        · rw [if_neg (fun h => hb h.2), if_neg hb]
      · rw [if_neg ha]
        apply finSum_congr; intro b; dsimp [g1]
        rw [if_neg (fun h => ha h.1)]
    have hsum1 := finSum_single_update R (fun a => finSum R (fun b => f a b)) p
      (finSum R (fun b => if b = q then f q p else f p b))
    have hsum2 := finSum_single_update R (fun b => f p b) q (f q p)
    rw [finSum_congr R hrow]
    apply r_add_left_cancel R (finSum R (fun b => f p b))
    have : Std.Associative R.add := ⟨R.add_assoc⟩
    have : Std.Commutative R.add := ⟨R.add_comm⟩
    have hA : R.add (finSum R (fun b => f p b))
        (R.add (finSum R (fun a => if a = p then finSum R (fun b => if b = q then f q p else f p b) else finSum R (fun b => f a b))) (f p q)) =
        R.add (R.add (finSum R (fun a => if a = p then finSum R (fun b => if b = q then f q p else f p b) else finSum R (fun b => f a b))) (finSum R (fun b => f p b))) (f p q) := by ac_rfl
    rw [hA, hsum1]
    have hB : R.add (R.add (finSum R (fun a => finSum R (fun b => f a b)))
        (finSum R (fun b => if b = q then f q p else f p b))) (f p q) =
        R.add (finSum R (fun a => finSum R (fun b => f a b)))
          (R.add (finSum R (fun b => if b = q then f q p else f p b)) (f p q)) := by ac_rfl
    rw [hB, hsum2]
    ac_rfl
  have step2 : R.add (finSum R (fun a => finSum R (fun b => g2 a b))) (f q p) =
      R.add (finSum R (fun a => finSum R (fun b => g1 a b))) (f p q) := by
    have hgp : g1 q p = f q p := by
      dsimp [g1]; rw [if_neg (fun h => hpq h.1.symm)]
    have hrow : ∀ a : Fin n, finSum R (fun b => g2 a b) =
        if a = q then finSum R (fun b => if b = p then f p q else g1 q b)
        else finSum R (fun b => g1 a b) := by
      intro a
      by_cases ha : a = q
      · subst ha
        rw [if_pos rfl]
        apply finSum_congr; intro b; dsimp [g2]
        by_cases hb : b = p
        · rw [if_pos ⟨rfl, hb⟩, if_pos hb]
        · rw [if_neg (fun h => hb h.2), if_neg hb]
      · rw [if_neg ha]
        apply finSum_congr; intro b; dsimp [g2]
        rw [if_neg (fun h => ha h.1)]
    have hsum1 := finSum_single_update R (fun a => finSum R (fun b => g1 a b)) q
      (finSum R (fun b => if b = p then f p q else g1 q b))
    have hsum2 := finSum_single_update R (fun b => g1 q b) p (f p q)
    rw [hgp] at hsum2
    rw [finSum_congr R hrow]
    apply r_add_left_cancel R (finSum R (fun b => g1 q b))
    have : Std.Associative R.add := ⟨R.add_assoc⟩
    have : Std.Commutative R.add := ⟨R.add_comm⟩
    have hA : R.add (finSum R (fun b => g1 q b))
        (R.add (finSum R (fun a => if a = q then finSum R (fun b => if b = p then f p q else g1 q b) else finSum R (fun b => g1 a b))) (f q p)) =
        R.add (R.add (finSum R (fun a => if a = q then finSum R (fun b => if b = p then f p q else g1 q b) else finSum R (fun b => g1 a b))) (finSum R (fun b => g1 q b))) (f q p) := by ac_rfl
    rw [hA, hsum1]
    have hB : R.add (R.add (finSum R (fun a => finSum R (fun b => g1 a b)))
        (finSum R (fun b => if b = p then f p q else g1 q b))) (f q p) =
        R.add (finSum R (fun a => finSum R (fun b => g1 a b)))
          (R.add (finSum R (fun b => if b = p then f p q else g1 q b)) (f q p)) := by ac_rfl
    rw [hB, hsum2]
    ac_rfl
  apply r_add_left_cancel R (f q p)
  rw [R.add_comm (f q p), step2, step1, R.add_comm]

/-! ### Section 2: Part 1 — Canonical `(1,1)`-form bijection and universal curvature -/

private theorem biAdd_zero_left {A U V : Type} (R : RingData A) (gU : AbGrp U) (gV : AbGrp V)
    (β : U → V → A) (hβ : IsBiAdditive R gU gV β) (v : V) : β gU.zero v = R.zero := by
  apply r_add_left_cancel R (β gU.zero v)
  rw [← hβ.1 gU.zero gU.zero v, gU.zero_add, r_add_zero]

private theorem biAdd_zero_right {A U V : Type} (R : RingData A) (gU : AbGrp U) (gV : AbGrp V)
    (β : U → V → A) (hβ : IsBiAdditive R gU gV β) (a : U) : β a gV.zero = R.zero := by
  apply r_add_left_cancel R (β a gV.zero)
  rw [← hβ.2 a gV.zero gV.zero, gV.zero_add, r_add_zero]

private theorem part1a :
    ∀ (A U V : Type) (R : RingData A) (gU : AbGrp U) (gV : AbGrp V),
      (∀ β : U → V → A, IsBiAdditive R gU gV β →
        IsPure11Form R gU gV (fromPairing R β) ∧
        (∀ a : U, ∀ v : V, fromPairing R β (a, gV.zero) (gU.zero, v) = β a v) ∧
        (∀ a : U, ∀ v : V, fromPairing R β (gU.zero, v) (a, gV.zero) = R.neg (β a v))) ∧
      (∀ ω : (U × V) → (U × V) → A, IsPure11Form R gU gV ω →
        IsBiAdditive R gU gV (fun a v => ω (a, gV.zero) (gU.zero, v)) ∧
        (∀ x y : U × V, ω x y = fromPairing R (fun a v => ω (a, gV.zero) (gU.zero, v)) x y)) := by
  intro A U V R gU gV
  constructor
  · intro β hβ
    have hzL := biAdd_zero_left R gU gV β hβ
    have hzR := biAdd_zero_right R gU gV β hβ
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro x y
      dsimp [fromPairing, rSub]
      rw [r_neg_add_distrib, r_neg_neg, R.add_comm]
    · intro a1 a2 v1 v2 y
      dsimp [fromPairing, rSub]
      rw [hβ.1 a1 a2 y.2, hβ.2 y.1 v1 v2, r_neg_add_distrib]
      have : Std.Associative R.add := ⟨R.add_assoc⟩
      have : Std.Commutative R.add := ⟨R.add_comm⟩
      ac_rfl
    · intro x a1 a2 v1 v2
      dsimp [fromPairing, rSub]
      rw [hβ.2 x.1 v1 v2, hβ.1 a1 a2 x.2, r_neg_add_distrib]
      have : Std.Associative R.add := ⟨R.add_assoc⟩
      have : Std.Commutative R.add := ⟨R.add_comm⟩
      ac_rfl
    · intro a1 a2
      dsimp [fromPairing]
      rw [hzR a1, hzR a2, rSub_self]
    · intro v1 v2
      dsimp [fromPairing]
      rw [hzL v2, hzL v1, rSub_self]
    · intro a v
      dsimp [fromPairing]
      rw [hzL gV.zero, rSub_zero]
    · intro a v
      dsimp [fromPairing]
      rw [hzL gV.zero, zero_rSub]
  · intro ω ⟨halt, haddL, haddR, hU, hV⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro a1 a2 v
      have h := haddL a1 a2 gV.zero gV.zero (gU.zero, v)
      rw [gV.zero_add] at h
      exact h
    · intro a v1 v2
      have h := haddR (a, gV.zero) gU.zero gU.zero v1 v2
      rw [gU.zero_add] at h
      exact h
    · intro ⟨a1, v1⟩ ⟨a2, v2⟩
      have hsplit1 : (a1, v1) = (gU.add a1 gU.zero, gV.add gV.zero v1) := by
        rw [g_add_zero, gV.zero_add]
      have hsplit2 : (a2, v2) = (gU.add a2 gU.zero, gV.add gV.zero v2) := by
        rw [g_add_zero, gV.zero_add]
      conv =>
        lhs
        rw [hsplit1, haddL, hsplit2, haddR, haddR, hU a1 a2, hV v1 v2,
            R.zero_add, r_add_zero, halt (gU.zero, v1) (a2, gV.zero)]
      rfl

private theorem part1b :
    ∀ (A V : Type) (R : RingData A) (v0 : V) (FA : V → V → A)
        (a1 a2 : V → A) (v1 v2 : V),
      a1 v0 = R.zero → a2 v0 = R.zero →
      univCurv R FA (a1, v1) (a2, v2) = R.add (FA v1 v2) (rSub R (a1 v2) (a2 v1)) ∧
      univF11 R (a1, v0) (fun _ => R.zero, v2) = a1 v2 ∧
      univF11 R (fun _ => R.zero, v1) (a2, v0) = R.neg (a2 v1) := by
  intro A V R v0 FA a1 a2 v1 v2 _ _
  refine ⟨rfl, ?_, ?_⟩
  · dsimp [univF11, fromPairing]
    exact rSub_zero R (a1 v2)
  · dsimp [univF11, fromPairing]
    exact zero_rSub R (a2 v1)

/-! ### Section 3: Alternating forms, `wedge2_isAlt`, and adjacent-swap permutations -/

private theorem univF11_alt {A V : Type} (R : RingData A) (x y : (V → A) × V) :
    univF11 R x y = R.neg (univF11 R y x) := by
  dsimp [univF11, fromPairing, rSub]
  rw [r_neg_add_distrib, r_neg_neg, R.add_comm]

private theorem swapAdj_invol {n : Nat} {α : Type} (p : Fin n) (f : Fin (n + 1) → α) :
    swapAdj p (swapAdj p f) = f := by
  funext i
  dsimp [swapAdj]
  by_cases h1 : i.1 = p.1
  · rw [if_pos h1]
    have hne : ¬ (p.1 + 1 = p.1) := by omega
    rw [if_neg hne, if_pos rfl]
    congr 1; apply Fin.ext; dsimp; omega
  · rw [if_neg h1]
    by_cases h2 : i.1 = p.1 + 1
    · rw [if_pos h2, if_pos rfl]
      congr 1; apply Fin.ext; dsimp; omega
    · rw [if_neg h2, if_neg h1, if_neg h2]

private theorem swapAdj_comp {n : Nat} {α : Type} (p : Fin n) (w : Fin (n + 1) → α) :
    (fun i => w (swapAdj p (fun j => j) i)) = swapAdj p w := by
  funext i
  dsimp [swapAdj]
  by_cases h1 : i.1 = p.1
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : i.1 = p.1 + 1
    · rw [if_pos h2, if_pos h2]
    · rw [if_neg h2, if_neg h2]

private theorem remove2_eq_idx {m : Nat} {α : Type} (a b : Fin (m + 2)) (hab : a.1 < b.1)
    (w : Fin (m + 2) → α) (j : Fin m) :
    remove2 a b hab w j =
      if _ : j.1 < a.1 then w ⟨j.1, by omega⟩
      else if _ : j.1 + 1 < b.1 then w ⟨j.1 + 1, by omega⟩
      else w ⟨j.1 + 2, by omega⟩ := by
  dsimp [remove2, removeAt]
  by_cases h1 : j.1 < a.1
  · have hb : j.1 < b.1 := by omega
    rw [dif_pos h1, dif_pos hb, if_pos h1]
  · rw [dif_neg h1, if_neg h1]
    by_cases h2 : j.1 + 1 < b.1
    · rw [dif_pos h2, if_pos h2]
    · rw [dif_neg h2, if_neg h2]

private theorem swapAdj_idx_val {n : Nat} (p : Fin n) (x : Fin (n + 1)) :
    (swapAdj p (fun j : Fin (n + 1) => j) x).1 =
      if x.1 = p.1 then p.1 + 1 else if x.1 = p.1 + 1 then p.1 else x.1 := by
  dsimp [swapAdj]
  by_cases h1 : x.1 = p.1
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : x.1 = p.1 + 1
    · rw [if_pos h2, if_pos h2]
    · rw [if_neg h2, if_neg h2]

private theorem swapAdj_lt_iff {n : Nat} (p : Fin n) (a b : Fin (n + 1))
    (h01 : ¬ (a.1 = p.1 ∧ b.1 = p.1 + 1)) (h10 : ¬ (a.1 = p.1 + 1 ∧ b.1 = p.1)) :
    (swapAdj p (fun j => j) a).1 < (swapAdj p (fun j => j) b).1 ↔ a.1 < b.1 := by
  rw [swapAdj_idx_val, swapAdj_idx_val]
  by_cases ha : a.1 = p.1
  · by_cases hb : b.1 = p.1
    · rw [if_pos ha, if_pos hb]; omega
    · by_cases hb' : b.1 = p.1 + 1
      · exact False.elim (h01 ⟨ha, hb'⟩)
      · rw [if_pos ha, if_neg hb, if_neg hb']; omega
  · by_cases ha' : a.1 = p.1 + 1
    · by_cases hb : b.1 = p.1
      · exact False.elim (h10 ⟨ha', hb⟩)
      · by_cases hb' : b.1 = p.1 + 1
        · rw [if_neg ha, if_pos ha', if_neg hb, if_pos hb']; omega
        · rw [if_neg ha, if_pos ha', if_neg hb, if_neg hb']; omega
    · by_cases hb : b.1 = p.1
      · rw [if_neg ha, if_neg ha', if_pos hb]; omega
      · by_cases hb' : b.1 = p.1 + 1
        · rw [if_neg ha, if_neg ha', if_neg hb, if_pos hb']; omega
        · rw [if_neg ha, if_neg ha', if_neg hb, if_neg hb']

private theorem remove2_swapAdj_a_in {m : Nat} {α : Type} (p : Fin (m + 1))
    (a b : Fin (m + 2)) (hab : a.1 < b.1)
    (hσab : (swapAdj p (fun j => j) a).1 < (swapAdj p (fun j => j) b).1)
    (ha_in : a.1 = p.1 ∨ a.1 = p.1 + 1) (hb_out : b.1 ≠ p.1 ∧ b.1 ≠ p.1 + 1)
    (w : Fin (m + 2) → α) :
    remove2 (swapAdj p (fun j => j) a) (swapAdj p (fun j => j) b) hσab (swapAdj p w) =
      remove2 a b hab w := by
  have hσb : (swapAdj p (fun j => j) b).1 = b.1 := by
    rw [swapAdj_idx_val, if_neg hb_out.1, if_neg hb_out.2]
  funext j
  rw [remove2_eq_idx, remove2_eq_idx, hσb]
  rcases ha_in with ha | ha
  · have hσa : (swapAdj p (fun j => j) a).1 = p.1 + 1 := by
      rw [swapAdj_idx_val, if_pos ha]
    rw [hσa, ha]
    by_cases hj1 : j.1 < p.1
    · have hpL : j.1 < p.1 + 1 := by omega
      rw [dif_pos hpL, dif_pos hj1]; dsimp [swapAdj]; rw [if_neg (by omega), if_neg (by omega)]
    · by_cases hj2 : j.1 = p.1
      · have hpL : j.1 < p.1 + 1 := by omega
        have hnR : ¬ (j.1 < p.1) := by omega
        have hpR : j.1 + 1 < b.1 := by omega
        rw [dif_pos hpL, dif_neg hnR, dif_pos hpR]; dsimp [swapAdj]
        rw [if_pos hj2]; congr 1; apply Fin.ext; dsimp; omega
      · have hnL : ¬ (j.1 < p.1 + 1) := by omega
        have hnR : ¬ (j.1 < p.1) := by omega
        rw [dif_neg hnL, dif_neg hnR]
        by_cases hj3 : j.1 + 1 < b.1
        · rw [dif_pos hj3, dif_pos hj3]; dsimp [swapAdj]; rw [if_neg (by omega), if_neg (by omega)]
        · rw [dif_neg hj3, dif_neg hj3]; dsimp [swapAdj]; rw [if_neg (by omega), if_neg (by omega)]
  · have hσa : (swapAdj p (fun j => j) a).1 = p.1 := by
      rw [swapAdj_idx_val, if_neg (by omega), if_pos ha]
    rw [hσa, ha]
    by_cases hj1 : j.1 < p.1
    · have hpR : j.1 < p.1 + 1 := by omega
      rw [dif_pos hj1, dif_pos hpR]; dsimp [swapAdj]; rw [if_neg (by omega), if_neg (by omega)]
    · by_cases hj2 : j.1 = p.1
      · have hnL : ¬ (j.1 < p.1) := by omega
        have hpL : j.1 + 1 < b.1 := by omega
        have hpR : j.1 < p.1 + 1 := by omega
        rw [dif_neg hnL, dif_pos hpL, dif_pos hpR]; dsimp [swapAdj]
        rw [if_neg (by omega), if_pos (by omega)]; congr 1; apply Fin.ext; dsimp; omega
      · have hnL : ¬ (j.1 < p.1) := by omega
        have hnR : ¬ (j.1 < p.1 + 1) := by omega
        rw [dif_neg hnL, dif_neg hnR]
        by_cases hj3 : j.1 + 1 < b.1
        · rw [dif_pos hj3, dif_pos hj3]; dsimp [swapAdj]; rw [if_neg (by omega), if_neg (by omega)]
        · rw [dif_neg hj3, dif_neg hj3]; dsimp [swapAdj]; rw [if_neg (by omega), if_neg (by omega)]

private theorem remove2_swapAdj_b_in {m : Nat} {α : Type} (p : Fin (m + 1))
    (a b : Fin (m + 2)) (hab : a.1 < b.1)
    (hσab : (swapAdj p (fun j => j) a).1 < (swapAdj p (fun j => j) b).1)
    (ha_out : a.1 ≠ p.1 ∧ a.1 ≠ p.1 + 1) (hb_in : b.1 = p.1 ∨ b.1 = p.1 + 1)
    (w : Fin (m + 2) → α) :
    remove2 (swapAdj p (fun j => j) a) (swapAdj p (fun j => j) b) hσab (swapAdj p w) =
      remove2 a b hab w := by
  have hσa : (swapAdj p (fun j => j) a).1 = a.1 := by
    rw [swapAdj_idx_val, if_neg ha_out.1, if_neg ha_out.2]
  funext j
  rw [remove2_eq_idx, remove2_eq_idx, hσa]
  rcases hb_in with hb | hb
  · have hσb : (swapAdj p (fun j => j) b).1 = p.1 + 1 := by
      rw [swapAdj_idx_val, if_pos hb]
    rw [hσb, hb]
    by_cases hj1 : j.1 < a.1
    · rw [dif_pos hj1, dif_pos hj1]; dsimp [swapAdj]; rw [if_neg (by omega), if_neg (by omega)]
    · rw [dif_neg hj1, dif_neg hj1]
      by_cases hj2 : j.1 + 1 < p.1
      · have hpL : j.1 + 1 < p.1 + 1 := by omega
        rw [dif_pos hpL, dif_pos hj2]; dsimp [swapAdj]; rw [if_neg (by omega), if_neg (by omega)]
      · by_cases hj3 : j.1 + 1 = p.1
        · have hpL : j.1 + 1 < p.1 + 1 := by omega
          have hnR : ¬ (j.1 + 1 < p.1) := by omega
          rw [dif_pos hpL, dif_neg hnR]; dsimp [swapAdj]
          rw [if_pos hj3]; congr 1; apply Fin.ext; dsimp; omega
        · have hnL : ¬ (j.1 + 1 < p.1 + 1) := by omega
          have hnR : ¬ (j.1 + 1 < p.1) := by omega
          rw [dif_neg hnL, dif_neg hnR]; dsimp [swapAdj]; rw [if_neg (by omega), if_neg (by omega)]
  · have hσb : (swapAdj p (fun j => j) b).1 = p.1 := by
      rw [swapAdj_idx_val, if_neg (by omega), if_pos hb]
    rw [hσb, hb]
    by_cases hj1 : j.1 < a.1
    · rw [dif_pos hj1, dif_pos hj1]; dsimp [swapAdj]; rw [if_neg (by omega), if_neg (by omega)]
    · rw [dif_neg hj1, dif_neg hj1]
      by_cases hj2 : j.1 + 1 < p.1
      · have hpR : j.1 + 1 < p.1 + 1 := by omega
        rw [dif_pos hj2, dif_pos hpR]; dsimp [swapAdj]; rw [if_neg (by omega), if_neg (by omega)]
      · by_cases hj3 : j.1 + 1 = p.1
        · have hnL : ¬ (j.1 + 1 < p.1) := by omega
          have hpR : j.1 + 1 < p.1 + 1 := by omega
          rw [dif_neg hnL, dif_pos hpR]; dsimp [swapAdj]
          rw [if_neg (by omega), if_pos (by omega)]; congr 1; apply Fin.ext; dsimp; omega
        · have hnL : ¬ (j.1 + 1 < p.1) := by omega
          have hnR : ¬ (j.1 + 1 < p.1 + 1) := by omega
          rw [dif_neg hnL, dif_neg hnR]; dsimp [swapAdj]; rw [if_neg (by omega), if_neg (by omega)]

private theorem remove2_swapAdj_out {m'' : Nat} {α : Type} (p : Fin (m'' + 3))
    (a b : Fin (m'' + 4)) (hab : a.1 < b.1)
    (ha_out : a.1 ≠ p.1 ∧ a.1 ≠ p.1 + 1) (hb_out : b.1 ≠ p.1 ∧ b.1 ≠ p.1 + 1)
    (w : Fin (m'' + 4) → α) :
    ∃ p' : Fin (m'' + 1), remove2 a b hab (swapAdj p w) = swapAdj p' (remove2 a b hab w) := by
  let p'v : Nat := if p.1 < a.1 then p.1 else if p.1 < b.1 then p.1 - 1 else p.1 - 2
  have hp'v : p'v < m'' + 1 := by
    dsimp [p'v]
    by_cases h1 : p.1 < a.1
    · rw [if_pos h1]; omega
    · by_cases h2 : p.1 < b.1
      · rw [if_neg h1, if_pos h2]; omega
      · rw [if_neg h1, if_neg h2]; omega
  refine ⟨⟨p'v, hp'v⟩, ?_⟩
  funext j
  rw [remove2_eq_idx]
  dsimp [swapAdj]
  by_cases hpa : p.1 < a.1
  · have hp'e : p'v = p.1 := by dsimp [p'v]; rw [if_pos hpa]
    by_cases hj1 : j.1 = p'v
    · have ha1 : j.1 < a.1 := by omega
      rw [if_pos ha1, if_pos (by omega), if_pos hj1, remove2_eq_idx, dif_pos (by dsimp; omega)]
      congr 1; apply Fin.ext; dsimp; omega
    · by_cases hj2 : j.1 = p'v + 1
      · have ha1 : j.1 < a.1 := by omega
        rw [if_pos ha1, if_neg (by omega), if_pos (by omega), if_neg hj1, if_pos hj2,
            remove2_eq_idx, dif_pos (by dsimp; omega)]
        congr 1; apply Fin.ext; dsimp; omega
      · rw [if_neg hj1, if_neg hj2, remove2_eq_idx]
        by_cases ha1 : j.1 < a.1
        · rw [dif_pos ha1, if_pos ha1, if_neg (by omega), if_neg (by omega)]
        · rw [dif_neg ha1, if_neg ha1]
          by_cases hb1 : j.1 + 1 < b.1
          · rw [dif_pos hb1, if_pos hb1, if_neg (by omega), if_neg (by omega)]
          · rw [dif_neg hb1, if_neg hb1, if_neg (by omega), if_neg (by omega)]
  · by_cases hpb : p.1 < b.1
    · have hp'e : p'v = p.1 - 1 := by dsimp [p'v]; rw [if_neg hpa, if_pos hpb]
      by_cases hj1 : j.1 = p'v
      · have ha1 : ¬ (j.1 < a.1) := by omega
        have hb1 : j.1 + 1 < b.1 := by omega
        rw [if_neg ha1, if_pos hb1, if_pos (by omega), if_pos hj1,
            remove2_eq_idx, dif_neg (by dsimp; omega), dif_pos (by dsimp; omega)]
        congr 1; apply Fin.ext; dsimp; omega
      · by_cases hj2 : j.1 = p'v + 1
        · have ha1 : ¬ (j.1 < a.1) := by omega
          have hb1 : j.1 + 1 < b.1 := by omega
          rw [if_neg ha1, if_pos hb1, if_neg (by omega), if_pos (by omega), if_neg hj1, if_pos hj2,
              remove2_eq_idx, dif_neg (by dsimp; omega), dif_pos (by dsimp; omega)]
          congr 1; apply Fin.ext; dsimp; omega
        · rw [if_neg hj1, if_neg hj2, remove2_eq_idx]
          by_cases ha1 : j.1 < a.1
          · rw [dif_pos ha1, if_pos ha1, if_neg (by omega), if_neg (by omega)]
          · rw [dif_neg ha1, if_neg ha1]
            by_cases hb1 : j.1 + 1 < b.1
            · rw [dif_pos hb1, if_pos hb1, if_neg (by omega), if_neg (by omega)]
            · rw [dif_neg hb1, if_neg hb1, if_neg (by omega), if_neg (by omega)]
    · have hp'e : p'v = p.1 - 2 := by dsimp [p'v]; rw [if_neg hpa, if_neg hpb]
      by_cases hj1 : j.1 = p'v
      · have ha1 : ¬ (j.1 < a.1) := by omega
        have hb1 : ¬ (j.1 + 1 < b.1) := by omega
        rw [if_neg ha1, if_neg hb1, if_pos (by omega), if_pos hj1,
            remove2_eq_idx, dif_neg (by dsimp; omega), dif_neg (by dsimp; omega)]
        congr 1; apply Fin.ext; dsimp; omega
      · by_cases hj2 : j.1 = p'v + 1
        · have ha1 : ¬ (j.1 < a.1) := by omega
          have hb1 : ¬ (j.1 + 1 < b.1) := by omega
          rw [if_neg ha1, if_neg hb1, if_neg (by omega), if_pos (by omega), if_neg hj1, if_pos hj2,
              remove2_eq_idx, dif_neg (by dsimp; omega), dif_neg (by dsimp; omega)]
          congr 1; apply Fin.ext; dsimp; omega
        · rw [if_neg hj1, if_neg hj2, remove2_eq_idx]
          by_cases ha1 : j.1 < a.1
          · rw [dif_pos ha1, if_pos ha1, if_neg (by omega), if_neg (by omega)]
          · rw [dif_neg ha1, if_neg ha1]
            by_cases hb1 : j.1 + 1 < b.1
            · rw [dif_pos hb1, if_pos hb1, if_neg (by omega), if_neg (by omega)]
            · rw [dif_neg hb1, if_neg hb1, if_neg (by omega), if_neg (by omega)]

private theorem wedge2_isAlt {A W : Type} (R : RingData A) {m : Nat}
    (ω : W → W → A) (hω : ∀ x y, ω x y = R.neg (ω y x))
    (η : (Fin m → W) → A) (hη : IsAltForm R η) :
    IsAltForm R (wedge2 R ω η) := by
  intro p w
  let σ : Fin (m + 2) → Fin (m + 2) := swapAdj p (fun j => j)
  let S : Fin (m + 2) → Fin (m + 2) → A := fun a b =>
    if h : a.1 < b.1 then
      negPow R (a.1 + b.1 - 1) (R.mul (ω (w a) (w b)) (η (remove2 a b h w)))
    else R.zero
  let T : Fin (m + 2) → Fin (m + 2) → A := fun a b =>
    if h : (σ a).1 < (σ b).1 then
      negPow R ((σ a).1 + (σ b).1 - 1) (R.mul (ω (w a) (w b)) (η (remove2 (σ a) (σ b) h (swapAdj p w))))
    else R.zero
  have hLHS : wedge2 R ω η (swapAdj p w) = finSum R (fun a => finSum R (fun b => T a b)) := by
    dsimp [wedge2]
    rw [← finSum_swapAdj R p]
    apply finSum_congr; intro a
    rw [← finSum_swapAdj R p]
    apply finSum_congr; intro b
    dsimp [T, σ]
    have hwa : swapAdj p w (swapAdj p (fun j => j) a) = w a := by
      have := congrFun (swapAdj_invol p w) a
      rw [← swapAdj_comp p (swapAdj p w)] at this
      exact this
    have hwb : swapAdj p w (swapAdj p (fun j => j) b) = w b := by
      have := congrFun (swapAdj_invol p w) b
      rw [← swapAdj_comp p (swapAdj p w)] at this
      exact this
    rw [hwa, hwb]
  rw [hLHS]
  let p0 : Fin (m + 2) := ⟨p.1, Nat.lt_trans p.2 (Nat.lt_succ_self (m + 1))⟩
  let p1 : Fin (m + 2) := ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩
  have hp01 : p0 ≠ p1 := by
    intro h; have := congrArg Fin.val h; dsimp [p0, p1] at this; omega
  rw [← finSum2_swap_entries R T p0 p1 hp01]
  have hRHS : R.neg (wedge2 R ω η w) = finSum R (fun a => finSum R (fun b => R.neg (S a b))) := by
    dsimp [wedge2]
    rw [← finSum_neg]
    apply finSum_congr; intro a
    rw [← finSum_neg]
  rw [hRHS]
  apply finSum_congr; intro a
  apply finSum_congr; intro b
  by_cases h_p01 : a = p0 ∧ b = p1
  · rcases h_p01 with ⟨rfl, rfl⟩
    rw [if_pos ⟨rfl, rfl⟩]
    dsimp [T, S, σ, p0, p1]
    have hσ1 : (swapAdj p (fun j : Fin (m + 2) => j) ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩).1 = p.1 := by
      rw [swapAdj_idx_val]; dsimp; rw [if_neg (by omega), if_pos rfl]
    have hσ0 : (swapAdj p (fun j : Fin (m + 2) => j) ⟨p.1, Nat.lt_trans p.2 (Nat.lt_succ_self (m + 1))⟩).1 = p.1 + 1 := by
      rw [swapAdj_idx_val]; dsimp; rw [if_pos rfl]
    have hlt1 : (swapAdj p (fun j : Fin (m + 2) => j) ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩).1 <
        (swapAdj p (fun j : Fin (m + 2) => j) ⟨p.1, Nat.lt_trans p.2 (Nat.lt_succ_self (m + 1))⟩).1 := by
      rw [hσ1, hσ0]; omega
    have hlt2 : p.1 < p.1 + 1 := by omega
    rw [dif_pos hlt1, dif_pos hlt2]
    have hrem : remove2 (swapAdj p (fun j => j) ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩)
        (swapAdj p (fun j => j) ⟨p.1, Nat.lt_trans p.2 (Nat.lt_succ_self (m + 1))⟩) hlt1 (swapAdj p w) =
        remove2 ⟨p.1, Nat.lt_trans p.2 (Nat.lt_succ_self (m + 1))⟩ ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩ hlt2 w := by
      funext j
      rw [remove2_eq_idx, remove2_eq_idx, hσ1, hσ0]
      by_cases hj : j.1 < p.1
      · rw [dif_pos hj, dif_pos hj]
        dsimp [swapAdj]; rw [if_neg (by omega), if_neg (by omega)]
      · rw [dif_neg hj, dif_neg hj]
        have hj2 : ¬ (j.1 + 1 < p.1 + 1) := by omega
        rw [dif_neg hj2, dif_neg hj2]
        dsimp [swapAdj]; rw [if_neg (by omega), if_neg (by omega)]
    have hsub : p.1 + (p.1 + 1) - 1 = p.1 + p.1 := by omega
    rw [hrem, hσ1, hσ0, hsub, hω, r_neg_mul, negPow_neg]
  · rw [if_neg h_p01]
    by_cases h_p10 : a = p1 ∧ b = p0
    · rcases h_p10 with ⟨rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl⟩]
      dsimp [T, S, σ, p0, p1]
      have hσ0 : (swapAdj p (fun j : Fin (m + 2) => j) ⟨p.1, Nat.lt_trans p.2 (Nat.lt_succ_self (m + 1))⟩).1 = p.1 + 1 := by
        rw [swapAdj_idx_val]; dsimp; rw [if_pos rfl]
      have hσ1 : (swapAdj p (fun j : Fin (m + 2) => j) ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩).1 = p.1 := by
        rw [swapAdj_idx_val]; dsimp; rw [if_neg (by omega), if_pos rfl]
      have hn1 : ¬ ((swapAdj p (fun j : Fin (m + 2) => j) ⟨p.1, Nat.lt_trans p.2 (Nat.lt_succ_self (m + 1))⟩).1 <
          (swapAdj p (fun j : Fin (m + 2) => j) ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩).1) := by
        rw [hσ0, hσ1]; omega
      have hn2 : ¬ (p.1 + 1 < p.1) := by omega
      rw [dif_neg hn1, dif_neg hn2, r_neg_zero]
    · rw [if_neg h_p10]
      dsimp [T, S]
      have h01' : ¬ (a.1 = p.1 ∧ b.1 = p.1 + 1) := fun ⟨h1, h2⟩ => h_p01 ⟨Fin.ext h1, Fin.ext h2⟩
      have h10' : ¬ (a.1 = p.1 + 1 ∧ b.1 = p.1) := fun ⟨h1, h2⟩ => h_p10 ⟨Fin.ext h1, Fin.ext h2⟩
      have hlt_iff : (σ a).1 < (σ b).1 ↔ a.1 < b.1 := swapAdj_lt_iff p a b h01' h10'
      by_cases hab : a.1 < b.1
      · have hσab : (σ a).1 < (σ b).1 := hlt_iff.mpr hab
        rw [dif_pos hσab, dif_pos hab]
        by_cases ha_in : a.1 = p.1 ∨ a.1 = p.1 + 1
        · have hb_out : b.1 ≠ p.1 ∧ b.1 ≠ p.1 + 1 := by
            constructor
            · intro h; rcases ha_in with h1 | h1
              · omega
              · exact h10' ⟨h1, h⟩
            · intro h; rcases ha_in with h1 | h1
              · exact h01' ⟨h1, h⟩
              · omega
          have hrem := remove2_swapAdj_a_in p a b hab hσab ha_in hb_out w
          have hσb : (σ b).1 = b.1 := by rw [swapAdj_idx_val, if_neg hb_out.1, if_neg hb_out.2]
          have hpar : ((σ a).1 + (σ b).1 - 1) % 2 = ((a.1 + b.1 - 1) + 1) % 2 := by
            rw [hσb, swapAdj_idx_val]
            rcases ha_in with ha | ha
            · rw [if_pos ha]; omega
            · rw [if_neg (by omega), if_pos ha]; omega
          rw [hrem, negPow_mod_eq R hpar, negPow_succ]
        · by_cases hb_in : b.1 = p.1 ∨ b.1 = p.1 + 1
          · have ha_out : a.1 ≠ p.1 ∧ a.1 ≠ p.1 + 1 := ⟨fun h => ha_in (Or.inl h), fun h => ha_in (Or.inr h)⟩
            have hrem := remove2_swapAdj_b_in p a b hab hσab ha_out hb_in w
            have hσa : (σ a).1 = a.1 := by rw [swapAdj_idx_val, if_neg ha_out.1, if_neg ha_out.2]
            have hpar : ((σ a).1 + (σ b).1 - 1) % 2 = ((a.1 + b.1 - 1) + 1) % 2 := by
              rw [hσa, swapAdj_idx_val]
              rcases hb_in with hb | hb
              · rw [if_pos hb]; omega
              · rw [if_neg (by omega), if_pos hb]; omega
            rw [hrem, negPow_mod_eq R hpar, negPow_succ]
          · have ha_out : a.1 ≠ p.1 ∧ a.1 ≠ p.1 + 1 := ⟨fun h => ha_in (Or.inl h), fun h => ha_in (Or.inr h)⟩
            have hb_out : b.1 ≠ p.1 ∧ b.1 ≠ p.1 + 1 := ⟨fun h => hb_in (Or.inl h), fun h => hb_in (Or.inr h)⟩
            have hσa : σ a = a := by apply Fin.ext; rw [swapAdj_idx_val, if_neg ha_out.1, if_neg ha_out.2]
            have hσb : σ b = b := by apply Fin.ext; rw [swapAdj_idx_val, if_neg hb_out.1, if_neg hb_out.2]
            have hη_swap : η (remove2 (σ a) (σ b) hσab (swapAdj p w)) = R.neg (η (remove2 a b hab w)) := by
              have hEq : remove2 (σ a) (σ b) hσab (swapAdj p w) = remove2 a b hab (swapAdj p w) := by
                congr 1
              rw [hEq]
              clear hLHS hRHS S T σ h01' h10' hlt_iff hσab hσa hσb hEq ha_in hb_in h_p01 h_p10 hp01 p0 p1 ω hω
              cases m with
              | zero => omega
              | succ m' =>
                cases m' with
                | zero => omega
                | succ m'' =>
                  rcases remove2_swapAdj_out p a b hab ha_out hb_out w with ⟨p', hp'⟩
                  rw [hp']
                  exact hη p' (remove2 a b hab w)
            rw [hη_swap, hσa, hσb, r_mul_neg, negPow_neg]
      · have hσab : ¬ ((σ a).1 < (σ b).1) := fun h => hab (hlt_iff.mp h)
        rw [dif_neg hσab, dif_neg hab, r_neg_zero]

private theorem wedge2Pow_isAlt {A W : Type} (R : RingData A)
    (ω : W → W → A) (hω : ∀ x y, ω x y = R.neg (ω y x)) :
    ∀ k : Nat, IsAltForm R (wedge2Pow R k ω)
  | 0 => trivial
  | k + 1 => wedge2_isAlt R ω hω (wedge2Pow R k ω) (wedge2Pow_isAlt R ω hω k)

/-! ### Section 4: Adjacent-swap chains for `interleave` and `grouped` -/

/-- Swap `d` disjoint adjacent pairs `(lo + 2*r, lo + 2*r + 1)` for `0 <= r < d`. -/
private def swapDisjointPairs {m : Nat} {α : Type} (lo : Nat) :
    (d : Nat) → lo + 2 * d ≤ m + 1 → (Fin (m + 1) → α) → (Fin (m + 1) → α)
  | 0, _, f => f
  | d + 1, hd, f =>
      swapAdj ⟨lo + 2 * d, by omega⟩ (swapDisjointPairs lo d (by omega) f)

private theorem isAlt_swapDisjointPairs {A W : Type} (R : RingData A) {m : Nat}
    (η : (Fin (m + 1) → W) → A) (hη : IsAltForm R η)
    (lo d : Nat) (hd : lo + 2 * d ≤ m + 1) (w : Fin (m + 1) → W) :
    η (swapDisjointPairs lo d hd w) = negPow R d (η w) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    dsimp [swapDisjointPairs]
    rw [hη, ih (by omega), negPow_succ]

private theorem swapDisjointPairs_eval {m : Nat} {α : Type} (lo d : Nat) (hd : lo + 2 * d ≤ m + 1)
    (f : Fin (m + 1) → α) (t : Fin (m + 1)) :
    swapDisjointPairs lo d hd f t =
      if h : lo ≤ t.1 ∧ t.1 < lo + 2 * d then
        if h' : (t.1 - lo) % 2 = 0 then f ⟨t.1 + 1, by omega⟩
        else f ⟨t.1 - 1, by omega⟩
      else f t := by
  induction d generalizing t with
  | zero =>
    dsimp [swapDisjointPairs]
    have h0 : ¬ (lo ≤ t.1 ∧ t.1 < lo) := by omega
    rw [dif_neg h0]
  | succ d ih =>
    dsimp [swapDisjointPairs, swapAdj]
    by_cases h1 : t.1 = lo + 2 * d
    · rw [if_pos h1, ih (by omega)]
      dsimp only
      rw [dif_neg (by omega), dif_pos (by omega), dif_pos (by omega)]
      congr 1; apply Fin.ext; dsimp; omega
    · rw [if_neg h1]
      by_cases h2 : t.1 = lo + 2 * d + 1
      · rw [if_pos h2, ih (by omega)]
        dsimp only
        rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega)]
        congr 1; apply Fin.ext; dsimp; omega
      · rw [if_neg h2, ih (by omega)]
        by_cases h3 : lo ≤ t.1 ∧ t.1 < lo + 2 * d
        · have h3' : lo ≤ t.1 ∧ t.1 < lo + 2 * (d + 1) := by omega
          rw [dif_pos h3, dif_pos h3']
        · have h3' : ¬ (lo ≤ t.1 ∧ t.1 < lo + 2 * (d + 1)) := by omega
          rw [dif_neg h3, dif_neg h3']

/-- Slide entry at `lo + d` left by `d` adjacent swaps to position `lo`. -/
private def slideLeft {m : Nat} {α : Type} (lo : Nat) :
    (d : Nat) → lo + d < m + 1 → (Fin (m + 1) → α) → (Fin (m + 1) → α)
  | 0, _, f => f
  | d + 1, hd, f =>
      swapAdj ⟨lo, by omega⟩ (slideLeft (lo + 1) d (by omega) f)

private theorem isAlt_slideLeft {A W : Type} (R : RingData A) {m : Nat}
    (η : (Fin (m + 1) → W) → A) (hη : IsAltForm R η)
    (lo d : Nat) (hd : lo + d < m + 1) (w : Fin (m + 1) → W) :
    η (slideLeft lo d hd w) = negPow R d (η w) := by
  induction d generalizing lo with
  | zero => rfl
  | succ d ih =>
    dsimp [slideLeft]
    rw [hη, ih (lo + 1) (by omega), negPow_succ]

private theorem slideLeft_eval {m : Nat} {α : Type} (lo d : Nat) (hd : lo + d < m + 1)
    (f : Fin (m + 1) → α) (t : Fin (m + 1)) :
    slideLeft lo d hd f t =
      if t.1 < lo then f t
      else if t.1 = lo then f ⟨lo + d, hd⟩
      else if t.1 ≤ lo + d then f ⟨t.1 - 1, by omega⟩
      else f t := by
  induction d generalizing lo t with
  | zero =>
    dsimp [slideLeft]
    by_cases h1 : t.1 < lo
    · rw [if_pos h1]
    · rw [if_neg h1]
      by_cases h2 : t.1 = lo
      · rw [if_pos h2]; congr 1; apply Fin.ext; dsimp; omega
      · rw [if_neg h2, if_neg (by omega)]
  | succ d ih =>
    dsimp [slideLeft, swapAdj]
    by_cases h0 : t.1 = lo
    · rw [if_pos h0, ih (lo + 1) (by omega)]
      dsimp only
      rw [if_neg (by omega), if_pos rfl, if_neg (by omega), if_pos h0]
      congr 1; apply Fin.ext; dsimp; omega
    · rw [if_neg h0]
      by_cases h1 : t.1 = lo + 1
      · rw [if_pos h1, ih (lo + 1) (by omega)]
        dsimp only
        rw [if_pos (by omega), if_neg (by omega), if_neg h0, if_pos (by omega)]
        congr 1; apply Fin.ext; dsimp; omega
      · rw [if_neg h1, ih (lo + 1) (by omega)]
        by_cases hlt : t.1 < lo
        · rw [if_pos (by omega), if_pos hlt]
        · rw [if_neg (by omega), if_neg hlt, if_neg h0, if_neg h1]
          by_cases hle : t.1 ≤ lo + (d + 1)
          · rw [if_pos (by omega), if_pos hle]
          · rw [if_neg (by omega), if_neg hle]

/-! ### Section 5: Part 2 — Exact exterior-power formula for all `k` -/

private theorem remove2_interleave_le {A V : Type} (R : RingData A) (v0 : V) {k : Nat}
    (B : Fin (k + 1) → V → A) (v : Fin (k + 1) → V)
    (i j : Fin (k + 1)) (hij : i.1 ≤ j.1)
    (η : (Fin (2 * k) → ((V → A) × V)) → A) (hη : IsAltForm R η) :
    η (remove2 ⟨2 * i.1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩ (by dsimp; omega)
        (interleave R v0 B v)) =
      negPow R (j.1 - i.1) (η (interleave R v0 (removeAt i B) (removeAt j v))) := by
  cases k with
  | zero =>
    have hi : i.1 = 0 := by omega
    have hj : j.1 = 0 := by omega
    have h0 : j.1 - i.1 = 0 := by omega
    rw [h0, negPow_zero]
    congr 1; funext t; exact Fin.elim0 t
  | succ k' =>
    have h2k : 2 * (k' + 1) = 2 * k' + 2 := rfl
    have hbd : 2 * i.1 + 2 * (j.1 - i.1) ≤ 2 * k' + 1 + 1 := by omega
    have hi_lt : 2 * i.1 < 2 * (k' + 2) := by omega
    have hj_lt : 2 * j.1 + 1 < 2 * (k' + 2) := by omega
    have heq : remove2 ⟨2 * i.1, hi_lt⟩ ⟨2 * j.1 + 1, hj_lt⟩ (by dsimp; omega)
        (interleave R v0 B v) =
        swapDisjointPairs (m := 2 * k' + 1) (2 * i.1) (j.1 - i.1) hbd
          (interleave R v0 (removeAt i B) (removeAt j v)) := by
      funext t
      rw [remove2_eq_idx, swapDisjointPairs_eval]
      dsimp [interleave, removeAt]
      by_cases h1 : t.1 < 2 * i.1
      · rw [if_pos h1, dif_neg (by omega)]
        by_cases hp : t.1 % 2 = 0
        · rw [if_pos hp, if_pos hp, dif_pos (by omega)]
        · rw [if_neg hp, if_neg hp, dif_pos (by omega)]
      · rw [if_neg h1]
        by_cases h2 : t.1 + 1 < 2 * j.1 + 1
        · rw [if_pos h2, dif_pos (by omega)]
          by_cases hp : (t.1 - 2 * i.1) % 2 = 0
          · have hp1 : (t.1 + 1) % 2 ≠ 0 := by omega
            rw [dif_pos hp, if_neg hp1, if_neg hp1, dif_pos (by omega)]
          · have hp1 : (t.1 + 1) % 2 = 0 := by omega
            have hp0 : (t.1 - 1) % 2 = 0 := by omega
            rw [dif_neg hp, if_pos hp1, if_pos hp0, dif_neg (by omega)]
            congr 1; congr 1; apply Fin.ext; dsimp; omega
        · rw [if_neg h2, dif_neg (by omega)]
          by_cases hp : t.1 % 2 = 0
          · have hp2 : (t.1 + 2) % 2 = 0 := by omega
            rw [if_pos hp2, if_pos hp, dif_neg (by omega)]
            congr 1; congr 1; apply Fin.ext; dsimp; omega
          · have hp2 : (t.1 + 2) % 2 ≠ 0 := by omega
            rw [if_neg hp2, if_neg hp, dif_neg (by omega)]
            congr 1; congr 1; apply Fin.ext; dsimp; omega
    rw [heq]
    exact isAlt_swapDisjointPairs R η hη (2 * i.1) (j.1 - i.1) hbd _

private theorem remove2_interleave_gt {A V : Type} (R : RingData A) (v0 : V) {k : Nat}
    (B : Fin (k + 1) → V → A) (v : Fin (k + 1) → V)
    (i j : Fin (k + 1)) (hji : j.1 < i.1)
    (η : (Fin (2 * k) → ((V → A) × V)) → A) (hη : IsAltForm R η) :
    η (remove2 ⟨2 * j.1 + 1, by omega⟩ ⟨2 * i.1, by omega⟩ (by dsimp; omega)
        (interleave R v0 B v)) =
      negPow R (i.1 - j.1 - 1) (η (interleave R v0 (removeAt i B) (removeAt j v))) := by
  cases k with
  | zero => omega
  | succ k' =>
    have h2k : 2 * (k' + 1) = 2 * k' + 2 := rfl
    have hbd : (2 * j.1 + 1) + 2 * (i.1 - j.1 - 1) ≤ 2 * k' + 1 + 1 := by omega
    have hj_lt : 2 * j.1 + 1 < 2 * (k' + 2) := by omega
    have hi_lt : 2 * i.1 < 2 * (k' + 2) := by omega
    have heq : remove2 ⟨2 * j.1 + 1, hj_lt⟩ ⟨2 * i.1, hi_lt⟩ (by dsimp; omega)
        (interleave R v0 B v) =
        swapDisjointPairs (m := 2 * k' + 1) (2 * j.1 + 1) (i.1 - j.1 - 1) hbd
          (interleave R v0 (removeAt i B) (removeAt j v)) := by
      funext t
      rw [remove2_eq_idx, swapDisjointPairs_eval]
      dsimp [interleave, removeAt]
      by_cases h1 : t.1 < 2 * j.1 + 1
      · rw [if_pos h1, dif_neg (by omega)]
        by_cases hp : t.1 % 2 = 0
        · rw [if_pos hp, if_pos hp, dif_pos (by omega)]
        · rw [if_neg hp, if_neg hp, dif_pos (by omega)]
      · rw [if_neg h1]
        by_cases h2 : t.1 + 1 < 2 * i.1
        · rw [if_pos h2, dif_pos (by omega)]
          by_cases hp : (t.1 - (2 * j.1 + 1)) % 2 = 0
          · have hp1 : (t.1 + 1) % 2 = 0 := by omega
            rw [dif_pos hp, if_pos hp1, if_pos hp1, dif_pos (by omega)]
          · have hp1 : (t.1 + 1) % 2 ≠ 0 := by omega
            have hp0 : (t.1 - 1) % 2 ≠ 0 := by omega
            rw [dif_neg hp, if_neg hp1, if_neg hp0, dif_neg (by omega)]
            congr 1; congr 1; apply Fin.ext; dsimp; omega
        · rw [if_neg h2, dif_neg (by omega)]
          by_cases hp : t.1 % 2 = 0
          · have hp2 : (t.1 + 2) % 2 = 0 := by omega
            rw [if_pos hp2, if_pos hp, dif_neg (by omega)]
            congr 1; congr 1; apply Fin.ext; dsimp; omega
          · have hp2 : (t.1 + 2) % 2 ≠ 0 := by omega
            rw [if_neg hp2, if_neg hp, dif_neg (by omega)]
            congr 1; congr 1; apply Fin.ext; dsimp; omega
    rw [heq]
    exact isAlt_swapDisjointPairs R η hη (2 * j.1 + 1) (i.1 - j.1 - 1) hbd _

private theorem wedge2Pow_interleave {A V : Type} (R : RingData A) (v0 : V) :
    ∀ (k : Nat) (B : Fin k → V → A) (v : Fin k → V),
      (∀ i : Fin k, B i v0 = R.zero) →
      wedge2Pow R k (univF11 R) (interleave R v0 B v) = antisymWedge R k B v
  | 0, _, _, _ => rfl
  | k + 1, B, v, hB0 => by
    dsimp [wedge2Pow, wedge2, antisymWedge]
    have hAlt := wedge2Pow_isAlt R (univF11 (V := V) R) (univF11_alt R) k
    rw [finSum_even_odd R (k := k + 1)]
    have hE : finSum R (fun i : Fin (k + 1) =>
        finSum R (fun b : Fin (2 * (k + 1)) =>
          if h : 2 * i.1 < b.1 then
            negPow R (2 * i.1 + b.1 - 1)
              (R.mul (univF11 R (interleave R v0 B v ⟨2 * i.1, by omega⟩) (interleave R v0 B v b))
                (wedge2Pow R k (univF11 R) (remove2 ⟨2 * i.1, by omega⟩ b h (interleave R v0 B v))))
          else R.zero)) =
        finSum R (fun i : Fin (k + 1) =>
          finSum R (fun j : Fin (k + 1) =>
            if i.1 ≤ j.1 then
              negPow R (i.1 + j.1)
                (R.mul (B i (v j)) (antisymWedge R k (removeAt i B) (removeAt j v)))
            else R.zero)) := by
      apply finSum_congr; intro i
      rw [finSum_even_odd R (k := k + 1)]
      dsimp only
      have hEE : finSum R (fun j : Fin (k + 1) =>
          if h : 2 * i.1 < 2 * j.1 then
            negPow R (2 * i.1 + 2 * j.1 - 1)
              (R.mul (univF11 R (interleave R v0 B v ⟨2 * i.1, by omega⟩)
                (interleave R v0 B v ⟨2 * j.1, by omega⟩))
                (wedge2Pow R k (univF11 R) (remove2 ⟨2 * i.1, by omega⟩ ⟨2 * j.1, by omega⟩ h (interleave R v0 B v))))
          else R.zero) = R.zero := by
        refine Eq.trans (finSum_congr R (g := fun _ => R.zero) ?_) (finSum_zero R (k + 1))
        intro j
        by_cases h : 2 * i.1 < 2 * j.1
        · rw [dif_pos h]
          have hval : univF11 R (interleave R v0 B v ⟨2 * i.1, by omega⟩)
              (interleave R v0 B v ⟨2 * j.1, by omega⟩) = R.zero := by
            dsimp [interleave, univF11, fromPairing]
            rw [if_pos (by omega), if_pos (by omega)]
            dsimp only
            rw [hB0, hB0, rSub_self]
          rw [hval, r_zero_mul, negPow_zero_val]
        · rw [dif_neg h]
      rw [hEE, R.zero_add]
      apply finSum_congr; intro j
      by_cases hij : i.1 ≤ j.1
      · have hlt : 2 * i.1 < 2 * j.1 + 1 := by omega
        rw [dif_pos hlt, if_pos hij]
        have hval : univF11 R (interleave R v0 B v ⟨2 * i.1, by omega⟩)
            (interleave R v0 B v ⟨2 * j.1 + 1, by omega⟩) = B i (v j) := by
          dsimp [interleave, univF11, fromPairing]
          rw [if_pos (by omega), if_neg (by omega)]
          have hi' : (⟨2 * i.1 / 2, by omega⟩ : Fin (k + 1)) = i := by apply Fin.ext; dsimp; omega
          have hj' : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin (k + 1)) = j := by apply Fin.ext; dsimp; omega
          rw [hi', hj', rSub_zero]
        rw [hval, remove2_interleave_le R v0 B v i j hij _ hAlt]
        have hB0' : ∀ r : Fin k, removeAt i B r v0 = R.zero := by
          intro r; dsimp [removeAt]; split <;> exact hB0 _
        rw [wedge2Pow_interleave R v0 k (removeAt i B) (removeAt j v) hB0']
        rw [negPow_mul_right, ← negPow_add]
        apply negPow_mod_eq R; omega
      · have hlt : ¬ (2 * i.1 < 2 * j.1 + 1) := by omega
        rw [dif_neg hlt, if_neg hij]
    have hO : finSum R (fun j : Fin (k + 1) =>
        finSum R (fun b : Fin (2 * (k + 1)) =>
          if h : 2 * j.1 + 1 < b.1 then
            negPow R (2 * j.1 + 1 + b.1 - 1)
              (R.mul (univF11 R (interleave R v0 B v ⟨2 * j.1 + 1, by omega⟩) (interleave R v0 B v b))
                (wedge2Pow R k (univF11 R) (remove2 ⟨2 * j.1 + 1, by omega⟩ b h (interleave R v0 B v))))
          else R.zero)) =
        finSum R (fun i : Fin (k + 1) =>
          finSum R (fun j : Fin (k + 1) =>
            if j.1 < i.1 then
              negPow R (i.1 + j.1)
                (R.mul (B i (v j)) (antisymWedge R k (removeAt i B) (removeAt j v)))
            else R.zero)) := by
      rw [finSum_comm R (m := k + 1) (n := k + 1) (f := fun i j => if j.1 < i.1 then negPow R (i.1 + j.1) (R.mul (B i (v j)) (antisymWedge R k (removeAt i B) (removeAt j v))) else R.zero)]
      apply finSum_congr; intro j
      rw [finSum_even_odd R (k := k + 1)]
      dsimp only
      have hOO : finSum R (fun i : Fin (k + 1) =>
          if h : 2 * j.1 + 1 < 2 * i.1 + 1 then
            negPow R (2 * j.1 + 1 + (2 * i.1 + 1) - 1)
              (R.mul (univF11 R (interleave R v0 B v ⟨2 * j.1 + 1, by omega⟩)
                (interleave R v0 B v ⟨2 * i.1 + 1, by omega⟩))
                (wedge2Pow R k (univF11 R) (remove2 ⟨2 * j.1 + 1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩ h (interleave R v0 B v))))
          else R.zero) = R.zero := by
        refine Eq.trans (finSum_congr R (g := fun _ => R.zero) ?_) (finSum_zero R (k + 1))
        intro i
        by_cases h : 2 * j.1 + 1 < 2 * i.1 + 1
        · rw [dif_pos h]
          have hval : univF11 R (interleave R v0 B v ⟨2 * j.1 + 1, by omega⟩)
              (interleave R v0 B v ⟨2 * i.1 + 1, by omega⟩) = R.zero := by
            dsimp [interleave, univF11, fromPairing]
            rw [if_neg (by omega), if_neg (by omega)]
            exact rSub_self R R.zero
          rw [hval, r_zero_mul, negPow_zero_val]
        · rw [dif_neg h]
      rw [hOO, r_add_zero]
      apply finSum_congr; intro i
      by_cases hji : j.1 < i.1
      · have hlt : 2 * j.1 + 1 < 2 * i.1 := by omega
        rw [dif_pos hlt, if_pos hji]
        have hval : univF11 R (interleave R v0 B v ⟨2 * j.1 + 1, by omega⟩)
            (interleave R v0 B v ⟨2 * i.1, by omega⟩) = R.neg (B i (v j)) := by
          dsimp [interleave, univF11, fromPairing]
          rw [if_neg (by omega), if_pos (by omega)]
          have hi' : (⟨2 * i.1 / 2, by omega⟩ : Fin (k + 1)) = i := by apply Fin.ext; dsimp; omega
          have hj' : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin (k + 1)) = j := by apply Fin.ext; dsimp; omega
          rw [hi', hj', zero_rSub]
        rw [hval, remove2_interleave_gt R v0 B v i j hji _ hAlt]
        have hB0' : ∀ r : Fin k, removeAt i B r v0 = R.zero := by
          intro r; dsimp [removeAt]; split <;> exact hB0 _
        rw [wedge2Pow_interleave R v0 k (removeAt i B) (removeAt j v) hB0']
        rw [r_neg_mul, negPow_mul_right, negPow_neg, ← negPow_succ, ← negPow_add]
        apply negPow_mod_eq R; omega
      · have hlt : ¬ (2 * j.1 + 1 < 2 * i.1) := by omega
        rw [dif_neg hlt, if_neg hji]
    refine Eq.trans (congrArg₂ R.add hE hO) ?_
    rw [← finSum_add]
    apply finSum_congr; intro i
    rw [← finSum_add]
    dsimp [wedge1]
    rw [← finSum_negPow]
    apply finSum_congr; intro j
    rw [← negPow_add]
    by_cases hij : i.1 ≤ j.1
    · have hji : ¬ (j.1 < i.1) := by omega
      rw [if_pos hij, if_neg hji, r_add_zero]
    · have hji : j.1 < i.1 := by omega
      rw [if_neg hij, if_pos hji, R.zero_add]

private theorem isAlt_reindex {A W : Type} (R : RingData A) {m n : Nat} (hmn : m = n)
    (η : (Fin m → W) → A) (hη : IsAltForm R η) :
    IsAltForm R (fun f : Fin n → W => η (fun t => f ⟨t.1, hmn ▸ t.2⟩)) := by
  subst hmn; exact hη

/-- General shifted `grouped`-to-`interleave` transformation: transforms a prefix of length `off`
followed by `grouped B v` into the same prefix followed by `interleave B v`. -/
private theorem isAlt_grouped_to_interleave {A V : Type} (R : RingData A) (v0 : V) :
    ∀ (k : Nat) {off : Nat}
      (η : (Fin (off + 2 * k) → ((V → A) × V)) → A),
      IsAltForm R η →
      ∀ (pref : Fin off → ((V → A) × V)) (B : Fin k → V → A) (v : Fin k → V),
      η (fun t => if h : t.1 < off then pref ⟨t.1, h⟩
                  else grouped R v0 B v ⟨t.1 - off, by omega⟩) =
      negPow R (k * (k - 1) / 2)
        (η (fun t => if h : t.1 < off then pref ⟨t.1, h⟩
                     else interleave R v0 B v ⟨t.1 - off, by omega⟩))
  | 0, off, _, _, _, _, _ => by
    have h0 : 0 * (0 - 1) / 2 = 0 := rfl
    rw [h0, negPow_zero]
    congr 1; funext t
    have ht : t.1 < off := by omega
    rw [dif_pos ht, dif_pos ht]
  | k + 1, off, η, hη, pref, B, v => by
    have hlen : off + 2 * (k + 1) = (off + 2) + 2 * k := by omega
    have hsl_bd : (off + 1) + k < off + 2 * (k + 1) := by omega
    let wG : Fin (off + 2 * (k + 1)) → ((V → A) × V) := fun t =>
      if h : t.1 < off then pref ⟨t.1, h⟩
      else grouped R v0 B v ⟨t.1 - off, by omega⟩
    let pref2 : Fin (off + 2) → ((V → A) × V) := fun t =>
      if h : t.1 < off then pref ⟨t.1, h⟩
      else if t.1 = off then (B 0, v0)
      else (fun _ => R.zero, v 0)
    let wM : Fin (off + 2 * (k + 1)) → ((V → A) × V) := fun t =>
      if h : t.1 < off + 2 then pref2 ⟨t.1, h⟩
      else grouped R v0 (fun i => B i.succ) (fun i => v i.succ) ⟨t.1 - (off + 2), by omega⟩
    have hsl : wM = slideLeft (m := off + 2 * k + 1) (off + 1) k hsl_bd wG := by
      funext t
      rw [slideLeft_eval]
      dsimp [wM, wG, pref2, grouped]
      by_cases h0 : t.1 < off
      · rw [dif_pos (by omega), dif_pos h0, if_pos (by omega), dif_pos h0]
      · by_cases h1 : t.1 = off
        · rw [dif_pos (by omega), dif_neg h0, if_pos h1, if_pos (by omega), dif_neg h0, dif_pos (by omega)]
          congr 1; congr 1; apply Fin.ext; dsimp; omega
        · by_cases h2 : t.1 = off + 1
          · rw [dif_pos (by omega), dif_neg h0, if_neg h1, if_neg (by omega), if_pos h2,
                dif_neg (by omega), dif_neg (by omega)]
            congr 1; congr 1; apply Fin.ext; dsimp; omega
          · have htge : off + 2 ≤ t.1 := by omega
            rw [dif_neg (by omega), if_neg (by omega), if_neg h2]
            by_cases h3 : t.1 ≤ off + 1 + k
            · have ha : t.1 - (off + 2) < k := by omega
              have hb : ¬ (t.1 - 1 < off) := by omega
              have hc : t.1 - 1 - off < k + 1 := by omega
              rw [if_pos h3, dif_pos ha, dif_neg hb, dif_pos hc]
              congr 1; congr 1; apply Fin.ext; dsimp [Fin.succ]; omega
            · have ha : ¬ (t.1 - (off + 2) < k) := by omega
              have hb : ¬ (t.1 < off) := by omega
              have hc : ¬ (t.1 - off < k + 1) := by omega
              rw [if_neg h3, dif_neg ha, dif_neg hb, dif_neg hc]
              congr 1; congr 1; apply Fin.ext; dsimp [Fin.succ]; omega
    have hstep1 : η wM = negPow R k (η wG) := by
      rw [hsl]
      exact isAlt_slideLeft R (m := off + 2 * k + 1) η hη (off + 1) k hsl_bd wG
    let η' : (Fin ((off + 2) + 2 * k) → ((V → A) × V)) → A :=
      fun f => η (fun t => f ⟨t.1, hlen ▸ t.2⟩)
    have hη' : IsAltForm R η' := isAlt_reindex R hlen η hη
    have hih := isAlt_grouped_to_interleave R v0 k η' hη' pref2 (fun i => B i.succ) (fun i => v i.succ)
    have hM_eq : η wM = η' (fun t => if h : t.1 < off + 2 then pref2 ⟨t.1, h⟩
        else grouped R v0 (fun i => B i.succ) (fun i => v i.succ) ⟨t.1 - (off + 2), by omega⟩) := rfl
    have hI_eq : η' (fun t => if h : t.1 < off + 2 then pref2 ⟨t.1, h⟩
        else interleave R v0 (fun i => B i.succ) (fun i => v i.succ) ⟨t.1 - (off + 2), by omega⟩) =
        η (fun t => if h : t.1 < off then pref ⟨t.1, h⟩
                    else interleave R v0 B v ⟨t.1 - off, by omega⟩) := by
      dsimp [η']
      congr 1; funext t
      dsimp [pref2, interleave]
      by_cases h0 : t.1 < off
      · rw [dif_pos (by omega), dif_pos h0, dif_pos h0]
      · rw [dif_neg h0]
        by_cases h1 : t.1 = off
        · rw [dif_pos (by omega), dif_neg h0, if_pos h1, if_pos (by omega)]
          congr 1; congr 1; apply Fin.ext; dsimp; omega
        · by_cases h2 : t.1 = off + 1
          · rw [dif_pos (by omega), dif_neg h0, if_neg h1, if_neg (by omega)]
            congr 1; congr 1; apply Fin.ext; dsimp; omega
          · rw [dif_neg (by omega)]
            have hpar : (t.1 - (off + 2)) % 2 = (t.1 - off) % 2 := by omega
            by_cases hp : (t.1 - off) % 2 = 0
            · rw [if_pos (by omega), if_pos hp]
              congr 1; congr 1; apply Fin.ext; dsimp [Fin.succ]; omega
            · rw [if_neg (by omega), if_neg hp]
              congr 1; congr 1; apply Fin.ext; dsimp [Fin.succ]; omega
    rw [hM_eq, hih, hI_eq] at hstep1
    have hcomb := congrArg (negPow R k) hstep1
    rw [← negPow_add, ← negPow_add] at hcomb
    have hkk : (k + k) % 2 = 0 % 2 := by omega
    rw [negPow_mod_eq R hkk, negPow_zero] at hcomb
    rw [← hcomb]
    apply negPow_mod_eq R
    have htri : (k + 1) * k / 2 = k + k * (k - 1) / 2 := by
      cases k with
      | zero => rfl
      | succ k' =>
        have h1 : (k' + 1 + 1) * (k' + 1) = 2 * (k' + 1) + (k' + 1) * k' := by
          rw [Nat.mul_comm (k' + 1) k', Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.two_mul]; omega
        rw [Nat.succ_sub_one, h1, Nat.mul_add_div (by omega)]
    rw [Nat.succ_sub_one, htri]

private theorem wedge2Pow_grouped {A V : Type} (R : RingData A) (v0 : V)
    (k : Nat) (B : Fin k → V → A) (v : Fin k → V) (hB0 : ∀ i : Fin k, B i v0 = R.zero) :
    wedge2Pow R k (univF11 R) (grouped R v0 B v) =
      negPow R (k * (k - 1) / 2) (antisymWedge R k B v) := by
  have hAlt := wedge2Pow_isAlt R (univF11 (V := V) R) (univF11_alt R) k
  have h0k : 2 * k = 0 + 2 * k := (Nat.zero_add (2 * k)).symm
  have h := isAlt_grouped_to_interleave R v0 k (off := 0)
    (fun f => wedge2Pow R k (univF11 R) (fun t => f ⟨t.1, h0k ▸ t.2⟩))
    (isAlt_reindex R h0k _ hAlt)
    Fin.elim0 B v
  dsimp at h
  rw [h, wedge2Pow_interleave R v0 k B v hB0]

private theorem part2 :
    ∀ (A V : Type) (R : RingData A) (v0 : V) (k : Nat)
        (B : Fin k → V → A) (v : Fin k → V),
      (∀ i : Fin k, B i v0 = R.zero) →
      IsAltForm R (wedge2Pow R k (univF11 (V := V) R)) ∧
      wedge2Pow R k (univF11 R) (interleave R v0 B v) = antisymWedge R k B v ∧
      wedge2Pow R k (univF11 R) (grouped R v0 B v) =
        negPow R (k * (k - 1) / 2) (antisymWedge R k B v) := by
  intro A V R v0 k B v hB0
  exact ⟨wedge2Pow_isAlt R (univF11 (V := V) R) (univF11_alt R) k,
         wedge2Pow_interleave R v0 k B v hB0,
         wedge2Pow_grouped R v0 k B v hB0⟩

/-! ### Section 6: Part 3 — Commutative collapse to `k! * (B_0 \wedge ... \wedge B_{k-1})` -/

private theorem finSum_removeAt_zero {A : Type} (R : RingData A) :
    ∀ (n : Nat) (h : Fin (n + 1) → A) (idx : Fin (n + 1)),
      h idx = R.zero → finSum R h = finSum R (removeAt idx h)
  | 0, h, idx, h0 => by
    dsimp [finSum, removeAt]
    have : idx = 0 := Fin.ext (by omega)
    rw [← this, h0, r_add_zero]
  | n + 1, h, ⟨0, hiv⟩, h0 => by
    change R.add (h ⟨0, hiv⟩) (finSum R (fun j : Fin (n + 1) => h j.succ)) =
      finSum R (removeAt ⟨0, hiv⟩ h)
    rw [h0, R.zero_add]
    apply finSum_congr; intro j; rfl
  | n + 1, h, ⟨iv' + 1, hiv⟩, h0 => by
    change R.add (h 0) (finSum R (fun j : Fin (n + 1) => h j.succ)) =
      R.add (removeAt ⟨iv' + 1, hiv⟩ h 0) (finSum R (fun j : Fin n => removeAt ⟨iv' + 1, hiv⟩ h j.succ))
    have h0' : (fun j : Fin (n + 1) => h j.succ) ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ = R.zero := h0
    rw [finSum_removeAt_zero R n (fun j => h j.succ) ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ h0']
    have hrem0 : removeAt ⟨iv' + 1, hiv⟩ h 0 = h 0 := rfl
    rw [hrem0]
    congr 1
    apply finSum_congr; intro j
    dsimp [removeAt, Fin.succ]
    by_cases hj : j.1 < iv'
    · rw [dif_pos hj, dif_pos (by omega)]
    · rw [dif_neg hj, dif_neg (by omega)]

private theorem finSum_tri_swap {A : Type} (R : RingData A) {m : Nat}
    (F : Fin (m + 2) → Fin (m + 1) → A) :
    finSum R (fun i : Fin (m + 2) => finSum R (fun j : Fin (m + 1) => F i j)) =
      finSum R (fun i : Fin (m + 2) => finSum R (fun j : Fin (m + 1) =>
        if h : j.1 < i.1 then F ⟨j.1, by omega⟩ ⟨i.1 - 1, by omega⟩
        else F ⟨j.1 + 1, by omega⟩ ⟨i.1, by omega⟩)) := by
  let G : Fin (m + 2) → Fin (m + 2) → A := fun a b =>
    if h1 : b.1 < a.1 then F a ⟨b.1, by omega⟩
    else if h2 : a.1 < b.1 then F a ⟨b.1 - 1, by omega⟩
    else R.zero
  have hrow1 : ∀ a : Fin (m + 2),
      finSum R (fun b : Fin (m + 2) => G a b) = finSum R (fun j : Fin (m + 1) => F a j) := by
    intro a
    rw [finSum_removeAt_zero R (m + 1) (G a) a (by dsimp [G]; rw [dif_neg (by omega), dif_neg (by omega)])]
    apply finSum_congr; intro j
    dsimp [removeAt, G]
    by_cases hj : j.1 < a.1
    · rw [dif_pos hj, if_pos hj]
    · rw [dif_neg hj, dif_neg (by omega), if_pos (by omega)]
  have hrow2 : ∀ b : Fin (m + 2),
      finSum R (fun a : Fin (m + 2) => G a b) =
        finSum R (fun j : Fin (m + 1) =>
          if h : j.1 < b.1 then F ⟨j.1, by omega⟩ ⟨b.1 - 1, by omega⟩
          else F ⟨j.1 + 1, by omega⟩ ⟨b.1, by omega⟩) := by
    intro b
    rw [finSum_removeAt_zero R (m + 1) (fun a => G a b) b (by dsimp [G]; rw [dif_neg (by omega), dif_neg (by omega)])]
    apply finSum_congr; intro j
    dsimp [removeAt, G]
    by_cases hj : j.1 < b.1
    · rw [dif_pos hj, dif_pos hj, dif_neg (by omega), dif_pos hj]
    · rw [dif_neg hj, dif_neg hj, dif_pos (by omega)]
  rw [← finSum_congr R hrow1, finSum_comm R]
  exact finSum_congr R hrow2

private theorem wedge1_wedge1_comm {A V : Type} (R : RingData A)
    (hcomm : ∀ x y : A, R.mul x y = R.mul y x) {m : Nat}
    (B1 B2 : V → A) (η : (Fin m → V) → A) (v : Fin (m + 2) → V) :
    wedge1 R B1 (wedge1 R B2 η) v = R.neg (wedge1 R B2 (wedge1 R B1 η) v) := by
  dsimp [wedge1]
  have hstep : ∀ (C1 C2 : V → A),
      finSum R (fun i : Fin (m + 2) =>
        negPow R i.1 (R.mul (C1 (v i))
          (finSum R (fun j : Fin (m + 1) =>
            negPow R j.1 (R.mul (C2 (removeAt i v j)) (η (removeAt j (removeAt i v)))))))) =
      finSum R (fun i : Fin (m + 2) =>
        finSum R (fun j : Fin (m + 1) =>
          negPow R (i.1 + j.1)
            (R.mul (R.mul (C1 (v i)) (C2 (removeAt i v j))) (η (removeAt j (removeAt i v)))))) := by
    intro C1 C2
    apply finSum_congr; intro i
    have hmul : ∀ (n : Nat) (c : A) (f : Fin n → A),
        R.mul c (finSum R f) = finSum R (fun j => R.mul c (f j)) := by
      intro n c f
      induction n with
      | zero => exact r_mul_zero R c
      | succ n ih => dsimp [finSum]; rw [R.left_distrib, ih]
    rw [hmul, ← finSum_negPow]
    apply finSum_congr; intro j
    rw [negPow_mul_right, ← negPow_add, R.mul_assoc]
  rw [hstep B1 B2, hstep B2 B1, finSum_tri_swap R, ← finSum_neg]
  apply finSum_congr; intro i
  rw [← finSum_neg]
  apply finSum_congr; intro j
  by_cases hj : j.1 < i.1
  · rw [dif_pos hj]
    have hrem : removeAt ⟨i.1 - 1, by omega⟩ (removeAt ⟨j.1, by omega⟩ v) =
        removeAt j (removeAt i v) := by
      funext t; dsimp [removeAt]
      by_cases h1 : t.1 < j.1
      · rw [dif_pos (by omega), dif_pos h1, dif_pos h1, dif_pos (by omega)]
      · rw [dif_neg h1]
        by_cases h2 : t.1 < i.1 - 1
        · rw [dif_pos h2, dif_neg h1, dif_pos (by omega)]
        · rw [dif_neg h2, dif_neg (by omega), dif_neg (by omega)]
    have hv1 : removeAt ⟨j.1, by omega⟩ v ⟨i.1 - 1, by omega⟩ = v i := by
      dsimp [removeAt]; rw [dif_neg (by omega)]; congr 1; apply Fin.ext; dsimp; omega
    have hv2 : removeAt i v j = v ⟨j.1, by omega⟩ := by
      dsimp [removeAt]; rw [dif_pos hj]
    rw [hrem, hv1, hv2, hcomm (B1 _) (B2 _)]
    have hpar : (j.1 + (i.1 - 1)) % 2 = (i.1 + j.1 + 1) % 2 := by omega
    rw [negPow_mod_eq R hpar, negPow_succ]
  · rw [dif_neg hj]
    have hrem : removeAt ⟨i.1, by omega⟩ (removeAt ⟨j.1 + 1, by omega⟩ v) =
        removeAt j (removeAt i v) := by
      funext t; dsimp [removeAt]
      by_cases h1 : t.1 < i.1
      · rw [dif_pos h1, dif_pos (by omega), dif_pos (by omega), dif_pos h1]
      · rw [dif_neg h1]
        by_cases h2 : t.1 < j.1
        · rw [dif_pos (by omega), dif_pos h2, dif_neg h1]
        · rw [dif_neg (by omega), dif_neg h2, dif_neg (by omega)]
    have hv1 : removeAt ⟨j.1 + 1, by omega⟩ v ⟨i.1, by omega⟩ = v i := by
      dsimp [removeAt]; split
      · rfl
      · omega
    have hv2 : removeAt i v j = v ⟨j.1 + 1, by omega⟩ := by
      dsimp [removeAt]; rw [dif_neg hj]
    rw [hrem, hv1, hv2, hcomm (B1 _) (B2 _)]
    have hpar : (j.1 + 1 + i.1) % 2 = (i.1 + j.1 + 1) % 2 := by omega
    rw [negPow_mod_eq R hpar, negPow_succ]

private theorem wedge1_pull_front_comm {A V : Type} (R : RingData A)
    (hcomm : ∀ x y : A, R.mul x y = R.mul y x) :
    ∀ (k : Nat) (i : Fin (k + 1)) (B : Fin (k + 1) → V → A) (v : Fin (k + 1) → V),
      wedge1 R (B i) (wedge1List R k (removeAt i B)) v =
        negPow R i.1 (wedge1List R (k + 1) B v)
  | 0, i, B, v => by
    have hi : i = 0 := Fin.ext (by omega)
    subst hi
    rfl
  | k + 1, i, B, v => by
    cases i with | mk iv hiv =>
    cases iv with
    | zero =>
      have hrem0 : removeAt ⟨0, hiv⟩ B = fun j : Fin (k + 1) => B j.succ := funext fun _ => rfl
      rw [hrem0]
      rfl
    | succ iv' =>
      have h0 : removeAt ⟨iv' + 1, hiv⟩ B 0 = B 0 := rfl
      have htail : (fun j : Fin k => removeAt ⟨iv' + 1, hiv⟩ B j.succ) =
          removeAt ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ (fun j : Fin (k + 1) => B j.succ) := by
        funext j; dsimp [removeAt, Fin.succ]
        by_cases hj : j.1 < iv'
        · rw [dif_pos (by omega), dif_pos hj]
        · rw [dif_neg (by omega), dif_neg hj]
      change wedge1 R (B ⟨iv' + 1, hiv⟩)
          (wedge1 R (removeAt ⟨iv' + 1, hiv⟩ B 0)
            (wedge1List R k (fun j => removeAt ⟨iv' + 1, hiv⟩ B j.succ))) v = _
      rw [h0, htail, wedge1_wedge1_comm R hcomm]
      have hih : wedge1 R (B ⟨iv' + 1, hiv⟩)
          (wedge1List R k (removeAt ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ (fun j => B j.succ))) =
          fun w => negPow R iv' (wedge1List R (k + 1) (fun j => B j.succ) w) := by
        funext w
        exact wedge1_pull_front_comm R hcomm k ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ (fun j => B j.succ) w
      rw [hih]
      dsimp [wedge1, wedge1List]
      rw [negPow_succ, ← finSum_negPow]
      congr 1
      apply finSum_congr; intro j
      rw [negPow_mul_right, ← negPow_add, Nat.add_comm, negPow_add]

private theorem wedge1_natMul {A V : Type} (R : RingData A) {m : Nat} (c : Nat)
    (B : V → A) (η : (Fin m → V) → A) (v : Fin (m + 1) → V) :
    wedge1 R B (fun w => natMul R c (η w)) v = natMul R c (wedge1 R B η v) := by
  dsimp [wedge1]
  rw [← finSum_natMul]
  apply finSum_congr; intro i
  rw [mul_natMul, natMul_negPow]

private theorem antisymWedge_comm {A V : Type} (R : RingData A)
    (hcomm : ∀ x y : A, R.mul x y = R.mul y x) :
    ∀ (k : Nat) (B : Fin k → V → A) (v : Fin k → V),
      antisymWedge R k B v = natMul R (fact k) (wedge1List R k B v)
  | 0, _, _ => by
    dsimp [antisymWedge, fact, natMul, wedge1List]
    exact (r_add_zero R R.one).symm
  | k + 1, B, v => by
    dsimp [antisymWedge]
    have hstep : ∀ i : Fin (k + 1),
        negPow R i.1 (wedge1 R (B i) (antisymWedge R k (removeAt i B)) v) =
          natMul R (fact k) (wedge1List R (k + 1) B v) := by
      intro i
      have hih : antisymWedge R k (removeAt i B) =
          fun w => natMul R (fact k) (wedge1List R k (removeAt i B) w) := by
        funext w; exact antisymWedge_comm R hcomm k (removeAt i B) w
      rw [hih, wedge1_natMul, wedge1_pull_front_comm R hcomm k i B v,
          natMul_negPow, ← negPow_add]
      have h2i : (i.1 + i.1) % 2 = 0 % 2 := by omega
      rw [negPow_mod_eq R h2i, negPow_zero]
    rw [finSum_congr R hstep, finSum_const, ← natMul_mul]
    rfl

private theorem part3 :
    ∀ (A V : Type) (R : RingData A) (v0 : V),
      (∀ x y : A, R.mul x y = R.mul y x) →
      ∀ (k : Nat) (B : Fin k → V → A) (v : Fin k → V),
        (∀ i : Fin k, B i v0 = R.zero) →
        antisymWedge R k B v = natMul R (fact k) (wedge1List R k B v) ∧
        wedge2Pow R k (univF11 R) (interleave R v0 B v) =
          natMul R (fact k) (wedge1List R k B v) ∧
        wedge2Pow R k (univF11 R) (grouped R v0 B v) =
          negPow R (k * (k - 1) / 2) (natMul R (fact k) (wedge1List R k B v)) := by
  intro A V R v0 hcomm k B v hB0
  have h1 := antisymWedge_comm R hcomm k B v
  have h2 := wedge2Pow_interleave R v0 k B v hB0
  have h3 := wedge2Pow_grouped R v0 k B v hB0
  rw [h1] at h2 h3
  exact ⟨h1, h2, h3⟩

/-! ### Section 7: Part 4 — Non-commutative cyclic trace identities for `k = 1, 2, 3` -/

private theorem tr_zero {A M : Type} {R : RingData A} {gM : AbGrp M} (T : CyclicTrace R gM) :
    T.tr R.zero = gM.zero := by
  apply g_add_left_cancel gM (T.tr R.zero)
  rw [← T.tr_add, R.zero_add, g_add_zero]

private theorem tr_neg {A M : Type} {R : RingData A} {gM : AbGrp M} (T : CyclicTrace R gM) (x : A) :
    T.tr (R.neg x) = gM.neg (T.tr x) := by
  apply g_add_left_cancel gM (T.tr x)
  rw [← T.tr_add, R.add_neg, tr_zero, gM.add_neg]

private theorem tr_mul3_cyclic {A M : Type} {R : RingData A} {gM : AbGrp M}
    (T : CyclicTrace R gM) (x y z : A) :
    T.tr (R.mul x (R.mul y z)) = T.tr (R.mul y (R.mul z x)) := by
  rw [T.tr_mul_comm x (R.mul y z), R.mul_assoc]

private theorem wedge1List2_expand {A V : Type} (R : RingData A)
    (B0 B1 : V → A) (v : Fin 2 → V) :
    wedge1List R 2 (fun i : Fin 2 => if i.1 = 0 then B0 else B1) v =
      R.add (R.mul (B0 (v 0)) (B1 (v 1))) (R.neg (R.mul (B0 (v 1)) (B1 (v 0)))) := by
  dsimp [wedge1List, wedge1, finSum, negPow, removeAt]
  simp only [R.mul_one, r_add_zero]

private theorem wedge1List3_expand {A V : Type} (R : RingData A)
    (B0 B1 B2 : V → A) (v : Fin 3 → V) :
    wedge1List R 3 (fun i : Fin 3 => if i.1 = 0 then B0 else if i.1 = 1 then B1 else B2) v =
      R.add
        (R.mul (B0 (v 0)) (R.add (R.mul (B1 (v 1)) (B2 (v 2))) (R.neg (R.mul (B1 (v 2)) (B2 (v 1))))))
        (R.add
          (R.neg (R.mul (B0 (v 1)) (R.add (R.mul (B1 (v 0)) (B2 (v 2))) (R.neg (R.mul (B1 (v 2)) (B2 (v 0)))))))
          (R.mul (B0 (v 2)) (R.add (R.mul (B1 (v 0)) (B2 (v 1))) (R.neg (R.mul (B1 (v 1)) (B2 (v 0))))))) := by
  dsimp [wedge1List, wedge1, finSum, negPow, removeAt]
  simp only [R.mul_one, r_add_zero]

private theorem tr_wedge3_cyclic {A V M : Type} {R : RingData A} {gM : AbGrp M}
    (T : CyclicTrace R gM) (B0 B1 B2 : V → A) (v : Fin 3 → V) :
    T.tr (wedge1List R 3 (fun i : Fin 3 => if i.1 = 0 then B0 else if i.1 = 1 then B1 else B2) v) =
    T.tr (wedge1List R 3 (fun i : Fin 3 => if i.1 = 0 then B1 else if i.1 = 1 then B2 else B0) v) := by
  rw [wedge1List3_expand, wedge1List3_expand]
  simp only [R.left_distrib, r_mul_neg, r_neg_add_distrib, r_neg_neg, T.tr_add, tr_neg]
  rw [tr_mul3_cyclic T (B0 (v 0)) (B1 (v 1)) (B2 (v 2)),
      tr_mul3_cyclic T (B0 (v 0)) (B1 (v 2)) (B2 (v 1)),
      tr_mul3_cyclic T (B0 (v 1)) (B1 (v 0)) (B2 (v 2)),
      tr_mul3_cyclic T (B0 (v 1)) (B1 (v 2)) (B2 (v 0)),
      tr_mul3_cyclic T (B0 (v 2)) (B1 (v 0)) (B2 (v 1)),
      tr_mul3_cyclic T (B0 (v 2)) (B1 (v 1)) (B2 (v 0))]
  have : Std.Associative gM.add := ⟨gM.add_assoc⟩
  have : Std.Commutative gM.add := ⟨gM.add_comm⟩
  ac_rfl

private theorem part4 :
    ∀ (A V M : Type) (R : RingData A) (gM : AbGrp M) (T : CyclicTrace R gM) (v0 : V),
      (∀ (B : Fin 1 → V → A) (v : Fin 1 → V), (∀ i, B i v0 = R.zero) →
        T.tr (wedge2Pow R 1 (univF11 R) (interleave R v0 B v)) =
          T.tr (wedge1List R 1 B v)) ∧
      (∀ (B : Fin 2 → V → A) (v : Fin 2 → V), (∀ i, B i v0 = R.zero) →
        T.tr (wedge2Pow R 2 (univF11 R) (interleave R v0 B v)) =
          natMulG gM 2 (T.tr (wedge1List R 2 B v))) ∧
      (∀ (B : Fin 3 → V → A) (v : Fin 3 → V), (∀ i, B i v0 = R.zero) →
        T.tr (wedge2Pow R 3 (univF11 R) (interleave R v0 B v)) =
          subG gM
            (natMulG gM 3 (T.tr (wedge1List R 3 B v)))
            (natMulG gM 3 (T.tr (wedge1List R 3 (swapAdj ⟨0, Nat.zero_lt_succ 1⟩ B) v)))) := by
  intro A V M R gM T v0
  refine ⟨?_, ?_, ?_⟩
  · intro B v hB0
    rw [wedge2Pow_interleave R v0 1 B v hB0]
    dsimp [antisymWedge, wedge1List, wedge1, finSum, negPow]
    rw [r_add_zero]
  · intro B v hB0
    rw [wedge2Pow_interleave R v0 2 B v hB0]
    have hB : B = fun i : Fin 2 => if i.1 = 0 then B 0 else B 1 := by
      funext i; cases i with | mk iv hiv => cases iv with | zero => rfl | succ iv' => cases iv' with | zero => rfl | succ _ => omega
    have hAnt : antisymWedge R 2 B v =
        R.add
          (R.add (R.mul (B 0 (v 0)) (B 1 (v 1))) (R.neg (R.mul (B 0 (v 1)) (B 1 (v 0)))))
          (R.neg (R.add (R.mul (B 1 (v 0)) (B 0 (v 1))) (R.neg (R.mul (B 1 (v 1)) (B 0 (v 0)))))) := by
      dsimp [antisymWedge, wedge1, finSum, negPow, removeAt]
      simp only [R.mul_one, r_add_zero]
    have hW : wedge1List R 2 B v =
        R.add (R.mul (B 0 (v 0)) (B 1 (v 1))) (R.neg (R.mul (B 0 (v 1)) (B 1 (v 0)))) := by
      conv => lhs; rw [hB]
      exact wedge1List2_expand R (B 0) (B 1) v
    rw [hAnt, hW]
    simp only [r_neg_add_distrib, r_neg_neg, T.tr_add, tr_neg, natMulG, g_add_zero]
    rw [T.tr_mul_comm (B 1 (v 0)) (B 0 (v 1)), T.tr_mul_comm (B 1 (v 1)) (B 0 (v 0))]
    have : Std.Associative gM.add := ⟨gM.add_assoc⟩
    have : Std.Commutative gM.add := ⟨gM.add_comm⟩
    ac_rfl
  · intro B v hB0
    rw [wedge2Pow_interleave R v0 3 B v hB0]
    let W3 (C0 C1 C2 : V → A) : A :=
      wedge1List R 3 (fun i : Fin 3 => if i.1 = 0 then C0 else if i.1 = 1 then C1 else C2) v
    have hB : B = fun i : Fin 3 => if i.1 = 0 then B 0 else if i.1 = 1 then B 1 else B 2 := by
      funext i; cases i with | mk iv hiv =>
      cases iv with | zero => rfl | succ iv' =>
      cases iv' with | zero => rfl | succ iv'' =>
      cases iv'' with | zero => rfl | succ _ => omega
    have hSwap : swapAdj ⟨0, Nat.zero_lt_succ 1⟩ B =
        fun i : Fin 3 => if i.1 = 0 then B 1 else if i.1 = 1 then B 0 else B 2 := by
      funext i; cases i with | mk iv hiv =>
      cases iv with | zero => rfl | succ iv' =>
      cases iv' with | zero => rfl | succ iv'' =>
      cases iv'' with | zero => rfl | succ _ => omega
    have hW1_add : ∀ {m : Nat} (C : V → A) (η1 η2 : (Fin m → V) → A) (w : Fin (m + 1) → V),
        wedge1 R C (fun u => R.add (η1 u) (η2 u)) w = R.add (wedge1 R C η1 w) (wedge1 R C η2 w) := by
      intro m C η1 η2 w
      dsimp [wedge1]
      rw [← finSum_add]
      apply finSum_congr; intro i
      rw [R.left_distrib, negPow_add_distrib]
    have hW1_neg : ∀ {m : Nat} (C : V → A) (η1 : (Fin m → V) → A) (w : Fin (m + 1) → V),
        wedge1 R C (fun u => R.neg (η1 u)) w = R.neg (wedge1 R C η1 w) := by
      intro m C η1 w
      dsimp [wedge1]
      rw [← finSum_neg]
      apply finSum_congr; intro i
      rw [r_mul_neg, negPow_neg]
    have hA2 : ∀ (C0 C1 : V → A) (w : Fin 2 → V),
        antisymWedge R 2 (fun i : Fin 2 => if i.1 = 0 then C0 else C1) w =
          R.add (wedge1List R 2 (fun i : Fin 2 => if i.1 = 0 then C0 else C1) w)
                (R.neg (wedge1List R 2 (fun i : Fin 2 => if i.1 = 0 then C1 else C0) w)) := by
      intro C0 C1 w
      dsimp [antisymWedge, wedge1List, wedge1, finSum, negPow, removeAt]
      simp only [R.mul_one, r_add_zero]
    have hStep3 : ∀ (C0 C1 C2 : V → A),
        wedge1 R C0 (antisymWedge R 2 (fun i : Fin 2 => if i.1 = 0 then C1 else C2)) v =
          R.add (W3 C0 C1 C2) (R.neg (W3 C0 C2 C1)) := by
      intro C0 C1 C2
      have hfn : antisymWedge R 2 (fun i : Fin 2 => if i.1 = 0 then C1 else C2) =
          fun w => R.add (wedge1List R 2 (fun i : Fin 2 => if i.1 = 0 then C1 else C2) w)
                         (R.neg (wedge1List R 2 (fun i : Fin 2 => if i.1 = 0 then C2 else C1) w)) := by
        funext w; exact hA2 C1 C2 w
      rw [hfn, hW1_add, hW1_neg]
      rfl
    have hR0 : removeAt (0 : Fin 3) B = fun i : Fin 2 => if i.1 = 0 then B 1 else B 2 := by
      funext i; cases i with | mk iv hiv => cases iv with | zero => rfl | succ iv' => cases iv' with | zero => rfl | succ _ => omega
    have hR1 : removeAt (1 : Fin 3) B = fun i : Fin 2 => if i.1 = 0 then B 0 else B 2 := by
      funext i; cases i with | mk iv hiv => cases iv with | zero => rfl | succ iv' => cases iv' with | zero => rfl | succ _ => omega
    have hR2 : removeAt (2 : Fin 3) B = fun i : Fin 2 => if i.1 = 0 then B 0 else B 1 := by
      funext i; cases i with | mk iv hiv => cases iv with | zero => rfl | succ iv' => cases iv' with | zero => rfl | succ _ => omega
    have hAnt : antisymWedge R 3 B v =
        R.add
          (R.add (W3 (B 0) (B 1) (B 2)) (R.neg (W3 (B 0) (B 2) (B 1))))
          (R.add
            (R.neg (R.add (W3 (B 1) (B 0) (B 2)) (R.neg (W3 (B 1) (B 2) (B 0)))))
            (R.add (W3 (B 2) (B 0) (B 1)) (R.neg (W3 (B 2) (B 1) (B 0))))) := by
      dsimp [antisymWedge, finSum, negPow]
      rw [r_add_zero]
      change R.add (wedge1 R (B 0) (antisymWedge R 2 (removeAt (0 : Fin 3) B)) v)
        (R.add (R.neg (wedge1 R (B 1) (antisymWedge R 2 (removeAt (1 : Fin 3) B)) v))
               (wedge1 R (B 2) (antisymWedge R 2 (removeAt (2 : Fin 3) B)) v)) = _
      rw [hR0, hR1, hR2, hStep3, hStep3, hStep3]
    rw [hAnt]
    have hW012 : wedge1List R 3 B v = W3 (B 0) (B 1) (B 2) := by
      dsimp [W3]; exact congrArg (fun f => wedge1List R 3 f v) hB
    have hW102 : wedge1List R 3 (swapAdj ⟨0, Nat.zero_lt_succ 1⟩ B) v = W3 (B 1) (B 0) (B 2) := by
      dsimp [W3]; exact congrArg (fun f => wedge1List R 3 f v) hSwap
    rw [hW012, hW102]
    have hc1 : T.tr (W3 (B 1) (B 2) (B 0)) = T.tr (W3 (B 0) (B 1) (B 2)) :=
      (tr_wedge3_cyclic T (B 0) (B 1) (B 2) v).symm
    have hc2 : T.tr (W3 (B 2) (B 0) (B 1)) = T.tr (W3 (B 0) (B 1) (B 2)) :=
      tr_wedge3_cyclic T (B 2) (B 0) (B 1) v
    have hd2 : T.tr (W3 (B 2) (B 1) (B 0)) = T.tr (W3 (B 1) (B 0) (B 2)) :=
      tr_wedge3_cyclic T (B 2) (B 1) (B 0) v
    have hd1 : T.tr (W3 (B 0) (B 2) (B 1)) = T.tr (W3 (B 1) (B 0) (B 2)) :=
      (tr_wedge3_cyclic T (B 0) (B 2) (B 1) v).trans hd2
    simp only [r_neg_add_distrib, r_neg_neg, T.tr_add, tr_neg, hc1, hc2, hd1, hd2,
               subG, natMulG, g_add_zero, g_neg_add_distrib]
    have : Std.Associative gM.add := ⟨gM.add_assoc⟩
    have : Std.Commutative gM.add := ⟨gM.add_comm⟩
    ac_rfl

/-! ### Section 8: Part 5 — Concrete `M_2(Z)` obstruction at `k = 3` -/

private theorem part5 :
    mat2Trace.tr (wedge2Pow mat2IntRing 3 (univF11 mat2IntRing)
        (interleave mat2IntRing (fun _ => (0 : Int)) mat2Forms stdBasis3)) = 3 ∧
      natMulG intAbGrp (fact 3)
        (mat2Trace.tr (wedge1List mat2IntRing 3 mat2Forms stdBasis3)) = 6 ∧
      mat2Trace.tr (wedge2Pow mat2IntRing 3 (univF11 mat2IntRing)
        (interleave mat2IntRing (fun _ => (0 : Int)) mat2Forms stdBasis3)) ≠
      natMulG intAbGrp (fact 3)
        (mat2Trace.tr (wedge1List mat2IntRing 3 mat2Forms stdBasis3)) := by
  have hB0 : ∀ i : Fin 3, mat2Forms i (fun _ => (0 : Int)) = mat2IntRing.zero := by
    intro i; cases i with | mk iv hiv =>
    cases iv with | zero => rfl | succ iv' =>
    cases iv' with | zero => rfl | succ iv'' =>
    cases iv'' with | zero => rfl | succ _ => omega
  have hB : mat2Forms = fun i : Fin 3 => if i.1 = 0 then mat2Forms 0 else if i.1 = 1 then mat2Forms 1 else mat2Forms 2 := by
    funext i; cases i with | mk iv hiv =>
    cases iv with | zero => rfl | succ iv' =>
    cases iv' with | zero => rfl | succ iv'' =>
    cases iv'' with | zero => rfl | succ _ => omega
  have hSwap : swapAdj ⟨0, Nat.zero_lt_succ 1⟩ mat2Forms =
      fun i : Fin 3 => if i.1 = 0 then mat2Forms 1 else if i.1 = 1 then mat2Forms 0 else mat2Forms 2 := by
    funext i; cases i with | mk iv hiv =>
    cases iv with | zero => rfl | succ iv' =>
    cases iv' with | zero => rfl | succ iv'' =>
    cases iv'' with | zero => rfl | succ _ => omega
  have hw1 : mat2Trace.tr (wedge1List mat2IntRing 3 mat2Forms stdBasis3) = 1 := by
    rw [congrArg (fun f => mat2Trace.tr (wedge1List mat2IntRing 3 f stdBasis3)) hB,
        wedge1List3_expand]
    rfl
  have hw2 : mat2Trace.tr (wedge1List mat2IntRing 3 (swapAdj ⟨0, Nat.zero_lt_succ 1⟩ mat2Forms) stdBasis3) = 0 := by
    rw [congrArg (fun f => mat2Trace.tr (wedge1List mat2IntRing 3 f stdBasis3)) hSwap,
        wedge1List3_expand]
    rfl
  have h1 : mat2Trace.tr (wedge2Pow mat2IntRing 3 (univF11 mat2IntRing)
      (interleave mat2IntRing (fun _ => (0 : Int)) mat2Forms stdBasis3)) = 3 := by
    rw [(part4 _ _ _ mat2IntRing intAbGrp mat2Trace (fun _ => (0 : Int))).2.2 mat2Forms stdBasis3 hB0,
        hw1, hw2]
    rfl
  have h2 : natMulG intAbGrp (fact 3)
      (mat2Trace.tr (wedge1List mat2IntRing 3 mat2Forms stdBasis3)) = 6 := by
    rw [hw1]
    rfl
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  omega

end OMA.P_mo_378897

theorem OMA.solution : type_of% @OMA.S_mo_378897.main := by
  exact ⟨OMA.P_mo_378897.part1a, OMA.P_mo_378897.part1b, OMA.P_mo_378897.part2,
         OMA.P_mo_378897.part3, OMA.P_mo_378897.part4, OMA.P_mo_378897.part5⟩
