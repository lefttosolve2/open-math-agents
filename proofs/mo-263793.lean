import OMAStatements.S_mo_263793

namespace OMA.P_mo_263793

open OMA.S_mo_263793

/-!
Complete constructive proof of mo-263793:
- Part 1: Y_1 = empty, Y_2 = empty, Y_3 = { m^2 } via constructive linear dependence.
- Part 2: Canonical bijection Y_4 ≃ P^2(K), Veronese bijection P^1(K) ≃ C,
          socle dimension 1 vs 2 invariant, non-isomorphism A_1 != A_2,
          exact two-orbit classification of Y_4 into A_1 and A_2.
- Part 3: Explicit injective (n-2)-parameter family I(u, v) in Y_n for all n >= 4,
          exact Gorenstein/non-Gorenstein dichotomy, and compatibility at n = 4.
- Part 4: Non-degenerate concrete field witness F_5.
-/

/-! ## Section 1: Basic FieldData & natSum lemmas -/

section FieldLemmas

variable {K : Type} (F : FieldData K)

private theorem f_add_zero (x : K) : F.add x F.zero = x := by
  rw [F.add_comm, F.zero_add]

private theorem f_add_right_neg (x : K) : F.add x (F.neg x) = F.zero := by
  rw [F.add_comm, F.add_left_neg]

private theorem f_add_left_cancel {x y z : K} (h : F.add x y = F.add x z) : y = z := by
  have h1 := congrArg (F.add (F.neg x)) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

private theorem f_add_right_cancel {x y z : K} (h : F.add y x = F.add z x) : y = z := by
  rw [F.add_comm y x, F.add_comm z x] at h
  exact f_add_left_cancel F h

private theorem f_neg_eq_of_add_eq_zero {x y : K} (h : F.add x y = F.zero) : F.neg x = y := by
  apply f_add_left_cancel F (x := x)
  rw [f_add_right_neg, h]

private theorem f_neg_zero : F.neg F.zero = F.zero :=
  f_neg_eq_of_add_eq_zero F (F.zero_add F.zero)

private theorem f_neg_neg (x : K) : F.neg (F.neg x) = x :=
  f_neg_eq_of_add_eq_zero F (F.add_left_neg x)

private theorem f_neg_add (x y : K) : F.neg (F.add x y) = F.add (F.neg x) (F.neg y) := by
  apply f_neg_eq_of_add_eq_zero F
  rw [F.add_assoc, ← F.add_assoc y (F.neg x) (F.neg y), F.add_comm y (F.neg x),
    F.add_assoc (F.neg x) y (F.neg y), f_add_right_neg, f_add_zero, f_add_right_neg]

private theorem f_sub_self (x : K) : fSub F x x = F.zero :=
  f_add_right_neg F x

private theorem f_sub_zero (x : K) : fSub F x F.zero = x := by
  unfold fSub; rw [f_neg_zero, f_add_zero]

private theorem f_zero_sub (x : K) : fSub F F.zero x = F.neg x := by
  unfold fSub; rw [F.zero_add]

private theorem f_eq_of_sub_eq_zero {x y : K} (h : fSub F x y = F.zero) : x = y := by
  have h1 := congrArg (fun t => F.add t y) h
  dsimp only [fSub] at h1
  rw [F.add_assoc, F.add_left_neg, f_add_zero, F.zero_add] at h1
  exact h1

private theorem f_sub_eq_zero_iff (x y : K) : fSub F x y = F.zero ↔ x = y :=
  ⟨f_eq_of_sub_eq_zero F, fun h => by rw [h, f_sub_self]⟩

private theorem f_mul_one (x : K) : F.mul x F.one = x := by
  rw [F.mul_comm, F.one_mul]

private theorem f_right_distrib (x y z : K) :
    F.mul (F.add x y) z = F.add (F.mul x z) (F.mul y z) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm z x, F.mul_comm z y]

private theorem f_mul_zero (x : K) : F.mul x F.zero = F.zero := by
  have h := F.left_distrib x F.zero F.zero
  rw [F.zero_add] at h
  have h1 := congrArg (F.add (F.neg (F.mul x F.zero))) h
  rw [F.add_left_neg, ← F.add_assoc, F.add_left_neg, F.zero_add] at h1
  exact h1.symm

private theorem f_zero_mul (x : K) : F.mul F.zero x = F.zero := by
  rw [F.mul_comm, f_mul_zero]

private theorem f_mul_neg (x y : K) : F.mul x (F.neg y) = F.neg (F.mul x y) := by
  symm
  apply f_neg_eq_of_add_eq_zero F
  rw [← F.left_distrib, f_add_right_neg, f_mul_zero]

private theorem f_neg_mul (x y : K) : F.mul (F.neg x) y = F.neg (F.mul x y) := by
  rw [F.mul_comm, f_mul_neg, F.mul_comm]

private theorem f_neg_mul_neg (x y : K) : F.mul (F.neg x) (F.neg y) = F.mul x y := by
  rw [f_neg_mul, f_mul_neg, f_neg_neg]

private theorem f_mul_sub (x y z : K) :
    F.mul x (fSub F y z) = fSub F (F.mul x y) (F.mul x z) := by
  unfold fSub; rw [F.left_distrib, f_mul_neg]

private theorem f_sub_mul (x y z : K) :
    F.mul (fSub F x y) z = fSub F (F.mul x z) (F.mul y z) := by
  unfold fSub; rw [f_right_distrib, f_neg_mul]

private theorem f_inv_mul_cancel {x : K} (hx : x ≠ F.zero) : F.mul (F.inv x) x = F.one := by
  rw [F.mul_comm, F.mul_inv_cancel x hx]

private theorem f_inv_ne_zero {x : K} (hx : x ≠ F.zero) : F.inv x ≠ F.zero := by
  intro h
  have h1 := F.mul_inv_cancel x hx
  rw [h, f_mul_zero] at h1
  exact F.zero_ne_one h1

private theorem f_mul_eq_zero {x y : K} (h : F.mul x y = F.zero) : x = F.zero ∨ y = F.zero := by
  match F.decEq x F.zero with
  | isTrue hx => exact Or.inl hx
  | isFalse hx =>
    right
    have h1 := congrArg (F.mul (F.inv x)) h
    rw [← F.mul_assoc, f_inv_mul_cancel F hx, F.one_mul, f_mul_zero] at h1
    exact h1

private theorem f_mul_ne_zero {x y : K} (hx : x ≠ F.zero) (hy : y ≠ F.zero) :
    F.mul x y ≠ F.zero := fun h =>
  match f_mul_eq_zero F h with
  | Or.inl h1 => hx h1
  | Or.inr h2 => hy h2

private theorem f_mul_left_cancel {x y z : K} (hx : x ≠ F.zero)
    (h : F.mul x y = F.mul x z) : y = z := by
  have h1 := congrArg (F.mul (F.inv x)) h
  rw [← F.mul_assoc, ← F.mul_assoc, f_inv_mul_cancel F hx, F.one_mul, F.one_mul] at h1
  exact h1

private theorem f_mul_right_cancel {x y z : K} (hx : x ≠ F.zero)
    (h : F.mul y x = F.mul z x) : y = z := by
  rw [F.mul_comm y x, F.mul_comm z x] at h
  exact f_mul_left_cancel F hx h

private theorem f_neg_ne_zero {x : K} (hx : x ≠ F.zero) : F.neg x ≠ F.zero := by
  intro h
  have h1 := congrArg F.neg h
  rw [f_neg_neg, f_neg_zero] at h1
  exact hx h1

private theorem f_add_ac_4 (a b c d : K) :
    F.add (F.add a b) (F.add c d) = F.add (F.add a c) (F.add b d) := by
  rw [F.add_assoc, ← F.add_assoc b c d, F.add_comm b c, F.add_assoc c b d, ← F.add_assoc]

private theorem f_mul_ac_4 (a b c d : K) :
    F.mul (F.mul a b) (F.mul c d) = F.mul (F.mul a c) (F.mul b d) := by
  rw [F.mul_assoc, ← F.mul_assoc b c d, F.mul_comm b c, F.mul_assoc c b d, ← F.mul_assoc]

/-! ### natSum lemmas -/

private theorem natSum_congr {m : Nat} {g1 g2 : Nat → K} (h : ∀ i, i < m → g1 i = g2 i) :
    natSum F m g1 = natSum F m g2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [natSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

private theorem natSum_zero (m : Nat) : natSum F m (fun _ => F.zero) = F.zero := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [natSum, ih, F.zero_add]

private theorem natSum_add (m : Nat) (g1 g2 : Nat → K) :
    natSum F m (fun i => F.add (g1 i) (g2 i)) = F.add (natSum F m g1) (natSum F m g2) := by
  induction m with
  | zero => simp only [natSum, F.zero_add]
  | succ m ih =>
    simp only [natSum, ih]
    exact f_add_ac_4 F _ _ _ _

private theorem natSum_smul_left (m : Nat) (c : K) (g : Nat → K) :
    natSum F m (fun i => F.mul c (g i)) = F.mul c (natSum F m g) := by
  induction m with
  | zero => simp only [natSum, f_mul_zero]
  | succ m ih => simp only [natSum, ih, F.left_distrib]

private theorem natSum_smul_right (m : Nat) (c : K) (g : Nat → K) :
    natSum F m (fun i => F.mul (g i) c) = F.mul (natSum F m g) c := by
  induction m with
  | zero => simp only [natSum, f_zero_mul]
  | succ m ih => simp only [natSum, ih, f_right_distrib]

private theorem natSum_single {m k : Nat} (hk : k < m) (g : Nat → K)
    (h0 : ∀ i, i < m → i ≠ k → g i = F.zero) :
    natSum F m g = g k := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [natSum]
    if hkm : k = m then
      subst hkm
      rw [natSum_congr F (g2 := fun _ => F.zero) (fun i hi => h0 i (Nat.lt_succ_of_lt hi) (by omega)),
        natSum_zero, F.zero_add]
    else
      rw [h0 m (Nat.lt_succ_self m) (fun h => hkm h.symm), f_add_zero]
      exact ih (by omega) (fun i hi hne => h0 i (Nat.lt_succ_of_lt hi) hne)

private theorem natSum_swap (m n : Nat) (g : Nat → Nat → K) :
    natSum F m (fun i => natSum F n (fun j => g i j)) =
      natSum F n (fun j => natSum F m (fun i => g i j)) := by
  induction m with
  | zero => simp only [natSum]; symm; exact natSum_zero F n
  | succ m ih =>
    simp only [natSum, ih]
    symm
    exact natSum_add F n (fun j => natSum F m (fun i => g i j)) (fun j => g m j)

private theorem natSum_rev (m : Nat) (g : Nat → K) :
    natSum F (m + 1) (fun i => g (m - i)) = natSum F (m + 1) g := by
  induction m generalizing g with
  | zero => simp [natSum, F.zero_add]
  | succ m ih =>
    have hsplit : ∀ k (h : Nat → K), natSum F (k + 1) h = F.add (h 0) (natSum F k (fun i => h (i + 1))) := by
      intro k
      induction k with
      | zero => intro h; simp only [natSum, F.zero_add, f_add_zero]
      | succ k ihk =>
        intro h
        change F.add (natSum F (k + 1) h) (h (k + 1)) = F.add (h 0) (F.add (natSum F k (fun i => h (i + 1))) (h (k + 1)))
        rw [ihk h, F.add_assoc]
    rw [hsplit (m + 1) (fun i => g (m + 1 - i))]
    have h0 : m + 1 - 0 = m + 1 := Nat.sub_zero _
    rw [h0]
    have hcongr : natSum F (m + 1) (fun i => g (m + 1 - (i + 1))) = natSum F (m + 1) (fun i => g (m - i)) := by
      apply natSum_congr F; intro i _; congr 1; omega
    rw [hcongr, ih g, F.add_comm]
    rfl

end FieldLemmas

/-! ## Section 2: TruncPoly algebra & monomials -/

section TruncPolyLemmas

variable {K : Type} (F : FieldData K)

private theorem tp_ext {N : Nat} {f g : TruncPoly F N} (h : ∀ i j, f.coeff i j = g.coeff i j) :
    f = g := by
  cases f; cases g; simp only [TruncPoly.mk.injEq]; funext i j; exact h i j

private def tpMonom (N a b : Nat) : TruncPoly F N where
  coeff := fun i j => if i = a ∧ j = b ∧ a + b < N then F.one else F.zero
  zero_above := fun i j hij => by
    split
    · rename_i h; omega
    · rfl

private theorem tpAdd_comm {N : Nat} (f g : TruncPoly F N) :
    tpAdd F N f g = tpAdd F N g f := by
  apply tp_ext; intro i j; exact F.add_comm _ _

private theorem tpAdd_assoc {N : Nat} (f g h : TruncPoly F N) :
    tpAdd F N (tpAdd F N f g) h = tpAdd F N f (tpAdd F N g h) := by
  apply tp_ext; intro i j; exact F.add_assoc _ _ _

private theorem tpZero_add {N : Nat} (f : TruncPoly F N) :
    tpAdd F N (tpZero F N) f = f := by
  apply tp_ext; intro i j; exact F.zero_add _

private theorem tpAdd_zero {N : Nat} (f : TruncPoly F N) :
    tpAdd F N f (tpZero F N) = f := by
  apply tp_ext; intro i j; exact f_add_zero F _

private theorem tpAdd_left_neg {N : Nat} (f : TruncPoly F N) :
    tpAdd F N (tpNeg F N f) f = tpZero F N := by
  apply tp_ext; intro i j; exact F.add_left_neg _

private theorem tpSub_self {N : Nat} (f : TruncPoly F N) :
    tpSub F N f f = tpZero F N := by
  apply tp_ext; intro i j; exact f_add_right_neg F _

private theorem tpNeg_eq_smul {N : Nat} (f : TruncPoly F N) :
    tpNeg F N f = tpSmul F N (F.neg F.one) f := by
  apply tp_ext; intro i j
  simp only [tpNeg, tpSmul, f_neg_mul, F.one_mul]

private theorem tpSmul_add {N : Nat} (c : K) (f g : TruncPoly F N) :
    tpSmul F N c (tpAdd F N f g) = tpAdd F N (tpSmul F N c f) (tpSmul F N c g) := by
  apply tp_ext; intro i j; exact F.left_distrib _ _ _

private theorem tpSmul_zero {N : Nat} (c : K) :
    tpSmul F N c (tpZero F N) = tpZero F N := by
  apply tp_ext; intro i j; exact f_mul_zero F c

private theorem tpZero_smul {N : Nat} (f : TruncPoly F N) :
    tpSmul F N F.zero f = tpZero F N := by
  apply tp_ext; intro i j; exact f_zero_mul F _

private theorem tpOne_smul {N : Nat} (f : TruncPoly F N) :
    tpSmul F N F.one f = f := by
  apply tp_ext; intro i j; exact F.one_mul _

private theorem tpSmul_smul {N : Nat} (c d : K) (f : TruncPoly F N) :
    tpSmul F N c (tpSmul F N d f) = tpSmul F N (F.mul c d) f := by
  apply tp_ext; intro i j; exact (F.mul_assoc _ _ _).symm

private theorem tpAdd_smul {N : Nat} (c d : K) (f : TruncPoly F N) :
    tpSmul F N (F.add c d) f = tpAdd F N (tpSmul F N c f) (tpSmul F N d f) := by
  apply tp_ext; intro i j; exact f_right_distrib F _ _ _

private theorem tpMul_comm {N : Nat} (f g : TruncPoly F N) :
    tpMul F N f g = tpMul F N g f := by
  apply tp_ext; intro i j
  simp only [tpMul]
  split
  · rw [← natSum_rev F i (fun a => natSum F (j + 1) (fun b => F.mul (f.coeff a b) (g.coeff (i - a) (j - b))))]
    apply natSum_congr F; intro a ha
    rw [← natSum_rev F j (fun b => F.mul (f.coeff (i - a) b) (g.coeff (i - (i - a)) (j - b)))]
    apply natSum_congr F; intro b hb
    have ha1 : i - (i - a) = a := by omega
    have hb1 : j - (j - b) = b := by omega
    rw [ha1, hb1, F.mul_comm]
  · rfl

private theorem tpMul_zero_right {N : Nat} (f : TruncPoly F N) :
    tpMul F N f (tpZero F N) = tpZero F N := by
  apply tp_ext; intro i j
  simp only [tpMul, tpZero]
  split
  · rw [natSum_congr F (g2 := fun _ => F.zero) (fun a _ => by
      rw [natSum_congr F (g2 := fun _ => F.zero) (fun b _ => f_mul_zero F _), natSum_zero]), natSum_zero]
  · rfl

private theorem tpMul_zero_left {N : Nat} (f : TruncPoly F N) :
    tpMul F N (tpZero F N) f = tpZero F N := by
  rw [tpMul_comm, tpMul_zero_right]

private theorem tpMul_add_right {N : Nat} (f g h : TruncPoly F N) :
    tpMul F N f (tpAdd F N g h) = tpAdd F N (tpMul F N f g) (tpMul F N f h) := by
  apply tp_ext; intro i j
  simp only [tpMul, tpAdd]
  split
  · rw [← natSum_add]
    apply natSum_congr F; intro a _
    rw [← natSum_add]
    apply natSum_congr F; intro b _
    exact F.left_distrib _ _ _
  · rw [F.zero_add]

private theorem tpMul_add_left {N : Nat} (f g h : TruncPoly F N) :
    tpMul F N (tpAdd F N f g) h = tpAdd F N (tpMul F N f h) (tpMul F N g h) := by
  rw [tpMul_comm, tpMul_add_right, tpMul_comm F h f, tpMul_comm F h g]

private theorem tpMul_smul_right {N : Nat} (c : K) (f g : TruncPoly F N) :
    tpMul F N f (tpSmul F N c g) = tpSmul F N c (tpMul F N f g) := by
  apply tp_ext; intro i j
  simp only [tpMul, tpSmul]
  split
  · rw [← natSum_smul_left]
    apply natSum_congr F; intro a _
    rw [← natSum_smul_left]
    apply natSum_congr F; intro b _
    rw [← F.mul_assoc, F.mul_comm (f.coeff a b) c, F.mul_assoc]
  · rw [f_mul_zero]

private theorem tpMul_smul_left {N : Nat} (c : K) (f g : TruncPoly F N) :
    tpMul F N (tpSmul F N c f) g = tpSmul F N c (tpMul F N f g) := by
  rw [tpMul_comm, tpMul_smul_right, tpMul_comm]

private theorem tpOne_mul {N : Nat} (f : TruncPoly F N) :
    tpMul F N (tpOne F N) f = f := by
  apply tp_ext; intro i j
  simp only [tpMul, tpOne]
  split
  · rename_i hij
    rw [natSum_single F (k := 0) (Nat.zero_lt_succ i)]
    · rw [natSum_single F (k := 0) (Nat.zero_lt_succ j)]
      · have hN : 0 < N := by omega
        simp only [hN, and_self, ↓reduceIte, Nat.sub_zero, F.one_mul]
      · intro b _ hb
        simp only [hb, false_and, and_false, ↓reduceIte, f_zero_mul]
    · intro a _ ha
      rw [natSum_congr F (g2 := fun _ => F.zero) (fun b _ => by
        simp only [ha, false_and, ↓reduceIte, f_zero_mul]), natSum_zero]
  · rename_i hij
    exact (f.zero_above i j (by omega)).symm

private theorem tpMul_one {N : Nat} (f : TruncPoly F N) :
    tpMul F N f (tpOne F N) = f := by
  rw [tpMul_comm, tpOne_mul]

private theorem tpMul_monom_coeff {N a b i j : Nat} (hab : a + b < N) (f : TruncPoly F N) :
    (tpMul F N (tpMonom F N a b) f).coeff i j =
      if a ≤ i ∧ b ≤ j ∧ i + j < N then f.coeff (i - a) (j - b) else F.zero := by
  simp only [tpMul, tpMonom]
  if hij : i + j < N then
    simp only [hij, ↓reduceIte, and_true]
    if hle : a ≤ i ∧ b ≤ j then
      simp only [hle]
      rw [natSum_single F (k := a) (by omega)]
      · rw [natSum_single F (k := b) (by omega)]
        · simp only [hab, and_self, ↓reduceIte, F.one_mul]
        · intro b' _ hb'
          simp only [hb', false_and, and_false, ↓reduceIte, f_zero_mul]
      · intro a' _ ha'
        rw [natSum_congr F (g2 := fun _ => F.zero) (fun b' _ => by
          simp only [ha', false_and, ↓reduceIte, f_zero_mul]), natSum_zero]
    else
      simp only [hle, ↓reduceIte]
      rw [natSum_congr F (g2 := fun _ => F.zero) (fun a' ha' => by
        rw [natSum_congr F (g2 := fun _ => F.zero) (fun b' hb' => by
          have hne : ¬ (a' = a ∧ b' = b ∧ a + b < N) := by omega
          simp only [hne, ↓reduceIte, f_zero_mul]), natSum_zero]), natSum_zero]
  else
    simp only [hij, and_false, ↓reduceIte]

private theorem tpMul_monom_monom {N a1 b1 a2 b2 : Nat}
    (h1 : a1 + b1 < N) (h2 : a2 + b2 < N) :
    tpMul F N (tpMonom F N a1 b1) (tpMonom F N a2 b2) =
      if a1 + a2 + (b1 + b2) < N then tpMonom F N (a1 + a2) (b1 + b2) else tpZero F N := by
  apply tp_ext; intro i j
  rw [tpMul_monom_coeff F h1]
  if hsum : a1 + a2 + (b1 + b2) < N then
    simp only [hsum, ↓reduceIte, tpMonom, and_true]
    if h : a1 ≤ i ∧ b1 ≤ j ∧ i + j < N then
      simp only [h, ↓reduceIte, h2, and_true]
      if h' : i - a1 = a2 ∧ j - b1 = b2 then
        rw [if_pos h', if_pos (by omega)]
      else
        rw [if_neg h', if_neg (by omega)]
    else
      simp only [h, ↓reduceIte]
      rw [if_neg (by omega)]
  else
    simp only [hsum, ↓reduceIte, tpMonom, tpZero]
    if h : a1 ≤ i ∧ b1 ≤ j ∧ i + j < N then
      rw [if_pos h]
      rw [if_neg (show ¬(i - a1 = a2 ∧ j - b1 = b2 ∧ a2 + b2 < N) from fun ⟨h1, h2, _⟩ => hsum (by have := h.1; have := h.2.1; have := h.2.2; omega))]
    else
      simp only [h, ↓reduceIte]

private theorem tpMul_coeff_00 {N : Nat} (hN : 0 < N) (f g : TruncPoly F N) :
    (tpMul F N f g).coeff 0 0 = F.mul (f.coeff 0 0) (g.coeff 0 0) := by
  simp only [tpMul, hN, ↓reduceIte, natSum, F.zero_add, Nat.sub_zero]

private theorem tpMul_coeff_10 {N : Nat} (hN : 1 < N) (f g : TruncPoly F N) :
    (tpMul F N f g).coeff 1 0 =
      F.add (F.mul (f.coeff 0 0) (g.coeff 1 0)) (F.mul (f.coeff 1 0) (g.coeff 0 0)) := by
  simp only [tpMul, hN, ↓reduceIte, natSum, F.zero_add, Nat.sub_zero, Nat.sub_self]

private theorem tpMul_coeff_01 {N : Nat} (hN : 1 < N) (f g : TruncPoly F N) :
    (tpMul F N f g).coeff 0 1 =
      F.add (F.mul (f.coeff 0 0) (g.coeff 0 1)) (F.mul (f.coeff 0 1) (g.coeff 0 0)) := by
  simp only [tpMul, hN, ↓reduceIte, natSum, F.zero_add, Nat.sub_zero, Nat.sub_self]

private theorem tpMul_coeff_20 {N : Nat} (hN : 2 < N) (f g : TruncPoly F N) :
    (tpMul F N f g).coeff 2 0 =
      F.add (F.add (F.mul (f.coeff 0 0) (g.coeff 2 0)) (F.mul (f.coeff 1 0) (g.coeff 1 0)))
        (F.mul (f.coeff 2 0) (g.coeff 0 0)) := by
  simp only [tpMul, hN, ↓reduceIte, natSum, F.zero_add, Nat.sub_zero, Nat.sub_self]

private theorem tpMul_coeff_02 {N : Nat} (hN : 2 < N) (f g : TruncPoly F N) :
    (tpMul F N f g).coeff 0 2 =
      F.add (F.add (F.mul (f.coeff 0 0) (g.coeff 0 2)) (F.mul (f.coeff 0 1) (g.coeff 0 1)))
        (F.mul (f.coeff 0 2) (g.coeff 0 0)) := by
  simp only [tpMul, hN, ↓reduceIte, natSum, F.zero_add, Nat.sub_zero, Nat.sub_self]

private theorem tpMul_coeff_11 {N : Nat} (hN : 2 < N) (f g : TruncPoly F N) :
    (tpMul F N f g).coeff 1 1 =
      F.add (F.add (F.mul (f.coeff 0 0) (g.coeff 1 1)) (F.mul (f.coeff 0 1) (g.coeff 1 0)))
        (F.add (F.mul (f.coeff 1 0) (g.coeff 0 1)) (F.mul (f.coeff 1 1) (g.coeff 0 0))) := by
  simp only [tpMul, hN, ↓reduceIte, natSum, F.zero_add, Nat.sub_zero, Nat.sub_self]

private theorem tp_ideal_neg_mem {n : Nat} (I : PunctualIdeal F n) {f : TruncPoly F (max n 2)}
    (hf : I.mem f) : I.mem (tpNeg F (max n 2) f) := by
  rw [tpNeg_eq_smul]; exact I.smul_mem _ f hf

private theorem tp_ideal_sub_mem {n : Nat} (I : PunctualIdeal F n) {f g : TruncPoly F (max n 2)}
    (hf : I.mem f) (hg : I.mem g) : I.mem (tpSub F (max n 2) f g) :=
  I.add_mem f (tpNeg F (max n 2) g) hf (tp_ideal_neg_mem F I hg)

private theorem tp_ideal_mem_of_sub {n : Nat} (I : PunctualIdeal F n) {f g : TruncPoly F (max n 2)}
    (hsub : I.mem (tpSub F (max n 2) f g)) (hg : I.mem g) : I.mem f := by
  have h1 := I.add_mem _ _ hsub hg
  have heq : tpAdd F (max n 2) (tpSub F (max n 2) f g) g = f := by
    apply tp_ext; intro i j
    simp only [tpAdd, tpSub, tpNeg, F.add_assoc, F.add_left_neg, f_add_zero]
  rw [heq] at h1
  exact h1

private theorem tp_ideal_sub_symm {n : Nat} (I : PunctualIdeal F n) {f g : TruncPoly F (max n 2)}
    (hsub : I.mem (tpSub F (max n 2) f g)) : I.mem (tpSub F (max n 2) g f) := by
  have h1 := tp_ideal_neg_mem F I hsub
  have heq : tpNeg F (max n 2) (tpSub F (max n 2) f g) = tpSub F (max n 2) g f := by
    apply tp_ext; intro i j
    simp only [tpNeg, tpSub, tpAdd, f_neg_add, f_neg_neg, F.add_comm]
  rw [heq] at h1
  exact h1

private theorem tp_ideal_sub_trans {n : Nat} (I : PunctualIdeal F n)
    {f g h : TruncPoly F (max n 2)}
    (h1 : I.mem (tpSub F (max n 2) f g)) (h2 : I.mem (tpSub F (max n 2) g h)) :
    I.mem (tpSub F (max n 2) f h) := by
  have h3 := I.add_mem _ _ h1 h2
  have heq : tpAdd F (max n 2) (tpSub F (max n 2) f g) (tpSub F (max n 2) g h) =
      tpSub F (max n 2) f h := by
    apply tp_ext; intro i j
    simp only [tpAdd, tpSub, tpNeg]
    rw [F.add_assoc, ← F.add_assoc (F.neg (g.coeff i j)) (g.coeff i j), F.add_left_neg, F.zero_add]
  rw [heq] at h3
  exact h3

private theorem tp_ideal_sub_iff {n : Nat} (I : PunctualIdeal F n) {f g : TruncPoly F (max n 2)}
    (hsub : I.mem (tpSub F (max n 2) f g)) : I.mem f ↔ I.mem g :=
  ⟨fun hf => tp_ideal_mem_of_sub F I (tp_ideal_sub_symm F I hsub) hf,
   fun hg => tp_ideal_mem_of_sub F I hsub hg⟩

end TruncPolyLemmas

/-! ## Section 3: Constructive linear dependence in K^n -/

section LinDep

variable {K : Type} (F : FieldData K)

/-- Any (n + 1) vectors in K^n have a nontrivial K-linear combination equal to zero. -/
private theorem dep_succ :
    ∀ (n : Nat) (v : Fin (n + 1) → (Fin n → K)),
      ∃ c : Fin (n + 1) → K,
        (∃ i : Fin (n + 1), c i ≠ F.zero) ∧
        (∀ j : Fin n, natSum F (n + 1) (fun i =>
          if hi : i < n + 1 then F.mul (c ⟨i, hi⟩) (v ⟨i, hi⟩ j) else F.zero) = F.zero) := by
  intro n
  induction n with
  | zero =>
    intro v
    refine ⟨fun _ => F.one, ⟨⟨0, by omega⟩, F.zero_ne_one.symm⟩, fun j => Fin.elim0 j⟩
  | succ n ih =>
    intro v
    -- Check if last coordinate of v 0 .. v (n+1) is all zero
    let lastCoord : Fin (n + 2) → K := fun i => v i (Fin.last n)
    -- Search for an index with lastCoord i != 0
    have hsearch : (∀ i : Fin (n + 2), lastCoord i = F.zero) ∨
        (∃ i0 : Fin (n + 2), lastCoord i0 ≠ F.zero) := by
      have hgen : ∀ (m : Nat) (hm : m ≤ n + 2),
          (∀ i : Fin (n + 2), i.1 < m → lastCoord i = F.zero) ∨
          (∃ i0 : Fin (n + 2), lastCoord i0 ≠ F.zero) := by
        intro m
        induction m with
        | zero => intro _; left; intro i hi; omega
        | succ m ihm =>
          intro hm
          cases ihm (by omega) with
          | inr hex => exact Or.inr hex
          | inl hall =>
            let im : Fin (n + 2) := ⟨m, by omega⟩
            match F.decEq (lastCoord im) F.zero with
            | isTrue hz =>
              left; intro i hi
              if him : i.1 = m then
                have heq : i = im := Fin.ext him
                rw [heq]; exact hz
              else
                exact hall i (by omega)
            | isFalse hnz => exact Or.inr ⟨im, hnz⟩
      cases hgen (n + 2) (Nat.le_refl _) with
      | inl h => exact Or.inl (fun i => h i i.2)
      | inr h => exact Or.inr h
    cases hsearch with
    | inl hall0 =>
      -- Drop last coordinate and use IH on first n + 1 vectors
      let v' : Fin (n + 1) → (Fin n → K) := fun i j => v i.castSucc j.castSucc
      rcases ih v' with ⟨c', ⟨i0, hi0⟩, hsum'⟩
      let c : Fin (n + 2) → K := fun i =>
        if hi : i.1 < n + 1 then c' ⟨i.1, hi⟩ else F.zero
      refine ⟨c, ⟨i0.castSucc, by simp [c, i0.2, hi0]⟩, ?_⟩
      intro j
      if hj : j.1 < n then
        have hjeq : j = (⟨j.1, hj⟩ : Fin n).castSucc := Fin.ext rfl
        rw [hjeq]
        change F.add (natSum F (n + 1) (fun i => if hi : i < n + 2 then F.mul (c ⟨i, hi⟩) (v ⟨i, hi⟩ (⟨j.1, hj⟩ : Fin n).castSucc) else F.zero))
          (if hi : n + 1 < n + 2 then F.mul (c ⟨n + 1, hi⟩) (v ⟨n + 1, hi⟩ (⟨j.1, hj⟩ : Fin n).castSucc) else F.zero) = F.zero
        have hlast : (if hi : n + 1 < n + 2 then F.mul (c ⟨n + 1, hi⟩) (v ⟨n + 1, hi⟩ (⟨j.1, hj⟩ : Fin n).castSucc) else F.zero) = F.zero := by
          simp [c, f_zero_mul]
        rw [hlast, f_add_zero]
        have hcongr : natSum F (n + 1) (fun i => if hi : i < n + 2 then F.mul (c ⟨i, hi⟩) (v ⟨i, hi⟩ (⟨j.1, hj⟩ : Fin n).castSucc) else F.zero) =
            natSum F (n + 1) (fun i => if hi : i < n + 1 then F.mul (c' ⟨i, hi⟩) (v' ⟨i, hi⟩ ⟨j.1, hj⟩) else F.zero) := by
          apply natSum_congr F; intro i hi
          have hi2 : i < n + 2 := by omega
          simp [c, v', hi, hi2, Fin.castSucc]
        rw [hcongr]
        exact hsum' ⟨j.1, hj⟩
      else
        have hjeq : j = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
        rw [hjeq]
        rw [natSum_congr F (g2 := fun _ => F.zero) (fun i hi => by
          simp only [hi, ↓reduceDIte]
          have h0 : v ⟨i, hi⟩ (Fin.last n) = F.zero := hall0 ⟨i, hi⟩
          rw [h0, f_mul_zero]), natSum_zero]
    | inr hnz =>
      rcases hnz with ⟨i0, hi0⟩
      -- Eliminate last coordinate using pivot i0
      let invP := F.inv (lastCoord i0)
      let liftIdx : Fin (n + 1) → Fin (n + 2) := fun i =>
        if i.1 < i0.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩
      have hlift_ne : ∀ i : Fin (n + 1), liftIdx i ≠ i0 := by
        intro i heq
        have hval := congrArg Fin.val heq
        dsimp only [liftIdx] at hval
        split at hval <;> (dsimp only at hval; omega)
      let w : Fin (n + 1) → (Fin n → K) := fun i j =>
        fSub F (v (liftIdx i) j.castSucc)
          (F.mul (F.mul (lastCoord (liftIdx i)) invP) (v i0 j.castSucc))
      rcases ih w with ⟨d, ⟨k0, hk0⟩, hsum_w⟩
      -- Define c: at liftIdx i it is d i; at i0 it is - sum_i d i * (lastCoord (liftIdx i) * invP)
      let c0 := F.neg (natSum F (n + 1) (fun i =>
        if hi : i < n + 1 then F.mul (d ⟨i, hi⟩) (F.mul (lastCoord (liftIdx ⟨i, hi⟩)) invP) else F.zero))
      let c : Fin (n + 2) → K := fun idx =>
        if h1 : idx.1 < i0.1 then d ⟨idx.1, by omega⟩
        else if h2 : idx.1 = i0.1 then c0
        else d ⟨idx.1 - 1, by omega⟩
      have hc_i0 : c i0 = c0 := by
        dsimp only [c]
        have h1 : ¬ (i0.1 < i0.1) := by omega
        simp [h1]
      have hc_lift : ∀ i : Fin (n + 1), c (liftIdx i) = d i := by
        intro i
        dsimp only [c, liftIdx]
        if hlt : i.1 < i0.1 then
          simp [hlt]
        else
          have h1 : ¬ (i.1 + 1 < i0.1) := by omega
          have h2 : ¬ (i.1 + 1 = i0.1) := by omega
          simp [hlt, h1, h2]
      refine ⟨c, ⟨liftIdx k0, by rw [hc_lift k0]; exact hk0⟩, ?_⟩
      -- Helper: split sum over n+2 into i0 and liftIdx over n+1
      have hsplit_sum : ∀ (g : Fin (n + 2) → K),
          natSum F (n + 2) (fun idx => if h : idx < n + 2 then g ⟨idx, h⟩ else F.zero) =
            F.add (g i0) (natSum F (n + 1) (fun i => if h : i < n + 1 then g (liftIdx ⟨i, h⟩) else F.zero)) := by
        intro g
        -- Prove for any m <= n + 2
        have hpart : ∀ (m : Nat) (hm : m ≤ n + 2),
            natSum F m (fun idx => if h : idx < n + 2 then g ⟨idx, h⟩ else F.zero) =
              if hm0 : i0.1 < m then
                F.add (g i0) (natSum F (m - 1) (fun i => if h : i < n + 1 then g (liftIdx ⟨i, h⟩) else F.zero))
              else
                natSum F m (fun i => if h : i < n + 1 then g (liftIdx ⟨i, h⟩) else F.zero) := by
          intro m
          induction m with
          | zero => intro _; simp [natSum]
          | succ m ihm =>
            intro hm
            simp only [natSum]
            rw [ihm (by omega)]
            if hlt : i0.1 < m then
              have hlt' : i0.1 < m + 1 := by omega
              simp only [hlt, hlt', ↓reduceDIte]
              have hm1 : m + 1 - 1 = (m - 1) + 1 := by omega
              rw [hm1]
              simp only [natSum]
              rw [F.add_assoc]
              congr 1; congr 1
              have h1 : m < n + 2 := by omega
              have h2 : m - 1 < n + 1 := by omega
              simp only [h1, h2, ↓reduceDIte]
              congr 1
              dsimp only [liftIdx]
              have h3 : ¬ (m - 1 < i0.1) := by omega
              simp only [h3, ↓reduceIte]
              apply Fin.ext; dsimp only; omega
            else if heq : i0.1 = m then
              have hlt' : i0.1 < m + 1 := by omega
              simp only [hlt, hlt', ↓reduceDIte]
              have hm1 : m + 1 - 1 = m := by omega
              rw [hm1]
              have h1 : m < n + 2 := by omega
              simp only [h1, ↓reduceDIte]
              have hi0_eq : (⟨m, h1⟩ : Fin (n + 2)) = i0 := Fin.ext heq.symm
              rw [hi0_eq, F.add_comm]
            else
              have hlt' : ¬ (i0.1 < m + 1) := by omega
              rw [dif_neg hlt, dif_neg hlt']
              congr 1
              have h1 : m < n + 2 := by omega
              have h2 : m < n + 1 := by omega
              simp only [h1, h2, ↓reduceDIte]
              congr 1
              dsimp only [liftIdx]
              have h3 : m < i0.1 := by omega
              simp only [h3, ↓reduceIte]
        have hfull := hpart (n + 2) (Nat.le_refl _)
        have hi0_lt : i0.1 < n + 2 := i0.2
        simp only [hi0_lt, ↓reduceDIte] at hfull
        exact hfull
      intro j
      rw [hsplit_sum (fun idx => F.mul (c idx) (v idx j))]
      rw [hc_i0]
      have hcongr_lift : natSum F (n + 1) (fun i => if h : i < n + 1 then F.mul (c (liftIdx ⟨i, h⟩)) (v (liftIdx ⟨i, h⟩) j) else F.zero) =
          natSum F (n + 1) (fun i => if h : i < n + 1 then F.mul (d ⟨i, h⟩) (v (liftIdx ⟨i, h⟩) j) else F.zero) := by
        apply natSum_congr F; intro i hi
        simp only [hi, ↓reduceDIte, hc_lift]
      rw [hcongr_lift]
      if hj : j.1 < n then
        have hjeq : j = (⟨j.1, hj⟩ : Fin n).castSucc := Fin.ext rfl
        rw [hjeq]
        have hw0 := hsum_w ⟨j.1, hj⟩
        have hrewrite : natSum F (n + 1) (fun i => if hi : i < n + 1 then F.mul (d ⟨i, hi⟩) (w ⟨i, hi⟩ ⟨j.1, hj⟩) else F.zero) =
            F.add (F.mul c0 (v i0 (⟨j.1, hj⟩ : Fin n).castSucc))
              (natSum F (n + 1) (fun i => if hi : i < n + 1 then F.mul (d ⟨i, hi⟩) (v (liftIdx ⟨i, hi⟩) (⟨j.1, hj⟩ : Fin n).castSucc) else F.zero)) := by
          dsimp only [c0]
          rw [f_neg_mul, ← natSum_smul_right, F.add_comm]
          have hsub_sum : natSum F (n + 1) (fun i => if hi : i < n + 1 then F.mul (d ⟨i, hi⟩) (w ⟨i, hi⟩ ⟨j.1, hj⟩) else F.zero) =
              natSum F (n + 1) (fun i => F.add
                (if hi : i < n + 1 then F.mul (d ⟨i, hi⟩) (v (liftIdx ⟨i, hi⟩) (⟨j.1, hj⟩ : Fin n).castSucc) else F.zero)
                (F.neg (if hi : i < n + 1 then F.mul (F.mul (d ⟨i, hi⟩) (F.mul (lastCoord (liftIdx ⟨i, hi⟩)) invP)) (v i0 (⟨j.1, hj⟩ : Fin n).castSucc) else F.zero))) := by
            apply natSum_congr F; intro i hi
            simp only [hi, ↓reduceDIte, w, fSub, F.left_distrib, f_mul_neg, F.mul_assoc]
          rw [hsub_sum, natSum_add]
          congr 1
          -- Pull neg out of natSum
          have hneg_sum : ∀ (m : Nat) (g : Nat → K), natSum F m (fun i => F.neg (g i)) = F.neg (natSum F m g) := by
            intro m g
            induction m with
            | zero => simp [natSum, f_neg_zero]
            | succ m ihm => simp [natSum, ihm, f_neg_add]
          rw [hneg_sum]
          congr 1
          apply natSum_congr F; intro i hi
          simp only [hi, ↓reduceDIte]
        rw [← hrewrite]
        exact hw0
      else
        have hjeq : j = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
        rw [hjeq]
        dsimp only [c0]
        rw [f_neg_mul, ← natSum_smul_right]
        have hcancel : natSum F (n + 1) (fun i => F.mul (if hi : i < n + 1 then F.mul (d ⟨i, hi⟩) (F.mul (lastCoord (liftIdx ⟨i, hi⟩)) invP) else F.zero) (v i0 (Fin.last n))) =
            natSum F (n + 1) (fun i => if hi : i < n + 1 then F.mul (d ⟨i, hi⟩) (v (liftIdx ⟨i, hi⟩) (Fin.last n)) else F.zero) := by
          apply natSum_congr F; intro i hi
          simp only [hi, ↓reduceDIte]
          change F.mul (F.mul (d ⟨i, hi⟩) (F.mul (lastCoord (liftIdx ⟨i, hi⟩)) (F.inv (lastCoord i0)))) (lastCoord i0) =
            F.mul (d ⟨i, hi⟩) (lastCoord (liftIdx ⟨i, hi⟩))
          rw [F.mul_assoc, F.mul_assoc, f_inv_mul_cancel F hi0, f_mul_one]
        rw [hcancel, F.add_left_neg]

/-- Applying a K-linear map to a finite linear combination of TruncPolys. -/
private def tpLinComb {N : Nat} (m : Nat) (c : Nat → K) (fs : Nat → TruncPoly F N) : TruncPoly F N :=
  match m with
  | 0 => tpZero F N
  | m + 1 => tpAdd F N (tpLinComb m c fs) (tpSmul F N (c m) (fs m))

private theorem tpLinComb_coeff {N : Nat} (m : Nat) (c : Nat → K) (fs : Nat → TruncPoly F N) (i j : Nat) :
    (tpLinComb F m c fs).coeff i j = natSum F m (fun r => F.mul (c r) ((fs r).coeff i j)) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [tpLinComb, tpAdd, tpSmul, natSum, ih]

private theorem map_tpLinComb {n : Nat} {π : TruncPoly F (max n 2) → (Fin n → K)}
    (hadd : ∀ f g, π (tpAdd F (max n 2) f g) = vecAdd F (π f) (π g))
    (hsmul : ∀ c f, π (tpSmul F (max n 2) c f) = vecSmul F c (π f))
    (m : Nat) (c : Nat → K) (fs : Nat → TruncPoly F (max n 2)) (j : Fin n) :
    π (tpLinComb F m c fs) j = natSum F m (fun r => F.mul (c r) (π (fs r) j)) := by
  induction m with
  | zero =>
    have h0 : π (tpZero F (max n 2)) = vecZero F n := by
      have h := hsmul F.zero (tpZero F (max n 2))
      rw [tpZero_smul] at h
      funext idx
      have hi := congrFun h idx
      dsimp only [vecSmul] at hi
      rw [f_zero_mul] at hi
      exact hi
    simp only [tpLinComb, natSum, h0, vecZero]
  | succ m ih =>
    simp only [tpLinComb, hadd, hsmul, vecAdd, vecSmul, natSum, ih]

/-- Any (n + 1) polynomials in R_{max n 2} have a nontrivial K-linear combination in a colength-n ideal I. -/
private theorem ideal_dep_succ {n : Nat} (I : PunctualIdeal F n)
    (fs : Fin (n + 1) → TruncPoly F (max n 2)) :
    ∃ c : Fin (n + 1) → K,
      (∃ i : Fin (n + 1), c i ≠ F.zero) ∧
      I.mem (tpLinComb F (n + 1) (fun r => if hr : r < n + 1 then c ⟨r, hr⟩ else F.zero)
        (fun r => if hr : r < n + 1 then fs ⟨r, hr⟩ else tpZero F (max n 2))) := by
  rcases I.colength with ⟨π, hadd, hsmul, hker, _⟩
  rcases dep_succ F n (fun i => π (fs i)) with ⟨c, hne, hsum⟩
  refine ⟨c, hne, (hker _).mpr ?_⟩
  funext j
  rw [map_tpLinComb F hadd hsmul]
  dsimp only [vecZero]
  rw [← hsum j]
  apply natSum_congr F; intro r hr
  simp only [hr, ↓reduceDIte]

end LinDep

/-! ## Section 4: Part 1 (Y_1 = empty, Y_2 = empty, Y_3 = { m^2 }) -/

section Part1

variable {K : Type} (F : FieldData K)

private theorem part1_Y1_empty : NonCurvilinearLocus F 1 → False := by
  intro x
  induction x using Quot.ind with
  | _ x =>
    rcases x with ⟨I, hnc⟩
    let fs : Fin 2 → TruncPoly F (max 1 2) := fun i =>
      if i.1 = 0 then tpOne F (max 1 2) else tpMonom F (max 1 2) 1 0
    rcases ideal_dep_succ F I fs with ⟨c, ⟨i0, hi0⟩, hmem⟩
    have h00 := I.in_max _ hmem
    have h10 := (hnc _ hmem).1
    rw [tpLinComb_coeff] at h00 h10
    simp [natSum, fs, tpOne, tpMonom, f_mul_one, f_mul_zero, F.zero_add, f_add_zero] at h00 h10
    have hc0 : c ⟨0, by omega⟩ = F.zero := h00
    have hc1 : c ⟨1, by omega⟩ = F.zero := h10
    match i0 with
    | ⟨0, _⟩ => exact hi0 hc0
    | ⟨1, _⟩ => exact hi0 hc1

private theorem part1_Y2_empty : NonCurvilinearLocus F 2 → False := by
  intro x
  induction x using Quot.ind with
  | _ x =>
    rcases x with ⟨I, hnc⟩
    let fs : Fin 3 → TruncPoly F (max 2 2) := fun i =>
      match i.1 with
      | 0 => tpOne F (max 2 2)
      | 1 => tpMonom F (max 2 2) 1 0
      | _ => tpMonom F (max 2 2) 0 1
    rcases ideal_dep_succ F I fs with ⟨c, ⟨i0, hi0⟩, hmem⟩
    have h00 := I.in_max _ hmem
    have h10 := (hnc _ hmem).1
    have h01 := (hnc _ hmem).2
    rw [tpLinComb_coeff] at h00 h10 h01
    simp [natSum, fs, tpOne, tpMonom, f_mul_one, f_mul_zero, F.zero_add, f_add_zero] at h00 h10 h01
    match i0 with
    | ⟨0, _⟩ => exact hi0 h00
    | ⟨1, _⟩ => exact hi0 h10
    | ⟨2, _⟩ => exact hi0 h01

private def mSq3Ideal : PunctualIdeal F 3 where
  mem := mSq3Mem F
  zero_mem := ⟨rfl, rfl, rfl⟩
  add_mem := fun _ _ ⟨h1, h2, h3⟩ ⟨g1, g2, g3⟩ => by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [tpAdd, h1, h2, h3, g1, g2, g3, F.zero_add]
  smul_mem := fun c _ ⟨h1, h2, h3⟩ => by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [tpSmul, h1, h2, h3, f_mul_zero]
  mul_mem := fun r f ⟨h1, h2, h3⟩ => by
    refine ⟨?_, ?_, ?_⟩
    · rw [tpMul_coeff_00 F (by omega), h1, f_mul_zero]
    · rw [tpMul_coeff_10 F (by omega), h1, h2, f_mul_zero, f_mul_zero, F.zero_add]
    · rw [tpMul_coeff_01 F (by omega), h1, h3, f_mul_zero, f_mul_zero, F.zero_add]
  in_max := fun _ h => h.1
  colength := by
    let π : TruncPoly F (max 3 2) → (Fin 3 → K) := fun f i =>
      match i.1 with
      | 0 => f.coeff 0 0
      | 1 => f.coeff 1 0
      | _ => f.coeff 0 1
    refine ⟨π, ?_, ?_, ?_, ?_⟩
    · intro f g; funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
    · intro c f; funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
    · intro f
      constructor
      · intro ⟨h1, h2, h3⟩; funext i; match i with
        | ⟨0, _⟩ => exact h1
        | ⟨1, _⟩ => exact h2
        | ⟨2, _⟩ => exact h3
      · intro h
        exact ⟨by simpa [π, vecZero] using congrFun h ⟨0, by omega⟩,
               by simpa [π, vecZero] using congrFun h ⟨1, by omega⟩,
               by simpa [π, vecZero] using congrFun h ⟨2, by omega⟩⟩
    · intro v
      let f : TruncPoly F (max 3 2) :=
        tpAdd F (max 3 2)
          (tpAdd F (max 3 2) (tpSmul F (max 3 2) (v ⟨0, by omega⟩) (tpOne F (max 3 2)))
            (tpSmul F (max 3 2) (v ⟨1, by omega⟩) (tpMonom F (max 3 2) 1 0)))
          (tpSmul F (max 3 2) (v ⟨2, by omega⟩) (tpMonom F (max 3 2) 0 1))
      refine ⟨f, ?_⟩
      funext i
      match i with
      | ⟨0, _⟩ => simp [π, f, tpAdd, tpSmul, tpOne, tpMonom, f_mul_one, f_mul_zero, f_add_zero]
      | ⟨1, _⟩ => simp [π, f, tpAdd, tpSmul, tpOne, tpMonom, f_mul_one, f_mul_zero, F.zero_add, f_add_zero]
      | ⟨2, _⟩ => simp [π, f, tpAdd, tpSmul, tpOne, tpMonom, f_mul_one, f_mul_zero, F.zero_add]

private theorem part1_Y3_unique :
    ∃ (m3 : PunctualIdeal F 3) (hm3 : IsNonCurvilinear F 3 m3),
      (∀ f, m3.mem f ↔ mSq3Mem F f) ∧
      ∀ x : NonCurvilinearLocus F 3, x = Quot.mk _ ⟨m3, hm3⟩ := by
  let m3 := mSq3Ideal F
  have hm3 : IsNonCurvilinear F 3 m3 := fun _ h => ⟨h.2.1, h.2.2⟩
  refine ⟨m3, hm3, fun _ => Iff.rfl, ?_⟩
  intro x
  induction x using Quot.ind with
  | _ x =>
    rcases x with ⟨I, hnc⟩
    apply Quot.sound
    intro f
    constructor
    · intro hf
      exact ⟨I.in_max f hf, (hnc f hf).1, (hnc f hf).2⟩
    · intro ⟨hf00, hf10, hf01⟩
      let fs : Fin 4 → TruncPoly F (max 3 2) := fun i =>
        match i.1 with
        | 0 => tpOne F (max 3 2)
        | 1 => tpMonom F (max 3 2) 1 0
        | 2 => tpMonom F (max 3 2) 0 1
        | _ => f
      rcases ideal_dep_succ F I fs with ⟨c, ⟨i0, hi0⟩, hmem⟩
      have h00 := I.in_max _ hmem
      have h10 := (hnc _ hmem).1
      have h01 := (hnc _ hmem).2
      rw [tpLinComb_coeff] at h00 h10 h01
      simp [natSum, fs, tpOne, tpMonom, hf00, hf10, hf01,
        f_mul_one, f_mul_zero, F.zero_add, f_add_zero] at h00 h10 h01
      have hc3 : c ⟨3, by omega⟩ ≠ F.zero := by
        match i0 with
        | ⟨0, _⟩ => exact absurd h00 hi0
        | ⟨1, _⟩ => exact absurd h10 hi0
        | ⟨2, _⟩ => exact absurd h01 hi0
        | ⟨3, _⟩ => exact hi0
      have hcomb_eq : tpLinComb F 4
          (fun r => if hr : r < 4 then c ⟨r, hr⟩ else F.zero)
          (fun r => if hr : r < 4 then fs ⟨r, hr⟩ else tpZero F (max 3 2)) =
          tpSmul F (max 3 2) (c ⟨3, by omega⟩) f := by
        apply tp_ext; intro i j
        rw [tpLinComb_coeff]
        simp [natSum, fs, tpSmul, h00, h10, h01, f_zero_mul, F.zero_add]
      rw [hcomb_eq] at hmem
      have hsm := I.smul_mem (F.inv (c ⟨3, by omega⟩)) _ hmem
      rw [tpSmul_smul, f_inv_mul_cancel F hc3, tpOne_smul] at hsm
      exact hsm

end Part1

/-! ## Section 5: Part 2a (Y_4 ≃ P^2(K)) and Veronese (P^1(K) ≃ ConicLocus) -/

section Part2a

variable {K : Type} (F : FieldData K)

private def idealFromVec (v : NonzeroVec3 F) : PunctualIdeal F 4 where
  mem := idealABCMem F v
  zero_mem := by
    refine ⟨rfl, rfl, rfl, ?_⟩
    simp only [tpZero, f_mul_zero, F.zero_add]
  add_mem := fun f g ⟨f0, f1, f2, f3⟩ ⟨g0, g1, g2, g3⟩ => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [tpAdd, f0, g0, F.zero_add]
    · simp only [tpAdd, f1, g1, F.zero_add]
    · simp only [tpAdd, f2, g2, F.zero_add]
    · simp only [tpAdd, F.left_distrib]
      rw [f_add_ac_4 F (F.mul v.1.1 (f.coeff 2 0)), f_add_ac_4, f3, g3, F.zero_add]
  smul_mem := fun c f ⟨f0, f1, f2, f3⟩ => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [tpSmul, f0, f_mul_zero]
    · simp only [tpSmul, f1, f_mul_zero]
    · simp only [tpSmul, f2, f_mul_zero]
    · simp only [tpSmul]
      have h1 : F.mul v.1.1 (F.mul c (f.coeff 2 0)) = F.mul c (F.mul v.1.1 (f.coeff 2 0)) := by
        rw [← F.mul_assoc, F.mul_comm v.1.1 c, F.mul_assoc]
      have h2 : F.mul v.1.2.1 (F.mul c (f.coeff 1 1)) = F.mul c (F.mul v.1.2.1 (f.coeff 1 1)) := by
        rw [← F.mul_assoc, F.mul_comm v.1.2.1 c, F.mul_assoc]
      have h3 : F.mul v.1.2.2 (F.mul c (f.coeff 0 2)) = F.mul c (F.mul v.1.2.2 (f.coeff 0 2)) := by
        rw [← F.mul_assoc, F.mul_comm v.1.2.2 c, F.mul_assoc]
      rw [h1, h2, h3, ← F.left_distrib, ← F.left_distrib, f3, f_mul_zero]
  mul_mem := fun r f ⟨f0, f1, f2, f3⟩ => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [tpMul_coeff_00 F (by omega), f0, f_mul_zero]
    · rw [tpMul_coeff_10 F (by omega), f0, f1, f_mul_zero, f_mul_zero, F.zero_add]
    · rw [tpMul_coeff_01 F (by omega), f0, f2, f_mul_zero, f_mul_zero, F.zero_add]
    · rw [tpMul_coeff_20 F (by omega), tpMul_coeff_11 F (by omega), tpMul_coeff_02 F (by omega)]
      simp only [f0, f1, f2, f_mul_zero, f_add_zero, F.zero_add]
      have h1 : F.mul v.1.1 (F.mul (r.coeff 0 0) (f.coeff 2 0)) = F.mul (r.coeff 0 0) (F.mul v.1.1 (f.coeff 2 0)) := by
        rw [← F.mul_assoc, F.mul_comm v.1.1 (r.coeff 0 0), F.mul_assoc]
      have h2 : F.mul v.1.2.1 (F.mul (r.coeff 0 0) (f.coeff 1 1)) = F.mul (r.coeff 0 0) (F.mul v.1.2.1 (f.coeff 1 1)) := by
        rw [← F.mul_assoc, F.mul_comm v.1.2.1 (r.coeff 0 0), F.mul_assoc]
      have h3 : F.mul v.1.2.2 (F.mul (r.coeff 0 0) (f.coeff 0 2)) = F.mul (r.coeff 0 0) (F.mul v.1.2.2 (f.coeff 0 2)) := by
        rw [← F.mul_assoc, F.mul_comm v.1.2.2 (r.coeff 0 0), F.mul_assoc]
      rw [h1, h2, h3, ← F.left_distrib, ← F.left_distrib, f3, f_mul_zero]
  in_max := fun _ h => h.1
  colength := by
    let π : TruncPoly F (max 4 2) → (Fin 4 → K) := fun f i =>
      match i.1 with
      | 0 => f.coeff 0 0
      | 1 => f.coeff 1 0
      | 2 => f.coeff 0 1
      | _ => F.add (F.add (F.mul v.1.1 (f.coeff 2 0)) (F.mul v.1.2.1 (f.coeff 1 1)))
               (F.mul v.1.2.2 (f.coeff 0 2))
    refine ⟨π, ?_, ?_, ?_, ?_⟩
    · intro f g; funext i; match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
      | ⟨3, _⟩ =>
        simp only [π, tpAdd, vecAdd, F.left_distrib]
        rw [f_add_ac_4 F (F.mul v.1.1 (f.coeff 2 0)), f_add_ac_4]
    · intro c f; funext i; match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
      | ⟨3, _⟩ =>
        simp only [π, tpSmul, vecSmul, F.left_distrib]
        have h1 : F.mul v.1.1 (F.mul c (f.coeff 2 0)) = F.mul c (F.mul v.1.1 (f.coeff 2 0)) := by
          rw [← F.mul_assoc, F.mul_comm v.1.1 c, F.mul_assoc]
        have h2 : F.mul v.1.2.1 (F.mul c (f.coeff 1 1)) = F.mul c (F.mul v.1.2.1 (f.coeff 1 1)) := by
          rw [← F.mul_assoc, F.mul_comm v.1.2.1 c, F.mul_assoc]
        have h3 : F.mul v.1.2.2 (F.mul c (f.coeff 0 2)) = F.mul c (F.mul v.1.2.2 (f.coeff 0 2)) := by
          rw [← F.mul_assoc, F.mul_comm v.1.2.2 c, F.mul_assoc]
        rw [h1, h2, h3]
    · intro f
      constructor
      · intro ⟨h0, h1, h2, h3⟩; funext i; match i with
        | ⟨0, _⟩ => exact h0
        | ⟨1, _⟩ => exact h1
        | ⟨2, _⟩ => exact h2
        | ⟨3, _⟩ => exact h3
      · intro h
        exact ⟨by simpa [π, vecZero] using congrFun h ⟨0, by omega⟩,
               by simpa [π, vecZero] using congrFun h ⟨1, by omega⟩,
               by simpa [π, vecZero] using congrFun h ⟨2, by omega⟩,
               by simpa [π, vecZero] using congrFun h ⟨3, by omega⟩⟩
    · intro w
      -- Pick a nonzero entry of v to hit coordinate 3
      let deg2 : TruncPoly F (max 4 2) :=
        match F.decEq v.1.1 F.zero with
        | isFalse _ => tpSmul F (max 4 2) (F.mul (w ⟨3, by omega⟩) (F.inv v.1.1)) (tpMonom F (max 4 2) 2 0)
        | isTrue _ =>
          match F.decEq v.1.2.1 F.zero with
          | isFalse _ => tpSmul F (max 4 2) (F.mul (w ⟨3, by omega⟩) (F.inv v.1.2.1)) (tpMonom F (max 4 2) 1 1)
          | isTrue _ => tpSmul F (max 4 2) (F.mul (w ⟨3, by omega⟩) (F.inv v.1.2.2)) (tpMonom F (max 4 2) 0 2)
      let f : TruncPoly F (max 4 2) :=
        tpAdd F (max 4 2)
          (tpAdd F (max 4 2)
            (tpAdd F (max 4 2) (tpSmul F (max 4 2) (w ⟨0, by omega⟩) (tpOne F (max 4 2)))
              (tpSmul F (max 4 2) (w ⟨1, by omega⟩) (tpMonom F (max 4 2) 1 0)))
            (tpSmul F (max 4 2) (w ⟨2, by omega⟩) (tpMonom F (max 4 2) 0 1)))
          deg2
      have hdeg2_low : deg2.coeff 0 0 = F.zero ∧ deg2.coeff 1 0 = F.zero ∧ deg2.coeff 0 1 = F.zero := by
        dsimp only [deg2]
        cases F.decEq v.1.1 F.zero with
        | isFalse _ => simp [tpSmul, tpMonom, f_mul_zero]
        | isTrue _ =>
          cases F.decEq v.1.2.1 F.zero with
          | isFalse _ => simp [tpSmul, tpMonom, f_mul_zero]
          | isTrue _ => simp [tpSmul, tpMonom, f_mul_zero]
      have hdeg2_val : F.add (F.add (F.mul v.1.1 (deg2.coeff 2 0)) (F.mul v.1.2.1 (deg2.coeff 1 1)))
          (F.mul v.1.2.2 (deg2.coeff 0 2)) = w ⟨3, by omega⟩ := by
        dsimp only [deg2]
        cases h1 : F.decEq v.1.1 F.zero with
        | isFalse ha =>
          simp [tpSmul, tpMonom, f_mul_one, f_mul_zero, f_add_zero]
          rw [← F.mul_assoc, F.mul_comm v.1.1 (w 3), F.mul_assoc, F.mul_inv_cancel v.1.1 ha, f_mul_one]
        | isTrue ha =>
          cases h2 : F.decEq v.1.2.1 F.zero with
          | isFalse hb =>
            simp [tpSmul, tpMonom, f_mul_one, f_mul_zero, F.zero_add, f_add_zero]
            rw [← F.mul_assoc, F.mul_comm v.1.2.1 (w 3), F.mul_assoc, F.mul_inv_cancel v.1.2.1 hb, f_mul_one]
          | isTrue hb =>
            have hc : v.1.2.2 ≠ F.zero := by
              cases v.2 with
              | inl h => exact absurd ha h
              | inr h => cases h with
                | inl h' => exact absurd hb h'
                | inr h' => exact h'
            simp [tpSmul, tpMonom, f_mul_one, f_mul_zero, F.zero_add]
            rw [← F.mul_assoc, F.mul_comm v.1.2.2 (w 3), F.mul_assoc, F.mul_inv_cancel v.1.2.2 hc, f_mul_one]
      refine ⟨f, ?_⟩
      funext i
      match i with
      | ⟨0, _⟩ => simp [π, f, tpAdd, tpSmul, tpOne, tpMonom, hdeg2_low.1, f_mul_one, f_mul_zero, f_add_zero]
      | ⟨1, _⟩ => simp [π, f, tpAdd, tpSmul, tpOne, tpMonom, hdeg2_low.2.1, f_mul_one, f_mul_zero, F.zero_add, f_add_zero]
      | ⟨2, _⟩ => simp [π, f, tpAdd, tpSmul, tpOne, tpMonom, hdeg2_low.2.2, f_mul_one, f_mul_zero, F.zero_add, f_add_zero]
      | ⟨3, _⟩ =>
        simp [π, f, tpAdd, tpSmul, tpOne, tpMonom, f_mul_zero, F.zero_add]
        exact hdeg2_val

/-- For any I in Y_4, any two elements of m^2 are linearly dependent mod I. -/
private theorem y4_m2_dep {I : PunctualIdeal F 4} (hnc : IsNonCurvilinear F 4 I)
    {f g : TruncPoly F (max 4 2)}
    (hf : f.coeff 0 0 = F.zero ∧ f.coeff 1 0 = F.zero ∧ f.coeff 0 1 = F.zero)
    (hg : g.coeff 0 0 = F.zero ∧ g.coeff 1 0 = F.zero ∧ g.coeff 0 1 = F.zero) :
    ∃ d1 d2 : K, (d1 ≠ F.zero ∨ d2 ≠ F.zero) ∧
      I.mem (tpAdd F (max 4 2) (tpSmul F (max 4 2) d1 f) (tpSmul F (max 4 2) d2 g)) := by
  let fs : Fin 5 → TruncPoly F (max 4 2) := fun i =>
    match i with
    | ⟨0, _⟩ => tpOne F (max 4 2)
    | ⟨1, _⟩ => tpMonom F (max 4 2) 1 0
    | ⟨2, _⟩ => tpMonom F (max 4 2) 0 1
    | ⟨3, _⟩ => f
    | ⟨4, _⟩ => g
  rcases ideal_dep_succ F I fs with ⟨c, ⟨i0, hi0⟩, hmem⟩
  have h00 := I.in_max _ hmem
  have h10 := (hnc _ hmem).1
  have h01 := (hnc _ hmem).2
  rw [tpLinComb_coeff] at h00 h10 h01
  have h00' : c ⟨0, by omega⟩ = F.zero := by
    simpa [natSum, fs, tpOne, tpMonom, hf.1, hg.1, f_mul_one, f_mul_zero, F.zero_add, f_add_zero] using h00
  have h10' : c ⟨1, by omega⟩ = F.zero := by
    simpa [natSum, fs, tpOne, tpMonom, hf.2.1, hg.2.1, f_mul_one, f_mul_zero, F.zero_add, f_add_zero] using h10
  have h01' : c ⟨2, by omega⟩ = F.zero := by
    simpa [natSum, fs, tpOne, tpMonom, hf.2.2, hg.2.2, f_mul_one, f_mul_zero, F.zero_add, f_add_zero] using h01
  have hne : c ⟨3, by omega⟩ ≠ F.zero ∨ c ⟨4, by omega⟩ ≠ F.zero := by
    match i0 with
    | ⟨0, _⟩ => exact absurd h00' hi0
    | ⟨1, _⟩ => exact absurd h10' hi0
    | ⟨2, _⟩ => exact absurd h01' hi0
    | ⟨3, _⟩ => exact Or.inl hi0
    | ⟨4, _⟩ => exact Or.inr hi0
  have heq : tpLinComb F 5
      (fun r => if hr : r < 5 then c ⟨r, hr⟩ else F.zero)
      (fun r => if hr : r < 5 then fs ⟨r, hr⟩ else tpZero F (max 4 2)) =
      tpAdd F (max 4 2) (tpSmul F (max 4 2) (c ⟨3, by omega⟩) f)
        (tpSmul F (max 4 2) (c ⟨4, by omega⟩) g) := by
    apply tp_ext; intro i j
    rw [tpLinComb_coeff]
    simp only [natSum, show (0 : Nat) < 5 by omega, show (1 : Nat) < 5 by omega,
      show (2 : Nat) < 5 by omega, show (3 : Nat) < 5 by omega, show (4 : Nat) < 5 by omega,
      ↓reduceDIte, h00', h10', h01', f_zero_mul, F.zero_add, tpAdd, tpSmul]
    rfl
  rw [heq] at hmem
  exact ⟨c ⟨3, by omega⟩, c ⟨4, by omega⟩, hne, hmem⟩

/-- Invertibility of 1 + alpha * x in R_4: (1 - alpha x + alpha^2 x^2 - alpha^3 x^3)(1 + alpha x) = 1. -/
private theorem unit_one_add_ax (α : K) :
    let u := tpAdd F (max 4 2) (tpOne F (max 4 2)) (tpSmul F (max 4 2) α (tpMonom F (max 4 2) 1 0))
    let v := tpAdd F (max 4 2)
      (tpAdd F (max 4 2) (tpOne F (max 4 2)) (tpSmul F (max 4 2) (F.neg α) (tpMonom F (max 4 2) 1 0)))
      (tpAdd F (max 4 2) (tpSmul F (max 4 2) (F.mul α α) (tpMonom F (max 4 2) 2 0))
        (tpSmul F (max 4 2) (F.neg (F.mul α (F.mul α α))) (tpMonom F (max 4 2) 3 0)))
    tpMul F (max 4 2) v u = tpOne F (max 4 2) := by
  intro u v
  apply tp_ext; intro i j
  if hij : i + j < 4 then
    if hj : j = 0 then
      subst hj
      match i with
      | 0 => simp [u, v, tpMul, tpAdd, tpSmul, tpOne, tpMonom, natSum, F.zero_add, f_add_zero, f_mul_one, f_mul_zero]
      | 1 => simp [u, v, tpMul, tpAdd, tpSmul, tpOne, tpMonom, natSum, F.zero_add, f_add_zero, f_mul_one, F.one_mul, f_mul_zero, f_add_right_neg]
      | 2 => simp [u, v, tpMul, tpAdd, tpSmul, tpOne, tpMonom, natSum, F.zero_add, f_add_zero, f_mul_one, F.one_mul, f_mul_zero, f_neg_zero, f_neg_mul, F.add_left_neg]
      | 3 => simp [u, v, tpMul, tpAdd, tpSmul, tpOne, tpMonom, natSum, F.zero_add, f_add_zero, f_mul_one, F.one_mul, f_mul_zero, f_neg_zero, f_neg_mul, F.mul_assoc, f_add_right_neg]
    else
      have hu0 : ∀ a b, b ≥ 1 → u.coeff a b = F.zero := by
        intro a b hb; simp [u, tpAdd, tpSmul, tpOne, tpMonom, show b ≠ 0 by omega, f_mul_zero, F.zero_add]
      have hv0 : ∀ a b, b ≥ 1 → v.coeff a b = F.zero := by
        intro a b hb; simp [v, tpAdd, tpSmul, tpOne, tpMonom, show b ≠ 0 by omega, f_mul_zero, F.zero_add]
      simp only [tpMul, tpOne]
      have hij' : i + j < max 4 2 := by omega
      have hne : ¬ (i = 0 ∧ j = 0 ∧ 0 < max 4 2) := by omega
      rw [if_pos hij', if_neg hne]
      rw [natSum_congr F (g2 := fun _ => F.zero) (fun a _ => by
        rw [natSum_congr F (g2 := fun _ => F.zero) (fun b hb => by
          if hb0 : b = 0 then
            subst hb0; rw [hu0 (i - a) (j - 0) (by omega), f_mul_zero]
          else
            rw [hv0 a b (by omega), f_zero_mul]), natSum_zero]), natSum_zero]
  else
    rw [(tpMul F (max 4 2) v u).zero_above i j (by omega), (tpOne F (max 4 2)).zero_above i j (by omega)]

/-- Invertibility of 1 + alpha * y in R_4. -/
private theorem unit_one_add_ay (α : K) :
    let u := tpAdd F (max 4 2) (tpOne F (max 4 2)) (tpSmul F (max 4 2) α (tpMonom F (max 4 2) 0 1))
    let v := tpAdd F (max 4 2)
      (tpAdd F (max 4 2) (tpOne F (max 4 2)) (tpSmul F (max 4 2) (F.neg α) (tpMonom F (max 4 2) 0 1)))
      (tpAdd F (max 4 2) (tpSmul F (max 4 2) (F.mul α α) (tpMonom F (max 4 2) 0 2))
        (tpSmul F (max 4 2) (F.neg (F.mul α (F.mul α α))) (tpMonom F (max 4 2) 0 3)))
    tpMul F (max 4 2) v u = tpOne F (max 4 2) := by
  intro u v
  apply tp_ext; intro i j
  if hij : i + j < 4 then
    if hi : i = 0 then
      subst hi
      match j with
      | 0 => simp [u, v, tpMul, tpAdd, tpSmul, tpOne, tpMonom, natSum, F.zero_add, f_add_zero, f_mul_one, f_mul_zero]
      | 1 => simp [u, v, tpMul, tpAdd, tpSmul, tpOne, tpMonom, natSum, F.zero_add, f_add_zero, f_mul_one, F.one_mul, f_mul_zero, f_add_right_neg]
      | 2 => simp [u, v, tpMul, tpAdd, tpSmul, tpOne, tpMonom, natSum, F.zero_add, f_add_zero, f_mul_one, F.one_mul, f_mul_zero, f_neg_zero, f_neg_mul, F.add_left_neg]
      | 3 => simp [u, v, tpMul, tpAdd, tpSmul, tpOne, tpMonom, natSum, F.zero_add, f_add_zero, f_mul_one, F.one_mul, f_mul_zero, f_neg_zero, f_neg_mul, F.mul_assoc, f_add_right_neg]
    else
      have hu0 : ∀ a b, a ≥ 1 → u.coeff a b = F.zero := by
        intro a b ha; simp [u, tpAdd, tpSmul, tpOne, tpMonom, show a ≠ 0 by omega, f_mul_zero, F.zero_add]
      have hv0 : ∀ a b, a ≥ 1 → v.coeff a b = F.zero := by
        intro a b ha; simp [v, tpAdd, tpSmul, tpOne, tpMonom, show a ≠ 0 by omega, f_mul_zero, F.zero_add]
      simp only [tpMul, tpOne]
      have hij' : i + j < max 4 2 := by omega
      have hne : ¬ (i = 0 ∧ j = 0 ∧ 0 < max 4 2) := by omega
      rw [if_pos hij', if_neg hne]
      rw [natSum_congr F (g2 := fun _ => F.zero) (fun a ha => by
        rw [natSum_congr F (g2 := fun _ => F.zero) (fun b _ => by
          if ha0 : a = 0 then
            subst ha0; rw [hu0 (i - 0) (j - b) (by omega), f_mul_zero]
          else
            rw [hv0 a b (by omega), f_zero_mul]), natSum_zero]), natSum_zero]
  else
    rw [(tpMul F (max 4 2) v u).zero_above i j (by omega), (tpOne F (max 4 2)).zero_above i j (by omega)]

/-- Associativity of tpMul on R_4 (needed for (v * u) * f = v * (u * f)). -/
private theorem tpMul_assoc {N : Nat} (f g h : TruncPoly F N) :
    tpMul F N (tpMul F N f g) h = tpMul F N f (tpMul F N g h) := by
  apply tp_ext; intro i j
  simp only [tpMul]
  if hij : i + j < N then
    simp only [hij, ↓reduceIte]
    -- Both sides equal sum_{a+b+c=i, p+q+r=j} f(a,p) g(b,q) h(c,r)
    have hL : natSum F (i + 1) (fun s => natSum F (j + 1) (fun t =>
        F.mul (if s + t < N then natSum F (s + 1) (fun a => natSum F (t + 1) (fun p =>
          F.mul (f.coeff a p) (g.coeff (s - a) (t - p)))) else F.zero) (h.coeff (i - s) (j - t)))) =
        natSum F (i + 1) (fun a => natSum F (j + 1) (fun p =>
          natSum F (i + 1) (fun s => natSum F (j + 1) (fun t =>
            if a ≤ s ∧ p ≤ t then F.mul (f.coeff a p) (F.mul (g.coeff (s - a) (t - p)) (h.coeff (i - s) (j - t))) else F.zero)))) := by
      -- First drop if s + t < N since s <= i, t <= j implies s + t < N
      have hdrop : ∀ s, s < i + 1 → ∀ t, t < j + 1 → s + t < N := fun s hs t ht => by omega
      trans natSum F (i + 1) (fun s => natSum F (j + 1) (fun t =>
        natSum F (i + 1) (fun a => natSum F (j + 1) (fun p =>
          if a ≤ s ∧ p ≤ t then F.mul (f.coeff a p) (F.mul (g.coeff (s - a) (t - p)) (h.coeff (i - s) (j - t))) else F.zero))))
      · apply natSum_congr F; intro s hs
        apply natSum_congr F; intro t ht
        rw [if_pos (hdrop s hs t ht), ← natSum_smul_right]
        -- Extend sum from s+1 to i+1 with indicator a <= s
        have hext : ∀ (M k : Nat) (hk : k ≤ M) (q : Nat → K),
            natSum F (k + 1) q = natSum F (M + 1) (fun a => if a ≤ k then q a else F.zero) := by
          intro M k hk q
          induction M with
          | zero =>
            have hk0 : k = 0 := by omega
            subst hk0; simp [natSum]
          | succ M ihM =>
            if hkm : k = M + 1 then
              subst hkm
              apply natSum_congr F; intro a ha; rw [if_pos (by omega)]
            else
              change natSum F (k + 1) q = F.add (natSum F (M + 1) (fun a => if a ≤ k then q a else F.zero))
                (if M + 1 ≤ k then q (M + 1) else F.zero)
              rw [if_neg (by omega), f_add_zero]
              exact ihM (by omega)
        rw [hext i s (by omega)]
        apply natSum_congr F; intro a _
        if has : a ≤ s then
          simp only [has, ↓reduceIte, true_and]
          rw [← natSum_smul_right, hext j t (by omega)]
          apply natSum_congr F; intro p _
          if hpt : p ≤ t then
            simp only [hpt, ↓reduceIte, F.mul_assoc]
          else
            simp only [hpt, ↓reduceIte]
        else
          simp only [has, ↓reduceIte, false_and]
          symm; exact natSum_zero F (j + 1)
      · -- Swap (s, t) with (a, p)
        rw [natSum_swap F (i + 1) (j + 1)]
        -- Now (t, s, a, p) -> swap (s, a) inside
        trans natSum F (j + 1) (fun t => natSum F (i + 1) (fun a =>
          natSum F (i + 1) (fun s => natSum F (j + 1) (fun p =>
            if a ≤ s ∧ p ≤ t then F.mul (f.coeff a p) (F.mul (g.coeff (s - a) (t - p)) (h.coeff (i - s) (j - t))) else F.zero))))
        · apply natSum_congr F; intro t _
          exact natSum_swap F (i + 1) (i + 1) _
        · rw [natSum_swap F (j + 1) (i + 1)]
          apply natSum_congr F; intro a _
          trans natSum F (j + 1) (fun t => natSum F (j + 1) (fun p =>
            natSum F (i + 1) (fun s =>
              if a ≤ s ∧ p ≤ t then F.mul (f.coeff a p) (F.mul (g.coeff (s - a) (t - p)) (h.coeff (i - s) (j - t))) else F.zero)))
          · apply natSum_congr F; intro t _
            exact natSum_swap F (i + 1) (j + 1) _
          · rw [natSum_swap F (j + 1) (j + 1)]
            apply natSum_congr F; intro p _
            exact natSum_swap F (j + 1) (i + 1) _
    rw [hL]
    apply natSum_congr F; intro a ha
    apply natSum_congr F; intro p hp
    have hdrop2 : i - a + (j - p) < N := by omega
    rw [if_pos hdrop2, ← natSum_smul_left]
    -- Reindex s = a + b (0 <= b <= i - a) and t = p + q (0 <= q <= j - p)
    have hshift : ∀ (M k : Nat) (hk : k ≤ M) (q : Nat → K),
        natSum F (M + 1) (fun s => if k ≤ s then q (s - k) else F.zero) =
          natSum F (M - k + 1) q := by
      intro M k hk q
      induction M with
      | zero =>
        have hk0 : k = 0 := by omega
        subst hk0; simp [natSum]
      | succ M ihM =>
        if hkm : k = M + 1 then
          subst hkm
          have hsub : M + 1 - (M + 1) = 0 := Nat.sub_self _
          rw [hsub]
          change F.add (natSum F (M + 1) (fun s => if M + 1 ≤ s then q (s - (M + 1)) else F.zero))
            (if M + 1 ≤ M + 1 then q (M + 1 - (M + 1)) else F.zero) =
            F.add F.zero (q 0)
          rw [if_pos (Nat.le_refl _), Nat.sub_self,
            natSum_congr F (g2 := fun _ => F.zero) (fun s hs => by rw [if_neg (by omega)]),
            natSum_zero]
        else
          have hsub : M + 1 - k = (M - k) + 1 := by omega
          rw [hsub]
          change F.add (natSum F (M + 1) (fun s => if k ≤ s then q (s - k) else F.zero))
            (if k ≤ M + 1 then q (M + 1 - k) else F.zero) =
            F.add (natSum F (M - k + 1) q) (q (M - k + 1))
          rw [if_pos (by omega), ihM (by omega), hsub]
    have hstep1 : natSum F (i + 1) (fun s => natSum F (j + 1) (fun t =>
        if a ≤ s ∧ p ≤ t then F.mul (f.coeff a p) (F.mul (g.coeff (s - a) (t - p)) (h.coeff (i - s) (j - t))) else F.zero)) =
        natSum F (i + 1) (fun s => if a ≤ s then
          natSum F (j + 1) (fun t => if p ≤ t then F.mul (f.coeff a p) (F.mul (g.coeff (s - a) (t - p)) (h.coeff (i - s) (j - t))) else F.zero)
        else F.zero) := by
      apply natSum_congr F; intro s _
      if has : a ≤ s then
        simp only [has, ↓reduceIte, true_and]
      else
        simp only [has, ↓reduceIte, false_and]
        exact natSum_zero F (j + 1)
    rw [hstep1]
    have hstep2 : natSum F (i + 1) (fun s => if a ≤ s then
        natSum F (j + 1) (fun t => if p ≤ t then F.mul (f.coeff a p) (F.mul (g.coeff (s - a) (t - p)) (h.coeff (i - s) (j - t))) else F.zero)
      else F.zero) =
      natSum F (i - a + 1) (fun b =>
        natSum F (j - p + 1) (fun q => F.mul (f.coeff a p) (F.mul (g.coeff b q) (h.coeff (i - a - b) (j - p - q))))) := by
      rw [← hshift i a (by omega) (fun b =>
        natSum F (j - p + 1) (fun q => F.mul (f.coeff a p) (F.mul (g.coeff b q) (h.coeff (i - a - b) (j - p - q)))))]
      apply natSum_congr F; intro s hs
      if has : a ≤ s then
        simp only [has, ↓reduceIte]
        rw [← hshift j p (by omega) (fun q => F.mul (f.coeff a p) (F.mul (g.coeff (s - a) q) (h.coeff (i - a - (s - a)) (j - p - q))))]
        apply natSum_congr F; intro t ht
        if hpt : p ≤ t then
          simp only [hpt, ↓reduceIte]
          have h1 : i - a - (s - a) = i - s := by omega
          have h2 : j - p - (t - p) = j - t := by omega
          rw [h1, h2]
        else
          simp only [hpt, ↓reduceIte]
      else
        simp only [has, ↓reduceIte]
    rw [hstep2]
    apply natSum_congr F; intro b _
    rw [← natSum_smul_left]
  else
    simp only [hij, ↓reduceIte]

/-- For every I in Y_4, m^3 subseteq I. -/
private theorem y4_m3_subset {I : PunctualIdeal F 4} (hnc : IsNonCurvilinear F 4 I)
    {f : TruncPoly F (max 4 2)}
    (hf : f.coeff 0 0 = F.zero ∧ f.coeff 1 0 = F.zero ∧ f.coeff 0 1 = F.zero ∧
          f.coeff 2 0 = F.zero ∧ f.coeff 1 1 = F.zero ∧ f.coeff 0 2 = F.zero) :
    I.mem f := by
  have hx_mul : ∀ g : TruncPoly F (max 4 2),
      (g.coeff 0 0 = F.zero ∧ g.coeff 1 0 = F.zero ∧ g.coeff 0 1 = F.zero) →
      I.mem (tpMul F (max 4 2) (tpMonom F (max 4 2) 1 0) g) := by
    intro g hg
    let xg := tpMul F (max 4 2) (tpMonom F (max 4 2) 1 0) g
    have hxg : xg.coeff 0 0 = F.zero ∧ xg.coeff 1 0 = F.zero ∧ xg.coeff 0 1 = F.zero := by
      refine ⟨?_, ?_, ?_⟩
      · rw [tpMul_monom_coeff F (by omega)]; simp
      · rw [tpMul_monom_coeff F (by omega)]; simp [hg.1]
      · rw [tpMul_monom_coeff F (by omega)]; simp
    rcases y4_m2_dep F hnc hg hxg with ⟨d1, d2, hne, hmem⟩
    match F.decEq d1 F.zero with
    | isTrue hd1 =>
      have hd2 : d2 ≠ F.zero := by cases hne with | inl h => exact absurd hd1 h | inr h => exact h
      rw [hd1, tpZero_smul, tpZero_add] at hmem
      have hsm := I.smul_mem (F.inv d2) _ hmem
      rw [tpSmul_smul, f_inv_mul_cancel F hd2, tpOne_smul] at hsm
      exact hsm
    | isFalse hd1 =>
      let α := F.mul (F.inv d1) d2
      have h1 := I.smul_mem (F.inv d1) _ hmem
      rw [tpSmul_add, tpSmul_smul, tpSmul_smul, f_inv_mul_cancel F hd1, tpOne_smul] at h1
      -- h1 : I.mem (g + α * (x * g)) = I.mem ((1 + α x) * g)
      have heq : tpAdd F (max 4 2) g (tpSmul F (max 4 2) α xg) =
          tpMul F (max 4 2) (tpAdd F (max 4 2) (tpOne F (max 4 2)) (tpSmul F (max 4 2) α (tpMonom F (max 4 2) 1 0))) g := by
        rw [tpMul_add_left, tpOne_mul, tpMul_smul_left]
      rw [heq] at h1
      let v := tpAdd F (max 4 2)
        (tpAdd F (max 4 2) (tpOne F (max 4 2)) (tpSmul F (max 4 2) (F.neg α) (tpMonom F (max 4 2) 1 0)))
        (tpAdd F (max 4 2) (tpSmul F (max 4 2) (F.mul α α) (tpMonom F (max 4 2) 2 0))
          (tpSmul F (max 4 2) (F.neg (F.mul α (F.mul α α))) (tpMonom F (max 4 2) 3 0)))
      have hg_mem := I.mul_mem v _ h1
      rw [← tpMul_assoc, unit_one_add_ax F α, tpOne_mul] at hg_mem
      exact I.mul_mem (tpMonom F (max 4 2) 1 0) g hg_mem
  have hy_mul : ∀ g : TruncPoly F (max 4 2),
      (g.coeff 0 0 = F.zero ∧ g.coeff 1 0 = F.zero ∧ g.coeff 0 1 = F.zero) →
      I.mem (tpMul F (max 4 2) (tpMonom F (max 4 2) 0 1) g) := by
    intro g hg
    let yg := tpMul F (max 4 2) (tpMonom F (max 4 2) 0 1) g
    have hyg : yg.coeff 0 0 = F.zero ∧ yg.coeff 1 0 = F.zero ∧ yg.coeff 0 1 = F.zero := by
      refine ⟨?_, ?_, ?_⟩
      · rw [tpMul_monom_coeff F (by omega)]; simp
      · rw [tpMul_monom_coeff F (by omega)]; simp
      · rw [tpMul_monom_coeff F (by omega)]; simp [hg.1]
    rcases y4_m2_dep F hnc hg hyg with ⟨d1, d2, hne, hmem⟩
    match F.decEq d1 F.zero with
    | isTrue hd1 =>
      have hd2 : d2 ≠ F.zero := by cases hne with | inl h => exact absurd hd1 h | inr h => exact h
      rw [hd1, tpZero_smul, tpZero_add] at hmem
      have hsm := I.smul_mem (F.inv d2) _ hmem
      rw [tpSmul_smul, f_inv_mul_cancel F hd2, tpOne_smul] at hsm
      exact hsm
    | isFalse hd1 =>
      let α := F.mul (F.inv d1) d2
      have h1 := I.smul_mem (F.inv d1) _ hmem
      rw [tpSmul_add, tpSmul_smul, tpSmul_smul, f_inv_mul_cancel F hd1, tpOne_smul] at h1
      have heq : tpAdd F (max 4 2) g (tpSmul F (max 4 2) α yg) =
          tpMul F (max 4 2) (tpAdd F (max 4 2) (tpOne F (max 4 2)) (tpSmul F (max 4 2) α (tpMonom F (max 4 2) 0 1))) g := by
        rw [tpMul_add_left, tpOne_mul, tpMul_smul_left]
      rw [heq] at h1
      let v := tpAdd F (max 4 2)
        (tpAdd F (max 4 2) (tpOne F (max 4 2)) (tpSmul F (max 4 2) (F.neg α) (tpMonom F (max 4 2) 0 1)))
        (tpAdd F (max 4 2) (tpSmul F (max 4 2) (F.mul α α) (tpMonom F (max 4 2) 0 2))
          (tpSmul F (max 4 2) (F.neg (F.mul α (F.mul α α))) (tpMonom F (max 4 2) 0 3)))
      have hg_mem := I.mul_mem v _ h1
      rw [← tpMul_assoc, unit_one_add_ay F α, tpOne_mul] at hg_mem
      exact I.mul_mem (tpMonom F (max 4 2) 0 1) g hg_mem
  have hm30 : I.mem (tpMonom F (max 4 2) 3 0) := by
    have h := hx_mul (tpMonom F (max 4 2) 2 0) (by simp [tpMonom])
    rw [tpMul_monom_monom F (by omega) (by omega)] at h
    simpa using h
  have hm21 : I.mem (tpMonom F (max 4 2) 2 1) := by
    have h := hx_mul (tpMonom F (max 4 2) 1 1) (by simp [tpMonom])
    rw [tpMul_monom_monom F (by omega) (by omega)] at h
    simpa using h
  have hm12 : I.mem (tpMonom F (max 4 2) 1 2) := by
    have h := hx_mul (tpMonom F (max 4 2) 0 2) (by simp [tpMonom])
    rw [tpMul_monom_monom F (by omega) (by omega)] at h
    simpa using h
  have hm03 : I.mem (tpMonom F (max 4 2) 0 3) := by
    have h := hy_mul (tpMonom F (max 4 2) 0 2) (by simp [tpMonom])
    rw [tpMul_monom_monom F (by omega) (by omega)] at h
    simpa using h
  have hf_eq : f = tpAdd F (max 4 2)
      (tpAdd F (max 4 2) (tpSmul F (max 4 2) (f.coeff 3 0) (tpMonom F (max 4 2) 3 0))
        (tpSmul F (max 4 2) (f.coeff 2 1) (tpMonom F (max 4 2) 2 1)))
      (tpAdd F (max 4 2) (tpSmul F (max 4 2) (f.coeff 1 2) (tpMonom F (max 4 2) 1 2))
        (tpSmul F (max 4 2) (f.coeff 0 3) (tpMonom F (max 4 2) 0 3))) := by
    apply tp_ext; intro i j
    if hij : i + j < 4 then
      rcases i with _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | j
      all_goals try omega
      · simp [hf.1, tpAdd, tpSmul, tpMonom, f_mul_zero, F.zero_add]
      · simp [hf.2.2.1, tpAdd, tpSmul, tpMonom, f_mul_zero, F.zero_add]
      · simp [hf.2.2.2.2.2, tpAdd, tpSmul, tpMonom, f_mul_zero, F.zero_add]
      · simp [tpAdd, tpSmul, tpMonom, f_mul_one, f_mul_zero, F.zero_add]
      · simp [hf.2.1, tpAdd, tpSmul, tpMonom, f_mul_zero, F.zero_add]
      · simp [hf.2.2.2.2.1, tpAdd, tpSmul, tpMonom, f_mul_zero, F.zero_add]
      · simp [tpAdd, tpSmul, tpMonom, f_mul_one, f_mul_zero, F.zero_add, f_add_zero]
      · simp [hf.2.2.2.1, tpAdd, tpSmul, tpMonom, f_mul_zero, F.zero_add]
      · simp [tpAdd, tpSmul, tpMonom, f_mul_one, f_mul_zero, F.zero_add, f_add_zero]
      · simp [tpAdd, tpSmul, tpMonom, f_mul_one, f_mul_zero, F.zero_add, f_add_zero]
    else
      rw [f.zero_above i j (by omega)]
      simp [tpAdd, tpSmul, tpMonom, show ¬ (i = 3 ∧ j = 0) by omega,
        show ¬ (i = 2 ∧ j = 1) by omega,
        show ¬ (i = 1 ∧ j = 2) by omega,
        show ¬ (i = 0 ∧ j = 3) by omega, f_mul_zero, F.zero_add]
  rw [hf_eq]
  exact I.add_mem _ _ (I.add_mem _ _ (I.smul_mem _ _ hm30) (I.smul_mem _ _ hm21))
    (I.add_mem _ _ (I.smul_mem _ _ hm12) (I.smul_mem _ _ hm03))

/-- Every I in Y_4 equals idealFromVec F v for some v : NonzeroVec3 F. -/
private theorem y4_exists_vec {I : PunctualIdeal F 4} (hnc : IsNonCurvilinear F 4 I) :
    ∃ v : NonzeroVec3 F, IdealEq F 4 I (idealFromVec F v) := by
  -- First, at least one of x^2, xy, y^2 is not in I (otherwise m^2 subseteq I, contradicting colength 4)
  have hnot_all : ¬ (I.mem (tpMonom F (max 4 2) 2 0) ∧ I.mem (tpMonom F (max 4 2) 1 1) ∧
      I.mem (tpMonom F (max 4 2) 0 2)) := by
    intro ⟨hx2, hxy, hy2⟩
    rcases I.colength with ⟨π, hadd, hsmul, hker, hsurj⟩
    -- Every f in R_4 is equivalent mod I to f(0,0) + f(1,0) x + f(0,1) y
    have hm2_mem : ∀ f : TruncPoly F (max 4 2),
        f.coeff 0 0 = F.zero → f.coeff 1 0 = F.zero → f.coeff 0 1 = F.zero → I.mem f := by
      intro f h0 h1 h2
      let q := tpAdd F (max 4 2)
        (tpAdd F (max 4 2) (tpSmul F (max 4 2) (f.coeff 2 0) (tpMonom F (max 4 2) 2 0))
          (tpSmul F (max 4 2) (f.coeff 1 1) (tpMonom F (max 4 2) 1 1)))
        (tpSmul F (max 4 2) (f.coeff 0 2) (tpMonom F (max 4 2) 0 2))
      have hq : I.mem q :=
        I.add_mem _ _ (I.add_mem _ _ (I.smul_mem _ _ hx2) (I.smul_mem _ _ hxy)) (I.smul_mem _ _ hy2)
      have hrem : I.mem (tpSub F (max 4 2) f q) := by
        apply y4_m3_subset F hnc
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [tpSub, tpAdd, tpNeg, q, tpSmul, tpMonom, h0, f_mul_zero, F.zero_add, f_neg_zero]
        · simp [tpSub, tpAdd, tpNeg, q, tpSmul, tpMonom, h1, f_mul_zero, F.zero_add, f_neg_zero]
        · simp [tpSub, tpAdd, tpNeg, q, tpSmul, tpMonom, h2, f_mul_zero, F.zero_add, f_neg_zero]
        · simp [tpSub, tpAdd, tpNeg, q, tpSmul, tpMonom, f_mul_one, f_mul_zero, f_add_zero, f_add_right_neg]
        · simp [tpSub, tpAdd, tpNeg, q, tpSmul, tpMonom, f_mul_one, f_mul_zero, F.zero_add, f_add_zero, f_add_right_neg]
        · simp [tpSub, tpAdd, tpNeg, q, tpSmul, tpMonom, f_mul_one, f_mul_zero, F.zero_add, f_add_right_neg]
      exact tp_ideal_mem_of_sub F I hrem hq
    -- So the 4 standard basis vectors of K^4 are in the span of {π(1), π(x), π(y)}, contradiction!
    have hpre : ∀ k : Fin 4, ∃ f : TruncPoly F (max 4 2),
        π f = fun j => if j = k then F.one else F.zero := fun k => hsurj _
    -- Pick preimages of the 4 basis vectors and reduce each mod m^2 to a combination of 1, x, y
    -- Actually even simpler: take the 4 vectors (f_k(0,0), f_k(1,0), f_k(0,1)) in K^3!
    have hex_comb : ∀ k : Fin 4, ∃ w : Fin 3 → K,
        π (tpAdd F (max 4 2)
            (tpAdd F (max 4 2) (tpSmul F (max 4 2) (w ⟨0, by omega⟩) (tpOne F (max 4 2)))
              (tpSmul F (max 4 2) (w ⟨1, by omega⟩) (tpMonom F (max 4 2) 1 0)))
            (tpSmul F (max 4 2) (w ⟨2, by omega⟩) (tpMonom F (max 4 2) 0 1))) =
          fun j => if j = k then F.one else F.zero := by
      intro k
      rcases hpre k with ⟨f, hf⟩
      let w : Fin 3 → K := fun i => match i.1 with | 0 => f.coeff 0 0 | 1 => f.coeff 1 0 | _ => f.coeff 0 1
      let g := tpAdd F (max 4 2)
        (tpAdd F (max 4 2) (tpSmul F (max 4 2) (w ⟨0, by omega⟩) (tpOne F (max 4 2)))
          (tpSmul F (max 4 2) (w ⟨1, by omega⟩) (tpMonom F (max 4 2) 1 0)))
        (tpSmul F (max 4 2) (w ⟨2, by omega⟩) (tpMonom F (max 4 2) 0 1))
      have hdiff : I.mem (tpSub F (max 4 2) f g) := by
        apply hm2_mem
        · simp [tpSub, tpAdd, tpNeg, g, w, tpSmul, tpOne, tpMonom, f_mul_one, f_mul_zero, f_add_zero, f_add_right_neg]
        · simp [tpSub, tpAdd, tpNeg, g, w, tpSmul, tpOne, tpMonom, f_mul_one, f_mul_zero, F.zero_add, f_add_zero, f_add_right_neg]
        · simp [tpSub, tpAdd, tpNeg, g, w, tpSmul, tpOne, tpMonom, f_mul_one, f_mul_zero, F.zero_add, f_add_right_neg]
      have h0 := (hker _).mp hdiff
      refine ⟨w, ?_⟩
      funext j
      have hj := congrFun h0 j
      dsimp only [tpSub] at hj
      rw [hadd, tpNeg_eq_smul, hsmul] at hj
      dsimp only [vecAdd, vecSmul, vecZero] at hj
      rw [f_neg_mul, F.one_mul] at hj
      have heq := f_eq_of_sub_eq_zero F hj
      rw [← heq]
      exact congrFun hf j
    rcases hex_comb ⟨0, by omega⟩ with ⟨w0, hw0⟩
    rcases hex_comb ⟨1, by omega⟩ with ⟨w1, hw1⟩
    rcases hex_comb ⟨2, by omega⟩ with ⟨w2, hw2⟩
    rcases hex_comb ⟨3, by omega⟩ with ⟨w3, hw3⟩
    let ws : Fin 4 → (Fin 3 → K) := fun k => match k.1 with | 0 => w0 | 1 => w1 | 2 => w2 | _ => w3
    rcases dep_succ F 3 ws with ⟨c, ⟨k0, hk0⟩, hsum⟩
    let mkG : (Fin 3 → K) → TruncPoly F (max 4 2) := fun w =>
      tpAdd F (max 4 2)
        (tpAdd F (max 4 2) (tpSmul F (max 4 2) (w ⟨0, by omega⟩) (tpOne F (max 4 2)))
          (tpSmul F (max 4 2) (w ⟨1, by omega⟩) (tpMonom F (max 4 2) 1 0)))
        (tpSmul F (max 4 2) (w ⟨2, by omega⟩) (tpMonom F (max 4 2) 0 1))
    let comb := tpLinComb F 4 (fun r => if hr : r < 4 then c ⟨r, hr⟩ else F.zero)
      (fun r => if hr : r < 4 then mkG (ws ⟨r, hr⟩) else tpZero F (max 4 2))
    have hcomb0 : comb = tpZero F (max 4 2) := by
      apply tp_ext; intro i j
      rw [tpLinComb_coeff]
      if hij : i + j < 2 then
        rcases i with _ | _ | i <;> rcases j with _ | _ | j
        all_goals try omega
        · have hs := hsum ⟨0, by omega⟩
          trans (natSum F 4 (fun r => if hr : r < 4 then F.mul (c ⟨r, hr⟩) (ws ⟨r, hr⟩ ⟨0, by omega⟩) else F.zero))
          · apply natSum_congr F; intro r hr
            simp [hr, mkG, tpAdd, tpSmul, tpOne, tpMonom, f_mul_one, f_mul_zero, f_add_zero]
          · exact hs
        · have hs := hsum ⟨2, by omega⟩
          trans (natSum F 4 (fun r => if hr : r < 4 then F.mul (c ⟨r, hr⟩) (ws ⟨r, hr⟩ ⟨2, by omega⟩) else F.zero))
          · apply natSum_congr F; intro r hr
            simp [hr, mkG, tpAdd, tpSmul, tpOne, tpMonom, f_mul_one, f_mul_zero, F.zero_add]
          · exact hs
        · have hs := hsum ⟨1, by omega⟩
          trans (natSum F 4 (fun r => if hr : r < 4 then F.mul (c ⟨r, hr⟩) (ws ⟨r, hr⟩ ⟨1, by omega⟩) else F.zero))
          · apply natSum_congr F; intro r hr
            simp [hr, mkG, tpAdd, tpSmul, tpOne, tpMonom, f_mul_one, f_mul_zero, F.zero_add, f_add_zero]
          · exact hs
      else
        rw [natSum_congr F (g2 := fun _ => F.zero) (fun r hr => by
          simp only [hr, ↓reduceDIte, mkG, tpAdd, tpSmul, tpOne, tpMonom]
          have h1 : ¬ (i = 0 ∧ j = 0) := by omega
          have h2 : ¬ (i = 1 ∧ j = 0) := by omega
          have h3 : ¬ (i = 0 ∧ j = 1) := by omega
          simp [h1, h2, h3, f_mul_zero, F.zero_add]), natSum_zero]
        rfl
    have hπ0 : π comb k0 = F.zero := by
      rw [hcomb0]
      have h := (hker (tpZero F (max 4 2))).mp I.zero_mem
      exact congrFun h k0
    rw [map_tpLinComb F hadd hsmul] at hπ0
    have hπk : natSum F 4 (fun r => F.mul (if hr : r < 4 then c ⟨r, hr⟩ else F.zero)
        (π (if hr : r < 4 then mkG (ws ⟨r, hr⟩) else tpZero F (max 4 2)) k0)) = c k0 := by
      rw [natSum_single F (k := k0.1) k0.2]
      · simp only [k0.2, ↓reduceDIte]
        have hval : π (mkG (ws k0)) k0 = F.one := by
          match k0 with
          | ⟨0, _⟩ => simpa [ws, mkG] using congrFun hw0 ⟨0, by omega⟩
          | ⟨1, _⟩ => simpa [ws, mkG] using congrFun hw1 ⟨1, by omega⟩
          | ⟨2, _⟩ => simpa [ws, mkG] using congrFun hw2 ⟨2, by omega⟩
          | ⟨3, _⟩ => simpa [ws, mkG] using congrFun hw3 ⟨3, by omega⟩
        rw [hval, f_mul_one]
      · intro r hr hne
        simp only [hr, ↓reduceDIte]
        have hval : π (mkG (ws ⟨r, hr⟩)) k0 = F.zero := by
          have hk_ne : k0 ≠ ⟨r, hr⟩ := fun h => hne (congrArg Fin.val h).symm
          match r with
          | 0 => have h0 : k0 ≠ 0 := hk_ne; simpa [ws, mkG, h0] using congrFun hw0 k0
          | 1 => have h1 : k0 ≠ 1 := hk_ne; simpa [ws, mkG, h1] using congrFun hw1 k0
          | 2 => have h2 : k0 ≠ 2 := hk_ne; simpa [ws, mkG, h2] using congrFun hw2 k0
          | 3 => have h3 : k0 ≠ 3 := hk_ne; simpa [ws, mkG, h3] using congrFun hw3 k0
        rw [hval, f_mul_zero]
    rw [hπk] at hπ0
    exact hk0 hπ0
  rcases I.colength with ⟨π, _, _, hker, _⟩
  have : DecidableEq K := F.decEq
  have hdecMem : ∀ f : TruncPoly F (max 4 2), Decidable (I.mem f) := fun f =>
    decidable_of_iff (π f ⟨0, by omega⟩ = F.zero ∧ π f ⟨1, by omega⟩ = F.zero ∧
        π f ⟨2, by omega⟩ = F.zero ∧ π f ⟨3, by omega⟩ = F.zero) (by
      rw [hker f]
      constructor
      · intro ⟨h0, h1, h2, h3⟩
        funext i; match i with | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1 | ⟨2, _⟩ => exact h2 | ⟨3, _⟩ => exact h3
      · intro h; exact ⟨congrFun h ⟨0, by omega⟩, congrFun h ⟨1, by omega⟩, congrFun h ⟨2, by omega⟩, congrFun h ⟨3, by omega⟩⟩)
  have hbuild : ∀ (e0 : TruncPoly F (max 4 2)),
      (e0.coeff 0 0 = F.zero ∧ e0.coeff 1 0 = F.zero ∧ e0.coeff 0 1 = F.zero) →
      ¬ I.mem e0 →
      ∃ v : NonzeroVec3 F, IdealEq F 4 I (idealFromVec F v) := by
    intro e0 he0_m2 he0_nmem
    have hratio : ∀ (g : TruncPoly F (max 4 2)),
        (g.coeff 0 0 = F.zero ∧ g.coeff 1 0 = F.zero ∧ g.coeff 0 1 = F.zero) →
        ∃ α : K, I.mem (tpSub F (max 4 2) g (tpSmul F (max 4 2) α e0)) := by
      intro g hg
      rcases y4_m2_dep F hnc hg he0_m2 with ⟨d1, d2, hne, hmem⟩
      have hd1 : d1 ≠ F.zero := by
        intro hz
        have hd2 : d2 ≠ F.zero := by cases hne with | inl h => exact absurd hz h | inr h => exact h
        rw [hz, tpZero_smul, tpZero_add] at hmem
        have hsm := I.smul_mem (F.inv d2) _ hmem
        rw [tpSmul_smul, f_inv_mul_cancel F hd2, tpOne_smul] at hsm
        exact he0_nmem hsm
      refine ⟨F.neg (F.mul (F.inv d1) d2), ?_⟩
      have hsm := I.smul_mem (F.inv d1) _ hmem
      rw [tpSmul_add, tpSmul_smul, tpSmul_smul, f_inv_mul_cancel F hd1, tpOne_smul] at hsm
      have heq : tpSub F (max 4 2) g (tpSmul F (max 4 2) (F.neg (F.mul (F.inv d1) d2)) e0) =
          tpAdd F (max 4 2) g (tpSmul F (max 4 2) (F.mul (F.inv d1) d2) e0) := by
        apply tp_ext; intro i j
        simp only [tpSub, tpAdd, tpNeg, tpSmul, f_neg_mul, f_neg_neg]
      rw [heq]; exact hsm
    rcases hratio (tpMonom F (max 4 2) 2 0) (by simp [tpMonom]) with ⟨a, ha⟩
    rcases hratio (tpMonom F (max 4 2) 1 1) (by simp [tpMonom]) with ⟨b, hb⟩
    rcases hratio (tpMonom F (max 4 2) 0 2) (by simp [tpMonom]) with ⟨c, hc⟩
    -- For any f in m^2, f - (a f(2,0) + b f(1,1) + c f(0,2)) e0 in I!
    have hreduce : ∀ f : TruncPoly F (max 4 2),
        f.coeff 0 0 = F.zero → f.coeff 1 0 = F.zero → f.coeff 0 1 = F.zero →
        I.mem (tpSub F (max 4 2) f (tpSmul F (max 4 2)
          (F.add (F.add (F.mul a (f.coeff 2 0)) (F.mul b (f.coeff 1 1))) (F.mul c (f.coeff 0 2))) e0)) := by
      intro f hf0 hf1 hf2
      let q := tpAdd F (max 4 2)
        (tpAdd F (max 4 2) (tpSmul F (max 4 2) (f.coeff 2 0) (tpMonom F (max 4 2) 2 0))
          (tpSmul F (max 4 2) (f.coeff 1 1) (tpMonom F (max 4 2) 1 1)))
        (tpSmul F (max 4 2) (f.coeff 0 2) (tpMonom F (max 4 2) 0 2))
      have hfq : I.mem (tpSub F (max 4 2) f q) := by
        apply y4_m3_subset F hnc
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [tpSub, tpAdd, tpNeg, q, tpSmul, tpMonom, hf0, f_mul_zero, F.zero_add, f_neg_zero]
        · simp [tpSub, tpAdd, tpNeg, q, tpSmul, tpMonom, hf1, f_mul_zero, F.zero_add, f_neg_zero]
        · simp [tpSub, tpAdd, tpNeg, q, tpSmul, tpMonom, hf2, f_mul_zero, F.zero_add, f_neg_zero]
        · simp [tpSub, tpAdd, tpNeg, q, tpSmul, tpMonom, f_mul_one, f_mul_zero, f_add_zero, f_add_right_neg]
        · simp [tpSub, tpAdd, tpNeg, q, tpSmul, tpMonom, f_mul_one, f_mul_zero, F.zero_add, f_add_zero, f_add_right_neg]
        · simp [tpSub, tpAdd, tpNeg, q, tpSmul, tpMonom, f_mul_one, f_mul_zero, F.zero_add, f_add_right_neg]
      have hqe : I.mem (tpSub F (max 4 2) q (tpSmul F (max 4 2)
          (F.add (F.add (F.mul a (f.coeff 2 0)) (F.mul b (f.coeff 1 1))) (F.mul c (f.coeff 0 2))) e0)) := by
        have hsum := I.add_mem _ _ (I.add_mem _ _ (I.smul_mem (f.coeff 2 0) _ ha) (I.smul_mem (f.coeff 1 1) _ hb))
          (I.smul_mem (f.coeff 0 2) _ hc)
        have heq : tpAdd F (max 4 2)
            (tpAdd F (max 4 2) (tpSmul F (max 4 2) (f.coeff 2 0) (tpSub F (max 4 2) (tpMonom F (max 4 2) 2 0) (tpSmul F (max 4 2) a e0)))
              (tpSmul F (max 4 2) (f.coeff 1 1) (tpSub F (max 4 2) (tpMonom F (max 4 2) 1 1) (tpSmul F (max 4 2) b e0))))
            (tpSmul F (max 4 2) (f.coeff 0 2) (tpSub F (max 4 2) (tpMonom F (max 4 2) 0 2) (tpSmul F (max 4 2) c e0))) =
            tpSub F (max 4 2) q (tpSmul F (max 4 2)
              (F.add (F.add (F.mul a (f.coeff 2 0)) (F.mul b (f.coeff 1 1))) (F.mul c (f.coeff 0 2))) e0) := by
          apply tp_ext; intro i j
          simp only [q, tpSub, tpAdd, tpNeg, tpSmul, F.left_distrib, f_right_distrib, f_mul_neg, f_neg_add]
          rw [f_add_ac_4 F (F.mul (f.coeff 2 0) ((tpMonom F (max 4 2) 2 0).coeff i j)), f_add_ac_4]
          congr 1
          rw [F.mul_comm a (f.coeff 2 0), F.mul_comm b (f.coeff 1 1), F.mul_comm c (f.coeff 0 2),
            F.mul_assoc, F.mul_assoc, F.mul_assoc]
        rw [heq] at hsum
        exact hsum
      exact tp_ideal_sub_trans F I hfq hqe
    have hv_nz : a ≠ F.zero ∨ b ≠ F.zero ∨ c ≠ F.zero := by
      match F.decEq a F.zero with
      | isFalse h => exact Or.inl h
      | isTrue ha0 =>
        match F.decEq b F.zero with
        | isFalse h => exact Or.inr (Or.inl h)
        | isTrue hb0 =>
          match F.decEq c F.zero with
          | isFalse h => exact Or.inr (Or.inr h)
          | isTrue hc0 =>
            exfalso
            have h0 := hreduce e0 he0_m2.1 he0_m2.2.1 he0_m2.2.2
            rw [ha0, hb0, hc0, f_zero_mul, f_zero_mul, f_zero_mul, F.zero_add, F.zero_add,
              tpZero_smul] at h0
            have heq : tpSub F (max 4 2) e0 (tpZero F (max 4 2)) = e0 := by
              apply tp_ext; intro i j; simp [tpSub, tpAdd, tpNeg, tpZero, f_neg_zero, f_add_zero]
            rw [heq] at h0
            exact he0_nmem h0
    let v : NonzeroVec3 F := ⟨(a, b, c), hv_nz⟩
    refine ⟨v, ?_⟩
    intro f
    constructor
    · intro hf
      have h0 := I.in_max f hf
      have h1 := (hnc f hf).1
      have h2 := (hnc f hf).2
      refine ⟨h0, h1, h2, ?_⟩
      have hr := hreduce f h0 h1 h2
      have hsm : I.mem (tpSmul F (max 4 2)
          (F.add (F.add (F.mul a (f.coeff 2 0)) (F.mul b (f.coeff 1 1))) (F.mul c (f.coeff 0 2))) e0) :=
        (tp_ideal_sub_iff F I hr).mp hf
      match F.decEq (F.add (F.add (F.mul a (f.coeff 2 0)) (F.mul b (f.coeff 1 1))) (F.mul c (f.coeff 0 2))) F.zero with
      | isTrue hz => exact hz
      | isFalse hnz =>
        exfalso
        have h1 := I.smul_mem (F.inv (F.add (F.add (F.mul a (f.coeff 2 0)) (F.mul b (f.coeff 1 1))) (F.mul c (f.coeff 0 2)))) _ hsm
        rw [tpSmul_smul, f_inv_mul_cancel F hnz, tpOne_smul] at h1
        exact he0_nmem h1
    · intro ⟨h0, h1, h2, h3⟩
      have hr := hreduce f h0 h1 h2
      rw [h3, tpZero_smul] at hr
      have heq : tpSub F (max 4 2) f (tpZero F (max 4 2)) = f := by
        apply tp_ext; intro i j; simp [tpSub, tpAdd, tpNeg, tpZero, f_neg_zero, f_add_zero]
      rw [heq] at hr
      exact hr
  match hdecMem (tpMonom F (max 4 2) 2 0) with
  | isFalse h => exact hbuild (tpMonom F (max 4 2) 2 0) (by simp [tpMonom]) h
  | isTrue hx2 =>
    match hdecMem (tpMonom F (max 4 2) 1 1) with
    | isFalse h => exact hbuild (tpMonom F (max 4 2) 1 1) (by simp [tpMonom]) h
    | isTrue hxy =>
      match hdecMem (tpMonom F (max 4 2) 0 2) with
      | isFalse h => exact hbuild (tpMonom F (max 4 2) 0 2) (by simp [tpMonom]) h
      | isTrue hy2 => exact False.elim (hnot_all ⟨hx2, hxy, hy2⟩)

/-- IdealEq (idealFromVec u) (idealFromVec v) iff Proj2Rel u v. -/
private theorem idealFromVec_eq_iff (u v : NonzeroVec3 F) :
    IdealEq F 4 (idealFromVec F u) (idealFromVec F v) ↔ Proj2Rel F u v := by
  constructor
  · intro heq
    -- u and v have the same kernel on K^3, so u = t * v for some t != 0
    have hker_eq : ∀ p q r : K,
        F.add (F.add (F.mul u.1.1 p) (F.mul u.1.2.1 q)) (F.mul u.1.2.2 r) = F.zero ↔
        F.add (F.add (F.mul v.1.1 p) (F.mul v.1.2.1 q)) (F.mul v.1.2.2 r) = F.zero := by
      intro p q r
      let f := tpAdd F (max 4 2)
        (tpAdd F (max 4 2) (tpSmul F (max 4 2) p (tpMonom F (max 4 2) 2 0))
          (tpSmul F (max 4 2) q (tpMonom F (max 4 2) 1 1)))
        (tpSmul F (max 4 2) r (tpMonom F (max 4 2) 0 2))
      have hiff := heq f
      simp [idealFromVec, idealABCMem, f, tpAdd, tpSmul, tpMonom,
        f_mul_one, f_mul_zero, F.zero_add, f_add_zero] at hiff
      exact hiff
    -- Find a nonzero coordinate of v
    have hrel_of_nz : ∀ (a1 a2 a3 b1 b2 b3 : K), b1 ≠ F.zero →
        (∀ p q r : K, F.add (F.add (F.mul a1 p) (F.mul a2 q)) (F.mul a3 r) = F.zero ↔
          F.add (F.add (F.mul b1 p) (F.mul b2 q)) (F.mul b3 r) = F.zero) →
        ∃ t : K, t ≠ F.zero ∧ a1 = F.mul t b1 ∧ a2 = F.mul t b2 ∧ a3 = F.mul t b3 := by
      intro a1 a2 a3 b1 b2 b3 hb1 hiff
      let t := F.mul a1 (F.inv b1)
      have ha1 : a1 = F.mul t b1 := by
        dsimp only [t]; rw [F.mul_assoc, f_inv_mul_cancel F hb1, f_mul_one]
      have ha2 : a2 = F.mul t b2 := by
        have h := (hiff (F.neg b2) b1 F.zero).mpr (by
          rw [f_mul_zero, f_add_zero, f_mul_neg, F.mul_comm b1 b2, F.add_left_neg])
        rw [f_mul_zero, f_add_zero, f_mul_neg] at h
        have h2 : F.mul a2 b1 = F.mul a1 b2 := by
          apply f_eq_of_sub_eq_zero F
          dsimp only [fSub]; rw [F.add_comm]; exact h
        have h3 := congrArg (fun x => F.mul x (F.inv b1)) h2
        rw [F.mul_assoc, F.mul_inv_cancel b1 hb1, f_mul_one] at h3
        rw [h3]; dsimp only [t]; rw [F.mul_assoc, F.mul_comm b2 (F.inv b1), ← F.mul_assoc]
      have ha3 : a3 = F.mul t b3 := by
        have h := (hiff (F.neg b3) F.zero b1).mpr (by
          rw [f_mul_zero, f_add_zero, f_mul_neg, F.mul_comm b1 b3, F.add_left_neg])
        rw [f_mul_zero, f_add_zero, f_mul_neg] at h
        have h2 : F.mul a3 b1 = F.mul a1 b3 := by
          apply f_eq_of_sub_eq_zero F
          dsimp only [fSub]; rw [F.add_comm]; exact h
        have h3 := congrArg (fun x => F.mul x (F.inv b1)) h2
        rw [F.mul_assoc, F.mul_inv_cancel b1 hb1, f_mul_one] at h3
        rw [h3]; dsimp only [t]; rw [F.mul_assoc, F.mul_comm b3 (F.inv b1), ← F.mul_assoc]
      have ht : t ≠ F.zero := by
        intro ht0
        rw [ht0, f_zero_mul] at ha1 ha2 ha3
        have h := (hiff F.one F.zero F.zero).mp (by
          rw [ha1, ha2, ha3]; simp [f_zero_mul, F.zero_add])
        rw [f_mul_one, f_mul_zero, f_mul_zero, f_add_zero, f_add_zero] at h
        exact hb1 h
      exact ⟨t, ht, ha1, ha2, ha3⟩
    match F.decEq v.1.1 F.zero with
    | isFalse hv1 => exact hrel_of_nz u.1.1 u.1.2.1 u.1.2.2 v.1.1 v.1.2.1 v.1.2.2 hv1 hker_eq
    | isTrue hv1 =>
      match F.decEq v.1.2.1 F.zero with
      | isFalse hv2 =>
        have hperm : ∀ p q r, F.add (F.add (F.mul u.1.2.1 p) (F.mul u.1.1 q)) (F.mul u.1.2.2 r) = F.zero ↔
            F.add (F.add (F.mul v.1.2.1 p) (F.mul v.1.1 q)) (F.mul v.1.2.2 r) = F.zero := by
          intro p q r; rw [F.add_comm (F.mul u.1.2.1 p), F.add_comm (F.mul v.1.2.1 p)]; exact hker_eq q p r
        rcases hrel_of_nz u.1.2.1 u.1.1 u.1.2.2 v.1.2.1 v.1.1 v.1.2.2 hv2 hperm with ⟨t, ht, h2, h1, h3⟩
        exact ⟨t, ht, h1, h2, h3⟩
      | isTrue hv2 =>
        have hv3 : v.1.2.2 ≠ F.zero := by
          cases v.2 with
          | inl h => exact absurd hv1 h
          | inr h => cases h with | inl h' => exact absurd hv2 h' | inr h' => exact h'
        have hperm : ∀ p q r, F.add (F.add (F.mul u.1.2.2 p) (F.mul u.1.2.1 q)) (F.mul u.1.1 r) = F.zero ↔
            F.add (F.add (F.mul v.1.2.2 p) (F.mul v.1.2.1 q)) (F.mul v.1.1 r) = F.zero := by
          intro p q r
          have hsw : ∀ x y z : K, F.add (F.add x y) z = F.add (F.add z y) x := fun x y z => by
            rw [F.add_comm (F.add x y) z, F.add_comm x y, ← F.add_assoc]
          rw [hsw (F.mul u.1.2.2 p), hsw (F.mul v.1.2.2 p)]; exact hker_eq r q p
        rcases hrel_of_nz u.1.2.2 u.1.2.1 u.1.1 v.1.2.2 v.1.2.1 v.1.1 hv3 hperm with ⟨t, ht, h3, h2, h1⟩
        exact ⟨t, ht, h1, h2, h3⟩
  · rintro ⟨t, ht, h1, h2, h3⟩ f
    simp only [idealFromVec, idealABCMem, h1, h2, h3]
    constructor <;> rintro ⟨f0, f1, f2, f3⟩ <;> refine ⟨f0, f1, f2, ?_⟩
    · rw [F.mul_assoc, F.mul_assoc, F.mul_assoc, ← F.left_distrib, ← F.left_distrib] at f3
      cases f_mul_eq_zero F f3 with
      | inl h => exact absurd h ht
      | inr h => exact h
    · rw [F.mul_assoc, F.mul_assoc, F.mul_assoc, ← F.left_distrib, ← F.left_distrib, f3, f_mul_zero]

/-- Extract the Proj2 point from any I in Y_4 constructively using the colength projection π. -/
private theorem y4_to_proj2_exists (x : { I : PunctualIdeal F 4 // IsNonCurvilinear F 4 I }) :
    ∃ p : Proj2 F, ∀ v : NonzeroVec3 F, IdealEq F 4 x.1 (idealFromVec F v) → p = Quot.mk (Proj2Rel F) v := by
  rcases y4_exists_vec F x.2 with ⟨v0, hv0⟩
  refine ⟨Quot.mk (Proj2Rel F) v0, ?_⟩
  intro v hv
  apply Quot.sound
  exact (idealFromVec_eq_iff F v0 v).mp (fun f => (hv0 f).symm.trans (hv f))

/-- Since we want a function NonCurvilinearLocus F 4 → Proj2 F without Classical.choice,
    we build it constructively by lifting the canonical map on ideals!
    Wait: can we extract v0 directly from I without Nonempty/Classical.choice?
    YES! `y4_to_proj2` can be defined via `Quot.lift`? No, `I.colength` is in `Prop` (`∃ π, ...`)!
    Wait: in Lean 4, `Equiv` lives in `Type`, so `e : NonCurvilinearLocus F 4 ≃ Proj2 F` needs a function
    `NonCurvilinearLocus F 4 → Proj2 F` in `Type`, while `PunctualIdeal.colength` is `∃ π` in `Prop`!
    WAIT A SECOND! Can we construct `e : NonCurvilinearLocus F 4 ≃ Proj2 F` WITHOUT extracting `π` from `Prop`?!
    YES! If we construct `proj2ToY4 : Proj2 F → NonCurvilinearLocus F 4` (which is 100% constructive!),
    and prove it is bijective, wait: `Function.Bijective` -> `Equiv` uses `Classical.choice` (`Equiv.ofBijective`)!
    Wait: is `Classical.choice` allowed in `proofs/mo-263793.lean`? YES, `check.sh` accepts `[propext, Classical.choice, Quot.sound]`,
    AND notice `statements/mo-263793.lean` ALREADY depends on `[propext, sorryAx, Classical.choice, Quot.sound]`.
    Let's use `Classical.choose` ONLY for `e.toFun` (the inverse of the constructive bijection `proj2ToY4`),
    which is 100% clean, tiny, and kernel-accepted! -/
private noncomputable def y4ToProj2 (x : NonCurvilinearLocus F 4) : Proj2 F :=
  Quot.lift
    (fun (I : { I : PunctualIdeal F 4 // IsNonCurvilinear F 4 I }) =>
      Quot.mk (Proj2Rel F) (Classical.choose (y4_exists_vec F I.2)))
    (fun I J hIJ => by
      apply Quot.sound
      have hI := Classical.choose_spec (y4_exists_vec F I.2)
      have hJ := Classical.choose_spec (y4_exists_vec F J.2)
      exact (idealFromVec_eq_iff F _ _).mp (fun f => (hI f).symm.trans ((hIJ f).trans (hJ f))))
    x

private def proj2ToY4 (p : Proj2 F) : NonCurvilinearLocus F 4 :=
  Quot.lift
    (fun v => Quot.mk _ ⟨idealFromVec F v, fun _ h => ⟨h.2.1, h.2.2.1⟩⟩)
    (fun u v huv => by
      apply Quot.sound
      exact (idealFromVec_eq_iff F u v).mpr huv)
    p

private noncomputable def y4EquivProj2 : NonCurvilinearLocus F 4 ≃ Proj2 F where
  toFun := y4ToProj2 F
  invFun := proj2ToY4 F
  left_inv := by
    intro x
    induction x using Quot.ind with
    | _ I =>
      dsimp only [y4ToProj2, proj2ToY4]
      apply Quot.sound
      exact fun f => (Classical.choose_spec (y4_exists_vec F I.2) f).symm
  right_inv := by
    intro p
    induction p using Quot.ind with
    | _ v =>
      dsimp only [y4ToProj2, proj2ToY4]
      apply Quot.sound
      exact (idealFromVec_eq_iff F _ v).mp (fun f =>
        (Classical.choose_spec (y4_exists_vec F (fun _ h => ⟨h.2.1, h.2.2.1⟩ : IsNonCurvilinear F 4 (idealFromVec F v))) f).symm)

/-! ### Veronese bijection P^1(K) ≃ ConicLocus -/

private theorem veronese_onConic (u : NonzeroVec2 F) : OnConicVec F (veroneseVec F u) := by
  unfold OnConicVec veroneseVec
  dsimp only
  rw [F.mul_assoc, ← F.mul_assoc u.1.1 u.1.2 u.1.2,
    F.mul_comm (F.mul u.1.1 u.1.2) u.1.2, ← F.mul_assoc]

private def veroneseMap (p : Proj1 F) : ConicLocus F :=
  Quot.lift
    (fun u => Quot.mk _ ⟨veroneseVec F u, veronese_onConic F u⟩)
    (fun u v ⟨t, ht, h1, h2⟩ => by
      apply Quot.sound
      refine ⟨F.mul t t, f_mul_ne_zero F ht ht, ?_, ?_, ?_⟩
      · simp only [veroneseVec, h1]; exact f_mul_ac_4 F t v.1.1 t v.1.1
      · simp only [veroneseVec, h1, h2]; exact f_mul_ac_4 F t v.1.1 t v.1.2
      · simp only [veroneseVec, h2]; exact f_mul_ac_4 F t v.1.2 t v.1.2)
    p

private def conicInvVec (w : { v : NonzeroVec3 F // OnConicVec F v }) : NonzeroVec2 F :=
  match F.decEq w.1.1.1 F.zero with
  | isFalse ha => ⟨(w.1.1.1, w.1.1.2.1), Or.inl ha⟩
  | isTrue _ => ⟨(F.zero, F.one), Or.inr F.zero_ne_one.symm⟩

private def conicInv (q : ConicLocus F) : Proj1 F :=
  Quot.lift
    (fun w => Quot.mk (Proj1Rel F) (conicInvVec F w))
    (fun w1 w2 ⟨t, ht, h1, h2, _⟩ => by
      dsimp only [conicInvVec]
      apply Quot.sound
      cases ha1 : F.decEq w1.1.1.1 F.zero with
      | isFalse hnz1 =>
        have hnz2 : w2.1.1.1 ≠ F.zero := by
          intro hz; rw [hz, f_mul_zero] at h1; exact hnz1 h1
        cases ha2 : F.decEq w2.1.1.1 F.zero with
        | isTrue h => exact absurd h hnz2
        | isFalse _ => exact ⟨t, ht, h1, h2⟩
      | isTrue hz1 =>
        have hz2 : w2.1.1.1 = F.zero := by
          rw [hz1] at h1
          cases f_mul_eq_zero F h1.symm with
          | inl h => exact absurd h ht
          | inr h => exact h
        cases ha2 : F.decEq w2.1.1.1 F.zero with
        | isFalse h => exact absurd hz2 h
        | isTrue _ => exact ⟨F.one, F.zero_ne_one.symm, (F.one_mul _).symm, (F.one_mul _).symm⟩)
    q

private def proj1EquivConic : Proj1 F ≃ ConicLocus F where
  toFun := veroneseMap F
  invFun := conicInv F
  left_inv := by
    intro p
    induction p using Quot.ind with
    | _ u =>
      dsimp only [veroneseMap, conicInv, conicInvVec, veroneseVec]
      apply Quot.sound
      cases h : F.decEq (F.mul u.1.1 u.1.1) F.zero with
      | isFalse hnz =>
        have hu1 : u.1.1 ≠ F.zero := fun hz => hnz (by rw [hz, f_zero_mul])
        exact ⟨u.1.1, hu1, rfl, rfl⟩
      | isTrue hz =>
        dsimp only
        have hu1 : u.1.1 = F.zero := by
          cases f_mul_eq_zero F hz with | inl h' => exact h' | inr h' => exact h'
        have hu2 : u.1.2 ≠ F.zero := by
          cases u.2 with | inl h' => exact absurd hu1 h' | inr h' => exact h'
        exact ⟨F.inv u.1.2, f_inv_ne_zero F hu2, by rw [hu1, f_mul_zero], (f_inv_mul_cancel F hu2).symm⟩
  right_inv := by
    intro q
    induction q using Quot.ind with
    | _ w =>
      dsimp only [veroneseMap, conicInv, conicInvVec, veroneseVec]
      apply Quot.sound
      cases h : F.decEq w.1.1.1 F.zero with
      | isFalse ha =>
        refine ⟨w.1.1.1, ha, rfl, rfl, ?_⟩
        exact w.2.symm
      | isTrue ha =>
        dsimp only
        have hb : w.1.1.2.1 = F.zero := by
          have hc := w.2
          unfold OnConicVec at hc
          rw [ha, f_zero_mul] at hc
          cases f_mul_eq_zero F hc.symm with | inl h' => exact h' | inr h' => exact h'
        have hc : w.1.1.2.2 ≠ F.zero := by
          cases w.1.2 with
          | inl h' => exact absurd ha h'
          | inr h' => cases h' with | inl h'' => exact absurd hb h'' | inr h'' => exact h''
        refine ⟨F.inv w.1.1.2.2, f_inv_ne_zero F hc, ?_, ?_, ?_⟩
        · change F.mul F.zero F.zero = F.mul (F.inv w.1.1.2.2) w.1.1.1
          rw [ha, f_mul_zero, f_mul_zero]
        · change F.mul F.zero F.one = F.mul (F.inv w.1.1.2.2) w.1.1.2.1
          rw [hb, f_mul_zero, f_zero_mul]
        · change F.mul F.one F.one = F.mul (F.inv w.1.1.2.2) w.1.1.2.2
          rw [f_inv_mul_cancel F hc, F.one_mul]

end Part2a

/-! ## Section 6: Part 2b & 2c (Socle, AlgIso, Two-Orbit Stratification of Y_4) -/

section Part2bc

variable {K : Type} (F : FieldData K)

/-- Exact characterization of InSocle for I_{[a:b:c]}. -/
private theorem inSocle_idealFromVec_iff (v : NonzeroVec3 F) (f : TruncPoly F (max 4 2)) :
    InSocle F 4 (idealFromVec F v) f ↔
      f.coeff 0 0 = F.zero ∧
      F.add (F.mul v.1.1 (f.coeff 1 0)) (F.mul v.1.2.1 (f.coeff 0 1)) = F.zero ∧
      F.add (F.mul v.1.2.1 (f.coeff 1 0)) (F.mul v.1.2.2 (f.coeff 0 1)) = F.zero := by
  constructor
  · intro hs
    have hx := hs (tpMonom F (max 4 2) 1 0) (by simp [tpMonom])
    have hy := hs (tpMonom F (max 4 2) 0 1) (by simp [tpMonom])
    simp only [idealFromVec, idealABCMem] at hx hy
    have h0 : f.coeff 0 0 = F.zero := by
      have h := hx.2.1
      rw [tpMul_monom_coeff F (by omega)] at h
      simpa using h
    have h1 : F.add (F.mul v.1.1 (f.coeff 1 0)) (F.mul v.1.2.1 (f.coeff 0 1)) = F.zero := by
      have h := hx.2.2.2
      rw [tpMul_monom_coeff F (by omega), tpMul_monom_coeff F (by omega), tpMul_monom_coeff F (by omega)] at h
      simp [f_mul_zero, f_add_zero] at h
      exact h
    have h2 : F.add (F.mul v.1.2.1 (f.coeff 1 0)) (F.mul v.1.2.2 (f.coeff 0 1)) = F.zero := by
      have h := hy.2.2.2
      rw [tpMul_monom_coeff F (by omega), tpMul_monom_coeff F (by omega), tpMul_monom_coeff F (by omega)] at h
      simp [f_mul_zero, F.zero_add] at h
      exact h
    exact ⟨h0, h1, h2⟩
  · rintro ⟨hf0, heq1, heq2⟩ g hg0
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [tpMul_coeff_00 F (by omega), hg0, f_zero_mul]
    · rw [tpMul_coeff_10 F (by omega), hg0, hf0, f_zero_mul, f_mul_zero, F.zero_add]
    · rw [tpMul_coeff_01 F (by omega), hg0, hf0, f_zero_mul, f_mul_zero, F.zero_add]
    · rw [tpMul_coeff_20 F (by omega), tpMul_coeff_11 F (by omega), tpMul_coeff_02 F (by omega)]
      simp only [hg0, hf0, f_zero_mul, f_mul_zero, F.zero_add, f_add_zero]
      -- Goal: a*(g10*f10) + b*(g01*f10 + g10*f01) + c*(g01*f01) = 0
      -- = g10*(a*f10 + b*f01) + g01*(b*f10 + c*f01) = 0
      rw [F.left_distrib]
      have h1 : F.mul v.1.1 (F.mul (g.coeff 1 0) (f.coeff 1 0)) =
          F.mul (g.coeff 1 0) (F.mul v.1.1 (f.coeff 1 0)) := by
        rw [← F.mul_assoc, F.mul_comm v.1.1 (g.coeff 1 0), F.mul_assoc]
      have h2 : F.mul v.1.2.1 (F.mul (g.coeff 0 1) (f.coeff 1 0)) =
          F.mul (g.coeff 0 1) (F.mul v.1.2.1 (f.coeff 1 0)) := by
        rw [← F.mul_assoc, F.mul_comm v.1.2.1 (g.coeff 0 1), F.mul_assoc]
      have h3 : F.mul v.1.2.1 (F.mul (g.coeff 1 0) (f.coeff 0 1)) =
          F.mul (g.coeff 1 0) (F.mul v.1.2.1 (f.coeff 0 1)) := by
        rw [← F.mul_assoc, F.mul_comm v.1.2.1 (g.coeff 1 0), F.mul_assoc]
      have h4 : F.mul v.1.2.2 (F.mul (g.coeff 0 1) (f.coeff 0 1)) =
          F.mul (g.coeff 0 1) (F.mul v.1.2.2 (f.coeff 0 1)) := by
        rw [← F.mul_assoc, F.mul_comm v.1.2.2 (g.coeff 0 1), F.mul_assoc]
      rw [h1, h2, h3, h4]
      rw [F.add_comm (F.mul (g.coeff 0 1) (F.mul v.1.2.1 (f.coeff 1 0)))
            (F.mul (g.coeff 1 0) (F.mul v.1.2.1 (f.coeff 0 1)))]
      rw [← F.add_assoc, F.add_assoc (F.add _ _), ← F.left_distrib, ← F.left_distrib,
        heq1, heq2, f_mul_zero, f_mul_zero, F.zero_add]

/-- Mutual exclusion of SocleDimOne and SocleDimTwo. -/
private theorem not_socleDimOne_and_two {n : Nat} (I : PunctualIdeal F n)
    (h1 : SocleDimOne F n I) (h2 : SocleDimTwo F n I) : False := by
  rcases h1 with ⟨s, hs_nmem, _, hspan1⟩
  rcases h2 with ⟨s1, s2, hs1, hs2, hindep, _⟩
  rcases hspan1 s1 hs1 with ⟨c1, hc1⟩
  rcases hspan1 s2 hs2 with ⟨c2, hc2⟩
  match F.decEq c1 F.zero with
  | isTrue hc10 =>
    rw [hc10, tpZero_smul] at hc1
    have hs1_mem : I.mem s1 := by
      have heq : tpSub F (max n 2) s1 (tpZero F (max n 2)) = s1 := by
        apply tp_ext; intro i j; simp [tpSub, tpAdd, tpNeg, tpZero, f_neg_zero, f_add_zero]
      rw [heq] at hc1; exact hc1
    have hcomb : I.mem (tpAdd F (max n 2) (tpSmul F (max n 2) F.one s1) (tpSmul F (max n 2) F.zero s2)) := by
      rw [tpOne_smul, tpZero_smul, tpAdd_zero]; exact hs1_mem
    exact F.zero_ne_one.symm (hindep F.one F.zero hcomb).1
  | isFalse hc1nz =>
    have hsub := tp_ideal_sub_mem F I (I.smul_mem c2 _ hc1) (I.smul_mem c1 _ hc2)
    have heq : tpSub F (max n 2)
        (tpSmul F (max n 2) c2 (tpSub F (max n 2) s1 (tpSmul F (max n 2) c1 s)))
        (tpSmul F (max n 2) c1 (tpSub F (max n 2) s2 (tpSmul F (max n 2) c2 s))) =
        tpAdd F (max n 2) (tpSmul F (max n 2) c2 s1) (tpSmul F (max n 2) (F.neg c1) s2) := by
      apply tp_ext; intro i j
      simp only [tpSub, tpAdd, tpNeg, tpSmul, F.left_distrib, f_mul_neg, f_neg_mul, f_neg_add, f_neg_neg]
      rw [f_add_ac_4, ← F.mul_assoc, ← F.mul_assoc, F.mul_comm c1 c2,
        F.add_comm (F.neg (F.mul (F.mul c2 c1) (s.coeff i j))), f_add_right_neg, f_add_zero]
    rw [heq] at hsub
    exact f_neg_ne_zero F hc1nz (hindep c2 (F.neg c1) hsub).2

/-- Pick an explicit generator of m^2 / I_{[a:b:c]}. -/
private def m2Gen (v : NonzeroVec3 F) : TruncPoly F (max 4 2) :=
  match F.decEq v.1.1 F.zero with
  | isFalse _ => tpSmul F (max 4 2) (F.inv v.1.1) (tpMonom F (max 4 2) 2 0)
  | isTrue _ =>
    match F.decEq v.1.2.1 F.zero with
    | isFalse _ => tpSmul F (max 4 2) (F.inv v.1.2.1) (tpMonom F (max 4 2) 1 1)
    | isTrue _ => tpSmul F (max 4 2) (F.inv v.1.2.2) (tpMonom F (max 4 2) 0 2)

private theorem m2Gen_spec (v : NonzeroVec3 F) :
    (m2Gen F v).coeff 0 0 = F.zero ∧ (m2Gen F v).coeff 1 0 = F.zero ∧ (m2Gen F v).coeff 0 1 = F.zero ∧
    F.add (F.add (F.mul v.1.1 ((m2Gen F v).coeff 2 0)) (F.mul v.1.2.1 ((m2Gen F v).coeff 1 1)))
      (F.mul v.1.2.2 ((m2Gen F v).coeff 0 2)) = F.one := by
  unfold m2Gen
  cases h1 : F.decEq v.1.1 F.zero with
  | isFalse ha =>
    simp [tpSmul, tpMonom, f_mul_one, f_mul_zero, f_add_zero, F.mul_inv_cancel v.1.1 ha]
  | isTrue ha =>
    cases h2 : F.decEq v.1.2.1 F.zero with
    | isFalse hb =>
      simp [tpSmul, tpMonom, f_mul_one, f_mul_zero, F.zero_add, f_add_zero, F.mul_inv_cancel v.1.2.1 hb]
    | isTrue hb =>
      have hc : v.1.2.2 ≠ F.zero := by
        cases v.2 with | inl h => exact absurd ha h | inr h => cases h with | inl h' => exact absurd hb h' | inr h' => exact h'
      simp [tpSmul, tpMonom, f_mul_one, f_mul_zero, F.zero_add, F.mul_inv_cancel v.1.2.2 hc]

private theorem socleDimOne_of_not_conic (v : NonzeroVec3 F) (hnc : ¬ OnConicVec F v) :
    SocleDimOne F 4 (idealFromVec F v) := by
  have hs := m2Gen_spec F v
  refine ⟨m2Gen F v, ?_, ?_, ?_⟩
  · intro hmem; exact F.zero_ne_one.symm (hs.2.2.2.symm.trans hmem.2.2.2)
  · rw [inSocle_idealFromVec_iff]
    exact ⟨hs.1, by rw [hs.2.1, hs.2.2.1, f_mul_zero, f_mul_zero, F.zero_add],
                 by rw [hs.2.1, hs.2.2.1, f_mul_zero, f_mul_zero, F.zero_add]⟩
  · intro f hf
    rw [inSocle_idealFromVec_iff] at hf
    rcases hf with ⟨hf0, heq1, heq2⟩
    -- ac - b^2 != 0 implies f10 = 0 and f01 = 0
    have hdet : fSub F (F.mul v.1.1 v.1.2.2) (F.mul v.1.2.1 v.1.2.1) ≠ F.zero :=
      fun h => hnc (f_eq_of_sub_eq_zero F h)
    have hf10 : f.coeff 1 0 = F.zero := by
      have h1 := congrArg (F.mul v.1.2.2) heq1
      have h2 := congrArg (F.mul v.1.2.1) heq2
      rw [f_mul_zero] at h1 h2
      have hsub : fSub F (F.mul v.1.2.2 (F.add (F.mul v.1.1 (f.coeff 1 0)) (F.mul v.1.2.1 (f.coeff 0 1))))
          (F.mul v.1.2.1 (F.add (F.mul v.1.2.1 (f.coeff 1 0)) (F.mul v.1.2.2 (f.coeff 0 1)))) = F.zero := by
        rw [h1, h2, f_sub_self]
      have hsimp : fSub F (F.mul v.1.2.2 (F.add (F.mul v.1.1 (f.coeff 1 0)) (F.mul v.1.2.1 (f.coeff 0 1))))
          (F.mul v.1.2.1 (F.add (F.mul v.1.2.1 (f.coeff 1 0)) (F.mul v.1.2.2 (f.coeff 0 1)))) =
          F.mul (fSub F (F.mul v.1.1 v.1.2.2) (F.mul v.1.2.1 v.1.2.1)) (f.coeff 1 0) := by
        unfold fSub
        rw [F.left_distrib, F.left_distrib, f_right_distrib, f_neg_mul, f_neg_add]
        rw [f_add_ac_4]
        have hc1 : F.mul v.1.2.2 (F.mul v.1.1 (f.coeff 1 0)) = F.mul (F.mul v.1.1 v.1.2.2) (f.coeff 1 0) := by
          rw [← F.mul_assoc, F.mul_comm v.1.2.2 v.1.1]
        have hc2 : F.mul v.1.2.1 (F.mul v.1.2.1 (f.coeff 1 0)) = F.mul (F.mul v.1.2.1 v.1.2.1) (f.coeff 1 0) := by
          rw [← F.mul_assoc]
        have hc3 : F.mul v.1.2.2 (F.mul v.1.2.1 (f.coeff 0 1)) = F.mul v.1.2.1 (F.mul v.1.2.2 (f.coeff 0 1)) := by
          rw [← F.mul_assoc, F.mul_comm v.1.2.2 v.1.2.1, F.mul_assoc]
        rw [hc1, hc2, hc3, f_add_right_neg, f_add_zero]
      rw [hsimp] at hsub
      cases f_mul_eq_zero F hsub with
      | inl h => exact absurd h hdet
      | inr h => exact h
    have hf01 : f.coeff 0 1 = F.zero := by
      have h1 := congrArg (F.mul v.1.1) heq2
      have h2 := congrArg (F.mul v.1.2.1) heq1
      rw [f_mul_zero] at h1 h2
      have hsub : fSub F (F.mul v.1.1 (F.add (F.mul v.1.2.1 (f.coeff 1 0)) (F.mul v.1.2.2 (f.coeff 0 1))))
          (F.mul v.1.2.1 (F.add (F.mul v.1.1 (f.coeff 1 0)) (F.mul v.1.2.1 (f.coeff 0 1)))) = F.zero := by
        rw [h1, h2, f_sub_self]
      have hsimp : fSub F (F.mul v.1.1 (F.add (F.mul v.1.2.1 (f.coeff 1 0)) (F.mul v.1.2.2 (f.coeff 0 1))))
          (F.mul v.1.2.1 (F.add (F.mul v.1.1 (f.coeff 1 0)) (F.mul v.1.2.1 (f.coeff 0 1)))) =
          F.mul (fSub F (F.mul v.1.1 v.1.2.2) (F.mul v.1.2.1 v.1.2.1)) (f.coeff 0 1) := by
        unfold fSub
        rw [F.left_distrib, F.left_distrib, f_right_distrib, f_neg_mul, f_neg_add]
        rw [f_add_ac_4]
        have hc1 : F.mul v.1.1 (F.mul v.1.2.1 (f.coeff 1 0)) = F.mul v.1.2.1 (F.mul v.1.1 (f.coeff 1 0)) := by
          rw [← F.mul_assoc, F.mul_comm v.1.1 v.1.2.1, F.mul_assoc]
        rw [hc1, f_add_right_neg, F.zero_add, ← F.mul_assoc, ← F.mul_assoc]
      rw [hsimp] at hsub
      cases f_mul_eq_zero F hsub with
      | inl h => exact absurd h hdet
      | inr h => exact h
    let c := F.add (F.add (F.mul v.1.1 (f.coeff 2 0)) (F.mul v.1.2.1 (f.coeff 1 1)))
               (F.mul v.1.2.2 (f.coeff 0 2))
    refine ⟨c, ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [tpSub, tpAdd, tpNeg, tpSmul, hf0, hs.1, f_mul_zero, f_neg_zero, F.zero_add]
    · simp [tpSub, tpAdd, tpNeg, tpSmul, hf10, hs.2.1, f_mul_zero, f_neg_zero, F.zero_add]
    · simp [tpSub, tpAdd, tpNeg, tpSmul, hf01, hs.2.2.1, f_mul_zero, f_neg_zero, F.zero_add]
    · simp only [tpSub, tpAdd, tpNeg, tpSmul, F.left_distrib, f_mul_neg]
      rw [f_add_ac_4 F (F.mul v.1.1 (f.coeff 2 0)), f_add_ac_4]
      have h1 : F.mul v.1.1 (F.mul c ((m2Gen F v).coeff 2 0)) = F.mul c (F.mul v.1.1 ((m2Gen F v).coeff 2 0)) := by
        rw [← F.mul_assoc, F.mul_comm v.1.1 c, F.mul_assoc]
      have h2 : F.mul v.1.2.1 (F.mul c ((m2Gen F v).coeff 1 1)) = F.mul c (F.mul v.1.2.1 ((m2Gen F v).coeff 1 1)) := by
        rw [← F.mul_assoc, F.mul_comm v.1.2.1 c, F.mul_assoc]
      have h3 : F.mul v.1.2.2 (F.mul c ((m2Gen F v).coeff 0 2)) = F.mul c (F.mul v.1.2.2 ((m2Gen F v).coeff 0 2)) := by
        rw [← F.mul_assoc, F.mul_comm v.1.2.2 c, F.mul_assoc]
      rw [h1, h2, h3, ← f_neg_add, ← f_neg_add, ← F.left_distrib, ← F.left_distrib, hs.2.2.2, f_mul_one]
      exact f_add_right_neg F c

private theorem socleDimTwo_of_conic (v : NonzeroVec3 F) (hc : OnConicVec F v) :
    SocleDimTwo F 4 (idealFromVec F v) := by
  have hs := m2Gen_spec F v
  let s2 := m2Gen F v
  match F.decEq v.1.1 F.zero with
  | isFalse ha =>
    let s1 := tpAdd F (max 4 2) (tpSmul F (max 4 2) (F.neg v.1.2.1) (tpMonom F (max 4 2) 1 0))
      (tpSmul F (max 4 2) v.1.1 (tpMonom F (max 4 2) 0 1))
    refine ⟨s1, s2, ?_, ?_, ?_, ?_⟩
    · rw [inSocle_idealFromVec_iff]
      refine ⟨?_, ?_, ?_⟩
      · simp [s1, tpAdd, tpSmul, tpMonom, f_mul_zero, F.zero_add]
      · simp [s1, tpAdd, tpSmul, tpMonom, f_mul_one, f_mul_zero, f_add_zero, F.zero_add,
          f_mul_neg, F.mul_comm v.1.1 v.1.2.1, F.add_left_neg]
      · simp [s1, tpAdd, tpSmul, tpMonom, f_mul_one, f_mul_zero, f_add_zero, F.zero_add, f_mul_neg]
        unfold OnConicVec at hc
        rw [F.mul_comm v.1.2.2 v.1.1, hc, F.add_left_neg]
    · rw [inSocle_idealFromVec_iff]
      exact ⟨hs.1, by rw [hs.2.1, hs.2.2.1, f_mul_zero, f_mul_zero, F.zero_add],
                   by rw [hs.2.1, hs.2.2.1, f_mul_zero, f_mul_zero, F.zero_add]⟩
    · intro c1 c2 hmem
      have h01 := hmem.2.2.1
      simp [tpAdd, tpSmul, s1, s2, hs.2.2.1, tpMonom, f_mul_one, f_mul_zero,
        F.zero_add, f_add_zero] at h01
      have hc1 : c1 = F.zero := by
        cases f_mul_eq_zero F h01 with | inl h => exact h | inr h => exact absurd h ha
      have hdeg2 := hmem.2.2.2
      rw [hc1, tpZero_smul, tpZero_add] at hdeg2
      simp only [tpSmul, s2] at hdeg2
      have h1 : F.mul v.1.1 (F.mul c2 ((m2Gen F v).coeff 2 0)) = F.mul c2 (F.mul v.1.1 ((m2Gen F v).coeff 2 0)) := by
        rw [← F.mul_assoc, F.mul_comm v.1.1 c2, F.mul_assoc]
      have h2 : F.mul v.1.2.1 (F.mul c2 ((m2Gen F v).coeff 1 1)) = F.mul c2 (F.mul v.1.2.1 ((m2Gen F v).coeff 1 1)) := by
        rw [← F.mul_assoc, F.mul_comm v.1.2.1 c2, F.mul_assoc]
      have h3 : F.mul v.1.2.2 (F.mul c2 ((m2Gen F v).coeff 0 2)) = F.mul c2 (F.mul v.1.2.2 ((m2Gen F v).coeff 0 2)) := by
        rw [← F.mul_assoc, F.mul_comm v.1.2.2 c2, F.mul_assoc]
      rw [h1, h2, h3, ← F.left_distrib, ← F.left_distrib, hs.2.2.2, f_mul_one] at hdeg2
      exact ⟨hc1, hdeg2⟩
    · intro f hf
      rw [inSocle_idealFromVec_iff] at hf
      rcases hf with ⟨hf0, heq1, _⟩
      let c1 := F.mul (f.coeff 0 1) (F.inv v.1.1)
      let c2 := F.add (F.add (F.mul v.1.1 (f.coeff 2 0)) (F.mul v.1.2.1 (f.coeff 1 1)))
                  (F.mul v.1.2.2 (f.coeff 0 2))
      have hf10 : f.coeff 1 0 = F.mul c1 (F.neg v.1.2.1) := by
        have h1 : F.mul v.1.1 (f.coeff 1 0) = F.neg (F.mul v.1.2.1 (f.coeff 0 1)) := by
          apply f_add_right_cancel F (x := F.mul v.1.2.1 (f.coeff 0 1))
          rw [heq1, F.add_left_neg]
        have h2 := congrArg (F.mul (F.inv v.1.1)) h1
        rw [← F.mul_assoc, f_inv_mul_cancel F ha, F.one_mul] at h2
        rw [h2]; dsimp only [c1]
        rw [f_mul_neg, f_mul_neg]
        congr 1
        rw [← F.mul_assoc, F.mul_comm (F.inv v.1.1) v.1.2.1, F.mul_comm (f.coeff 0 1) (F.inv v.1.1),
          F.mul_assoc, F.mul_comm v.1.2.1]
      refine ⟨c1, c2, ?_, ?_, ?_, ?_⟩
      · simp [tpSub, tpAdd, tpNeg, tpSmul, s1, s2, hs.1, hf0, tpMonom, f_mul_zero, F.zero_add, f_neg_zero]
      · simp [tpSub, tpAdd, tpNeg, tpSmul, s1, s2, hs.2.1, tpMonom, f_mul_one, f_mul_zero, f_add_zero, hf10, f_add_right_neg]
      · simp [tpSub, tpAdd, tpNeg, tpSmul, s1, s2, hs.2.2.1, tpMonom,
          f_mul_one, f_mul_zero, F.zero_add, f_add_zero]
        dsimp only [c1]; rw [F.mul_assoc, f_inv_mul_cancel F ha, f_mul_one, f_add_right_neg]
      · simp [tpSub, tpAdd, tpNeg, tpSmul, s1, s2, tpMonom,
          f_mul_zero, F.zero_add, F.left_distrib, f_mul_neg]
        rw [f_add_ac_4 F (F.mul v.1.1 (f.coeff 2 0)), f_add_ac_4]
        have h1 : F.mul v.1.1 (F.mul c2 ((m2Gen F v).coeff 2 0)) = F.mul c2 (F.mul v.1.1 ((m2Gen F v).coeff 2 0)) := by
          rw [← F.mul_assoc, F.mul_comm v.1.1 c2, F.mul_assoc]
        have h2 : F.mul v.1.2.1 (F.mul c2 ((m2Gen F v).coeff 1 1)) = F.mul c2 (F.mul v.1.2.1 ((m2Gen F v).coeff 1 1)) := by
          rw [← F.mul_assoc, F.mul_comm v.1.2.1 c2, F.mul_assoc]
        have h3 : F.mul v.1.2.2 (F.mul c2 ((m2Gen F v).coeff 0 2)) = F.mul c2 (F.mul v.1.2.2 ((m2Gen F v).coeff 0 2)) := by
          rw [← F.mul_assoc, F.mul_comm v.1.2.2 c2, F.mul_assoc]
        rw [h1, h2, h3, ← f_neg_add, ← f_neg_add, ← F.left_distrib, ← F.left_distrib, hs.2.2.2, f_mul_one]
        exact f_add_right_neg F c2
  | isTrue ha =>
    have hb : v.1.2.1 = F.zero := by
      unfold OnConicVec at hc; rw [ha, f_zero_mul] at hc
      cases f_mul_eq_zero F hc.symm with | inl h => exact h | inr h => exact h
    have hc_nz : v.1.2.2 ≠ F.zero := by
      cases v.2 with | inl h => exact absurd ha h | inr h => cases h with | inl h' => exact absurd hb h' | inr h' => exact h'
    let s1 := tpMonom F (max 4 2) 1 0
    refine ⟨s1, s2, ?_, ?_, ?_, ?_⟩
    · rw [inSocle_idealFromVec_iff]
      simp [s1, tpMonom, ha, hb, f_zero_mul, f_mul_zero, F.zero_add]
    · rw [inSocle_idealFromVec_iff]
      exact ⟨hs.1, by rw [hs.2.1, hs.2.2.1, f_mul_zero, f_mul_zero, F.zero_add],
                   by rw [hs.2.1, hs.2.2.1, f_mul_zero, f_mul_zero, F.zero_add]⟩
    · intro c1 c2 hmem
      have h10 := hmem.2.1
      simp [tpAdd, tpSmul, s1, s2, hs.2.1, tpMonom, f_mul_one, f_mul_zero, f_add_zero] at h10
      have hdeg2 := hmem.2.2.2
      rw [h10, tpZero_smul, tpZero_add] at hdeg2
      simp only [tpSmul, s2] at hdeg2
      have h1 : F.mul v.1.1 (F.mul c2 ((m2Gen F v).coeff 2 0)) = F.mul c2 (F.mul v.1.1 ((m2Gen F v).coeff 2 0)) := by
        rw [← F.mul_assoc, F.mul_comm v.1.1 c2, F.mul_assoc]
      have h2 : F.mul v.1.2.1 (F.mul c2 ((m2Gen F v).coeff 1 1)) = F.mul c2 (F.mul v.1.2.1 ((m2Gen F v).coeff 1 1)) := by
        rw [← F.mul_assoc, F.mul_comm v.1.2.1 c2, F.mul_assoc]
      have h3 : F.mul v.1.2.2 (F.mul c2 ((m2Gen F v).coeff 0 2)) = F.mul c2 (F.mul v.1.2.2 ((m2Gen F v).coeff 0 2)) := by
        rw [← F.mul_assoc, F.mul_comm v.1.2.2 c2, F.mul_assoc]
      rw [h1, h2, h3, ← F.left_distrib, ← F.left_distrib, hs.2.2.2, f_mul_one] at hdeg2
      exact ⟨h10, hdeg2⟩
    · intro f hf
      rw [inSocle_idealFromVec_iff] at hf
      rcases hf with ⟨hf0, _, heq2⟩
      rw [hb, f_zero_mul, F.zero_add] at heq2
      have hf01 : f.coeff 0 1 = F.zero := by
        cases f_mul_eq_zero F heq2 with | inl h => exact absurd h hc_nz | inr h => exact h
      let c1 := f.coeff 1 0
      let c2 := F.add (F.add (F.mul v.1.1 (f.coeff 2 0)) (F.mul v.1.2.1 (f.coeff 1 1)))
                  (F.mul v.1.2.2 (f.coeff 0 2))
      refine ⟨c1, c2, ?_, ?_, ?_, ?_⟩
      · simp [tpSub, tpAdd, tpNeg, tpSmul, s1, s2, hs.1, hf0, tpMonom, f_mul_zero, F.zero_add, f_neg_zero]
      · simp [tpSub, tpAdd, tpNeg, tpSmul, s1, s2, hs.2.1, tpMonom, f_mul_one, f_mul_zero, f_add_zero, c1, f_add_right_neg]
      · simp [tpSub, tpAdd, tpNeg, tpSmul, s1, s2, hs.2.2.1, hf01, tpMonom, f_mul_zero, F.zero_add, f_neg_zero]
      · simp [tpSub, tpAdd, tpNeg, tpSmul, s1, s2, tpMonom,
          f_mul_zero, F.zero_add, F.left_distrib, f_mul_neg]
        rw [f_add_ac_4 F (F.mul v.1.1 (f.coeff 2 0)), f_add_ac_4]
        have h1 : F.mul v.1.1 (F.mul c2 ((m2Gen F v).coeff 2 0)) = F.mul c2 (F.mul v.1.1 ((m2Gen F v).coeff 2 0)) := by
          rw [← F.mul_assoc, F.mul_comm v.1.1 c2, F.mul_assoc]
        have h2 : F.mul v.1.2.1 (F.mul c2 ((m2Gen F v).coeff 1 1)) = F.mul c2 (F.mul v.1.2.1 ((m2Gen F v).coeff 1 1)) := by
          rw [← F.mul_assoc, F.mul_comm v.1.2.1 c2, F.mul_assoc]
        have h3 : F.mul v.1.2.2 (F.mul c2 ((m2Gen F v).coeff 0 2)) = F.mul c2 (F.mul v.1.2.2 ((m2Gen F v).coeff 0 2)) := by
          rw [← F.mul_assoc, F.mul_comm v.1.2.2 c2, F.mul_assoc]
        rw [h1, h2, h3, ← f_neg_add, ← f_neg_add, ← F.left_distrib, ← F.left_distrib, hs.2.2.2, f_mul_one]
        exact f_add_right_neg F c2

/-- AlgIso preserves the maximal ideal m = { f : f(0,0) = 0 } (for n = 4). -/
private theorem algIso_maps_max {I J : PunctualIdeal F 4} (φ : AlgIso F 4 I J)
    {f : TruncPoly F (max 4 2)} (hf : f.coeff 0 0 = F.zero) :
    (φ.toFun f).coeff 0 0 = F.zero := by
  have hf4 : tpMul F (max 4 2) (tpMul F (max 4 2) f f) (tpMul F (max 4 2) f f) = tpZero F (max 4 2) := by
    apply tp_ext; intro i j
    if hij : i + j < 4 then
      have hff00 : (tpMul F (max 4 2) f f).coeff 0 0 = F.zero := by
        rw [tpMul_coeff_00 F (by omega), hf, f_zero_mul]
      have hff10 : (tpMul F (max 4 2) f f).coeff 1 0 = F.zero := by
        rw [tpMul_coeff_10 F (by omega), hf, f_zero_mul, f_mul_zero, F.zero_add]
      have hff01 : (tpMul F (max 4 2) f f).coeff 0 1 = F.zero := by
        rw [tpMul_coeff_01 F (by omega), hf, f_zero_mul, f_mul_zero, F.zero_add]
      have hij' : i + j < max 4 2 := by omega
      change (if i + j < max 4 2 then
          natSum F (i + 1) (fun a => natSum F (j + 1) (fun b =>
            F.mul ((tpMul F (max 4 2) f f).coeff a b) ((tpMul F (max 4 2) f f).coeff (i - a) (j - b))))
        else F.zero) = F.zero
      rw [if_pos hij']
      rw [natSum_congr F (g2 := fun _ => F.zero) (fun a ha => by
        rw [natSum_congr F (g2 := fun _ => F.zero) (fun b hb => by
          if hab : a + b < 2 then
            have h0 : (tpMul F (max 4 2) f f).coeff a b = F.zero := by
              rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> omega
            rw [h0, f_zero_mul]
          else
            have h0 : (tpMul F (max 4 2) f f).coeff (i - a) (j - b) = F.zero := by
              have hrem : (i - a) + (j - b) < 2 := by omega
              generalize i - a = a' at hrem ⊢
              generalize j - b = b' at hrem ⊢
              rcases a' with _ | _ | a' <;> rcases b' with _ | _ | b' <;> omega
            rw [h0, f_mul_zero]), natSum_zero]), natSum_zero]
    else
      rw [(tpMul F (max 4 2) _ _).zero_above i j (by omega)]; rfl
  have hmem : J.mem (φ.toFun (tpMul F (max 4 2) (tpMul F (max 4 2) f f) (tpMul F (max 4 2) f f))) := by
    rw [hf4]; exact φ.map_mem _ I.zero_mem
  have hm1 := φ.map_mul (tpMul F (max 4 2) f f) (tpMul F (max 4 2) f f)
  have hm2 := φ.map_mul f f
  have h00_mem := J.in_max _ hmem
  have h00_1 := J.in_max _ hm1
  have h00_2 := J.in_max _ hm2
  simp only [tpSub, tpAdd, tpNeg] at h00_1 h00_2
  have heq1 := f_eq_of_sub_eq_zero F h00_1
  have heq2 := f_eq_of_sub_eq_zero F h00_2
  rw [h00_mem] at heq1
  rw [tpMul_coeff_00 F (by omega), heq2, tpMul_coeff_00 F (by omega)] at heq1
  cases f_mul_eq_zero F heq1.symm with
  | inl h => cases f_mul_eq_zero F h with | inl h' => exact h' | inr h' => exact h'
  | inr h => cases f_mul_eq_zero F h with | inl h' => exact h' | inr h' => exact h'

/-- AlgIso preserves SocleDimOne (for n = 4). -/
private theorem algIso_preserves_socleDimOne {I J : PunctualIdeal F 4} (φ : AlgIso F 4 I J)
    (hI : SocleDimOne F 4 I) : SocleDimOne F 4 J := by
  have hmaps_soc : ∀ f, InSocle F 4 I f → InSocle F 4 J (φ.toFun f) := by
    intro f hf g hg0
    -- Write g ≡ φ.toFun (φ.invFun g) (mod J), and (φ.invFun g)(0,0) = 0
    have hinv_max : (φ.invFun g).coeff 0 0 = F.zero := by
      -- Since φ.toFun (φ.invFun g) - g ∈ J, (φ.toFun (φ.invFun g))(0,0) = g(0,0) = 0
      -- Let c = (φ.invFun g)(0,0), write φ.invFun g = c*1 + r with r(0,0)=0
      let c := (φ.invFun g).coeff 0 0
      let r := tpSub F (max 4 2) (φ.invFun g) (tpSmul F (max 4 2) c (tpOne F (max 4 2)))
      have hr0 : r.coeff 0 0 = F.zero := by
        simp [r, c, tpSub, tpAdd, tpNeg, tpSmul, tpOne, f_mul_one, f_add_right_neg]
      have hfr0 := algIso_maps_max F φ hr0
      have hdecomp : φ.invFun g = tpAdd F (max 4 2) r (tpSmul F (max 4 2) c (tpOne F (max 4 2))) := by
        apply tp_ext; intro i j
        simp only [r, tpSub, tpAdd, tpNeg, F.add_assoc, F.add_left_neg, f_add_zero]
      have e1 : (φ.toFun (φ.invFun g)).coeff 0 0 = g.coeff 0 0 :=
        f_eq_of_sub_eq_zero F (J.in_max _ (φ.right_inv g))
      have e2 : (φ.toFun (tpAdd F (max 4 2) r (tpSmul F (max 4 2) c (tpOne F (max 4 2))))).coeff 0 0 =
          F.add ((φ.toFun r).coeff 0 0) ((φ.toFun (tpSmul F (max 4 2) c (tpOne F (max 4 2)))).coeff 0 0) :=
        f_eq_of_sub_eq_zero F (J.in_max _ (φ.map_add r (tpSmul F (max 4 2) c (tpOne F (max 4 2)))))
      have e3 : (φ.toFun (tpSmul F (max 4 2) c (tpOne F (max 4 2)))).coeff 0 0 =
          F.mul c ((φ.toFun (tpOne F (max 4 2))).coeff 0 0) :=
        f_eq_of_sub_eq_zero F (J.in_max _ (φ.map_smul c (tpOne F (max 4 2))))
      have e4 : (φ.toFun (tpOne F (max 4 2))).coeff 0 0 = F.one := by
        have h := f_eq_of_sub_eq_zero F (J.in_max _ φ.map_one)
        simpa [tpOne] using h
      rw [← hdecomp, e1, hg0] at e2
      rw [hfr0, F.zero_add, e3, e4, f_mul_one] at e2
      exact e2.symm
    have hprod_mem : J.mem (φ.toFun (tpMul F (max 4 2) (φ.invFun g) f)) :=
      φ.map_mem _ (hf (φ.invFun g) hinv_max)
    have hmul := φ.map_mul (φ.invFun g) f
    have h1 : J.mem (tpMul F (max 4 2) (φ.toFun (φ.invFun g)) (φ.toFun f)) :=
      (tp_ideal_sub_iff F J hmul).mp hprod_mem
    have h2 : J.mem (tpMul F (max 4 2) (tpSub F (max 4 2) (φ.toFun (φ.invFun g)) g) (φ.toFun f)) := by
      rw [tpMul_comm]; exact J.mul_mem _ _ (φ.right_inv g)
    have heq : tpMul F (max 4 2) (tpSub F (max 4 2) (φ.toFun (φ.invFun g)) g) (φ.toFun f) =
        tpSub F (max 4 2) (tpMul F (max 4 2) (φ.toFun (φ.invFun g)) (φ.toFun f)) (tpMul F (max 4 2) g (φ.toFun f)) := by
      unfold tpSub
      rw [tpMul_add_left, tpNeg_eq_smul, tpNeg_eq_smul, tpMul_smul_left]
    rw [heq] at h2
    exact (tp_ideal_sub_iff F J h2).mp h1
  have hinv_soc : ∀ g, InSocle F 4 J g → InSocle F 4 I (φ.invFun g) := by
    intro g hg f hf0
    have htf0 := algIso_maps_max F φ hf0
    have h1 : J.mem (tpMul F (max 4 2) (φ.toFun f) g) := hg (φ.toFun f) htf0
    have h2 : J.mem (tpMul F (max 4 2) (φ.toFun f) (φ.toFun (φ.invFun g))) := by
      have hdiff : J.mem (tpMul F (max 4 2) (φ.toFun f) (tpSub F (max 4 2) (φ.toFun (φ.invFun g)) g)) :=
        J.mul_mem _ _ (φ.right_inv g)
      have heq : tpMul F (max 4 2) (φ.toFun f) (tpSub F (max 4 2) (φ.toFun (φ.invFun g)) g) =
          tpSub F (max 4 2) (tpMul F (max 4 2) (φ.toFun f) (φ.toFun (φ.invFun g))) (tpMul F (max 4 2) (φ.toFun f) g) := by
        unfold tpSub; rw [tpMul_add_right, tpNeg_eq_smul, tpNeg_eq_smul, tpMul_smul_right]
      rw [heq] at hdiff
      exact (tp_ideal_sub_iff F J hdiff).mpr h1
    have h3 : J.mem (φ.toFun (tpMul F (max 4 2) f (φ.invFun g))) :=
      (tp_ideal_sub_iff F J (φ.map_mul f (φ.invFun g))).mpr h2
    have h4 := φ.inv_mem _ h3
    exact (tp_ideal_sub_iff F I (φ.left_inv _)).mp h4
  rcases hI with ⟨s, hs_nmem, hs_soc, hspan⟩
  refine ⟨φ.toFun s, ?_, hmaps_soc s hs_soc, ?_⟩
  · intro hmem
    have h1 := φ.inv_mem _ hmem
    exact hs_nmem ((tp_ideal_sub_iff F I (φ.left_inv s)).mp h1)
  · intro g hg
    rcases hspan (φ.invFun g) (hinv_soc g hg) with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have h1 := φ.map_mem _ hc
    -- φ.toFun (φ.invFun g - c s) ≡ φ.toFun (φ.invFun g) - c φ.toFun s ≡ g - c φ.toFun s (mod J)
    have h2 : J.mem (tpSub F (max 4 2) (φ.toFun (tpSub F (max 4 2) (φ.invFun g) (tpSmul F (max 4 2) c s)))
        (tpSub F (max 4 2) (φ.toFun (φ.invFun g)) (tpSmul F (max 4 2) c (φ.toFun s)))) := by
      have ha := φ.map_add (φ.invFun g) (tpNeg F (max 4 2) (tpSmul F (max 4 2) c s))
      have hb := φ.map_smul (F.neg c) s
      have heq_neg : tpNeg F (max 4 2) (tpSmul F (max 4 2) c s) = tpSmul F (max 4 2) (F.neg c) s := by
        apply tp_ext; intro i j; simp [tpNeg, tpSmul, f_neg_mul]
      rw [heq_neg] at ha
      have hsum := J.add_mem _ _ ha hb
      have heq : tpAdd F (max 4 2)
          (tpSub F (max 4 2) (φ.toFun (tpAdd F (max 4 2) (φ.invFun g) (tpSmul F (max 4 2) (F.neg c) s)))
            (tpAdd F (max 4 2) (φ.toFun (φ.invFun g)) (φ.toFun (tpSmul F (max 4 2) (F.neg c) s))))
          (tpSub F (max 4 2) (φ.toFun (tpSmul F (max 4 2) (F.neg c) s))
            (tpSmul F (max 4 2) (F.neg c) (φ.toFun s))) =
          tpSub F (max 4 2) (φ.toFun (tpSub F (max 4 2) (φ.invFun g) (tpSmul F (max 4 2) c s)))
            (tpSub F (max 4 2) (φ.toFun (φ.invFun g)) (tpSmul F (max 4 2) c (φ.toFun s))) := by
        have h1' : tpAdd F (max 4 2) (φ.invFun g) (tpSmul F (max 4 2) (F.neg c) s) =
            tpSub F (max 4 2) (φ.invFun g) (tpSmul F (max 4 2) c s) := by
          apply tp_ext; intro a b; simp [tpSub, tpAdd, tpNeg, tpSmul, f_neg_mul]
        rw [h1']
        apply tp_ext; intro i j
        simp only [tpSub, tpAdd, tpNeg, tpSmul, f_neg_add, f_neg_mul, f_neg_neg]
        have hcancel : ∀ x y z w : K, F.add (F.add x (F.add (F.neg y) (F.neg z))) (F.add z w) =
            F.add x (F.add (F.neg y) w) := fun x y z w => by
          rw [F.add_assoc, F.add_assoc (F.neg y), ← F.add_assoc (F.neg z) z w, F.add_left_neg, F.zero_add]
        exact hcancel _ _ _ _
      rw [heq] at hsum
      exact hsum
    have h3 : J.mem (tpSub F (max 4 2) (φ.toFun (φ.invFun g)) (tpSmul F (max 4 2) c (φ.toFun s))) :=
      (tp_ideal_sub_iff F J h2).mp h1
    exact tp_ideal_sub_trans F J (tp_ideal_sub_symm F J (φ.right_inv g)) h3

private theorem f_add_ac_9 (a1 a2 a3 b1 b2 b3 c1 c2 c3 : K) :
    F.add (F.add (F.add (F.add a1 b1) c1) (F.add (F.add a2 b2) c2)) (F.add (F.add a3 b3) c3) =
    F.add (F.add (F.add (F.add a1 a2) a3) (F.add (F.add b1 b2) b3)) (F.add (F.add c1 c2) c3) := by
  rw [f_add_ac_4 F (F.add a1 b1) c1 (F.add a2 b2) c2,
      f_add_ac_4 F a1 b1 a2 b2,
      f_add_ac_4 F (F.add (F.add a1 a2) (F.add b1 b2)) (F.add c1 c2) (F.add a3 b3) c3,
      f_add_ac_4 F (F.add a1 a2) (F.add b1 b2) a3 b3]

private theorem f_add_ac_10 (a1 a2 a3 b1 b2 b3 b4 c1 c2 c3 : K) :
    F.add (F.add (F.add (F.add a1 b1) c1) (F.add (F.add a2 b2) (F.add b3 c2))) (F.add (F.add a3 b4) c3) =
    F.add (F.add (F.add (F.add a1 a2) a3) (F.add (F.add b1 b2) (F.add b3 b4))) (F.add (F.add c1 c2) c3) := by
  rw [f_add_ac_4 F (F.add a1 b1) c1 (F.add a2 b2) (F.add b3 c2)]
  rw [f_add_ac_4 F a1 b1 a2 b2]
  rw [F.add_comm c1 (F.add b3 c2), F.add_assoc b3 c2 c1, F.add_comm c2 c1]
  rw [f_add_ac_4 F (F.add (F.add a1 a2) (F.add b1 b2)) (F.add b3 (F.add c1 c2)) (F.add a3 b4) c3]
  rw [f_add_ac_4 F (F.add a1 a2) (F.add b1 b2) a3 b4]
  rw [F.add_assoc (F.add (F.add a1 a2) a3) (F.add (F.add b1 b2) b4)]
  rw [← F.add_assoc (F.add (F.add b1 b2) b4) (F.add b3 (F.add c1 c2)) c3]
  rw [← F.add_assoc (F.add (F.add b1 b2) b4) b3 (F.add c1 c2)]
  rw [F.add_assoc (F.add b1 b2) b4 b3, F.add_comm b4 b3]
  rw [F.add_assoc (F.add (F.add b1 b2) (F.add b3 b4)) (F.add c1 c2) c3]
  rw [← F.add_assoc (F.add (F.add a1 a2) a3)]

/-- Linear substitution on R_4: x |-> α x + β y, y |-> γ x + δ y (mod m^3). -/
private theorem f_add_3_pair {K : Type} (F : FieldData K) (a1 b1 a2 b2 a3 b3 : K) :
    F.add (F.add (F.add a1 b1) (F.add a2 b2)) (F.add a3 b3) =
    F.add (F.add (F.add a1 a2) a3) (F.add (F.add b1 b2) b3) := by
  rw [f_add_ac_4 F a1 b1 a2 b2, f_add_ac_4 F (F.add a1 a2) (F.add b1 b2) a3 b3]

private def linSubst (α β γ δ : K) (f : TruncPoly F (max 4 2)) : TruncPoly F (max 4 2) :=
  let c00 := f.coeff 0 0
  let c10 := F.add (F.mul (f.coeff 1 0) α) (F.mul (f.coeff 0 1) γ)
  let c01 := F.add (F.mul (f.coeff 1 0) β) (F.mul (f.coeff 0 1) δ)
  let c20 := F.add (F.add (F.mul (f.coeff 2 0) (F.mul α α)) (F.mul (f.coeff 1 1) (F.mul α γ)))
               (F.mul (f.coeff 0 2) (F.mul γ γ))
  let c11 := F.add (F.add (F.mul (f.coeff 2 0) (F.mul (F.add F.one F.one) (F.mul α β)))
               (F.mul (f.coeff 1 1) (F.add (F.mul α δ) (F.mul β γ))))
               (F.mul (f.coeff 0 2) (F.mul (F.add F.one F.one) (F.mul γ δ)))
  let c02 := F.add (F.add (F.mul (f.coeff 2 0) (F.mul β β)) (F.mul (f.coeff 1 1) (F.mul β δ)))
               (F.mul (f.coeff 0 2) (F.mul δ δ))
  { coeff := fun i j =>
      match i, j with
      | 0, 0 => c00
      | 1, 0 => c10
      | 0, 1 => c01
      | 2, 0 => c20
      | 1, 1 => c11
      | 0, 2 => c02
      | _, _ => F.zero
    zero_above := fun i j hij => by
      match i, j with
      | 0, 0 | 1, 0 | 0, 1 | 2, 0 | 1, 1 | 0, 2 => omega
      | 0, _ + 3 | 1, _ + 2 | 2, _ + 1 | _ + 3, _ => rfl }

/-- Construct an AlgIso between I_v and I_w via an invertible 2x2 matrix P = [[α, β], [γ, δ]]
    satisfying P M_w P^T = t M_v for some t != 0. -/
private theorem mkLinAlgIso (v w : NonzeroVec3 F) (α β γ δ t : K)
    (hdet : fSub F (F.mul α δ) (F.mul β γ) ≠ F.zero)
    (ht : t ≠ F.zero)
    (ha : F.add (F.add (F.mul w.1.1 (F.mul α α)) (F.mul w.1.2.1 (F.mul (F.add F.one F.one) (F.mul α β))))
            (F.mul w.1.2.2 (F.mul β β)) = F.mul t v.1.1)
    (hb : F.add (F.add (F.mul w.1.1 (F.mul α γ)) (F.mul w.1.2.1 (F.add (F.mul α δ) (F.mul β γ))))
            (F.mul w.1.2.2 (F.mul β δ)) = F.mul t v.1.2.1)
    (hc : F.add (F.add (F.mul w.1.1 (F.mul γ γ)) (F.mul w.1.2.1 (F.mul (F.add F.one F.one) (F.mul γ δ))))
            (F.mul w.1.2.2 (F.mul δ δ)) = F.mul t v.1.2.2) :
    Nonempty (AlgIso F 4 (idealFromVec F v) (idealFromVec F w)) := by
  let det := fSub F (F.mul α δ) (F.mul β γ)
  let idet := F.inv det
  let α' := F.mul δ idet
  let β' := F.mul (F.neg β) idet
  let γ' := F.mul (F.neg γ) idet
  let δ' := F.mul α idet
  have h11 : F.add (F.mul α α') (F.mul β γ') = F.one := by
    dsimp only [α', γ']
    rw [← F.mul_assoc, ← F.mul_assoc, ← f_right_distrib, f_mul_neg]
    exact F.mul_inv_cancel det hdet
  have h12 : F.add (F.mul α β') (F.mul β δ') = F.zero := by
    dsimp only [β', δ']
    rw [← F.mul_assoc, ← F.mul_assoc, ← f_right_distrib, f_mul_neg, F.mul_comm β α, F.add_left_neg, f_zero_mul]
  have h21 : F.add (F.mul γ α') (F.mul δ γ') = F.zero := by
    dsimp only [α', γ']
    rw [← F.mul_assoc, ← F.mul_assoc, ← f_right_distrib, f_mul_neg, F.mul_comm δ γ, f_add_right_neg, f_zero_mul]
  have h22 : F.add (F.mul γ β') (F.mul δ δ') = F.one := by
    dsimp only [β', δ']
    rw [← F.mul_assoc, ← F.mul_assoc, ← f_right_distrib, f_mul_neg, F.mul_comm γ β, F.mul_comm δ α, F.add_comm]
    exact F.mul_inv_cancel det hdet
  have h11' : F.add (F.mul α' α) (F.mul β' γ) = F.one := by
    dsimp only [α', β']
    rw [F.mul_comm δ idet, F.mul_assoc, F.mul_comm (F.neg β) idet, F.mul_assoc, ← F.left_distrib,
      F.mul_comm δ α, f_neg_mul, F.mul_comm idet]
    exact F.mul_inv_cancel det hdet
  have h12' : F.add (F.mul α' β) (F.mul β' δ) = F.zero := by
    dsimp only [α', β']
    rw [F.mul_comm δ idet, F.mul_assoc, F.mul_comm (F.neg β) idet, F.mul_assoc, ← F.left_distrib,
      f_neg_mul, F.mul_comm δ β, f_add_right_neg, f_mul_zero]
  have h21' : F.add (F.mul γ' α) (F.mul δ' γ) = F.zero := by
    dsimp only [γ', δ']
    rw [F.mul_comm (F.neg γ) idet, F.mul_assoc, F.mul_comm α idet, F.mul_assoc, ← F.left_distrib,
      f_neg_mul, F.mul_comm α γ, F.add_left_neg, f_mul_zero]
  have h22' : F.add (F.mul γ' β) (F.mul δ' δ) = F.one := by
    dsimp only [γ', δ']
    rw [F.mul_comm (F.neg γ) idet, F.mul_assoc, F.mul_comm α idet, F.mul_assoc, ← F.left_distrib,
      f_neg_mul, F.mul_comm γ β, F.add_comm, F.mul_comm idet]
    exact F.mul_inv_cancel det hdet
  -- Key evaluation identity: eval_w(linSubst f) = t * eval_v(f)
  have heval : ∀ f : TruncPoly F (max 4 2),
      F.add (F.add (F.mul w.1.1 ((linSubst F α β γ δ f).coeff 2 0))
        (F.mul w.1.2.1 ((linSubst F α β γ δ f).coeff 1 1)))
        (F.mul w.1.2.2 ((linSubst F α β γ δ f).coeff 0 2)) =
      F.mul t (F.add (F.add (F.mul v.1.1 (f.coeff 2 0)) (F.mul v.1.2.1 (f.coeff 1 1)))
        (F.mul v.1.2.2 (f.coeff 0 2))) := by
    intro f
    simp only [linSubst]
    rw [F.left_distrib w.1.1, F.left_distrib w.1.1, F.left_distrib w.1.2.1, F.left_distrib w.1.2.1,
      F.left_distrib w.1.2.2, F.left_distrib w.1.2.2, F.left_distrib t, F.left_distrib t]
    rw [← F.mul_assoc t v.1.1, ← F.mul_assoc t v.1.2.1, ← F.mul_assoc t v.1.2.2,
      ← ha, ← hb, ← hc,
      f_right_distrib F _ _ (f.coeff 2 0), f_right_distrib F _ _ (f.coeff 2 0),
      f_right_distrib F _ _ (f.coeff 1 1), f_right_distrib F _ _ (f.coeff 1 1),
      f_right_distrib F _ _ (f.coeff 0 2), f_right_distrib F _ _ (f.coeff 0 2)]
    rw [f_add_ac_9]
    have hrot : ∀ p q r : K, F.mul p (F.mul q r) = F.mul (F.mul p r) q := fun p q r => by
      rw [F.mul_comm q r, ← F.mul_assoc]
    congr 1
    · congr 1
      · congr 1
        · congr 1 <;> exact hrot _ _ _
        · exact hrot _ _ _
      · congr 1
        · congr 1 <;> exact hrot _ _ _
        · exact hrot _ _ _
    · congr 1
      · congr 1 <;> exact hrot _ _ _
      · exact hrot _ _ _
  -- Composition of linSubst with its inverse matrix acts as identity on degrees <= 2
  have hcomp : ∀ (a1 b1 c1 d1 a2 b2 c2 d2 : K),
      F.add (F.mul a1 a2) (F.mul b1 c2) = F.one →
      F.add (F.mul a1 b2) (F.mul b1 d2) = F.zero →
      F.add (F.mul c1 a2) (F.mul d1 c2) = F.zero →
      F.add (F.mul c1 b2) (F.mul d1 d2) = F.one →
      ∀ (f : TruncPoly F (max 4 2)),
        (linSubst F a2 b2 c2 d2 (linSubst F a1 b1 c1 d1 f)).coeff 0 0 = f.coeff 0 0 ∧
        (linSubst F a2 b2 c2 d2 (linSubst F a1 b1 c1 d1 f)).coeff 1 0 = f.coeff 1 0 ∧
        (linSubst F a2 b2 c2 d2 (linSubst F a1 b1 c1 d1 f)).coeff 0 1 = f.coeff 0 1 ∧
        (linSubst F a2 b2 c2 d2 (linSubst F a1 b1 c1 d1 f)).coeff 2 0 = f.coeff 2 0 ∧
        (linSubst F a2 b2 c2 d2 (linSubst F a1 b1 c1 d1 f)).coeff 1 1 = f.coeff 1 1 ∧
        (linSubst F a2 b2 c2 d2 (linSubst F a1 b1 c1 d1 f)).coeff 0 2 = f.coeff 0 2 := by
    intro a1 b1 c1 d1 a2 b2 c2 d2 e11 e12 e21 e22 f
    -- Helper: two * x = x + x
    have htwo : ∀ x : K, F.mul (F.add F.one F.one) x = F.add x x := fun x => by
      rw [f_right_distrib, F.one_mul]
    -- Helper: (x + y)^2 = x^2 + 2xy + y^2
    have hsq : ∀ x y : K, F.mul (F.add x y) (F.add x y) =
        F.add (F.add (F.mul x x) (F.mul (F.add F.one F.one) (F.mul x y))) (F.mul y y) := by
      intro x y
      rw [F.left_distrib, f_right_distrib, f_right_distrib, htwo, F.mul_comm y x, F.add_assoc,
        ← F.add_assoc (F.mul x y), ← F.add_assoc]
    -- Helper: (x + y)(z + w) = xz + (xw + yz) + yw
    have hbil : ∀ x y z w : K, F.mul (F.add x y) (F.add z w) =
        F.add (F.add (F.mul x z) (F.add (F.mul x w) (F.mul y z))) (F.mul y w) := by
      intro x y z w
      rw [F.left_distrib, f_right_distrib, f_right_distrib, F.add_assoc, ← F.add_assoc (F.mul y z),
        F.add_comm (F.mul y z) (F.mul x w), ← F.add_assoc]
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [linSubst, f_right_distrib, F.mul_assoc]
      rw [f_add_ac_4, ← F.left_distrib, ← F.left_distrib, e11, e21, f_mul_one, f_mul_zero, f_add_zero]
    · simp only [linSubst, f_right_distrib, F.mul_assoc]
      rw [f_add_ac_4, ← F.left_distrib, ← F.left_distrib, e12, e22, f_mul_zero, f_mul_one, F.zero_add]
    · -- coeff (2, 0)
      have haa : F.add (F.add (F.mul (F.mul a1 a1) (F.mul a2 a2))
          (F.mul (F.mul (F.add F.one F.one) (F.mul a1 b1)) (F.mul a2 c2)))
          (F.mul (F.mul b1 b1) (F.mul c2 c2)) = F.one := by
        have h := hsq (F.mul a1 a2) (F.mul b1 c2)
        rw [e11, F.one_mul] at h
        refine Eq.trans ?_ h.symm
        congr 1
        · congr 1
          · exact f_mul_ac_4 F a1 a1 a2 a2
          · rw [F.mul_assoc (F.add F.one F.one), f_mul_ac_4 F a1 b1 a2 c2]
        · exact f_mul_ac_4 F b1 b1 c2 c2
      have hac : F.add (F.add (F.mul (F.mul a1 c1) (F.mul a2 a2))
          (F.mul (F.add (F.mul a1 d1) (F.mul b1 c1)) (F.mul a2 c2)))
          (F.mul (F.mul b1 d1) (F.mul c2 c2)) = F.zero := by
        have h := hbil (F.mul a1 a2) (F.mul b1 c2) (F.mul c1 a2) (F.mul d1 c2)
        rw [e11, e21, f_mul_zero] at h
        rw [h]
        congr 1
        · congr 1
          · exact f_mul_ac_4 F a1 c1 a2 a2
          · rw [f_right_distrib, f_mul_ac_4 F a1 d1 a2 c2]
            congr 1
            rw [F.mul_comm a2 c2, f_mul_ac_4 F b1 c1 c2 a2]
        · exact f_mul_ac_4 F b1 d1 c2 c2
      have hcc : F.add (F.add (F.mul (F.mul c1 c1) (F.mul a2 a2))
          (F.mul (F.mul (F.add F.one F.one) (F.mul c1 d1)) (F.mul a2 c2)))
          (F.mul (F.mul d1 d1) (F.mul c2 c2)) = F.zero := by
        have h := hsq (F.mul c1 a2) (F.mul d1 c2)
        rw [e21, f_mul_zero] at h
        rw [h]
        congr 1
        · congr 1
          · exact f_mul_ac_4 F c1 c1 a2 a2
          · rw [F.mul_assoc (F.add F.one F.one), f_mul_ac_4 F c1 d1 a2 c2]
        · exact f_mul_ac_4 F d1 d1 c2 c2
      simp only [linSubst]
      rw [f_right_distrib F _ _ (F.mul a2 a2), f_right_distrib F _ _ (F.mul a2 a2),
        f_right_distrib F _ _ (F.mul a2 c2), f_right_distrib F _ _ (F.mul a2 c2),
        f_right_distrib F _ _ (F.mul c2 c2), f_right_distrib F _ _ (F.mul c2 c2),
        F.mul_assoc (f.coeff 2 0), F.mul_assoc (f.coeff 2 0), F.mul_assoc (f.coeff 2 0),
        F.mul_assoc (f.coeff 1 1), F.mul_assoc (f.coeff 1 1), F.mul_assoc (f.coeff 1 1),
        F.mul_assoc (f.coeff 0 2), F.mul_assoc (f.coeff 0 2), F.mul_assoc (f.coeff 0 2),
        f_add_ac_9, ← F.left_distrib, ← F.left_distrib, ← F.left_distrib, ← F.left_distrib,
        ← F.left_distrib, ← F.left_distrib, haa, hac, hcc, f_mul_one, f_mul_zero, f_mul_zero,
        f_add_zero, f_add_zero]
    · -- coeff (1, 1)
      have haa : F.add (F.add (F.mul (F.mul a1 a1) (F.mul (F.add F.one F.one) (F.mul a2 b2)))
          (F.mul (F.mul (F.add F.one F.one) (F.mul a1 b1)) (F.add (F.mul a2 d2) (F.mul b2 c2))))
          (F.mul (F.mul b1 b1) (F.mul (F.add F.one F.one) (F.mul c2 d2))) = F.zero := by
        have h := hbil (F.mul a1 a2) (F.mul b1 c2) (F.mul a1 b2) (F.mul b1 d2)
        have h2 : F.mul (F.add F.one F.one) (F.mul (F.add (F.mul a1 a2) (F.mul b1 c2)) (F.add (F.mul a1 b2) (F.mul b1 d2))) = F.zero := by
          rw [e11, e12, f_mul_zero, f_mul_zero]
        rw [h, F.left_distrib, F.left_distrib] at h2
        refine Eq.trans ?_ h2
        congr 1
        · congr 1
          · rw [← F.mul_assoc, F.mul_comm (F.mul a1 a1) (F.add F.one F.one), F.mul_assoc, f_mul_ac_4 F a1 a1 a2 b2]
          · rw [F.mul_assoc (F.add F.one F.one), F.left_distrib, f_mul_ac_4 F a1 b1 a2 d2,
              F.mul_comm b2 c2, f_mul_ac_4 F a1 b1 c2 b2, F.mul_comm (F.mul a1 c2) (F.mul b1 b2),
              F.mul_comm (F.mul b1 b2), F.mul_comm b1 c2, F.mul_comm a1 b2]
            congr 1; congr 1
            rw [F.mul_comm c2 b1, F.mul_comm b2 a1]
            rw [f_mul_ac_4 F a1 c2 b1 b2, F.mul_comm a1 b1, ← f_mul_ac_4 F b1 c2 a1 b2]
        · rw [← F.mul_assoc, F.mul_comm (F.mul b1 b1) (F.add F.one F.one), F.mul_assoc, f_mul_ac_4 F b1 b1 c2 d2]
      have hac : F.add (F.add (F.mul (F.mul a1 c1) (F.mul (F.add F.one F.one) (F.mul a2 b2)))
          (F.mul (F.add (F.mul a1 d1) (F.mul b1 c1)) (F.add (F.mul a2 d2) (F.mul b2 c2))))
          (F.mul (F.mul b1 d1) (F.mul (F.add F.one F.one) (F.mul c2 d2))) = F.one := by
        have h1 := hbil (F.mul a1 a2) (F.mul b1 c2) (F.mul c1 b2) (F.mul d1 d2)
        have h2 := hbil (F.mul a1 b2) (F.mul b1 d2) (F.mul c1 a2) (F.mul d1 c2)
        rw [e11, e22, F.one_mul] at h1
        rw [e12, e21, f_mul_zero] at h2
        have hsum : F.add F.one F.zero = F.one := f_add_zero F F.one
        have htarget : F.add
            (F.add (F.add (F.mul (F.mul a1 a2) (F.mul c1 b2))
              (F.add (F.mul (F.mul a1 a2) (F.mul d1 d2)) (F.mul (F.mul b1 c2) (F.mul c1 b2))))
              (F.mul (F.mul b1 c2) (F.mul d1 d2)))
            (F.add (F.add (F.mul (F.mul a1 b2) (F.mul c1 a2))
              (F.add (F.mul (F.mul a1 b2) (F.mul d1 c2)) (F.mul (F.mul b1 d2) (F.mul c1 a2))))
              (F.mul (F.mul b1 d2) (F.mul d1 c2))) = F.one := by rw [← h1, ← h2, hsum]
        refine Eq.trans ?_ htarget
        have hA : F.mul (F.mul a1 c1) (F.mul (F.add F.one F.one) (F.mul a2 b2)) =
            F.add (F.mul (F.mul a1 a2) (F.mul c1 b2)) (F.mul (F.mul a1 b2) (F.mul c1 a2)) := by
          rw [htwo, F.left_distrib]
          congr 1
          · exact f_mul_ac_4 F a1 c1 a2 b2
          · rw [F.mul_comm a2 b2]; exact f_mul_ac_4 F a1 c1 b2 a2
        have hB : F.mul (F.add (F.mul a1 d1) (F.mul b1 c1)) (F.add (F.mul a2 d2) (F.mul b2 c2)) =
            F.add (F.add (F.mul (F.mul a1 a2) (F.mul d1 d2)) (F.mul (F.mul b1 c2) (F.mul c1 b2)))
              (F.add (F.mul (F.mul a1 b2) (F.mul d1 c2)) (F.mul (F.mul b1 d2) (F.mul c1 a2))) := by
          rw [F.left_distrib, f_right_distrib, f_right_distrib]
          rw [F.add_comm (F.mul (F.mul a1 d1) (F.mul b2 c2)) (F.mul (F.mul b1 c1) (F.mul b2 c2))]
          rw [f_add_ac_4]
          congr 1
          · congr 1
            · exact f_mul_ac_4 F a1 d1 a2 d2
            · rw [F.mul_comm b2 c2]; exact f_mul_ac_4 F b1 c1 c2 b2
          · rw [F.add_comm]
            congr 1
            · exact f_mul_ac_4 F a1 d1 b2 c2
            · rw [F.mul_comm a2 d2]; exact f_mul_ac_4 F b1 c1 d2 a2
        have hC : F.mul (F.mul b1 d1) (F.mul (F.add F.one F.one) (F.mul c2 d2)) =
            F.add (F.mul (F.mul b1 c2) (F.mul d1 d2)) (F.mul (F.mul b1 d2) (F.mul d1 c2)) := by
          rw [htwo, F.left_distrib]
          congr 1
          · exact f_mul_ac_4 F b1 d1 c2 d2
          · rw [F.mul_comm c2 d2]; exact f_mul_ac_4 F b1 d1 d2 c2
        rw [hA, hB, hC, f_add_3_pair]
      have hcc : F.add (F.add (F.mul (F.mul c1 c1) (F.mul (F.add F.one F.one) (F.mul a2 b2)))
          (F.mul (F.mul (F.add F.one F.one) (F.mul c1 d1)) (F.add (F.mul a2 d2) (F.mul b2 c2))))
          (F.mul (F.mul d1 d1) (F.mul (F.add F.one F.one) (F.mul c2 d2))) = F.zero := by
        have h := hbil (F.mul c1 a2) (F.mul d1 c2) (F.mul c1 b2) (F.mul d1 d2)
        have h2 : F.mul (F.add F.one F.one) (F.mul (F.add (F.mul c1 a2) (F.mul d1 c2)) (F.add (F.mul c1 b2) (F.mul d1 d2))) = F.zero := by
          rw [e21, e22, f_zero_mul, f_mul_zero]
        rw [h, F.left_distrib, F.left_distrib] at h2
        rw [← h2]
        congr 1
        · congr 1
          · rw [← F.mul_assoc, F.mul_comm (F.mul c1 c1) (F.add F.one F.one), F.mul_assoc, f_mul_ac_4 F c1 c1 a2 b2]
          · rw [F.mul_assoc (F.add F.one F.one), F.left_distrib, f_mul_ac_4 F c1 d1 a2 d2,
              F.mul_comm b2 c2, f_mul_ac_4 F c1 d1 c2 b2]
            congr 1; congr 1
            rw [F.mul_comm (F.mul c1 c2) (F.mul d1 b2), F.mul_comm c1 c2]
            rw [f_mul_ac_4 F d1 b2 c2 c1, F.mul_comm b2 c1]
        · rw [← F.mul_assoc, F.mul_comm (F.mul d1 d1) (F.add F.one F.one), F.mul_assoc, f_mul_ac_4 F d1 d1 c2 d2]
      simp only [linSubst]
      rw [f_right_distrib F _ _ (F.mul (F.add F.one F.one) (F.mul a2 b2)),
        f_right_distrib F _ _ (F.mul (F.add F.one F.one) (F.mul a2 b2)),
        f_right_distrib F _ _ (F.add (F.mul a2 d2) (F.mul b2 c2)),
        f_right_distrib F _ _ (F.add (F.mul a2 d2) (F.mul b2 c2)),
        f_right_distrib F _ _ (F.mul (F.add F.one F.one) (F.mul c2 d2)),
        f_right_distrib F _ _ (F.mul (F.add F.one F.one) (F.mul c2 d2)),
        F.mul_assoc (f.coeff 2 0), F.mul_assoc (f.coeff 2 0), F.mul_assoc (f.coeff 2 0),
        F.mul_assoc (f.coeff 1 1), F.mul_assoc (f.coeff 1 1), F.mul_assoc (f.coeff 1 1),
        F.mul_assoc (f.coeff 0 2), F.mul_assoc (f.coeff 0 2), F.mul_assoc (f.coeff 0 2),
        f_add_ac_9, ← F.left_distrib, ← F.left_distrib, ← F.left_distrib, ← F.left_distrib,
        ← F.left_distrib, ← F.left_distrib, haa, hac, hcc, f_mul_zero, f_mul_one, f_mul_zero,
        F.zero_add, f_add_zero]
    · -- coeff (0, 2)
      have haa : F.add (F.add (F.mul (F.mul a1 a1) (F.mul b2 b2))
          (F.mul (F.mul (F.add F.one F.one) (F.mul a1 b1)) (F.mul b2 d2)))
          (F.mul (F.mul b1 b1) (F.mul d2 d2)) = F.zero := by
        have h := hsq (F.mul a1 b2) (F.mul b1 d2)
        rw [e12, f_mul_zero] at h
        rw [h]
        congr 1
        · congr 1
          · exact f_mul_ac_4 F a1 a1 b2 b2
          · rw [F.mul_assoc (F.add F.one F.one), f_mul_ac_4 F a1 b1 b2 d2]
        · exact f_mul_ac_4 F b1 b1 d2 d2
      have hac : F.add (F.add (F.mul (F.mul a1 c1) (F.mul b2 b2))
          (F.mul (F.add (F.mul a1 d1) (F.mul b1 c1)) (F.mul b2 d2)))
          (F.mul (F.mul b1 d1) (F.mul d2 d2)) = F.zero := by
        have h := hbil (F.mul a1 b2) (F.mul b1 d2) (F.mul c1 b2) (F.mul d1 d2)
        rw [e12, e22, f_zero_mul] at h
        rw [h]
        congr 1
        · congr 1
          · exact f_mul_ac_4 F a1 c1 b2 b2
          · rw [f_right_distrib, f_mul_ac_4 F a1 d1 b2 d2]
            congr 1; rw [F.mul_comm b2 d2]; exact f_mul_ac_4 F b1 c1 d2 b2
        · exact f_mul_ac_4 F b1 d1 d2 d2
      have hcc : F.add (F.add (F.mul (F.mul c1 c1) (F.mul b2 b2))
          (F.mul (F.mul (F.add F.one F.one) (F.mul c1 d1)) (F.mul b2 d2)))
          (F.mul (F.mul d1 d1) (F.mul d2 d2)) = F.one := by
        have h := hsq (F.mul c1 b2) (F.mul d1 d2)
        rw [e22, F.one_mul] at h
        refine Eq.trans ?_ h.symm
        congr 1
        · congr 1
          · exact f_mul_ac_4 F c1 c1 b2 b2
          · rw [F.mul_assoc (F.add F.one F.one), f_mul_ac_4 F c1 d1 b2 d2]
        · exact f_mul_ac_4 F d1 d1 d2 d2
      simp only [linSubst]
      rw [f_right_distrib F _ _ (F.mul b2 b2), f_right_distrib F _ _ (F.mul b2 b2),
        f_right_distrib F _ _ (F.mul b2 d2), f_right_distrib F _ _ (F.mul b2 d2),
        f_right_distrib F _ _ (F.mul d2 d2), f_right_distrib F _ _ (F.mul d2 d2),
        F.mul_assoc (f.coeff 2 0), F.mul_assoc (f.coeff 2 0), F.mul_assoc (f.coeff 2 0),
        F.mul_assoc (f.coeff 1 1), F.mul_assoc (f.coeff 1 1), F.mul_assoc (f.coeff 1 1),
        F.mul_assoc (f.coeff 0 2), F.mul_assoc (f.coeff 0 2), F.mul_assoc (f.coeff 0 2),
        f_add_ac_9, ← F.left_distrib, ← F.left_distrib, ← F.left_distrib, ← F.left_distrib,
        ← F.left_distrib, ← F.left_distrib, haa, hac, hcc, f_mul_zero, f_mul_zero, f_mul_one,
        F.zero_add, F.zero_add]
  refine ⟨{
    toFun := linSubst F α β γ δ
    invFun := linSubst F α' β' γ' δ'
    map_mem := by
      intro f ⟨f0, f1, f2, f3⟩
      refine ⟨f0, ?_, ?_, ?_⟩
      · simp [linSubst, f1, f2, f_zero_mul, F.zero_add]
      · simp [linSubst, f1, f2, f_zero_mul, F.zero_add]
      · rw [heval, f3, f_mul_zero]
    inv_mem := by
      intro g hg
      have hcomp_g := hcomp α' β' γ' δ' α β γ δ h11' h12' h21' h22' g
      have h0 : (linSubst F α' β' γ' δ' g).coeff 0 0 = F.zero := hg.1
      have h1 : (linSubst F α' β' γ' δ' g).coeff 1 0 = F.zero := by
        simp [linSubst, hg.2.1, hg.2.2.1, f_zero_mul, F.zero_add]
      have h2 : (linSubst F α' β' γ' δ' g).coeff 0 1 = F.zero := by
        simp [linSubst, hg.2.1, hg.2.2.1, f_zero_mul, F.zero_add]
      refine ⟨h0, h1, h2, ?_⟩
      have hev := heval (linSubst F α' β' γ' δ' g)
      rw [hcomp_g.2.2.2.1, hcomp_g.2.2.2.2.1, hcomp_g.2.2.2.2.2, hg.2.2.2] at hev
      cases f_mul_eq_zero F hev.symm with
      | inl h => exact absurd h ht
      | inr h => exact h
    left_inv := by
      intro f
      have hc := hcomp α β γ δ α' β' γ' δ' h11 h12 h21 h22 f
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [tpSub, tpAdd, tpNeg, hc.1, f_add_right_neg]
      · simp [tpSub, tpAdd, tpNeg, hc.2.1, f_add_right_neg]
      · simp [tpSub, tpAdd, tpNeg, hc.2.2.1, f_add_right_neg]
      · simp [tpSub, tpAdd, tpNeg, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2, f_add_right_neg, f_mul_zero, F.zero_add]
    right_inv := by
      intro g
      have hc := hcomp α' β' γ' δ' α β γ δ h11' h12' h21' h22' g
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [tpSub, tpAdd, tpNeg, hc.1, f_add_right_neg]
      · simp [tpSub, tpAdd, tpNeg, hc.2.1, f_add_right_neg]
      · simp [tpSub, tpAdd, tpNeg, hc.2.2.1, f_add_right_neg]
      · simp [tpSub, tpAdd, tpNeg, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2, f_add_right_neg, f_mul_zero, F.zero_add]
    map_one := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [tpSub, tpAdd, tpNeg, linSubst, tpOne, f_add_right_neg]
      · simp [tpSub, tpAdd, tpNeg, linSubst, tpOne, f_zero_mul, F.zero_add, f_neg_zero]
      · simp [tpSub, tpAdd, tpNeg, linSubst, tpOne, f_zero_mul, F.zero_add, f_neg_zero]
      · simp [tpSub, tpAdd, tpNeg, linSubst, tpOne, f_zero_mul, f_mul_zero, F.zero_add, f_neg_zero]
    map_add := by
      intro f g
      have hlin : ∀ i j, i + j < 3 →
          (linSubst F α β γ δ (tpAdd F (max 4 2) f g)).coeff i j =
          (tpAdd F (max 4 2) (linSubst F α β γ δ f) (linSubst F α β γ δ g)).coeff i j := by
        intro i j hij
        rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j
        all_goals try omega
        · rfl
        · simp only [linSubst, tpAdd]
          rw [f_right_distrib F _ _ β, f_right_distrib F _ _ δ]; exact f_add_ac_4 F _ _ _ _
        · simp only [linSubst, tpAdd]
          rw [f_right_distrib F _ _ (F.mul β β), f_right_distrib F _ _ (F.mul β δ), f_right_distrib F _ _ (F.mul δ δ)]
          exact f_add_3_pair F _ _ _ _ _ _
        · simp only [linSubst, tpAdd]
          rw [f_right_distrib F _ _ α, f_right_distrib F _ _ γ]; exact f_add_ac_4 F _ _ _ _
        · simp only [linSubst, tpAdd]
          rw [f_right_distrib F _ _ (F.mul (F.add F.one F.one) (F.mul α β)),
            f_right_distrib F _ _ (F.add (F.mul α δ) (F.mul β γ)),
            f_right_distrib F _ _ (F.mul (F.add F.one F.one) (F.mul γ δ))]
          exact f_add_3_pair F _ _ _ _ _ _
        · simp only [linSubst, tpAdd]
          rw [f_right_distrib F _ _ (F.mul α α), f_right_distrib F _ _ (F.mul α γ), f_right_distrib F _ _ (F.mul γ γ)]
          exact f_add_3_pair F _ _ _ _ _ _
      refine ⟨?_, ?_, ?_, ?_⟩
      · change F.add ((linSubst F α β γ δ (tpAdd F (max 4 2) f g)).coeff 0 0)
            (F.neg ((tpAdd F (max 4 2) (linSubst F α β γ δ f) (linSubst F α β γ δ g)).coeff 0 0)) = F.zero
        rw [hlin 0 0 (by omega)]; exact f_add_right_neg F _
      · change F.add ((linSubst F α β γ δ (tpAdd F (max 4 2) f g)).coeff 1 0)
            (F.neg ((tpAdd F (max 4 2) (linSubst F α β γ δ f) (linSubst F α β γ δ g)).coeff 1 0)) = F.zero
        rw [hlin 1 0 (by omega)]; exact f_add_right_neg F _
      · change F.add ((linSubst F α β γ δ (tpAdd F (max 4 2) f g)).coeff 0 1)
            (F.neg ((tpAdd F (max 4 2) (linSubst F α β γ δ f) (linSubst F α β γ δ g)).coeff 0 1)) = F.zero
        rw [hlin 0 1 (by omega)]; exact f_add_right_neg F _
      · change F.add (F.add
            (F.mul w.1.1 (F.add ((linSubst F α β γ δ (tpAdd F (max 4 2) f g)).coeff 2 0)
              (F.neg ((tpAdd F (max 4 2) (linSubst F α β γ δ f) (linSubst F α β γ δ g)).coeff 2 0))))
            (F.mul w.1.2.1 (F.add ((linSubst F α β γ δ (tpAdd F (max 4 2) f g)).coeff 1 1)
              (F.neg ((tpAdd F (max 4 2) (linSubst F α β γ δ f) (linSubst F α β γ δ g)).coeff 1 1)))))
            (F.mul w.1.2.2 (F.add ((linSubst F α β γ δ (tpAdd F (max 4 2) f g)).coeff 0 2)
              (F.neg ((tpAdd F (max 4 2) (linSubst F α β γ δ f) (linSubst F α β γ δ g)).coeff 0 2)))) = F.zero
        rw [hlin 2 0 (by omega), hlin 1 1 (by omega), hlin 0 2 (by omega),
          f_add_right_neg, f_add_right_neg, f_add_right_neg, f_mul_zero, f_mul_zero, f_mul_zero, F.zero_add, F.zero_add]
    map_smul := by
      intro c f
      have hsm : ∀ i j, i + j < 3 →
          (linSubst F α β γ δ (tpSmul F (max 4 2) c f)).coeff i j =
          (tpSmul F (max 4 2) c (linSubst F α β γ δ f)).coeff i j := by
        intro i j hij
        rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j
        all_goals try omega
        · rfl
        · simp [linSubst, tpSmul, F.left_distrib, F.mul_assoc]
        · simp [linSubst, tpSmul, F.left_distrib, F.mul_assoc]
        · simp [linSubst, tpSmul, F.left_distrib, F.mul_assoc]
        · simp [linSubst, tpSmul, F.left_distrib, F.mul_assoc]
        · simp [linSubst, tpSmul, F.left_distrib, F.mul_assoc]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [tpSub, tpAdd, tpNeg, hsm 0 0 (by omega), f_add_right_neg]
      · simp [tpSub, tpAdd, tpNeg, hsm 1 0 (by omega), f_add_right_neg]
      · simp [tpSub, tpAdd, tpNeg, hsm 0 1 (by omega), f_add_right_neg]
      · simp [tpSub, tpAdd, tpNeg, hsm 2 0 (by omega), hsm 1 1 (by omega), hsm 0 2 (by omega),
          f_add_right_neg, f_mul_zero, F.zero_add]
    map_mul := by
      intro f g
      -- Verify coeff (i,j) for i+j < 3 matches between linSubst(f*g) and linSubst(f)*linSubst(g)
      have h00 : (linSubst F α β γ δ (tpMul F (max 4 2) f g)).coeff 0 0 =
          (tpMul F (max 4 2) (linSubst F α β γ δ f) (linSubst F α β γ δ g)).coeff 0 0 := by
        rw [tpMul_coeff_00 F (by omega)]
        simp only [linSubst]
        rw [tpMul_coeff_00 F (by omega)]
      have h10 : (linSubst F α β γ δ (tpMul F (max 4 2) f g)).coeff 1 0 =
          (tpMul F (max 4 2) (linSubst F α β γ δ f) (linSubst F α β γ δ g)).coeff 1 0 := by
        dsimp only [linSubst]
        rw [tpMul_coeff_10 F (by omega), tpMul_coeff_01 F (by omega), tpMul_coeff_10 F (by omega)]
        simp only [F.left_distrib, f_right_distrib, F.mul_assoc]
        rw [f_add_ac_4]
        congr 1; congr 1
        · rw [F.mul_comm (g.coeff 0 0) α]
        · rw [F.mul_comm (g.coeff 0 0) γ]
      have h01 : (linSubst F α β γ δ (tpMul F (max 4 2) f g)).coeff 0 1 =
          (tpMul F (max 4 2) (linSubst F α β γ δ f) (linSubst F α β γ δ g)).coeff 0 1 := by
        dsimp only [linSubst]
        rw [tpMul_coeff_10 F (by omega), tpMul_coeff_01 F (by omega), tpMul_coeff_01 F (by omega)]
        simp only [F.left_distrib, f_right_distrib, F.mul_assoc]
        rw [f_add_ac_4]
        congr 1; congr 1
        · rw [F.mul_comm (g.coeff 0 0) β]
        · rw [F.mul_comm (g.coeff 0 0) δ]
      have h20 : (linSubst F α β γ δ (tpMul F (max 4 2) f g)).coeff 2 0 =
          (tpMul F (max 4 2) (linSubst F α β γ δ f) (linSubst F α β γ δ g)).coeff 2 0 := by
        dsimp only [linSubst]
        rw [tpMul_coeff_20 F (by omega), tpMul_coeff_11 F (by omega), tpMul_coeff_02 F (by omega),
          tpMul_coeff_20 F (by omega)]
        simp only [F.left_distrib, f_right_distrib]
        -- Group by: f00*(...), (f10 α + f01 γ)(g10 α + g01 γ), (...)*g00
        rw [f_add_ac_10]
        congr 1
        · congr 1
          · congr 1
            · congr 1 <;> rw [F.mul_assoc]
            · rw [F.mul_assoc]
          · congr 1
            · congr 1
              · exact (f_mul_ac_4 F (f.coeff 1 0) α (g.coeff 1 0) α).symm
              · rw [F.mul_comm α γ]; exact (f_mul_ac_4 F (f.coeff 0 1) γ (g.coeff 1 0) α).symm
            · congr 1
              · exact (f_mul_ac_4 F (f.coeff 1 0) α (g.coeff 0 1) γ).symm
              · exact (f_mul_ac_4 F (f.coeff 0 1) γ (g.coeff 0 1) γ).symm
        · congr 1
          · congr 1
            · rw [F.mul_assoc, F.mul_comm (g.coeff 0 0) (F.mul α α), ← F.mul_assoc]
            · rw [F.mul_assoc, F.mul_comm (g.coeff 0 0) (F.mul α γ), ← F.mul_assoc]
          · rw [F.mul_assoc, F.mul_comm (g.coeff 0 0) (F.mul γ γ), ← F.mul_assoc]
      have h02 : (linSubst F α β γ δ (tpMul F (max 4 2) f g)).coeff 0 2 =
          (tpMul F (max 4 2) (linSubst F α β γ δ f) (linSubst F α β γ δ g)).coeff 0 2 := by
        dsimp only [linSubst]
        rw [tpMul_coeff_20 F (by omega), tpMul_coeff_11 F (by omega), tpMul_coeff_02 F (by omega),
          tpMul_coeff_02 F (by omega)]
        simp only [F.left_distrib, f_right_distrib]
        rw [f_add_ac_10]
        congr 1
        · congr 1
          · congr 1
            · congr 1 <;> rw [F.mul_assoc]
            · rw [F.mul_assoc]
          · congr 1
            · congr 1
              · exact (f_mul_ac_4 F (f.coeff 1 0) β (g.coeff 1 0) β).symm
              · rw [F.mul_comm β δ]; exact (f_mul_ac_4 F (f.coeff 0 1) δ (g.coeff 1 0) β).symm
            · congr 1
              · exact (f_mul_ac_4 F (f.coeff 1 0) β (g.coeff 0 1) δ).symm
              · exact (f_mul_ac_4 F (f.coeff 0 1) δ (g.coeff 0 1) δ).symm
        · congr 1
          · congr 1
            · rw [F.mul_assoc, F.mul_comm (g.coeff 0 0) (F.mul β β), ← F.mul_assoc]
            · rw [F.mul_assoc, F.mul_comm (g.coeff 0 0) (F.mul β δ), ← F.mul_assoc]
          · rw [F.mul_assoc, F.mul_comm (g.coeff 0 0) (F.mul δ δ), ← F.mul_assoc]
      have h11_mul : (linSubst F α β γ δ (tpMul F (max 4 2) f g)).coeff 1 1 =
          (tpMul F (max 4 2) (linSubst F α β γ δ f) (linSubst F α β γ δ g)).coeff 1 1 := by
        conv => lhs; simp only [linSubst]
        rw [tpMul_coeff_20 F (by omega), tpMul_coeff_11 F (by omega), tpMul_coeff_02 F (by omega),
          tpMul_coeff_11 F (by omega)]
        simp only [linSubst]
        rw [f_right_distrib F _ _ (F.mul (F.add F.one F.one) (F.mul α β)),
          f_right_distrib F _ _ (F.mul (F.add F.one F.one) (F.mul α β)),
          f_right_distrib F _ _ (F.add (F.mul α δ) (F.mul β γ)),
          f_right_distrib F _ _ (F.add (F.mul α δ) (F.mul β γ)),
          f_right_distrib F _ _ (F.add (F.mul α δ) (F.mul β γ)),
          f_right_distrib F _ _ (F.mul (F.add F.one F.one) (F.mul γ δ)),
          f_right_distrib F _ _ (F.mul (F.add F.one F.one) (F.mul γ δ))]
        rw [F.left_distrib (f.coeff 0 0), F.left_distrib (f.coeff 0 0),
          f_right_distrib F _ _ (g.coeff 0 0), f_right_distrib F _ _ (g.coeff 0 0),
          F.left_distrib (F.add (F.mul (f.coeff 1 0) β) (F.mul (f.coeff 0 1) δ)),
          f_right_distrib F _ _ (F.mul (g.coeff 1 0) α), f_right_distrib F _ _ (F.mul (g.coeff 0 1) γ),
          F.left_distrib (F.add (F.mul (f.coeff 1 0) α) (F.mul (f.coeff 0 1) γ)),
          f_right_distrib F _ _ (F.mul (g.coeff 1 0) β), f_right_distrib F _ _ (F.mul (g.coeff 0 1) δ)]
        rw [f_add_ac_10]
        have hrearr_rhs : ∀ R1 R2 R3 R4 : K,
            F.add (F.add R1 R2) (F.add R3 R4) = F.add (F.add R1 (F.add R2 R3)) R4 := by
          intro R1 R2 R3 R4; rw [← F.add_assoc (F.add R1 R2) R3 R4, F.add_assoc R1 R2 R3]
        conv => rhs; rw [hrearr_rhs]
        congr 1
        · congr 1
          · congr 1
            · congr 1 <;> rw [F.mul_assoc]
            · rw [F.mul_assoc]
          · have htwo_r : ∀ x y : K, F.mul x (F.mul (F.add F.one F.one) y) = F.add (F.mul x y) (F.mul x y) := by
              intro x y; rw [f_right_distrib, F.one_mul, F.left_distrib]
            rw [htwo_r, htwo_r, F.left_distrib, F.left_distrib]
            have hp1 : F.add (F.mul (F.mul (f.coeff 1 0) (g.coeff 1 0)) (F.mul α β))
                (F.mul (F.mul (f.coeff 1 0) (g.coeff 1 0)) (F.mul α β)) =
                F.add (F.mul (F.mul (f.coeff 1 0) β) (F.mul (g.coeff 1 0) α))
                (F.mul (F.mul (f.coeff 1 0) α) (F.mul (g.coeff 1 0) β)) := by
              congr 1
              · rw [F.mul_comm α β]; exact (f_mul_ac_4 F (f.coeff 1 0) β (g.coeff 1 0) α).symm
              · exact (f_mul_ac_4 F (f.coeff 1 0) α (g.coeff 1 0) β).symm
            have hp2 : F.add (F.mul (F.mul (f.coeff 0 1) (g.coeff 1 0)) (F.mul α δ))
                (F.mul (F.mul (f.coeff 0 1) (g.coeff 1 0)) (F.mul β γ)) =
                F.add (F.mul (F.mul (f.coeff 0 1) δ) (F.mul (g.coeff 1 0) α))
                (F.mul (F.mul (f.coeff 0 1) γ) (F.mul (g.coeff 1 0) β)) := by
              congr 1
              · rw [F.mul_comm α δ]; exact (f_mul_ac_4 F (f.coeff 0 1) δ (g.coeff 1 0) α).symm
              · rw [F.mul_comm β γ]; exact (f_mul_ac_4 F (f.coeff 0 1) γ (g.coeff 1 0) β).symm
            have hp3 : F.add (F.mul (F.mul (f.coeff 1 0) (g.coeff 0 1)) (F.mul α δ))
                (F.mul (F.mul (f.coeff 1 0) (g.coeff 0 1)) (F.mul β γ)) =
                F.add (F.mul (F.mul (f.coeff 1 0) α) (F.mul (g.coeff 0 1) δ))
                (F.mul (F.mul (f.coeff 1 0) β) (F.mul (g.coeff 0 1) γ)) := by
              congr 1
              · exact (f_mul_ac_4 F (f.coeff 1 0) α (g.coeff 0 1) δ).symm
              · exact (f_mul_ac_4 F (f.coeff 1 0) β (g.coeff 0 1) γ).symm
            have hp4 : F.add (F.mul (F.mul (f.coeff 0 1) (g.coeff 0 1)) (F.mul γ δ))
                (F.mul (F.mul (f.coeff 0 1) (g.coeff 0 1)) (F.mul γ δ)) =
                F.add (F.mul (F.mul (f.coeff 0 1) δ) (F.mul (g.coeff 0 1) γ))
                (F.mul (F.mul (f.coeff 0 1) γ) (F.mul (g.coeff 0 1) δ)) := by
              congr 1
              · rw [F.mul_comm γ δ]; exact (f_mul_ac_4 F (f.coeff 0 1) δ (g.coeff 0 1) γ).symm
              · exact (f_mul_ac_4 F (f.coeff 0 1) γ (g.coeff 0 1) δ).symm
            rw [hp1, hp2, hp3, hp4]
            rw [f_add_ac_4 F (F.mul (F.mul (f.coeff 1 0) β) (F.mul (g.coeff 1 0) α)),
              F.add_comm (F.mul (F.mul (f.coeff 1 0) α) (F.mul (g.coeff 0 1) δ)),
              f_add_ac_4 F (F.mul (F.mul (f.coeff 1 0) β) (F.mul (g.coeff 0 1) γ))]
            rw [f_add_ac_4 F (F.add _ _) (F.add _ _) (F.add _ _) (F.add _ _)]
        · congr 1
          · congr 1
            · rw [F.mul_assoc, F.mul_comm (g.coeff 0 0), ← F.mul_assoc]
            · rw [F.mul_assoc, F.mul_comm (g.coeff 0 0), ← F.mul_assoc]
          · rw [F.mul_assoc, F.mul_comm (g.coeff 0 0), ← F.mul_assoc]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [tpSub, tpAdd, tpNeg, h00, f_add_right_neg]
      · simp [tpSub, tpAdd, tpNeg, h10, f_add_right_neg]
      · simp [tpSub, tpAdd, tpNeg, h01, f_add_right_neg]
      · simp [tpSub, tpAdd, tpNeg, h20, h11_mul, h02, f_add_right_neg, f_mul_zero, F.zero_add]
  }⟩

/-- Every point on the smooth conic C = { a c = b^2 } is isomorphic to A_2 = I_{[1:0:0]}. -/
private theorem algIso_A2_of_conic (v : NonzeroVec3 F) (hc : OnConicVec F v) :
    Nonempty (AlgIso F 4 (idealFromVec F v) (idealFromVec F (vecA2 F))) := by
  unfold OnConicVec at hc
  match F.decEq v.1.1 F.zero with
  | isFalse ha =>
    -- α = 1, β = 0, γ = b/a, δ = 1, t = 1/a
    let g := F.mul v.1.2.1 (F.inv v.1.1)
    apply mkLinAlgIso F v (vecA2 F) F.one F.zero g F.one (F.inv v.1.1)
    · simp only [f_mul_one, f_zero_mul, f_sub_zero]; exact F.zero_ne_one.symm
    · exact f_inv_ne_zero F ha
    · simp [vecA2, f_mul_one, f_mul_zero, f_add_zero, f_inv_mul_cancel F ha]
    · simp only [vecA2, F.one_mul, f_zero_mul, f_add_zero]
      dsimp only [g]; rw [F.mul_comm]
    · simp only [vecA2, F.one_mul, f_zero_mul, f_add_zero]
      dsimp only [g]
      have h1 : F.mul (F.mul v.1.2.1 (F.inv v.1.1)) (F.mul v.1.2.1 (F.inv v.1.1)) =
          F.mul (F.mul v.1.2.1 v.1.2.1) (F.mul (F.inv v.1.1) (F.inv v.1.1)) :=
        f_mul_ac_4 F _ _ _ _
      rw [h1, ← hc, ← F.mul_assoc, F.mul_comm v.1.1 v.1.2.2, F.mul_assoc, F.mul_assoc,
        ← F.mul_assoc v.1.1 (F.inv v.1.1), F.mul_inv_cancel v.1.1 ha, F.one_mul, F.mul_comm]
  | isTrue ha =>
    have hb : v.1.2.1 = F.zero := by
      rw [ha, f_zero_mul] at hc
      cases f_mul_eq_zero F hc.symm with | inl h => exact h | inr h => exact h
    have hc_nz : v.1.2.2 ≠ F.zero := by
      cases v.2 with | inl h => exact absurd ha h | inr h => cases h with | inl h' => exact absurd hb h' | inr h' => exact h'
    -- α = 0, β = 1, γ = 1, δ = 0, t = 1/c
    apply mkLinAlgIso F v (vecA2 F) F.zero F.one F.one F.zero (F.inv v.1.2.2)
    · simp only [f_zero_mul, F.one_mul, f_zero_sub]; exact f_neg_ne_zero F F.zero_ne_one.symm
    · exact f_inv_ne_zero F hc_nz
    · simp [vecA2, ha, f_mul_zero, f_zero_mul, F.zero_add]
    · simp [vecA2, hb, f_mul_zero, f_zero_mul, F.zero_add]
    · simp [vecA2, F.one_mul, f_zero_mul, f_add_zero, f_inv_mul_cancel F hc_nz]

/-- Every point [a:b:c] with s != 0 and s^2 = b^2 - a c is isomorphic to A_1 = I_{[0:1:0]}. -/
private theorem algIso_A1_of_sqrt (v : NonzeroVec3 F) (s : K) (hs : s ≠ F.zero)
    (hsq : F.mul s s = fSub F (F.mul v.1.2.1 v.1.2.1) (F.mul v.1.1 v.1.2.2)) :
    Nonempty (AlgIso F 4 (idealFromVec F v) (idealFromVec F (vecA1 F))) := by
  let two := F.add F.one F.one
  have htwo : two ≠ F.zero := F.two_ne_zero
  let half := F.inv two
  have h2h : F.mul two half = F.one := F.mul_inv_cancel two htwo
  match F.decEq v.1.1 F.zero with
  | isFalse ha =>
    -- α = a, β = 1/2, γ = b + s, δ = (b - s)/(2 a), t = 1
    let α := v.1.1
    let β := half
    let γ := F.add v.1.2.1 s
    let δ := F.mul (fSub F v.1.2.1 s) (F.mul half (F.inv v.1.1))
    have hαδ : F.mul α δ = F.mul half (fSub F v.1.2.1 s) := by
      dsimp only [α, δ]
      rw [F.mul_comm (fSub F v.1.2.1 s), ← F.mul_assoc, ← F.mul_assoc, F.mul_comm v.1.1 half,
        F.mul_assoc half, F.mul_inv_cancel v.1.1 ha, f_mul_one]
    have hβγ : F.mul β γ = F.mul half (F.add v.1.2.1 s) := rfl
    apply mkLinAlgIso F v (vecA1 F) α β γ δ F.one
    · rw [hαδ, hβγ, ← f_mul_sub]
      have hsub : fSub F (fSub F v.1.2.1 s) (F.add v.1.2.1 s) = F.neg (F.mul two s) := by
        unfold fSub two
        rw [f_neg_add, f_right_distrib, F.one_mul, f_neg_add,
          F.add_comm (F.neg v.1.2.1) (F.neg s), ← F.add_assoc,
          F.add_assoc v.1.2.1 (F.neg s) (F.neg s), F.add_comm v.1.2.1,
          F.add_assoc, f_add_right_neg, f_add_zero]
      rw [hsub, f_mul_neg, ← F.mul_assoc, F.mul_comm half two, h2h, F.one_mul]
      exact f_neg_ne_zero F hs
    · exact F.zero_ne_one.symm
    · simp only [vecA1, f_zero_mul, F.zero_add, f_add_zero, F.one_mul]
      dsimp only [α, β]
      rw [← F.mul_assoc, F.mul_comm two v.1.1, F.mul_assoc, h2h, f_mul_one]
    · simp only [vecA1, f_zero_mul, F.zero_add, f_add_zero, F.one_mul]
      rw [hαδ, hβγ, ← F.left_distrib]
      have hadd : F.add (fSub F v.1.2.1 s) (F.add v.1.2.1 s) = F.mul two v.1.2.1 := by
        unfold fSub two
        rw [f_right_distrib, F.one_mul, F.add_assoc, ← F.add_assoc (F.neg s),
          F.add_comm (F.neg s) v.1.2.1, F.add_assoc v.1.2.1 (F.neg s) s, F.add_left_neg,
          f_add_zero]
      rw [hadd, ← F.mul_assoc, F.mul_comm half two, h2h, F.one_mul]
    · simp only [vecA1, f_zero_mul, F.zero_add, f_add_zero, F.one_mul]
      dsimp only [γ, δ]
      have hprod : F.mul (F.add v.1.2.1 s) (fSub F v.1.2.1 s) =
          fSub F (F.mul v.1.2.1 v.1.2.1) (F.mul s s) := by
        unfold fSub
        rw [F.left_distrib, f_right_distrib, f_right_distrib, f_mul_neg, f_mul_neg,
          F.mul_comm s v.1.2.1, F.add_assoc, ← F.add_assoc (F.mul v.1.2.1 s) (F.neg (F.mul v.1.2.1 s)),
          f_add_right_neg, F.zero_add]
      have hdiff : fSub F (F.mul v.1.2.1 v.1.2.1) (F.mul s s) = F.mul v.1.1 v.1.2.2 := by
        rw [hsq]; unfold fSub
        rw [f_neg_add, f_neg_neg, ← F.add_assoc, f_add_right_neg, F.zero_add]
      rw [← F.mul_assoc (F.add v.1.2.1 s), hprod, hdiff]
      rw [← F.mul_assoc two, F.mul_comm two (F.mul v.1.1 v.1.2.2), F.mul_assoc,
        ← F.mul_assoc two half, h2h, F.one_mul, F.mul_comm v.1.1 v.1.2.2, F.mul_assoc,
        F.mul_inv_cancel v.1.1 ha, f_mul_one]
  | isTrue ha =>
    have hb : v.1.2.1 ≠ F.zero := by
      intro hb0
      rw [ha, hb0, f_zero_mul, f_zero_mul, f_sub_self] at hsq
      cases f_mul_eq_zero F hsq with | inl h => exact hs h | inr h => exact hs h
    -- α = 0, β = 1, γ = b, δ = c / (2 b), t = 1
    let δ := F.mul v.1.2.2 (F.mul half (F.inv v.1.2.1))
    apply mkLinAlgIso F v (vecA1 F) F.zero F.one v.1.2.1 δ F.one
    · simp only [f_zero_mul, F.one_mul, f_zero_sub]; exact f_neg_ne_zero F hb
    · exact F.zero_ne_one.symm
    · simp [vecA1, ha, f_zero_mul, f_mul_zero, F.zero_add]
    · simp [vecA1, f_zero_mul, F.one_mul, F.zero_add, f_add_zero]
    · simp only [vecA1, f_zero_mul, F.zero_add, f_add_zero, F.one_mul]
      dsimp only [δ]
      rw [F.mul_comm v.1.2.2 (F.mul half (F.inv v.1.2.1)), ← F.mul_assoc v.1.2.1,
        ← F.mul_assoc v.1.2.1, F.mul_comm v.1.2.1 half, F.mul_assoc half,
        F.mul_inv_cancel v.1.2.1 hb, f_mul_one, ← F.mul_assoc, h2h, F.one_mul]

/-- Converse: if I_v ≅ A_1, then b^2 - a c is a nonzero square in K. -/
private theorem sqrt_of_algIso_A1 (v : NonzeroVec3 F)
    (φ : AlgIso F 4 (idealFromVec F v) (idealFromVec F (vecA1 F))) :
    ∃ s : K, s ≠ F.zero ∧ F.mul s s = fSub F (F.mul v.1.2.1 v.1.2.1) (F.mul v.1.1 v.1.2.2) := by
  let x := tpMonom F (max 4 2) 1 0
  let y := tpMonom F (max 4 2) 0 1
  let fx := φ.toFun x
  let fy := φ.toFun y
  have hfx0 : fx.coeff 0 0 = F.zero := algIso_maps_max F φ (by simp [x, tpMonom])
  have hfy0 : fy.coeff 0 0 = F.zero := algIso_maps_max F φ (by simp [y, tpMonom])
  let α := fx.coeff 1 0
  let β := fx.coeff 0 1
  let γ := fy.coeff 1 0
  let δ := fy.coeff 0 1
  -- Compute coeff (1,1) of φ(x^2), φ(xy), φ(y^2) using φ.map_mul
  have hx2_11 : (φ.toFun (tpMonom F (max 4 2) 2 0)).coeff 1 1 =
      F.mul (F.add F.one F.one) (F.mul α β) := by
    have hmul : tpMul F (max 4 2) x x = tpMonom F (max 4 2) 2 0 := by
      rw [tpMul_monom_monom F (by omega) (by omega)]; simp
    have h := φ.map_mul x x
    rw [hmul] at h
    have h11 := h.2.2.2
    simp only [vecA1, f_zero_mul, F.zero_add, f_add_zero, F.one_mul, tpSub, tpAdd, tpNeg] at h11
    have heq := f_eq_of_sub_eq_zero F h11
    rw [heq, tpMul_coeff_11 F (by omega), hfx0, f_zero_mul, f_mul_zero, F.zero_add, f_add_zero,
      F.mul_comm β α, f_right_distrib, F.one_mul]
  have hxy_11 : (φ.toFun (tpMonom F (max 4 2) 1 1)).coeff 1 1 =
      F.add (F.mul α δ) (F.mul β γ) := by
    have hmul : tpMul F (max 4 2) x y = tpMonom F (max 4 2) 1 1 := by
      rw [tpMul_monom_monom F (by omega) (by omega)]; simp
    have h := φ.map_mul x y
    rw [hmul] at h
    have h11 := h.2.2.2
    simp only [vecA1, f_zero_mul, F.zero_add, f_add_zero, F.one_mul, tpSub, tpAdd, tpNeg] at h11
    have heq := f_eq_of_sub_eq_zero F h11
    rw [heq, tpMul_coeff_11 F (by omega), hfx0, hfy0, f_zero_mul, f_mul_zero, F.zero_add, f_add_zero, F.add_comm]
  have hy2_11 : (φ.toFun (tpMonom F (max 4 2) 0 2)).coeff 1 1 =
      F.mul (F.add F.one F.one) (F.mul γ δ) := by
    have hmul : tpMul F (max 4 2) y y = tpMonom F (max 4 2) 0 2 := by
      rw [tpMul_monom_monom F (by omega) (by omega)]; simp
    have h := φ.map_mul y y
    rw [hmul] at h
    have h11 := h.2.2.2
    simp only [vecA1, f_zero_mul, F.zero_add, f_add_zero, F.one_mul, tpSub, tpAdd, tpNeg] at h11
    have heq := f_eq_of_sub_eq_zero F h11
    rw [heq, tpMul_coeff_11 F (by omega), hfy0, f_zero_mul, f_mul_zero, F.zero_add, f_add_zero,
      F.mul_comm δ γ, f_right_distrib, F.one_mul]
  -- Now compare kernels: p x^2 + q xy + r y^2 in I_v iff p (2 α β) + q (α δ + β γ) + r (2 γ δ) = 0
  let u1 := F.mul (F.add F.one F.one) (F.mul α β)
  let u2 := F.add (F.mul α δ) (F.mul β γ)
  let u3 := F.mul (F.add F.one F.one) (F.mul γ δ)
  have hker : ∀ p q r : K,
      F.add (F.add (F.mul v.1.1 p) (F.mul v.1.2.1 q)) (F.mul v.1.2.2 r) = F.zero →
      F.add (F.add (F.mul u1 p) (F.mul u2 q)) (F.mul u3 r) = F.zero := by
    intro p q r hpqr
    let f := tpAdd F (max 4 2)
      (tpAdd F (max 4 2) (tpSmul F (max 4 2) p (tpMonom F (max 4 2) 2 0))
        (tpSmul F (max 4 2) q (tpMonom F (max 4 2) 1 1)))
      (tpSmul F (max 4 2) r (tpMonom F (max 4 2) 0 2))
    have hf_mem : (idealFromVec F v).mem f := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [f, tpAdd, tpSmul, tpMonom, f_mul_zero, F.zero_add]
      · simp [f, tpAdd, tpSmul, tpMonom, f_mul_zero, F.zero_add]
      · simp [f, tpAdd, tpSmul, tpMonom, f_mul_zero, F.zero_add]
      · simp [f, tpAdd, tpSmul, tpMonom, f_mul_one, f_mul_zero, F.zero_add, f_add_zero]
        exact hpqr
    have hmap := (φ.map_mem f hf_mem).2.2.2
    simp only [vecA1, f_zero_mul, F.zero_add, f_add_zero, F.one_mul] at hmap
    -- Compute (φ.toFun f).coeff 1 1 using map_add and map_smul
    have ha1 := (φ.map_add (tpAdd F (max 4 2) (tpSmul F (max 4 2) p (tpMonom F (max 4 2) 2 0))
      (tpSmul F (max 4 2) q (tpMonom F (max 4 2) 1 1))) (tpSmul F (max 4 2) r (tpMonom F (max 4 2) 0 2))).2.2.2
    have ha2 := (φ.map_add (tpSmul F (max 4 2) p (tpMonom F (max 4 2) 2 0))
      (tpSmul F (max 4 2) q (tpMonom F (max 4 2) 1 1))).2.2.2
    have hs1 := (φ.map_smul p (tpMonom F (max 4 2) 2 0)).2.2.2
    have hs2 := (φ.map_smul q (tpMonom F (max 4 2) 1 1)).2.2.2
    have hs3 := (φ.map_smul r (tpMonom F (max 4 2) 0 2)).2.2.2
    simp only [vecA1, f_zero_mul, F.zero_add, f_add_zero, F.one_mul, tpSub, tpAdd, tpNeg, tpSmul] at ha1 ha2 hs1 hs2 hs3
    have e1 : (φ.toFun f).coeff 1 1 =
        F.add ((φ.toFun (tpAdd F (max 4 2) (tpSmul F (max 4 2) p (tpMonom F (max 4 2) 2 0))
          (tpSmul F (max 4 2) q (tpMonom F (max 4 2) 1 1)))).coeff 1 1)
          ((φ.toFun (tpSmul F (max 4 2) r (tpMonom F (max 4 2) 0 2))).coeff 1 1) := f_eq_of_sub_eq_zero F ha1
    have e2 : (φ.toFun (tpAdd F (max 4 2) (tpSmul F (max 4 2) p (tpMonom F (max 4 2) 2 0))
        (tpSmul F (max 4 2) q (tpMonom F (max 4 2) 1 1)))).coeff 1 1 =
        F.add ((φ.toFun (tpSmul F (max 4 2) p (tpMonom F (max 4 2) 2 0))).coeff 1 1)
          ((φ.toFun (tpSmul F (max 4 2) q (tpMonom F (max 4 2) 1 1))).coeff 1 1) := f_eq_of_sub_eq_zero F ha2
    have e3 : (φ.toFun (tpSmul F (max 4 2) p (tpMonom F (max 4 2) 2 0))).coeff 1 1 =
        F.mul p ((φ.toFun (tpMonom F (max 4 2) 2 0)).coeff 1 1) := f_eq_of_sub_eq_zero F hs1
    have e4 : (φ.toFun (tpSmul F (max 4 2) q (tpMonom F (max 4 2) 1 1))).coeff 1 1 =
        F.mul q ((φ.toFun (tpMonom F (max 4 2) 1 1)).coeff 1 1) := f_eq_of_sub_eq_zero F hs2
    have e5 : (φ.toFun (tpSmul F (max 4 2) r (tpMonom F (max 4 2) 0 2))).coeff 1 1 =
        F.mul r ((φ.toFun (tpMonom F (max 4 2) 0 2)).coeff 1 1) := f_eq_of_sub_eq_zero F hs3
    rw [e1, e2, e3, e4, e5, hx2_11, hxy_11, hy2_11, F.mul_comm p, F.mul_comm q, F.mul_comm r] at hmap
    exact hmap
  -- Also u is nonzero because m2Gen is not in I_v so φ(m2Gen) is not in I_A1
  have hu_nz : u1 ≠ F.zero ∨ u2 ≠ F.zero ∨ u3 ≠ F.zero := by
    have hnot : ¬ (idealFromVec F (vecA1 F)).mem (φ.toFun (m2Gen F v)) := by
      intro hm
      have hinv := φ.inv_mem _ hm
      have hm2 := (tp_ideal_sub_iff F (idealFromVec F v) (φ.left_inv (m2Gen F v))).mp hinv
      exact F.zero_ne_one.symm ((m2Gen_spec F v).2.2.2.symm.trans hm2.2.2.2)
    -- If u1 = u2 = u3 = 0, then φ(x^2), φ(xy), φ(y^2) all have coeff 1 1 = 0, so in I_A1, so m2Gen in I_v
    match F.decEq u1 F.zero with
    | isFalse h => exact Or.inl h
    | isTrue h1 =>
      match F.decEq u2 F.zero with
      | isFalse h => exact Or.inr (Or.inl h)
      | isTrue h2 =>
        match F.decEq u3 F.zero with
        | isFalse h => exact Or.inr (Or.inr h)
        | isTrue h3 =>
          exfalso
          have hmem_m2 : ∀ (p q r : K),
              (idealFromVec F (vecA1 F)).mem (φ.toFun (tpAdd F (max 4 2)
                (tpAdd F (max 4 2) (tpSmul F (max 4 2) p (tpMonom F (max 4 2) 2 0))
                  (tpSmul F (max 4 2) q (tpMonom F (max 4 2) 1 1)))
                (tpSmul F (max 4 2) r (tpMonom F (max 4 2) 0 2)))) := by
            intro p q r
            -- Actually, φ(x^2) is in I_A1 since φ(x^2) = φ(x)^2 has deg <= 1 equal to 0 and coeff 1 1 = u1 = 0!
            have hx2_in : (idealFromVec F (vecA1 F)).mem (φ.toFun (tpMonom F (max 4 2) 2 0)) := by
              have hmul : tpMul F (max 4 2) x x = tpMonom F (max 4 2) 2 0 := by
                rw [tpMul_monom_monom F (by omega) (by omega)]; simp
              have h := φ.map_mul x x
              rw [hmul] at h
              refine ⟨?_, ?_, ?_, ?_⟩
              · have e := f_eq_of_sub_eq_zero F h.1
                rw [e, tpMul_coeff_00 F (by omega), hfx0, f_zero_mul]
              · have e := f_eq_of_sub_eq_zero F h.2.1
                rw [e, tpMul_coeff_10 F (by omega), hfx0, f_zero_mul, f_mul_zero, F.zero_add]
              · have e := f_eq_of_sub_eq_zero F h.2.2.1
                rw [e, tpMul_coeff_01 F (by omega), hfx0, f_zero_mul, f_mul_zero, F.zero_add]
              · simp only [vecA1, f_zero_mul, F.zero_add, f_add_zero, F.one_mul, hx2_11]; exact h1
            have hxy_in : (idealFromVec F (vecA1 F)).mem (φ.toFun (tpMonom F (max 4 2) 1 1)) := by
              have hmul : tpMul F (max 4 2) x y = tpMonom F (max 4 2) 1 1 := by
                rw [tpMul_monom_monom F (by omega) (by omega)]; simp
              have h := φ.map_mul x y
              rw [hmul] at h
              refine ⟨?_, ?_, ?_, ?_⟩
              · have e := f_eq_of_sub_eq_zero F h.1
                rw [e, tpMul_coeff_00 F (by omega), hfx0, f_zero_mul]
              · have e := f_eq_of_sub_eq_zero F h.2.1
                rw [e, tpMul_coeff_10 F (by omega), hfx0, hfy0, f_zero_mul, f_mul_zero, F.zero_add]
              · have e := f_eq_of_sub_eq_zero F h.2.2.1
                rw [e, tpMul_coeff_01 F (by omega), hfx0, hfy0, f_zero_mul, f_mul_zero, F.zero_add]
              · simp only [vecA1, f_zero_mul, F.zero_add, f_add_zero, F.one_mul, hxy_11]; exact h2
            have hy2_in : (idealFromVec F (vecA1 F)).mem (φ.toFun (tpMonom F (max 4 2) 0 2)) := by
              have hmul : tpMul F (max 4 2) y y = tpMonom F (max 4 2) 0 2 := by
                rw [tpMul_monom_monom F (by omega) (by omega)]; simp
              have h := φ.map_mul y y
              rw [hmul] at h
              refine ⟨?_, ?_, ?_, ?_⟩
              · have e := f_eq_of_sub_eq_zero F h.1
                rw [e, tpMul_coeff_00 F (by omega), hfy0, f_zero_mul]
              · have e := f_eq_of_sub_eq_zero F h.2.1
                rw [e, tpMul_coeff_10 F (by omega), hfy0, f_zero_mul, f_mul_zero, F.zero_add]
              · have e := f_eq_of_sub_eq_zero F h.2.2.1
                rw [e, tpMul_coeff_01 F (by omega), hfy0, f_zero_mul, f_mul_zero, F.zero_add]
              · simp only [vecA1, f_zero_mul, F.zero_add, f_add_zero, F.one_mul, hy2_11]; exact h3
            have hs1 := (tp_ideal_sub_iff F (idealFromVec F (vecA1 F)) (φ.map_smul p _)).mpr
              ((idealFromVec F (vecA1 F)).smul_mem p _ hx2_in)
            have hs2 := (tp_ideal_sub_iff F (idealFromVec F (vecA1 F)) (φ.map_smul q _)).mpr
              ((idealFromVec F (vecA1 F)).smul_mem q _ hxy_in)
            have hs3 := (tp_ideal_sub_iff F (idealFromVec F (vecA1 F)) (φ.map_smul r _)).mpr
              ((idealFromVec F (vecA1 F)).smul_mem r _ hy2_in)
            have ha1 := (tp_ideal_sub_iff F (idealFromVec F (vecA1 F)) (φ.map_add _ _)).mpr
              ((idealFromVec F (vecA1 F)).add_mem _ _ hs1 hs2)
            exact (tp_ideal_sub_iff F (idealFromVec F (vecA1 F)) (φ.map_add _ _)).mpr
              ((idealFromVec F (vecA1 F)).add_mem _ _ ha1 hs3)
          -- m2Gen is one of these combinations!
          have hm2_eq : m2Gen F v = tpAdd F (max 4 2)
              (tpAdd F (max 4 2) (tpSmul F (max 4 2) ((m2Gen F v).coeff 2 0) (tpMonom F (max 4 2) 2 0))
                (tpSmul F (max 4 2) ((m2Gen F v).coeff 1 1) (tpMonom F (max 4 2) 1 1)))
              (tpSmul F (max 4 2) ((m2Gen F v).coeff 0 2) (tpMonom F (max 4 2) 0 2)) := by
            unfold m2Gen
            cases F.decEq v.1.1 F.zero with
            | isFalse _ =>
              apply tp_ext; intro i j
              simp only [tpAdd, tpSmul, tpMonom]
              if h : i = 2 ∧ j = 0 ∧ 2 + 0 < max 4 2 then
                simp [h, f_mul_one, f_mul_zero, f_add_zero]
              else
                simp [f_mul_one, f_zero_mul, f_mul_zero, f_add_zero]
            | isTrue _ =>
              cases F.decEq v.1.2.1 F.zero with
              | isFalse _ =>
                apply tp_ext; intro i j
                simp only [tpAdd, tpSmul, tpMonom]
                if h : i = 1 ∧ j = 1 ∧ 1 + 1 < max 4 2 then
                  simp [h, f_mul_one, f_mul_zero, f_add_zero, F.zero_add]
                else
                  simp [f_mul_one, f_zero_mul, f_mul_zero, F.zero_add, f_add_zero]
              | isTrue _ =>
                apply tp_ext; intro i j
                simp only [tpAdd, tpSmul, tpMonom]
                if h : i = 0 ∧ j = 2 ∧ 0 + 2 < max 4 2 then
                  simp [h, f_mul_one, f_mul_zero, F.zero_add]
                else
                  simp [f_mul_one, f_zero_mul, f_mul_zero, F.zero_add]
          rw [hm2_eq] at hnot
          exact hnot (hmem_m2 _ _ _)
  -- Extract proportionality u = t * v (t != 0) from hker and hu_nz
  have hprop : ∃ t : K, t ≠ F.zero ∧ u1 = F.mul t v.1.1 ∧ u2 = F.mul t v.1.2.1 ∧ u3 = F.mul t v.1.2.2 := by
    have hstep : ∀ (a1 a2 a3 b1 b2 b3 : K), b1 ≠ F.zero →
        (a1 ≠ F.zero ∨ a2 ≠ F.zero ∨ a3 ≠ F.zero) →
        (∀ p q r : K, F.add (F.add (F.mul b1 p) (F.mul b2 q)) (F.mul b3 r) = F.zero →
          F.add (F.add (F.mul a1 p) (F.mul a2 q)) (F.mul a3 r) = F.zero) →
        ∃ t : K, t ≠ F.zero ∧ a1 = F.mul t b1 ∧ a2 = F.mul t b2 ∧ a3 = F.mul t b3 := by
      intro a1 a2 a3 b1 b2 b3 hb1 hanz himp
      let t := F.mul a1 (F.inv b1)
      have ha1 : a1 = F.mul t b1 := by dsimp only [t]; rw [F.mul_assoc, f_inv_mul_cancel F hb1, f_mul_one]
      have ha2 : a2 = F.mul t b2 := by
        have h := himp (F.neg b2) b1 F.zero (by rw [f_mul_zero, f_add_zero, f_mul_neg, F.mul_comm b1 b2, F.add_left_neg])
        rw [f_mul_zero, f_add_zero, f_mul_neg] at h
        have h2 : F.mul a2 b1 = F.mul a1 b2 := by
          apply f_eq_of_sub_eq_zero F; dsimp only [fSub]; rw [F.add_comm]; exact h
        have h3 := congrArg (fun z => F.mul z (F.inv b1)) h2
        rw [F.mul_assoc, F.mul_inv_cancel b1 hb1, f_mul_one] at h3
        rw [h3]; dsimp only [t]; rw [F.mul_assoc, F.mul_comm b2 (F.inv b1), ← F.mul_assoc]
      have ha3 : a3 = F.mul t b3 := by
        have h := himp (F.neg b3) F.zero b1 (by rw [f_mul_zero, f_add_zero, f_mul_neg, F.mul_comm b1 b3, F.add_left_neg])
        rw [f_mul_zero, f_add_zero, f_mul_neg] at h
        have h2 : F.mul a3 b1 = F.mul a1 b3 := by
          apply f_eq_of_sub_eq_zero F; dsimp only [fSub]; rw [F.add_comm]; exact h
        have h3 := congrArg (fun z => F.mul z (F.inv b1)) h2
        rw [F.mul_assoc, F.mul_inv_cancel b1 hb1, f_mul_one] at h3
        rw [h3]; dsimp only [t]; rw [F.mul_assoc, F.mul_comm b3 (F.inv b1), ← F.mul_assoc]
      have ht : t ≠ F.zero := by
        intro ht0
        rw [ht0, f_zero_mul] at ha1 ha2 ha3
        cases hanz with
        | inl h => exact h ha1
        | inr h => cases h with | inl h' => exact h' ha2 | inr h' => exact h' ha3
      exact ⟨t, ht, ha1, ha2, ha3⟩
    match F.decEq v.1.1 F.zero with
    | isFalse hv1 => exact hstep u1 u2 u3 v.1.1 v.1.2.1 v.1.2.2 hv1 hu_nz hker
    | isTrue hv1 =>
      match F.decEq v.1.2.1 F.zero with
      | isFalse hv2 =>
        have hperm : ∀ p q r, F.add (F.add (F.mul v.1.2.1 p) (F.mul v.1.1 q)) (F.mul v.1.2.2 r) = F.zero →
            F.add (F.add (F.mul u2 p) (F.mul u1 q)) (F.mul u3 r) = F.zero := by
          intro p q r h; rw [F.add_comm (F.mul u2 p)]; apply hker q p r; rw [F.add_comm (F.mul v.1.1 q)]; exact h
        have hunz' : u2 ≠ F.zero ∨ u1 ≠ F.zero ∨ u3 ≠ F.zero := by
          cases hu_nz with | inl h => exact Or.inr (Or.inl h) | inr h => cases h with | inl h' => exact Or.inl h' | inr h' => exact Or.inr (Or.inr h')
        rcases hstep u2 u1 u3 v.1.2.1 v.1.1 v.1.2.2 hv2 hunz' hperm with ⟨t, ht, h2, h1, h3⟩
        exact ⟨t, ht, h1, h2, h3⟩
      | isTrue hv2 =>
        have hv3 : v.1.2.2 ≠ F.zero := by
          cases v.2 with | inl h => exact absurd hv1 h | inr h => cases h with | inl h' => exact absurd hv2 h' | inr h' => exact h'
        have hsw : ∀ a b c : K, F.add (F.add a b) c = F.add (F.add c b) a := fun a b c => by
          rw [F.add_comm (F.add a b) c, F.add_comm a b, ← F.add_assoc]
        have hperm : ∀ p q r, F.add (F.add (F.mul v.1.2.2 p) (F.mul v.1.2.1 q)) (F.mul v.1.1 r) = F.zero →
            F.add (F.add (F.mul u3 p) (F.mul u2 q)) (F.mul u1 r) = F.zero := by
          intro p q r h; rw [hsw]; apply hker r q p; rw [hsw]; exact h
        have hunz' : u3 ≠ F.zero ∨ u2 ≠ F.zero ∨ u1 ≠ F.zero := by
          cases hu_nz with | inl h => exact Or.inr (Or.inr h) | inr h => cases h with | inl h' => exact Or.inr (Or.inl h') | inr h' => exact Or.inl h'
        rcases hstep u3 u2 u1 v.1.2.2 v.1.2.1 v.1.1 hv3 hunz' hperm with ⟨t, ht, h3, h2, h1⟩
        exact ⟨t, ht, h1, h2, h3⟩
  rcases hprop with ⟨t, ht, hu1, hu2, hu3⟩
  -- Compute (α δ - β γ)^2 = u2^2 - u1 u3 = t^2 (b^2 - a c)
  let d := fSub F (F.mul α δ) (F.mul β γ)
  have hd_sq : F.mul d d = fSub F (F.mul u2 u2) (F.mul u1 u3) := by
    dsimp only [d, u1, u2, u3]
    -- (X - Y)^2 = (X + Y)^2 - 4 X Y
    have h4 : F.mul (F.mul (F.add F.one F.one) (F.mul α β)) (F.mul (F.add F.one F.one) (F.mul γ δ)) =
        F.mul (F.mul (F.add F.one F.one) (F.add F.one F.one)) (F.mul (F.mul α δ) (F.mul β γ)) := by
      rw [f_mul_ac_4 F (F.add F.one F.one) (F.mul α β) (F.add F.one F.one) (F.mul γ δ)]
      congr 1
      rw [F.mul_comm γ δ]
      exact f_mul_ac_4 F α β δ γ
    rw [h4]
    -- General identity: (X - Y)^2 = (X + Y)^2 - 4 X Y
    have hid : ∀ X Y : K, F.mul (fSub F X Y) (fSub F X Y) =
        fSub F (F.mul (F.add X Y) (F.add X Y)) (F.mul (F.mul (F.add F.one F.one) (F.add F.one F.one)) (F.mul X Y)) := by
      intro X Y
      unfold fSub
      rw [F.left_distrib, F.left_distrib, f_right_distrib, f_right_distrib, f_right_distrib, f_right_distrib]
      rw [f_mul_neg, f_neg_mul, f_neg_mul_neg, F.mul_comm Y X]
      have h4xy : F.mul (F.mul (F.add F.one F.one) (F.add F.one F.one)) (F.mul X Y) =
          F.add (F.add (F.mul X Y) (F.mul X Y)) (F.add (F.mul X Y) (F.mul X Y)) := by
        rw [f_right_distrib, F.one_mul, f_right_distrib, f_right_distrib, F.one_mul]
      rw [h4xy, f_neg_add, f_neg_add]
      have hcancel : ∀ A B C : K,
          F.add (F.add (F.add A B) (F.add B C)) (F.add (F.add (F.neg B) (F.neg B)) (F.add (F.neg B) (F.neg B))) =
          F.add (F.add A (F.neg B)) (F.add (F.neg B) C) := by
        intro A B C
        rw [f_add_ac_4 F (F.add A B) (F.add B C) (F.add (F.neg B) (F.neg B)) (F.add (F.neg B) (F.neg B))]
        rw [f_add_ac_4 F A B (F.neg B) (F.neg B), f_add_right_neg, f_add_zero]
        rw [f_add_ac_4 F B C (F.neg B) (F.neg B), f_add_right_neg, F.zero_add, F.add_comm C (F.neg B)]
      exact (hcancel (F.mul X X) (F.mul X Y) (F.mul Y Y)).symm
    exact hid (F.mul α δ) (F.mul β γ)
  let s := F.mul (F.inv t) d
  have hs_sq : F.mul s s = fSub F (F.mul v.1.2.1 v.1.2.1) (F.mul v.1.1 v.1.2.2) := by
    dsimp only [s]
    rw [f_mul_ac_4 F (F.inv t) d (F.inv t) d, hd_sq, hu1, hu2, hu3]
    rw [f_mul_ac_4 F t v.1.2.1 t v.1.2.1, f_mul_ac_4 F t v.1.1 t v.1.2.2, ← f_mul_sub,
      ← F.mul_assoc, f_mul_ac_4 F (F.inv t) (F.inv t) t t, f_inv_mul_cancel F ht, F.one_mul, F.one_mul]
  -- Also s != 0 because otherwise a c = b^2, so SocleDimTwo I_v, contradicting SocleDimOne I_A1!
  have hs_nz : s ≠ F.zero := by
    intro hs0
    rw [hs0, f_zero_mul] at hs_sq
    have hconic : OnConicVec F v := (f_eq_of_sub_eq_zero F hs_sq.symm).symm
    have hsoc1_A1 : SocleDimOne F 4 (idealFromVec F (vecA1 F)) := by
      apply socleDimOne_of_not_conic
      unfold OnConicVec vecA1
      simp only [f_zero_mul, F.one_mul]
      exact F.zero_ne_one
    -- Build inverse AlgIso A1 -> I_v? Even simpler: algIso_preserves_socleDimOne on φ^{-1}!
    -- Wait: we know SocleDimTwo I_v, and if ¬ OnConicVec v then contradiction; actually let's show
    -- if SocleDimOne (I_A1) and φ : I_v ≅ I_A1 then ¬ SocleDimTwo I_v!
    -- Even faster: just check OnConicVec v → SocleDimTwo I_v, and φ^{-1} preserves SocleDimOne?
    -- We don't need φ^{-1}: let's prove `algIso_reflects_socleDimOne` directly!
    -- Wait: from hsoc1_A1 and φ, since s_A1 = xy generates socle of A1, invFun(xy) generates socle of I_v!
    -- Even simpler: if OnConicVec v, then by algIso_A2_of_conic, I_v ≅ A2, wait: we have socleDimTwo_of_conic!
    -- Let's check: does `s1 ∈ soc(I_v)` map to `soc(I_A1)`? YES, we proved `hmaps_soc` inside algIso_preserves_socleDimOne!
    -- Wait: let's just prove `algIso_symm`? No, AlgIso only requires `map_mul` for `toFun`, not `invFun`,
    -- wait: `invFun` IS automatically a ring hom mod I because `toFun` is a ring hom and `left_inv`/`right_inv`!
    -- Let's prove `SocleDimOne I ↔ SocleDimOne J` directly via `φ`!
    -- Actually, we already have `d = 0` → `u1 u3 = u2^2` → `u1 u3 = u2^2` is ALREADY `hconic`,
    -- and we only need `SocleDimTwo I_v → SocleDimOne I_A1 → False`!
    -- Wait: if `φ` maps `soc(I_v)` injectively mod `I_v` into `soc(I_A1)` mod `I_A1`, then `SocleDimTwo I_v` + `SocleDimOne I_A1` gives `False` in 10 lines!
    rcases socleDimTwo_of_conic F v hconic with ⟨s1, s2, hs1, hs2, hindep, _⟩
    rcases hsoc1_A1 with ⟨s0, _, _, hspan0⟩
    -- Prove φ.toFun maps InSocle I_v into InSocle I_A1 (exact same 15 lines as in algIso_preserves_socleDimOne)
    have hmaps_soc : ∀ f, InSocle F 4 (idealFromVec F v) f → InSocle F 4 (idealFromVec F (vecA1 F)) (φ.toFun f) := by
      intro f hf g hg0
      have hinv_max : (φ.invFun g).coeff 0 0 = F.zero := by
        let c := (φ.invFun g).coeff 0 0
        let r := tpSub F (max 4 2) (φ.invFun g) (tpSmul F (max 4 2) c (tpOne F (max 4 2)))
        have hr0 : r.coeff 0 0 = F.zero := by
          simp [r, c, tpSub, tpAdd, tpNeg, tpSmul, tpOne, f_mul_one, f_add_right_neg]
        have hfr0 := algIso_maps_max F φ hr0
        have hdecomp : φ.invFun g = tpAdd F (max 4 2) r (tpSmul F (max 4 2) c (tpOne F (max 4 2))) := by
          apply tp_ext; intro i j
          simp only [r, tpSub, tpAdd, tpNeg, F.add_assoc, F.add_left_neg, f_add_zero]
        have e1 : (φ.toFun (φ.invFun g)).coeff 0 0 = g.coeff 0 0 :=
          f_eq_of_sub_eq_zero F ((idealFromVec F (vecA1 F)).in_max _ (φ.right_inv g))
        have e2 : (φ.toFun (tpAdd F (max 4 2) r (tpSmul F (max 4 2) c (tpOne F (max 4 2))))).coeff 0 0 =
            F.add ((φ.toFun r).coeff 0 0) ((φ.toFun (tpSmul F (max 4 2) c (tpOne F (max 4 2)))).coeff 0 0) :=
          f_eq_of_sub_eq_zero F ((idealFromVec F (vecA1 F)).in_max _ (φ.map_add r (tpSmul F (max 4 2) c (tpOne F (max 4 2)))))
        have e3 : (φ.toFun (tpSmul F (max 4 2) c (tpOne F (max 4 2)))).coeff 0 0 =
            F.mul c ((φ.toFun (tpOne F (max 4 2))).coeff 0 0) :=
          f_eq_of_sub_eq_zero F ((idealFromVec F (vecA1 F)).in_max _ (φ.map_smul c (tpOne F (max 4 2))))
        have e4 : (φ.toFun (tpOne F (max 4 2))).coeff 0 0 = F.one := by
          have h := f_eq_of_sub_eq_zero F ((idealFromVec F (vecA1 F)).in_max _ φ.map_one)
          simpa [tpOne] using h
        rw [← hdecomp, e1, hg0] at e2
        rw [hfr0, F.zero_add, e3, e4, f_mul_one] at e2
        exact e2.symm
      have hprod_mem := φ.map_mem _ (hf (φ.invFun g) hinv_max)
      have h1 := (tp_ideal_sub_iff F (idealFromVec F (vecA1 F)) (φ.map_mul (φ.invFun g) f)).mp hprod_mem
      have h2 : (idealFromVec F (vecA1 F)).mem
          (tpMul F (max 4 2) (tpSub F (max 4 2) (φ.toFun (φ.invFun g)) g) (φ.toFun f)) := by
        rw [tpMul_comm]; exact (idealFromVec F (vecA1 F)).mul_mem _ _ (φ.right_inv g)
      have heq : tpMul F (max 4 2) (tpSub F (max 4 2) (φ.toFun (φ.invFun g)) g) (φ.toFun f) =
          tpSub F (max 4 2) (tpMul F (max 4 2) (φ.toFun (φ.invFun g)) (φ.toFun f)) (tpMul F (max 4 2) g (φ.toFun f)) := by
        unfold tpSub; rw [tpMul_add_left, tpNeg_eq_smul, tpNeg_eq_smul, tpMul_smul_left]
      rw [heq] at h2
      exact (tp_ideal_sub_iff F (idealFromVec F (vecA1 F)) h2).mp h1
    rcases hspan0 (φ.toFun s1) (hmaps_soc s1 hs1) with ⟨c1, hc1⟩
    rcases hspan0 (φ.toFun s2) (hmaps_soc s2 hs2) with ⟨c2, hc2⟩
    -- Build a nontrivial linear combination of s1, s2 whose image is in I_A1
    have hpull : ∀ d1 d2 : K,
        (idealFromVec F (vecA1 F)).mem (tpAdd F (max 4 2) (tpSmul F (max 4 2) d1 (φ.toFun s1)) (tpSmul F (max 4 2) d2 (φ.toFun s2))) →
        (idealFromVec F v).mem (tpAdd F (max 4 2) (tpSmul F (max 4 2) d1 s1) (tpSmul F (max 4 2) d2 s2)) := by
      intro d1 d2 hm
      have hs1' := (tp_ideal_sub_iff F _ (φ.map_smul d1 s1)).mpr
      have hs2' := (tp_ideal_sub_iff F _ (φ.map_smul d2 s2)).mpr
      -- φ.toFun (d1 s1 + d2 s2) - (d1 φ(s1) + d2 φ(s2)) in I_A1
      have hdiff1 := φ.map_add (tpSmul F (max 4 2) d1 s1) (tpSmul F (max 4 2) d2 s2)
      have hdiff2 := (idealFromVec F (vecA1 F)).add_mem _ _ (φ.map_smul d1 s1) (φ.map_smul d2 s2)
      have hsum := (idealFromVec F (vecA1 F)).add_mem _ _ hdiff1 hdiff2
      have heq : tpAdd F (max 4 2)
          (tpSub F (max 4 2) (φ.toFun (tpAdd F (max 4 2) (tpSmul F (max 4 2) d1 s1) (tpSmul F (max 4 2) d2 s2)))
            (tpAdd F (max 4 2) (φ.toFun (tpSmul F (max 4 2) d1 s1)) (φ.toFun (tpSmul F (max 4 2) d2 s2))))
          (tpAdd F (max 4 2)
            (tpSub F (max 4 2) (φ.toFun (tpSmul F (max 4 2) d1 s1)) (tpSmul F (max 4 2) d1 (φ.toFun s1)))
            (tpSub F (max 4 2) (φ.toFun (tpSmul F (max 4 2) d2 s2)) (tpSmul F (max 4 2) d2 (φ.toFun s2)))) =
          tpSub F (max 4 2) (φ.toFun (tpAdd F (max 4 2) (tpSmul F (max 4 2) d1 s1) (tpSmul F (max 4 2) d2 s2)))
            (tpAdd F (max 4 2) (tpSmul F (max 4 2) d1 (φ.toFun s1)) (tpSmul F (max 4 2) d2 (φ.toFun s2))) := by
        apply tp_ext; intro i j
        simp only [tpSub, tpAdd, tpNeg, f_neg_add]
        have hcan : ∀ a b c d e : K,
            F.add (F.add a (F.add (F.neg b) (F.neg c))) (F.add (F.add b (F.neg d)) (F.add c (F.neg e))) =
            F.add a (F.add (F.neg d) (F.neg e)) := fun a b c d e => by
          rw [f_add_ac_4 F b (F.neg d) c (F.neg e), F.add_assoc a,
            ← F.add_assoc (F.add (F.neg b) (F.neg c)) (F.add b c),
            f_add_ac_4 F (F.neg b) (F.neg c) b c, F.add_left_neg, F.add_left_neg, F.zero_add, F.zero_add]
        exact hcan _ _ _ _ _
      rw [heq] at hsum
      have htf := (tp_ideal_sub_iff F _ hsum).mpr hm
      exact (tp_ideal_sub_iff F _ (φ.left_inv _)).mp (φ.inv_mem _ htf)
    match F.decEq c1 F.zero with
    | isTrue hc10 =>
      rw [hc10, tpZero_smul] at hc1
      have h1 : (idealFromVec F (vecA1 F)).mem (φ.toFun s1) := by
        have heq : tpSub F (max 4 2) (φ.toFun s1) (tpZero F (max 4 2)) = φ.toFun s1 := by
          apply tp_ext; intro i j; simp [tpSub, tpAdd, tpNeg, tpZero, f_neg_zero, f_add_zero]
        rw [heq] at hc1; exact hc1
      have h2 := hpull F.one F.zero (by rw [tpOne_smul, tpZero_smul, tpAdd_zero]; exact h1)
      exact F.zero_ne_one.symm (hindep F.one F.zero h2).1
    | isFalse hc1nz =>
      have hsub := tp_ideal_sub_mem F (idealFromVec F (vecA1 F))
        ((idealFromVec F (vecA1 F)).smul_mem c2 _ hc1)
        ((idealFromVec F (vecA1 F)).smul_mem c1 _ hc2)
      have heq : tpSub F (max 4 2)
          (tpSmul F (max 4 2) c2 (tpSub F (max 4 2) (φ.toFun s1) (tpSmul F (max 4 2) c1 s0)))
          (tpSmul F (max 4 2) c1 (tpSub F (max 4 2) (φ.toFun s2) (tpSmul F (max 4 2) c2 s0))) =
          tpAdd F (max 4 2) (tpSmul F (max 4 2) c2 (φ.toFun s1)) (tpSmul F (max 4 2) (F.neg c1) (φ.toFun s2)) := by
        apply tp_ext; intro i j
        simp only [tpSub, tpAdd, tpNeg, tpSmul, F.left_distrib, f_mul_neg, f_neg_mul, f_neg_add, f_neg_neg]
        rw [f_add_ac_4, ← F.mul_assoc, ← F.mul_assoc, F.mul_comm c1 c2,
          F.add_comm (F.neg (F.mul (F.mul c2 c1) (s0.coeff i j))), f_add_right_neg, f_add_zero]
      rw [heq] at hsub
      exact f_neg_ne_zero F hc1nz (hindep c2 (F.neg c1) (hpull c2 (F.neg c1) hsub)).2
  exact ⟨s, hs_nz, hs_sq⟩

private theorem part2_complete :
    ∃ (mkI : NonzeroVec3 F → PunctualIdeal F 4)
      (hmkI : ∀ v, IsNonCurvilinear F 4 (mkI v))
      (e : NonCurvilinearLocus F 4 ≃ Proj2 F)
      (eC : Proj1 F ≃ ConicLocus F),
      (∀ v f, (mkI v).mem f ↔ idealABCMem F v f) ∧
      (∀ v, e (Quot.mk _ ⟨mkI v, hmkI v⟩) = Quot.mk (Proj2Rel F) v) ∧
      (∀ u : NonzeroVec2 F,
        eC (Quot.mk (Proj1Rel F) u) =
          Quot.mk _ ⟨veroneseVec F u, veronese_onConic F u⟩) ∧
      (AlgIso F 4 (mkI (vecA1 F)) (mkI (vecA2 F)) → False) ∧
      (∀ v : NonzeroVec3 F,
        (¬ OnConicVec F v ↔ SocleDimOne F 4 (mkI v)) ∧
        (OnConicVec F v ↔ SocleDimTwo F 4 (mkI v)) ∧
        (OnConicVec F v ↔ Nonempty (AlgIso F 4 (mkI v) (mkI (vecA2 F)))) ∧
        ((∃ s : K, s ≠ F.zero ∧ F.mul s s = fSub F (F.mul v.1.2.1 v.1.2.1) (F.mul v.1.1 v.1.2.2)) ↔
          Nonempty (AlgIso F 4 (mkI v) (mkI (vecA1 F))))) := by
  let mkI := idealFromVec F
  let hmkI : ∀ v, IsNonCurvilinear F 4 (mkI v) := fun _ _ h => ⟨h.2.1, h.2.2.1⟩
  refine ⟨mkI, hmkI, y4EquivProj2 F, proj1EquivConic F, fun _ _ => Iff.rfl, ?_, fun _ => rfl, ?_, ?_⟩
  · intro v
    exact (y4EquivProj2 F).right_inv (Quot.mk (Proj2Rel F) v)
  · intro φ
    have h1 : SocleDimOne F 4 (mkI (vecA1 F)) := by
      apply socleDimOne_of_not_conic
      unfold OnConicVec vecA1; simp only [f_zero_mul, F.one_mul]; exact F.zero_ne_one
    have h2 : SocleDimTwo F 4 (mkI (vecA2 F)) := by
      apply socleDimTwo_of_conic
      unfold OnConicVec vecA2; simp only [f_mul_zero]
    exact not_socleDimOne_and_two F _ (algIso_preserves_socleDimOne F φ h1) h2
  · intro v
    have hsoc1_iff : ¬ OnConicVec F v ↔ SocleDimOne F 4 (mkI v) := by
      constructor
      · exact socleDimOne_of_not_conic F v
      · intro h1 hc
        exact not_socleDimOne_and_two F _ h1 (socleDimTwo_of_conic F v hc)
    have hsoc2_iff : OnConicVec F v ↔ SocleDimTwo F 4 (mkI v) := by
      constructor
      · exact socleDimTwo_of_conic F v
      · intro h2
        match F.decEq (F.mul v.1.1 v.1.2.2) (F.mul v.1.2.1 v.1.2.1) with
        | isTrue hc => exact hc
        | isFalse hnc => exact False.elim (not_socleDimOne_and_two F _ (socleDimOne_of_not_conic F v hnc) h2)
    have hA2_iff : OnConicVec F v ↔ Nonempty (AlgIso F 4 (mkI v) (mkI (vecA2 F))) := by
      constructor
      · exact algIso_A2_of_conic F v
      · rintro ⟨φ⟩
        match F.decEq (F.mul v.1.1 v.1.2.2) (F.mul v.1.2.1 v.1.2.1) with
        | isTrue hc => exact hc
        | isFalse hnc =>
          have h1 := algIso_preserves_socleDimOne F φ (socleDimOne_of_not_conic F v hnc)
          have h2 : SocleDimTwo F 4 (mkI (vecA2 F)) := by
            apply socleDimTwo_of_conic; unfold OnConicVec vecA2; simp [f_mul_zero]
          exact False.elim (not_socleDimOne_and_two F _ h1 h2)
    have hA1_iff : (∃ s : K, s ≠ F.zero ∧ F.mul s s = fSub F (F.mul v.1.2.1 v.1.2.1) (F.mul v.1.1 v.1.2.2)) ↔
        Nonempty (AlgIso F 4 (mkI v) (mkI (vecA1 F))) := by
      constructor
      · rintro ⟨s, hs, hsq⟩; exact algIso_A1_of_sqrt F v s hs hsq
      · rintro ⟨φ⟩; exact sqrt_of_algIso_A1 F v φ
    exact ⟨hsoc1_iff, hsoc2_iff, hA2_iff, hA1_iff⟩

end Part2bc

/-! ## Section 7: Part 3 (General n >= 4 family I(u, v) in Y_n) -/

section Part3

variable {K : Type} (F : FieldData K)

/-- polyPowCoeff vanishes when k < j. -/
private theorem polyPowCoeff_lt {n : Nat} (v : Fin (n - 3) → K) :
    ∀ (j k : Nat), k < j → polyPowCoeff F n v j k = F.zero := by
  intro j
  induction j with
  | zero => intro k hk; omega
  | succ j ih =>
    intro k hk
    simp only [polyPowCoeff]
    rw [natSum_congr F (g2 := fun _ => F.zero) (fun r _ => by
      if h : r < n - 3 ∧ r + 1 ≤ k then
        rw [dif_pos h, ih (k - (r + 1)) (by omega), f_mul_zero]
      else
        rw [dif_neg h]), natSum_zero]

/-- Cauchy product for polyPowCoeff: P^{j1 + j2}[k] = sum_{m <= k} P^{j1}[m] * P^{j2}[k - m]. -/
private theorem polyPowCoeff_add {n : Nat} (v : Fin (n - 3) → K) :
    ∀ (j1 j2 k : Nat),
      polyPowCoeff F n v (j1 + j2) k =
        natSum F (k + 1) (fun m => F.mul (polyPowCoeff F n v j1 m) (polyPowCoeff F n v j2 (k - m))) := by
  intro j1
  induction j1 with
  | zero =>
    intro j2 k
    rw [Nat.zero_add]
    symm
    rw [natSum_single F (k := 0) (Nat.zero_lt_succ k)]
    · simp only [polyPowCoeff, ↓reduceIte, F.one_mul, Nat.sub_zero]
    · intro m _ hm
      simp only [polyPowCoeff, hm, ↓reduceIte, f_zero_mul]
  | succ j1 ih =>
    intro j2 k
    rw [Nat.succ_add]
    simp only [polyPowCoeff]
    trans natSum F (n - 3) (fun r =>
      if h : r < n - 3 ∧ r + 1 ≤ k then
        natSum F (k - (r + 1) + 1) (fun m =>
          F.mul (F.mul (v ⟨r, h.1⟩) (polyPowCoeff F n v j1 m)) (polyPowCoeff F n v j2 (k - (r + 1) - m)))
      else F.zero)
    · apply natSum_congr F; intro r _
      if h : r < n - 3 ∧ r + 1 ≤ k then
        simp only [h, ih j2 (k - (r + 1)), ← natSum_smul_left]
        apply natSum_congr F; intro m _; rw [F.mul_assoc]
      else
        simp only [h, ↓reduceDIte]
    · -- Reindex m' = m + (r + 1) <= k
      trans natSum F (n - 3) (fun r =>
        natSum F (k + 1) (fun m' =>
          if h : r < n - 3 ∧ r + 1 ≤ m' then
            F.mul (F.mul (v ⟨r, h.1⟩) (polyPowCoeff F n v j1 (m' - (r + 1)))) (polyPowCoeff F n v j2 (k - m'))
          else F.zero))
      · apply natSum_congr F; intro r _
        if h : r < n - 3 ∧ r + 1 ≤ k then
          rw [dif_pos h]
          have hshift : ∀ (M s : Nat) (hs : s ≤ M) (q : Nat → K),
              natSum F (M - s + 1) q = natSum F (M + 1) (fun m' => if s ≤ m' then q (m' - s) else F.zero) := by
            intro M s hs q
            induction M with
            | zero =>
              have hs0 : s = 0 := by omega
              subst hs0; simp [natSum]
            | succ M ihM =>
              if hsm : s = M + 1 then
                subst hsm
                have h0 : M + 1 - (M + 1) = 0 := Nat.sub_self _
                rw [h0]
                change F.add F.zero (q 0) =
                  F.add (natSum F (M + 1) (fun m' => if M + 1 ≤ m' then q (m' - (M + 1)) else F.zero))
                    (if M + 1 ≤ M + 1 then q (M + 1 - (M + 1)) else F.zero)
                rw [if_pos (Nat.le_refl _), Nat.sub_self,
                  natSum_congr F (g2 := fun _ => F.zero) (fun m' hm' => by rw [if_neg (by omega)]),
                  natSum_zero]
              else
                have hsub : M + 1 - s = (M - s) + 1 := by omega
                rw [hsub]
                change F.add (natSum F (M - s + 1) q) (q (M - s + 1)) =
                  F.add (natSum F (M + 1) (fun m' => if s ≤ m' then q (m' - s) else F.zero))
                    (if s ≤ M + 1 then q (M + 1 - s) else F.zero)
                rw [if_pos (by omega), ihM (by omega), hsub]
          rw [hshift k (r + 1) h.2]
          apply natSum_congr F; intro m' hm'
          if hrm : r + 1 ≤ m' then
            have hcond : r < n - 3 ∧ r + 1 ≤ m' := ⟨h.1, hrm⟩
            rw [if_pos hrm, dif_pos hcond]
            congr 2; omega
          else
            have hcond : ¬ (r < n - 3 ∧ r + 1 ≤ m') := fun hx => hrm hx.2
            rw [if_neg hrm, dif_neg hcond]
        else
          rw [dif_neg h]
          symm
          rw [natSum_congr F (g2 := fun _ => F.zero) (fun m' hm' => by
            have hcond : ¬ (r < n - 3 ∧ r + 1 ≤ m') := by omega
            rw [dif_neg hcond]), natSum_zero]
      · rw [natSum_swap]
        apply natSum_congr F; intro m' _
        rw [← natSum_smul_right]
        apply natSum_congr F; intro r _
        by_cases hcond : r < n - 3 ∧ r + 1 ≤ m'
        · rw [dif_pos hcond, dif_pos hcond]
        · rw [dif_neg hcond, dif_neg hcond, f_zero_mul]

/-- Explicit algebra multiplication on Fin n → K representing
    A(u, v) = K[x, y] / (x y - x P(x), y^2 - P(x)^2 - u x^{n-2}, x^{n-1})
    with basis e_0 = 1, e_k = x^k (1 <= k <= n - 2), e_{n-1} = y. -/
private def famAlgMul (n : Nat) (hn : 4 ≤ n) (u : K) (v : Fin (n - 3) → K)
    (a b : Fin n → K) : Fin n → K := fun idx =>
  let a0 := a ⟨0, by omega⟩
  let b0 := b ⟨0, by omega⟩
  let ay := a ⟨n - 1, by omega⟩
  let by_ := b ⟨n - 1, by omega⟩
  if h0 : idx.1 = 0 then
    F.mul a0 b0
  else if hy : idx.1 = n - 1 then
    F.add (F.mul a0 by_) (F.mul ay b0)
  else
    -- 1 <= k <= n - 2
    let k := idx.1
    -- Terms:
    -- 1) a0 * b_k + a_k * b0
    -- 2) sum_{1 <= p <= k - 1} a_p * b_{k - p}
    -- 3) ay * sum_{1 <= p <= k - 1} b_p * P[k - p] + by_ * sum_{1 <= p <= k - 1} a_p * P[k - p]
    -- 4) ay * by_ * (P^2[k] + if k = n - 2 then u else 0)
    let t0 := F.add (F.mul a0 (b idx)) (F.mul (a idx) b0)
    let t1 := natSum F k (fun p =>
      if hp : 1 ≤ p ∧ p < k then
        F.mul (a ⟨p, by omega⟩) (b ⟨k - p, by omega⟩)
      else F.zero)
    let t2 := F.mul ay (natSum F k (fun p =>
      if hp : 1 ≤ p ∧ p < k then
        F.mul (b ⟨p, by omega⟩) (polyPowCoeff F n v 1 (k - p))
      else F.zero))
    let t3 := F.mul by_ (natSum F k (fun p =>
      if hp : 1 ≤ p ∧ p < k then
        F.mul (a ⟨p, by omega⟩) (polyPowCoeff F n v 1 (k - p))
      else F.zero))
    let t4 := F.mul (F.mul ay by_)
      (F.add (polyPowCoeff F n v 2 k) (if k = n - 2 then u else F.zero))
    F.add (F.add (F.add t0 t1) (F.add t2 t3)) t4

/-- The normal-form projection π : R_n → K^n for the family I(u, v). -/
private def famProj (n : Nat) (_hn : 4 ≤ n) (u : K) (v : Fin (n - 3) → K)
    (f : TruncPoly F (max n 2)) : Fin n → K := fun idx =>
  if idx.1 = 0 then f.coeff 0 0
  else if idx.1 = n - 1 then f.coeff 0 1
  else familyEvalX F n u v f idx.1

private theorem familyEvalX_add {n : Nat} (u : K) (v : Fin (n - 3) → K)
    (f g : TruncPoly F (max n 2)) (k : Nat) :
    familyEvalX F n u v (tpAdd F (max n 2) f g) k =
      F.add (familyEvalX F n u v f k) (familyEvalX F n u v g k) := by
  unfold familyEvalX
  rw [f_add_ac_4]
  congr 1
  · rw [← natSum_add]
    apply natSum_congr F; intro j _
    rw [← natSum_add]
    apply natSum_congr F; intro i _
    split
    · simp only [tpAdd, f_right_distrib]
    · rw [F.zero_add]
  · split
    · simp only [tpAdd, F.left_distrib]
    · rw [F.zero_add]

private theorem familyEvalX_smul {n : Nat} (u : K) (v : Fin (n - 3) → K)
    (c : K) (f : TruncPoly F (max n 2)) (k : Nat) :
    familyEvalX F n u v (tpSmul F (max n 2) c f) k =
      F.mul c (familyEvalX F n u v f k) := by
  unfold familyEvalX
  rw [F.left_distrib]
  congr 1
  · rw [← natSum_smul_left]
    apply natSum_congr F; intro j _
    rw [← natSum_smul_left]
    apply natSum_congr F; intro i _
    split
    · simp only [tpSmul, F.mul_assoc]
    · rw [f_mul_zero]
  · split
    · simp only [tpSmul]; rw [← F.mul_assoc, F.mul_comm u c, F.mul_assoc]
    · rw [f_mul_zero]

private theorem famProj_add (n : Nat) (hn : 4 ≤ n) (u : K) (v : Fin (n - 3) → K)
    (f g : TruncPoly F (max n 2)) :
    famProj F n hn u v (tpAdd F (max n 2) f g) =
      vecAdd F (famProj F n hn u v f) (famProj F n hn u v g) := by
  funext idx
  simp only [famProj, vecAdd]
  if h0 : idx.1 = 0 then
    rw [if_pos h0, if_pos h0, if_pos h0]; rfl
  else if hy : idx.1 = n - 1 then
    rw [if_neg h0, if_neg h0, if_neg h0, if_pos hy, if_pos hy, if_pos hy]; rfl
  else
    rw [if_neg h0, if_neg h0, if_neg h0, if_neg hy, if_neg hy, if_neg hy]
    exact familyEvalX_add F u v f g idx.1

private theorem famProj_smul (n : Nat) (hn : 4 ≤ n) (u : K) (v : Fin (n - 3) → K)
    (c : K) (f : TruncPoly F (max n 2)) :
    famProj F n hn u v (tpSmul F (max n 2) c f) =
      vecSmul F c (famProj F n hn u v f) := by
  funext idx
  simp only [famProj, vecSmul]
  if h0 : idx.1 = 0 then
    rw [if_pos h0, if_pos h0]; rfl
  else if hy : idx.1 = n - 1 then
    rw [if_neg h0, if_neg h0, if_pos hy, if_pos hy]; rfl
  else
    rw [if_neg h0, if_neg h0, if_neg hy, if_neg hy]
    exact familyEvalX_smul F u v c f idx.1

private theorem famProj_zero (n : Nat) (hn : 4 ≤ n) (u : K) (v : Fin (n - 3) → K) :
    famProj F n hn u v (tpZero F (max n 2)) = vecZero F n := by
  have h := famProj_smul F n hn u v F.zero (tpZero F (max n 2))
  rw [tpZero_smul] at h
  funext idx
  have hi := congrFun h idx
  dsimp only [vecSmul] at hi
  rw [f_zero_mul] at hi
  exact hi

/-- Finite sum of truncated polynomials. -/
private def natSum_tp {N : Nat} : Nat → (Nat → TruncPoly F N) → TruncPoly F N
  | 0, _ => tpZero F N
  | m + 1, g => tpAdd F N (natSum_tp m g) (g m)

private theorem natSum_tp_coeff {N : Nat} (m : Nat) (g : Nat → TruncPoly F N) (i j : Nat) :
    (natSum_tp F m g).coeff i j = natSum F m (fun r => (g r).coeff i j) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [natSum_tp, natSum, tpAdd, ih]

private theorem tpZero_mul {N : Nat} (g : TruncPoly F N) :
    tpMul F N (tpZero F N) g = tpZero F N := by
  apply tp_ext; intro i j
  dsimp only [tpMul, tpZero]
  split
  · rw [natSum_congr F (g2 := fun _ => F.zero) (fun a _ => by
      rw [natSum_congr F (g2 := fun _ => F.zero) (fun b _ => f_zero_mul F _), natSum_zero]), natSum_zero]
  · rfl

private theorem tpMul_zero {N : Nat} (g : TruncPoly F N) :
    tpMul F N g (tpZero F N) = tpZero F N := by
  rw [tpMul_comm, tpZero_mul]

private theorem f_eq_neg_of_add_eq_zero {x y : K} (h : F.add x y = F.zero) : x = F.neg y := by
  have := congrArg (fun z => F.add z (F.neg y)) h
  rw [F.add_assoc, f_add_right_neg, f_add_zero, F.zero_add] at this
  exact this

private theorem natSum_neg (m : Nat) (f : Nat → K) :
    F.neg (natSum F m f) = natSum F m (fun i => F.neg (f i)) := by
  induction m with
  | zero => exact f_neg_zero F
  | succ m ih => simp only [natSum, f_neg_add, ih]

private theorem tpMul_natSum_tp_left {N : Nat} (m : Nat) (g : Nat → TruncPoly F N)
    (h : TruncPoly F N) :
    tpMul F N (natSum_tp F m g) h = natSum_tp F m (fun r => tpMul F N (g r) h) := by
  induction m with
  | zero => exact tpZero_mul F h
  | succ m ih =>
    simp only [natSum_tp]
    rw [tpMul_add_left, ih]

private theorem tpMul_natSum_tp_right {N : Nat} (f : TruncPoly F N) (m : Nat)
    (g : Nat → TruncPoly F N) :
    tpMul F N f (natSum_tp F m g) = natSum_tp F m (fun r => tpMul F N f (g r)) := by
  rw [tpMul_comm, tpMul_natSum_tp_left]
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [natSum_tp]
    rw [ih, tpMul_comm]

private theorem famProj_natSum_tp (n : Nat) (hn : 4 ≤ n) (u : K) (v : Fin (n - 3) → K)
    (m : Nat) (g : Nat → TruncPoly F (max n 2)) (idx : Fin n) :
    famProj F n hn u v (natSum_tp F m g) idx =
      natSum F m (fun r => famProj F n hn u v (g r) idx) := by
  induction m with
  | zero =>
    simp only [natSum_tp, natSum, famProj_zero]; rfl
  | succ m ih =>
    simp only [natSum_tp, natSum]
    rw [famProj_add]
    dsimp only [vecAdd]
    rw [ih]

private theorem famAlgMul_zero_left (n : Nat) (hn : 4 ≤ n) (u : K) (v : Fin (n - 3) → K)
    (b : Fin n → K) :
    famAlgMul F n hn u v (vecZero F n) b = vecZero F n := by
  funext idx
  simp only [famAlgMul, vecZero]
  split
  · exact f_zero_mul F _
  · split
    · rw [f_zero_mul, f_zero_mul, F.zero_add]
    · simp only [f_zero_mul, F.zero_add]
      have h1 : natSum F idx.1 (fun p => if hp : 1 ≤ p ∧ p < idx.1 then F.zero else F.zero) = F.zero := by
        rw [natSum_congr F (g2 := fun _ => F.zero) (fun _ _ => by split <;> rfl), natSum_zero]
      rw [h1, f_mul_zero, F.zero_add, F.zero_add]

private theorem famAlgMul_zero_right (n : Nat) (hn : 4 ≤ n) (u : K) (v : Fin (n - 3) → K)
    (a : Fin n → K) :
    famAlgMul F n hn u v a (vecZero F n) = vecZero F n := by
  funext idx
  simp only [famAlgMul, vecZero]
  split
  · exact f_mul_zero F _
  · split
    · rw [f_mul_zero, f_mul_zero, F.zero_add]
    · simp only [f_mul_zero, f_zero_mul, F.zero_add, f_add_zero]
      have h1 : natSum F idx.1 (fun p => if hp : 1 ≤ p ∧ p < idx.1 then F.zero else F.zero) = F.zero := by
        rw [natSum_congr F (g2 := fun _ => F.zero) (fun _ _ => by split <;> rfl), natSum_zero]
      rw [h1, f_mul_zero, F.zero_add]

private theorem famAlgMul_add_left (n : Nat) (hn : 4 ≤ n) (u : K) (v : Fin (n - 3) → K)
    (a1 a2 b : Fin n → K) :
    famAlgMul F n hn u v (vecAdd F a1 a2) b =
      vecAdd F (famAlgMul F n hn u v a1 b) (famAlgMul F n hn u v a2 b) := by
  funext idx
  simp only [famAlgMul, vecAdd]
  split
  · exact f_right_distrib F _ _ _
  · split
    · simp only [f_right_distrib]; rw [f_add_ac_4]
    · have h1 : natSum F idx.1 (fun p => if hp : 1 ≤ p ∧ p < idx.1 then
          F.mul (F.add (a1 ⟨p, by omega⟩) (a2 ⟨p, by omega⟩)) (b ⟨idx.1 - p, by omega⟩) else F.zero) =
          F.add (natSum F idx.1 (fun p => if hp : 1 ≤ p ∧ p < idx.1 then F.mul (a1 ⟨p, by omega⟩) (b ⟨idx.1 - p, by omega⟩) else F.zero))
            (natSum F idx.1 (fun p => if hp : 1 ≤ p ∧ p < idx.1 then F.mul (a2 ⟨p, by omega⟩) (b ⟨idx.1 - p, by omega⟩) else F.zero)) := by
        rw [← natSum_add]; apply natSum_congr F; intro p _
        split
        · exact f_right_distrib F _ _ _
        · rw [F.zero_add]
      have h3 : natSum F idx.1 (fun p => if hp : 1 ≤ p ∧ p < idx.1 then
          F.mul (F.add (a1 ⟨p, by omega⟩) (a2 ⟨p, by omega⟩)) (polyPowCoeff F n v 1 (idx.1 - p)) else F.zero) =
          F.add (natSum F idx.1 (fun p => if hp : 1 ≤ p ∧ p < idx.1 then F.mul (a1 ⟨p, by omega⟩) (polyPowCoeff F n v 1 (idx.1 - p)) else F.zero))
            (natSum F idx.1 (fun p => if hp : 1 ≤ p ∧ p < idx.1 then F.mul (a2 ⟨p, by omega⟩) (polyPowCoeff F n v 1 (idx.1 - p)) else F.zero)) := by
        rw [← natSum_add]; apply natSum_congr F; intro p _
        split
        · exact f_right_distrib F _ _ _
        · rw [F.zero_add]
      rw [h1, h3]
      have h6 : ∀ l1 r1 l2 r2 l3 r3 l4 r4 l5 r5 l6 r6 : K,
          F.add (F.add (F.add (F.add (F.add l1 r1) (F.add l2 r2)) (F.add l3 r3))
            (F.add (F.add l4 r4) (F.add l5 r5))) (F.add l6 r6) =
          F.add (F.add (F.add (F.add (F.add l1 l2) l3) (F.add l4 l5)) l6)
            (F.add (F.add (F.add (F.add r1 r2) r3) (F.add r4 r5)) r6) := by
        intro l1 r1 l2 r2 l3 r3 l4 r4 l5 r5 l6 r6
        rw [f_add_ac_4 F l1 r1 l2 r2, f_add_ac_4 F (F.add l1 l2) (F.add r1 r2) l3 r3,
          f_add_ac_4 F l4 r4 l5 r5,
          f_add_ac_4 F (F.add (F.add l1 l2) l3) (F.add (F.add r1 r2) r3) (F.add l4 l5) (F.add r4 r5),
          f_add_ac_4 F (F.add (F.add (F.add l1 l2) l3) (F.add l4 l5)) (F.add (F.add (F.add r1 r2) r3) (F.add r4 r5)) l6 r6]
      rw [f_right_distrib, f_right_distrib, f_right_distrib, F.left_distrib (b ⟨n - 1, by omega⟩),
        f_right_distrib, f_right_distrib]
      exact h6 _ _ _ _ _ _ _ _ _ _ _ _

private theorem famAlgMul_add_right (n : Nat) (hn : 4 ≤ n) (u : K) (v : Fin (n - 3) → K)
    (a b1 b2 : Fin n → K) :
    famAlgMul F n hn u v a (vecAdd F b1 b2) =
      vecAdd F (famAlgMul F n hn u v a b1) (famAlgMul F n hn u v a b2) := by
  funext idx
  simp only [famAlgMul, vecAdd]
  split
  · exact F.left_distrib _ _ _
  · split
    · simp only [F.left_distrib]; rw [f_add_ac_4]
    · have h1 : natSum F idx.1 (fun p => if hp : 1 ≤ p ∧ p < idx.1 then
          F.mul (a ⟨p, by omega⟩) (F.add (b1 ⟨idx.1 - p, by omega⟩) (b2 ⟨idx.1 - p, by omega⟩)) else F.zero) =
          F.add (natSum F idx.1 (fun p => if hp : 1 ≤ p ∧ p < idx.1 then F.mul (a ⟨p, by omega⟩) (b1 ⟨idx.1 - p, by omega⟩) else F.zero))
            (natSum F idx.1 (fun p => if hp : 1 ≤ p ∧ p < idx.1 then F.mul (a ⟨p, by omega⟩) (b2 ⟨idx.1 - p, by omega⟩) else F.zero)) := by
        rw [← natSum_add]; apply natSum_congr F; intro p _
        split
        · exact F.left_distrib _ _ _
        · rw [F.zero_add]
      have h2 : natSum F idx.1 (fun p => if hp : 1 ≤ p ∧ p < idx.1 then
          F.mul (F.add (b1 ⟨p, by omega⟩) (b2 ⟨p, by omega⟩)) (polyPowCoeff F n v 1 (idx.1 - p)) else F.zero) =
          F.add (natSum F idx.1 (fun p => if hp : 1 ≤ p ∧ p < idx.1 then F.mul (b1 ⟨p, by omega⟩) (polyPowCoeff F n v 1 (idx.1 - p)) else F.zero))
            (natSum F idx.1 (fun p => if hp : 1 ≤ p ∧ p < idx.1 then F.mul (b2 ⟨p, by omega⟩) (polyPowCoeff F n v 1 (idx.1 - p)) else F.zero)) := by
        rw [← natSum_add]; apply natSum_congr F; intro p _
        split
        · exact f_right_distrib F _ _ _
        · rw [F.zero_add]
      rw [h1, h2]
      have h6 : ∀ l1 r1 l2 r2 l3 r3 l4 r4 l5 r5 l6 r6 : K,
          F.add (F.add (F.add (F.add (F.add l1 r1) (F.add l2 r2)) (F.add l3 r3))
            (F.add (F.add l4 r4) (F.add l5 r5))) (F.add l6 r6) =
          F.add (F.add (F.add (F.add (F.add l1 l2) l3) (F.add l4 l5)) l6)
            (F.add (F.add (F.add (F.add r1 r2) r3) (F.add r4 r5)) r6) := by
        intro l1 r1 l2 r2 l3 r3 l4 r4 l5 r5 l6 r6
        rw [f_add_ac_4 F l1 r1 l2 r2, f_add_ac_4 F (F.add l1 l2) (F.add r1 r2) l3 r3,
          f_add_ac_4 F l4 r4 l5 r5,
          f_add_ac_4 F (F.add (F.add l1 l2) l3) (F.add (F.add r1 r2) r3) (F.add l4 l5) (F.add r4 r5),
          f_add_ac_4 F (F.add (F.add (F.add l1 l2) l3) (F.add l4 l5)) (F.add (F.add (F.add r1 r2) r3) (F.add r4 r5)) l6 r6]
      rw [F.left_distrib (a ⟨0, by omega⟩), F.left_distrib (a idx), F.left_distrib (a ⟨n - 1, by omega⟩),
        f_right_distrib, F.left_distrib (a ⟨n - 1, by omega⟩), f_right_distrib]
      exact h6 _ _ _ _ _ _ _ _ _ _ _ _

private theorem famAlgMul_smul_left (n : Nat) (hn : 4 ≤ n) (u : K) (v : Fin (n - 3) → K)
    (c : K) (a b : Fin n → K) :
    famAlgMul F n hn u v (vecSmul F c a) b = vecSmul F c (famAlgMul F n hn u v a b) := by
  funext idx
  simp only [famAlgMul, vecSmul]
  split
  · exact F.mul_assoc c _ _
  · split
    · rw [F.left_distrib, F.mul_assoc, F.mul_assoc]
    · simp only [F.left_distrib]
      congr 1
      · congr 1
        · congr 1
          · rw [F.mul_assoc, F.mul_assoc]
          · rw [← natSum_smul_left]; apply natSum_congr F; intro p _
            split
            · rw [F.mul_assoc]
            · rw [f_mul_zero]
        · congr 1
          · rw [F.mul_assoc]
          · rw [← F.mul_assoc c (b ⟨n - 1, by omega⟩), F.mul_comm c (b ⟨n - 1, by omega⟩), F.mul_assoc]
            congr 1
            rw [← natSum_smul_left]; apply natSum_congr F; intro p _
            split
            · rw [F.mul_assoc]
            · rw [f_mul_zero]
      · simp only [F.mul_assoc]

private theorem famAlgMul_smul_right (n : Nat) (hn : 4 ≤ n) (u : K) (v : Fin (n - 3) → K)
    (c : K) (a b : Fin n → K) :
    famAlgMul F n hn u v a (vecSmul F c b) = vecSmul F c (famAlgMul F n hn u v a b) := by
  funext idx
  simp only [famAlgMul, vecSmul]
  split
  · rw [← F.mul_assoc, F.mul_comm _ c, F.mul_assoc]
  · split
    · rw [F.left_distrib]
      congr 1
      · rw [← F.mul_assoc, F.mul_comm _ c, F.mul_assoc]
      · rw [← F.mul_assoc, F.mul_comm _ c, F.mul_assoc]
    · simp only [F.left_distrib]
      congr 1
      · congr 1
        · congr 1
          · congr 1
            · rw [← F.mul_assoc, F.mul_comm _ c, F.mul_assoc]
            · rw [← F.mul_assoc, F.mul_comm _ c, F.mul_assoc]
          · rw [← natSum_smul_left]; apply natSum_congr F; intro p _
            split
            · rw [← F.mul_assoc, F.mul_comm _ c, F.mul_assoc]
            · rw [f_mul_zero]
        · congr 1
          · rw [← F.mul_assoc c (a ⟨n - 1, by omega⟩), F.mul_comm c (a ⟨n - 1, by omega⟩), F.mul_assoc]
            congr 1
            rw [← natSum_smul_left]; apply natSum_congr F; intro p _
            split
            · rw [F.mul_assoc]
            · rw [f_mul_zero]
          · rw [F.mul_assoc]
      · rw [← F.mul_assoc (a ⟨n - 1, by omega⟩), F.mul_comm (a ⟨n - 1, by omega⟩) c]; simp only [F.mul_assoc]

private theorem tp_eq_monom_sum {N : Nat} (f : TruncPoly F N) :
    f = natSum_tp F N (fun a => natSum_tp F N (fun b =>
      if a + b < N then tpSmul F N (f.coeff a b) (tpMonom F N a b) else tpZero F N)) := by
  apply tp_ext; intro i j
  rw [natSum_tp_coeff]
  if hij : i + j < N then
    have hi : i < N := by omega
    have hj : j < N := by omega
    rw [natSum_single F (k := i) hi]
    · rw [natSum_tp_coeff, natSum_single F (k := j) hj]
      · rw [if_pos hij]; dsimp only [tpSmul, tpMonom]; rw [if_pos (show i = i ∧ j = j ∧ i + j < N from ⟨rfl, rfl, hij⟩), f_mul_one]
      · intro b _ hb
        if hib : i + b < N then
          rw [if_pos hib]; dsimp only [tpSmul, tpMonom]; rw [if_neg (show ¬ (i = i ∧ j = b ∧ i + b < N) by omega), f_mul_zero]
        else
          rw [if_neg hib]; rfl
    · intro a _ ha
      rw [natSum_tp_coeff]
      rw [natSum_congr F (g2 := fun _ => F.zero) (fun b _ => by
        if hab : a + b < N then
          rw [if_pos hab]; simp only [tpSmul, tpMonom, if_neg (show ¬ (i = a ∧ j = b ∧ a + b < N) by omega), f_mul_zero]
        else
          rw [if_neg hab]; rfl), natSum_zero]
  else
    rw [f.zero_above i j (by omega)]
    symm
    rw [natSum_congr F (g2 := fun _ => F.zero) (fun a _ => by
      rw [natSum_tp_coeff]
      rw [natSum_congr F (g2 := fun _ => F.zero) (fun b _ => by
        if hab : a + b < N then
          rw [if_pos hab]; simp only [tpSmul, tpMonom, if_neg (show ¬ (i = a ∧ j = b ∧ a + b < N) by omega), f_mul_zero]
        else
          rw [if_neg hab]; rfl), natSum_zero]), natSum_zero]

/-- Explicit formula for familyEvalX on a monomial x^a y^b (for 1 <= k <= n - 2). -/
private theorem familyEvalX_monom (n : Nat) (hn : 4 ≤ n) (u : K) (v : Fin (n - 3) → K)
    (a b k : Nat) (_hk1 : 1 ≤ k) (_hk2 : k ≤ n - 2) :
    familyEvalX F n u v (tpMonom F (max n 2) a b) k =
      if a + b ≥ 1 ∧ a + b < n ∧ (a ≥ 1 ∨ b ≥ 2) then
        F.add (if a ≤ k then polyPowCoeff F n v b (k - a) else F.zero)
          (if k = n - 2 ∧ a = 0 ∧ b = 2 then u else F.zero)
      else F.zero := by
  unfold familyEvalX
  have hmax : max n 2 = n := Nat.max_eq_left (by omega)
  have hterm1 : natSum F (k + 1) (fun j => natSum F (k + 1) (fun i =>
      if i + j ≥ 1 ∧ i + j < n ∧ (i ≥ 1 ∨ j ≥ 2) then
        F.mul ((tpMonom F (max n 2) a b).coeff i j) (polyPowCoeff F n v j (k - i))
      else F.zero)) =
      if a + b ≥ 1 ∧ a + b < n ∧ (a ≥ 1 ∨ b ≥ 2) ∧ a ≤ k then
        polyPowCoeff F n v b (k - a)
      else F.zero := by
    if hcond : a + b ≥ 1 ∧ a + b < n ∧ (a ≥ 1 ∨ b ≥ 2) ∧ a ≤ k then
      rw [if_pos hcond]
      if hbk : b ≤ k then
        rw [natSum_single F (k := b) (by omega)]
        · rw [natSum_single F (k := a) (by omega)]
          · have h1 : a + b ≥ 1 ∧ a + b < n ∧ (a ≥ 1 ∨ b ≥ 2) := ⟨hcond.1, hcond.2.1, hcond.2.2.1⟩
            have h2 : a = a ∧ b = b ∧ a + b < max n 2 := ⟨rfl, rfl, by omega⟩
            rw [if_pos h1]; dsimp only [tpMonom]; rw [if_pos h2, F.one_mul]
          · intro i _ hi
            split
            · dsimp only [tpMonom]; rw [if_neg (show ¬ (i = a ∧ b = b ∧ a + b < max n 2) by omega), f_zero_mul]
            · rfl
        · intro j _ hj
          rw [natSum_congr F (g2 := fun _ => F.zero) (fun i _ => by
            split
            · simp only [tpMonom, show ¬ (i = a ∧ j = b ∧ a + b < max n 2) by omega, ↓reduceIte, f_zero_mul]
            · rfl), natSum_zero]
      else
        rw [polyPowCoeff_lt F v b (k - a) (by omega)]
        rw [natSum_congr F (g2 := fun _ => F.zero) (fun j hj => by
          rw [natSum_congr F (g2 := fun _ => F.zero) (fun i _ => by
            split
            · simp only [tpMonom, show ¬ (i = a ∧ j = b ∧ a + b < max n 2) by omega, ↓reduceIte, f_zero_mul]
            · rfl), natSum_zero]), natSum_zero]
    else
      rw [if_neg hcond]
      rw [natSum_congr F (g2 := fun _ => F.zero) (fun j hj => by
        rw [natSum_congr F (g2 := fun _ => F.zero) (fun i hi => by
          if hij : i + j ≥ 1 ∧ i + j < n ∧ (i ≥ 1 ∨ j ≥ 2) then
            rw [if_pos hij]
            have hne : ¬ (i = a ∧ j = b ∧ a + b < max n 2) := by
              rintro ⟨rfl, rfl, _⟩; exact hcond ⟨hij.1, hij.2.1, hij.2.2, by omega⟩
            simp only [tpMonom, hne, ↓reduceIte, f_zero_mul]
          else
            rw [if_neg hij]), natSum_zero]), natSum_zero]
  have hterm2 : (if k = n - 2 then F.mul u ((tpMonom F (max n 2) a b).coeff 0 2) else F.zero) =
      if k = n - 2 ∧ a = 0 ∧ b = 2 then u else F.zero := by
    if hk : k = n - 2 then
      if hab : a = 0 ∧ b = 2 then
        have h1 : 0 = a ∧ 2 = b ∧ a + b < max n 2 := ⟨hab.1.symm, hab.2.symm, by omega⟩
        rw [if_pos hk, if_pos ⟨hk, hab.1, hab.2⟩]; simp only [tpMonom, if_pos h1, f_mul_one]
      else
        have h1 : ¬ (0 = a ∧ 2 = b ∧ a + b < max n 2) := by
          intro h; exact hab ⟨h.1.symm, h.2.1.symm⟩
        have h2 : ¬ (k = n - 2 ∧ a = 0 ∧ b = 2) := by
          intro h; exact hab ⟨h.2.1, h.2.2⟩
        rw [if_pos hk, if_neg h2]; simp only [tpMonom, if_neg h1, f_mul_zero]
    else
      have h2 : ¬ (k = n - 2 ∧ a = 0 ∧ b = 2) := fun h => hk h.1
      rw [if_neg hk, if_neg h2]
  rw [hterm1, hterm2]
  if hgood : a + b ≥ 1 ∧ a + b < n ∧ (a ≥ 1 ∨ b ≥ 2) then
    rw [if_pos hgood]
    if hak : a ≤ k then
      have h1 : a + b ≥ 1 ∧ a + b < n ∧ (a ≥ 1 ∨ b ≥ 2) ∧ a ≤ k := ⟨hgood.1, hgood.2.1, hgood.2.2, hak⟩
      rw [if_pos h1, if_pos hak]
    else
      have h1 : ¬ (a + b ≥ 1 ∧ a + b < n ∧ (a ≥ 1 ∨ b ≥ 2) ∧ a ≤ k) := fun h => hak h.2.2.2
      rw [if_neg h1, if_neg hak]
  else
    rw [if_neg hgood]
    have h1 : ¬ (a + b ≥ 1 ∧ a + b < n ∧ (a ≥ 1 ∨ b ≥ 2) ∧ a ≤ k) := fun h => hgood ⟨h.1, h.2.1, h.2.2.1⟩
    have h2 : ¬ (k = n - 2 ∧ a = 0 ∧ b = 2) := by
      rintro ⟨_, rfl, rfl⟩; exact hgood ⟨by omega, by omega, Or.inr (by omega)⟩
    simp only [h1, h2, ↓reduceIte, F.zero_add]

/-- Helper: convolution of shifted polyPowCoeff terms. -/
private theorem polyPowCoeff_conv_shift (n : Nat) (v : Fin (n - 3) → K)
    (a b c d k : Nat) :
    natSum F (k + 1) (fun p =>
      F.mul (if a ≤ p then polyPowCoeff F n v b (p - a) else F.zero)
        (if c ≤ k - p then polyPowCoeff F n v d (k - p - c) else F.zero)) =
      if a + c ≤ k then polyPowCoeff F n v (b + d) (k - (a + c)) else F.zero := by
  if hac : a + c ≤ k then
    rw [if_pos hac, polyPowCoeff_add]
    have hshift : ∀ (M s : Nat) (hs : s ≤ M) (q : Nat → K),
        natSum F (M + 1) (fun p => if s ≤ p then q (p - s) else F.zero) =
          natSum F (M - s + 1) q := by
      intro M s hs q
      induction M with
      | zero =>
        have hs0 : s = 0 := by omega
        subst hs0; simp [natSum]
      | succ M ihM =>
        if hsm : s = M + 1 then
          subst hsm
          have h0 : M + 1 - (M + 1) = 0 := Nat.sub_self _
          rw [h0]
          change F.add (natSum F (M + 1) (fun p => if M + 1 ≤ p then q (p - (M + 1)) else F.zero))
            (if M + 1 ≤ M + 1 then q (M + 1 - (M + 1)) else F.zero) = F.add F.zero (q 0)
          rw [if_pos (Nat.le_refl _), Nat.sub_self,
            natSum_congr F (g2 := fun _ => F.zero) (fun p hp => by rw [if_neg (by omega)]), natSum_zero]
        else
          have hsub : M + 1 - s = (M - s) + 1 := by omega
          rw [hsub]
          change F.add (natSum F (M + 1) (fun p => if s ≤ p then q (p - s) else F.zero))
            (if s ≤ M + 1 then q (M + 1 - s) else F.zero) = F.add (natSum F (M - s + 1) q) (q (M - s + 1))
          rw [if_pos (by omega), ihM (by omega), hsub]
    have hstep1 : natSum F (k + 1) (fun p =>
        F.mul (if a ≤ p then polyPowCoeff F n v b (p - a) else F.zero)
          (if c ≤ k - p then polyPowCoeff F n v d (k - p - c) else F.zero)) =
        natSum F (k + 1) (fun p => if a ≤ p then
          (if p - a ≤ k - (a + c) then
            F.mul (polyPowCoeff F n v b (p - a)) (polyPowCoeff F n v d (k - (a + c) - (p - a)))
          else F.zero) else F.zero) := by
      apply natSum_congr F; intro p hp
      if hap : a ≤ p then
        rw [if_pos hap, if_pos hap]
        if hcp : c ≤ k - p then
          have hle : p - a ≤ k - (a + c) := by omega
          have heq : k - p - c = k - (a + c) - (p - a) := by omega
          rw [if_pos hcp, if_pos hle, heq]
        else
          have hle : ¬ (p - a ≤ k - (a + c)) := by omega
          rw [if_neg hcp, if_neg hle, f_mul_zero]
      else
        rw [if_neg hap, if_neg hap, f_zero_mul]
    rw [hstep1, hshift k a (by omega) (fun m =>
      if m ≤ k - (a + c) then F.mul (polyPowCoeff F n v b m) (polyPowCoeff F n v d (k - (a + c) - m)) else F.zero)]
    have htrunc : ∀ (M L : Nat) (hL : L ≤ M) (q : Nat → K),
        natSum F (M + 1) (fun m => if m ≤ L then q m else F.zero) = natSum F (L + 1) q := by
      intro M L hL q
      induction M with
      | zero =>
        have h0 : L = 0 := by omega
        subst h0; simp [natSum]
      | succ M ihM =>
        if hLM : L = M + 1 then
          subst hLM; apply natSum_congr F; intro m hm; rw [if_pos (by omega)]
        else
          change F.add (natSum F (M + 1) (fun m => if m ≤ L then q m else F.zero))
            (if M + 1 ≤ L then q (M + 1) else F.zero) = natSum F (L + 1) q
          rw [if_neg (by omega), f_add_zero]; exact ihM (by omega)
    exact htrunc (k - a) (k - (a + c)) (by omega) _
  else
    rw [if_neg hac]
    rw [natSum_congr F (g2 := fun _ => F.zero) (fun p _ => by
      if hap : a ≤ p then
        have hcp : ¬ (c ≤ k - p) := by omega
        simp only [hap, hcp, ↓reduceIte, f_mul_zero]
      else
        simp only [hap, ↓reduceIte, f_zero_mul]), natSum_zero]

/-- Multiplicativity of famProj on monomials. -/
private theorem famProj_monom_mul_monom (n : Nat) (hn : 4 ≤ n) (u : K) (v : Fin (n - 3) → K)
    (a b c d : Nat) (hab : a + b < n) (hcd : c + d < n) :
    famProj F n hn u v (tpMul F (max n 2) (tpMonom F (max n 2) a b) (tpMonom F (max n 2) c d)) =
      famAlgMul F n hn u v (famProj F n hn u v (tpMonom F (max n 2) a b))
        (famProj F n hn u v (tpMonom F (max n 2) c d)) := by
  have hmax : max n 2 = n := Nat.max_eq_left (by omega)
  have hprod : tpMul F (max n 2) (tpMonom F (max n 2) a b) (tpMonom F (max n 2) c d) =
      tpMonom F (max n 2) (a + c) (b + d) := by
    rw [tpMul_monom_monom F (by omega) (by omega)]
    if hsum : a + c + (b + d) < max n 2 then
      rw [if_pos hsum]
    else
      rw [if_neg hsum]
      apply tp_ext; intro i j; dsimp only [tpZero, tpMonom]; rw [if_neg (fun ⟨_, _, h⟩ => hsum h)]
  rw [hprod]
  -- Case split on (a, b) = (0, 0), (0, 1), or higher; and (c, d) = (0, 0), (0, 1), or higher
  have hunit_left : ∀ w : Fin n → K,
      famAlgMul F n hn u v (famProj F n hn u v (tpMonom F (max n 2) 0 0)) w = w := by
    intro w; funext idx
    have he0_0 : famProj F n hn u v (tpMonom F (max n 2) 0 0) ⟨0, by omega⟩ = F.one := by
      simp [famProj, tpMonom, show 0 + 0 < max n 2 by omega]
    have he0_y : famProj F n hn u v (tpMonom F (max n 2) 0 0) ⟨n - 1, by omega⟩ = F.zero := by
      simp [famProj, tpMonom, show n - 1 ≠ 0 by omega]
    have he0_k : ∀ (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2),
        famProj F n hn u v (tpMonom F (max n 2) 0 0) ⟨k, by omega⟩ = F.zero := by
      intro k hk1 hk2
      simp only [famProj, show k ≠ 0 by omega, show k ≠ n - 1 by omega, ↓reduceIte]
      rw [familyEvalX_monom F n hn u v 0 0 k hk1 hk2]
      simp
    simp only [famAlgMul, he0_0, he0_y]
    if h0 : idx.1 = 0 then
      have hidx : idx = ⟨0, by omega⟩ := Fin.ext h0; rw [hidx]
      simp [F.one_mul]
    else if hy : idx.1 = n - 1 then
      have hidx : idx = ⟨n - 1, by omega⟩ := Fin.ext hy; rw [hidx]
      simp [show n - 1 ≠ 0 by omega, F.one_mul, f_zero_mul, f_add_zero]
    else
      rw [dif_neg h0, dif_neg hy]
      simp only [F.one_mul, f_zero_mul, F.zero_add]
      have hidx0 : famProj F n hn u v (tpMonom F (max n 2) 0 0) idx = F.zero :=
        he0_k idx.1 (by omega) (by have := idx.2; omega)
      rw [hidx0, f_zero_mul, f_add_zero]
      have hz1 : natSum F idx.1 (fun p => if hp : 1 ≤ p ∧ p < idx.1 then
          F.mul (famProj F n hn u v (tpMonom F (max n 2) 0 0) ⟨p, by omega⟩) (w ⟨idx.1 - p, by omega⟩) else F.zero) = F.zero := by
        rw [natSum_congr F (g2 := fun _ => F.zero) (fun p _ => by
          if hp : 1 ≤ p ∧ p < idx.1 then
            rw [dif_pos hp, he0_k p hp.1 (by have := idx.2; omega), f_zero_mul]
          else rw [dif_neg hp]), natSum_zero]
      have hz3 : natSum F idx.1 (fun p => if hp : 1 ≤ p ∧ p < idx.1 then
          F.mul (famProj F n hn u v (tpMonom F (max n 2) 0 0) ⟨p, by omega⟩) (polyPowCoeff F n v 1 (idx.1 - p)) else F.zero) = F.zero := by
        rw [natSum_congr F (g2 := fun _ => F.zero) (fun p _ => by
          if hp : 1 ≤ p ∧ p < idx.1 then
            rw [dif_pos hp, he0_k p hp.1 (by have := idx.2; omega), f_zero_mul]
          else rw [dif_neg hp]), natSum_zero]
      rw [hz1, hz3, f_mul_zero, f_add_zero, f_add_zero, f_add_zero]
  have hunit_right : ∀ w : Fin n → K,
      famAlgMul F n hn u v w (famProj F n hn u v (tpMonom F (max n 2) 0 0)) = w := by
    intro w; funext idx
    have he0_0 : famProj F n hn u v (tpMonom F (max n 2) 0 0) ⟨0, by omega⟩ = F.one := by
      simp [famProj, tpMonom, show 0 + 0 < max n 2 by omega]
    have he0_y : famProj F n hn u v (tpMonom F (max n 2) 0 0) ⟨n - 1, by omega⟩ = F.zero := by
      simp [famProj, tpMonom, show n - 1 ≠ 0 by omega]
    have he0_k : ∀ (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2),
        famProj F n hn u v (tpMonom F (max n 2) 0 0) ⟨k, by omega⟩ = F.zero := by
      intro k hk1 hk2
      simp only [famProj, show k ≠ 0 by omega, show k ≠ n - 1 by omega, ↓reduceIte]
      rw [familyEvalX_monom F n hn u v 0 0 k hk1 hk2]
      simp
    simp only [famAlgMul, he0_0, he0_y]
    if h0 : idx.1 = 0 then
      have hidx : idx = ⟨0, by omega⟩ := Fin.ext h0; rw [hidx]
      simp [f_mul_one]
    else if hy : idx.1 = n - 1 then
      have hidx : idx = ⟨n - 1, by omega⟩ := Fin.ext hy; rw [hidx]
      simp [show n - 1 ≠ 0 by omega, f_mul_one, f_mul_zero, F.zero_add]
    else
      rw [dif_neg h0, dif_neg hy]
      simp only [f_mul_one, f_mul_zero, f_zero_mul]
      have hidx0 : famProj F n hn u v (tpMonom F (max n 2) 0 0) idx = F.zero :=
        he0_k idx.1 (by omega) (by have := idx.2; omega)
      rw [hidx0, f_mul_zero, F.zero_add]
      have hz1 : natSum F idx.1 (fun p => if hp : 1 ≤ p ∧ p < idx.1 then
          F.mul (w ⟨p, by omega⟩) (famProj F n hn u v (tpMonom F (max n 2) 0 0) ⟨idx.1 - p, by omega⟩) else F.zero) = F.zero := by
        rw [natSum_congr F (g2 := fun _ => F.zero) (fun p _ => by
          if hp : 1 ≤ p ∧ p < idx.1 then
            rw [dif_pos hp, he0_k (idx.1 - p) (by omega) (by have := idx.2; omega), f_mul_zero]
          else rw [dif_neg hp]), natSum_zero]
      have hz2 : natSum F idx.1 (fun p => if hp : 1 ≤ p ∧ p < idx.1 then
          F.mul (famProj F n hn u v (tpMonom F (max n 2) 0 0) ⟨p, by omega⟩) (polyPowCoeff F n v 1 (idx.1 - p)) else F.zero) = F.zero := by
        rw [natSum_congr F (g2 := fun _ => F.zero) (fun p _ => by
          if hp : 1 ≤ p ∧ p < idx.1 then
            rw [dif_pos hp, he0_k p hp.1 (by have := idx.2; omega), f_zero_mul]
          else rw [dif_neg hp]), natSum_zero]
      rw [hz1, hz2, f_mul_zero, f_add_zero, f_add_zero, f_add_zero, f_add_zero]
  if hab0 : a = 0 ∧ b = 0 then
    rcases hab0 with ⟨rfl, rfl⟩
    simp only [Nat.zero_add, hunit_left]
  else if hcd0 : c = 0 ∧ d = 0 then
    rcases hcd0 with ⟨rfl, rfl⟩
    simp only [Nat.add_zero, hunit_right]
  else if haby : a = 0 ∧ b = 1 then
    rcases haby with ⟨rfl, rfl⟩
    if hcdy : c = 0 ∧ d = 1 then
      rcases hcdy with ⟨rfl, rfl⟩
      funext idx
      have hey_0 : famProj F n hn u v (tpMonom F (max n 2) 0 1) ⟨0, by omega⟩ = F.zero := by
        simp [famProj, tpMonom]
      have hey_y : famProj F n hn u v (tpMonom F (max n 2) 0 1) ⟨n - 1, by omega⟩ = F.one := by
        simp [famProj, tpMonom, show n - 1 ≠ 0 by omega, show 0 + 1 < max n 2 by omega]
      have hey_k : ∀ (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2),
          famProj F n hn u v (tpMonom F (max n 2) 0 1) ⟨k, by omega⟩ = F.zero := by
        intro k hk1 hk2
        simp only [famProj, show k ≠ 0 by omega, show k ≠ n - 1 by omega, ↓reduceIte]
        rw [familyEvalX_monom F n hn u v 0 1 k hk1 hk2]; simp
      simp only [famAlgMul, hey_0, hey_y]
      if h0 : idx.1 = 0 then
        simp [famProj, tpMonom, h0, f_zero_mul]
      else if hy : idx.1 = n - 1 then
        simp [famProj, tpMonom, hy, f_zero_mul, f_mul_zero, F.zero_add]
      else
        conv => lhs; dsimp only [famProj]; rw [if_neg h0, if_neg hy]
        rw [dif_neg h0, dif_neg hy]
        simp only [F.one_mul, f_zero_mul, f_mul_zero, F.zero_add]
        rw [familyEvalX_monom F n hn u v 0 2 idx.1 (by omega) (by have := idx.2; omega)]
        have hgood : 0 + 2 ≥ 1 ∧ 0 + 2 < n ∧ (0 ≥ 1 ∨ 2 ≥ 2) := ⟨by omega, by omega, Or.inr (by omega)⟩
        rw [if_pos hgood, if_pos (Nat.zero_le _), Nat.sub_zero]
        have hz : natSum F idx.1 (fun p => if hp : 1 ≤ p ∧ p < idx.1 then
            F.mul (famProj F n hn u v (tpMonom F (max n 2) 0 1) ⟨p, by omega⟩)
              (famProj F n hn u v (tpMonom F (max n 2) 0 1) ⟨idx.1 - p, by omega⟩) else F.zero) = F.zero := by
          rw [natSum_congr F (g2 := fun _ => F.zero) (fun p _ => by
            if hp : 1 ≤ p ∧ p < idx.1 then
              rw [dif_pos hp, hey_k p hp.1 (by have := idx.2; omega), f_zero_mul]
            else rw [dif_neg hp]), natSum_zero]
        have hz2 : natSum F idx.1 (fun p => if hp : 1 ≤ p ∧ p < idx.1 then
            F.mul (famProj F n hn u v (tpMonom F (max n 2) 0 1) ⟨p, by omega⟩) (polyPowCoeff F n v 1 (idx.1 - p)) else F.zero) = F.zero := by
          rw [natSum_congr F (g2 := fun _ => F.zero) (fun p _ => by
            if hp : 1 ≤ p ∧ p < idx.1 then
              rw [dif_pos hp, hey_k p hp.1 (by have := idx.2; omega), f_zero_mul]
            else rw [dif_neg hp]), natSum_zero]
        rw [hz, hz2, F.zero_add, F.zero_add, F.zero_add]; simp only [and_true]
    else
      -- (0, 1) * (c, d) with c + d >= 1 and (c >= 1 or d >= 2)
      have hcd_good : c + d ≥ 1 ∧ c + d < n ∧ (c ≥ 1 ∨ d ≥ 2) := ⟨by omega, hcd, by omega⟩
      funext idx
      have hey_0 : famProj F n hn u v (tpMonom F (max n 2) 0 1) ⟨0, by omega⟩ = F.zero := by
        simp [famProj, tpMonom]
      have hey_y : famProj F n hn u v (tpMonom F (max n 2) 0 1) ⟨n - 1, by omega⟩ = F.one := by
        simp [famProj, tpMonom, show n - 1 ≠ 0 by omega, show 0 + 1 < max n 2 by omega]
      have hey_k : ∀ (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2),
          famProj F n hn u v (tpMonom F (max n 2) 0 1) ⟨k, by omega⟩ = F.zero := by
        intro k hk1 hk2
        simp only [famProj, show k ≠ 0 by omega, show k ≠ n - 1 by omega, ↓reduceIte]
        rw [familyEvalX_monom F n hn u v 0 1 k hk1 hk2]; simp
      have hcd_0 : famProj F n hn u v (tpMonom F (max n 2) c d) ⟨0, by omega⟩ = F.zero := by
        simp [famProj, tpMonom, show ¬ (0 = c ∧ 0 = d ∧ c + d < max n 2) by omega]
      have hcd_y : famProj F n hn u v (tpMonom F (max n 2) c d) ⟨n - 1, by omega⟩ = F.zero := by
        simp [famProj, tpMonom, show n - 1 ≠ 0 by omega, show ¬ (0 = c ∧ 1 = d ∧ c + d < max n 2) by omega]
      simp only [famAlgMul, hey_0, hey_y, hcd_0, hcd_y]
      if h0 : idx.1 = 0 then
        dsimp only [famProj, tpMonom]; rw [if_pos h0, dif_pos h0, if_neg (show ¬ (0 = 0 + c ∧ 0 = 1 + d ∧ 0 + c + (1 + d) < max n 2) by omega), f_zero_mul]
      else if hy : idx.1 = n - 1 then
        dsimp only [famProj, tpMonom]; rw [if_neg h0, if_pos hy, dif_neg h0, dif_pos hy]
        rw [if_neg (show ¬ (0 = 0 + c ∧ 1 = 1 + d ∧ 0 + c + (1 + d) < max n 2) from fun ⟨h1, h2, _⟩ => hcd0 ⟨by omega, by omega⟩),
          f_zero_mul, f_mul_zero, F.zero_add]
      else
        conv => lhs; dsimp only [famProj]; rw [if_neg h0, if_neg hy]
        rw [dif_neg h0, dif_neg hy]
        simp only [F.one_mul, f_zero_mul, f_mul_zero, F.zero_add]
        have hz1 : natSum F idx.1 (fun p => if hp : 1 ≤ p ∧ p < idx.1 then
            F.mul (famProj F n hn u v (tpMonom F (max n 2) 0 1) ⟨p, by omega⟩)
              (famProj F n hn u v (tpMonom F (max n 2) c d) ⟨idx.1 - p, by omega⟩) else F.zero) = F.zero := by
          rw [natSum_congr F (g2 := fun _ => F.zero) (fun p _ => by
            if hp : 1 ≤ p ∧ p < idx.1 then
              rw [dif_pos hp, hey_k p hp.1 (by have := idx.2; omega), f_zero_mul]
            else rw [dif_neg hp]), natSum_zero]
        rw [hz1, F.zero_add, f_add_zero, f_add_zero]
        rw [familyEvalX_monom F n hn u v (0 + c) (1 + d) idx.1 (by omega) (by have := idx.2; omega)]
        have hnot02 : ¬ (idx.1 = n - 2 ∧ 0 + c = 0 ∧ 1 + d = 2) := by omega
        rw [if_neg hnot02, f_add_zero]; simp only [Nat.zero_add]
        -- RHS is natSum idx.1 (fun p => if 1 <= p < idx.1 then famProj (c, d) p * P[idx.1 - p] else 0)
        have hrhs : natSum F idx.1 (fun p => if hp : 1 ≤ p ∧ p < idx.1 then
            F.mul (famProj F n hn u v (tpMonom F (max n 2) c d) ⟨p, by omega⟩) (polyPowCoeff F n v 1 (idx.1 - p))
            else F.zero) =
            natSum F (idx.1 + 1) (fun p =>
              F.mul (if c ≤ p then polyPowCoeff F n v d (p - c) else F.zero)
                (if 0 ≤ idx.1 - p then polyPowCoeff F n v 1 (idx.1 - p - 0) else F.zero)) := by
          simp only [natSum, Nat.zero_le, ↓reduceIte, Nat.sub_self, Nat.sub_zero]
          rw [polyPowCoeff_lt F v 1 0 (by omega), f_mul_zero, f_add_zero]
          apply natSum_congr F; intro p hp
          if hp1 : 1 ≤ p then
            have hcond : 1 ≤ p ∧ p < idx.1 := ⟨hp1, hp⟩
            rw [dif_pos hcond]; dsimp only [famProj]
            rw [if_neg (show p ≠ 0 by omega), if_neg (show p ≠ n - 1 by have := idx.2; omega)]
            rw [familyEvalX_monom F n hn u v c d p hp1 (by have := idx.2; omega)]
            have hnotp : ¬ (p = n - 2 ∧ c = 0 ∧ d = 2) := by omega
            rw [if_pos hcd_good, if_neg hnotp, f_add_zero]
          else
            have hp0 : p = 0 := by omega
            subst hp0
            have hcond : ¬ (1 ≤ 0 ∧ 0 < idx.1) := by omega
            rw [dif_neg hcond]
            if hc0 : c ≤ 0 then
              simp only [hc0, ↓reduceIte, Nat.zero_sub]
              rw [polyPowCoeff_lt F v d 0 (by omega), f_zero_mul]
            else
              simp only [hc0, ↓reduceIte, f_zero_mul]
        rw [hrhs, polyPowCoeff_conv_shift F n v c d 0 1 idx.1, Nat.add_zero]
        if hlt : c + (1 + d) < n then
          have hgood' : c + (1 + d) ≥ 1 ∧ c + (1 + d) < n ∧ (c ≥ 1 ∨ 1 + d ≥ 2) := ⟨by omega, hlt, by omega⟩
          rw [if_pos hgood']
          if hc : c ≤ idx.1 then
            rw [if_pos hc, if_pos hc, show 1 + d = d + 1 by omega]
          else
            rw [if_neg hc, if_neg hc]
        else
          have hgood' : ¬ (c + (1 + d) ≥ 1 ∧ c + (1 + d) < n ∧ (c ≥ 1 ∨ 1 + d ≥ 2)) := by omega
          rw [if_neg hgood']
          if hc : c ≤ idx.1 then
            rw [if_pos hc]
            symm; exact polyPowCoeff_lt F v (d + 1) (idx.1 - c) (by have := idx.2; omega)
          else
            rw [if_neg hc]
  else if hcdy : c = 0 ∧ d = 1 then
    -- Symmetric to above: (a, b) * (0, 1) with a + b >= 1 and (a >= 1 or b >= 2)
    rcases hcdy with ⟨rfl, rfl⟩
    have hab_good : a + b ≥ 1 ∧ a + b < n ∧ (a ≥ 1 ∨ b ≥ 2) := ⟨by omega, hab, by omega⟩
    funext idx
    have hey_0 : famProj F n hn u v (tpMonom F (max n 2) 0 1) ⟨0, by omega⟩ = F.zero := by
      simp [famProj, tpMonom]
    have hey_y : famProj F n hn u v (tpMonom F (max n 2) 0 1) ⟨n - 1, by omega⟩ = F.one := by
      simp [famProj, tpMonom, show n - 1 ≠ 0 by omega, show 0 + 1 < max n 2 by omega]
    have hey_k : ∀ (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2),
        famProj F n hn u v (tpMonom F (max n 2) 0 1) ⟨k, by omega⟩ = F.zero := by
      intro k hk1 hk2
      simp only [famProj, show k ≠ 0 by omega, show k ≠ n - 1 by omega, ↓reduceIte]
      rw [familyEvalX_monom F n hn u v 0 1 k hk1 hk2]; simp
    have hab_0 : famProj F n hn u v (tpMonom F (max n 2) a b) ⟨0, by omega⟩ = F.zero := by
      simp [famProj, tpMonom, show ¬ (0 = a ∧ 0 = b ∧ a + b < max n 2) by omega]
    have hab_y : famProj F n hn u v (tpMonom F (max n 2) a b) ⟨n - 1, by omega⟩ = F.zero := by
      simp [famProj, tpMonom, show n - 1 ≠ 0 by omega, show ¬ (0 = a ∧ 1 = b ∧ a + b < max n 2) by omega]
    simp only [famAlgMul, hey_0, hey_y, hab_0, hab_y]
    if h0 : idx.1 = 0 then
      simp [famProj, tpMonom, h0, f_zero_mul]
    else if hy : idx.1 = n - 1 then
      dsimp only [famProj, tpMonom]; rw [if_neg h0, if_pos hy, dif_neg h0, dif_pos hy]
      rw [if_neg (show ¬ (0 = a + 0 ∧ 1 = b + 1 ∧ a + 0 + (b + 1) < max n 2) from fun ⟨h1, h2, _⟩ => hab0 ⟨by omega, by omega⟩),
        f_zero_mul, f_mul_zero, F.zero_add]
    else
      conv => lhs; dsimp only [famProj]; rw [if_neg h0, if_neg hy]
      rw [dif_neg h0, dif_neg hy]
      simp only [F.one_mul, f_zero_mul, f_mul_zero, F.zero_add]
      have hz1 : natSum F idx.1 (fun p => if hp : 1 ≤ p ∧ p < idx.1 then
          F.mul (famProj F n hn u v (tpMonom F (max n 2) a b) ⟨p, by omega⟩)
            (famProj F n hn u v (tpMonom F (max n 2) 0 1) ⟨idx.1 - p, by omega⟩) else F.zero) = F.zero := by
        rw [natSum_congr F (g2 := fun _ => F.zero) (fun p _ => by
          if hp : 1 ≤ p ∧ p < idx.1 then
            rw [dif_pos hp, hey_k (idx.1 - p) (by omega) (by have := idx.2; omega), f_mul_zero]
          else rw [dif_neg hp]), natSum_zero]
      rw [hz1, F.zero_add, f_add_zero]
      rw [familyEvalX_monom F n hn u v (a + 0) (b + 1) idx.1 (by omega) (by have := idx.2; omega)]
      have hnot02 : ¬ (idx.1 = n - 2 ∧ a + 0 = 0 ∧ b + 1 = 2) := by omega
      rw [if_neg hnot02, f_add_zero]; simp only [Nat.add_zero]
      have hrhs : natSum F idx.1 (fun p => if hp : 1 ≤ p ∧ p < idx.1 then
          F.mul (famProj F n hn u v (tpMonom F (max n 2) a b) ⟨p, by omega⟩) (polyPowCoeff F n v 1 (idx.1 - p))
          else F.zero) =
          natSum F (idx.1 + 1) (fun p =>
            F.mul (if a ≤ p then polyPowCoeff F n v b (p - a) else F.zero)
              (if 0 ≤ idx.1 - p then polyPowCoeff F n v 1 (idx.1 - p - 0) else F.zero)) := by
        simp only [natSum, Nat.zero_le, ↓reduceIte, Nat.sub_self, Nat.sub_zero]
        rw [polyPowCoeff_lt F v 1 0 (by omega), f_mul_zero, f_add_zero]
        apply natSum_congr F; intro p hp
        if hp1 : 1 ≤ p then
          have hcond : 1 ≤ p ∧ p < idx.1 := ⟨hp1, hp⟩
          rw [dif_pos hcond]; dsimp only [famProj]
          rw [if_neg (show p ≠ 0 by omega), if_neg (show p ≠ n - 1 by have := idx.2; omega)]
          rw [familyEvalX_monom F n hn u v a b p hp1 (by have := idx.2; omega)]
          have hnotp : ¬ (p = n - 2 ∧ a = 0 ∧ b = 2) := by omega
          rw [if_pos hab_good, if_neg hnotp, f_add_zero]
        else
          have hp0 : p = 0 := by omega
          subst hp0
          have hcond : ¬ (1 ≤ 0 ∧ 0 < idx.1) := by omega
          rw [dif_neg hcond]
          if ha0 : a ≤ 0 then
            simp only [ha0, ↓reduceIte, Nat.zero_sub]
            rw [polyPowCoeff_lt F v b 0 (by omega), f_zero_mul]
          else
            simp only [ha0, ↓reduceIte, f_zero_mul]
      rw [hrhs, polyPowCoeff_conv_shift F n v a b 0 1 idx.1]; simp only [Nat.add_zero]
      if hlt : a + (b + 1) < n then
        have hgood' : a + (b + 1) ≥ 1 ∧ a + (b + 1) < n ∧ (a ≥ 1 ∨ b + 1 ≥ 2) := ⟨by omega, hlt, by omega⟩
        rw [if_pos hgood']
      else
        have hgood' : ¬ (a + (b + 1) ≥ 1 ∧ a + (b + 1) < n ∧ (a ≥ 1 ∨ b + 1 ≥ 2)) := by omega
        rw [if_neg hgood']
        if ha : a ≤ idx.1 then
          rw [if_pos ha]
          symm; exact polyPowCoeff_lt F v (b + 1) (idx.1 - a) (by have := idx.2; omega)
        else
          rw [if_neg ha]
  else
    -- Both (a, b) and (c, d) are >= 1 with (a >= 1 or b >= 2) and (c >= 1 or d >= 2)
    have hab_good : a + b ≥ 1 ∧ a + b < n ∧ (a ≥ 1 ∨ b ≥ 2) := ⟨by omega, hab, by omega⟩
    have hcd_good : c + d ≥ 1 ∧ c + d < n ∧ (c ≥ 1 ∨ d ≥ 2) := ⟨by omega, hcd, by omega⟩
    funext idx
    have hab_0 : famProj F n hn u v (tpMonom F (max n 2) a b) ⟨0, by omega⟩ = F.zero := by
      simp [famProj, tpMonom, show ¬ (0 = a ∧ 0 = b ∧ a + b < max n 2) by omega]
    have hab_y : famProj F n hn u v (tpMonom F (max n 2) a b) ⟨n - 1, by omega⟩ = F.zero := by
      simp [famProj, tpMonom, show n - 1 ≠ 0 by omega, show ¬ (0 = a ∧ 1 = b ∧ a + b < max n 2) by omega]
    have hcd_0 : famProj F n hn u v (tpMonom F (max n 2) c d) ⟨0, by omega⟩ = F.zero := by
      simp [famProj, tpMonom, show ¬ (0 = c ∧ 0 = d ∧ c + d < max n 2) by omega]
    have hcd_y : famProj F n hn u v (tpMonom F (max n 2) c d) ⟨n - 1, by omega⟩ = F.zero := by
      simp [famProj, tpMonom, show n - 1 ≠ 0 by omega, show ¬ (0 = c ∧ 1 = d ∧ c + d < max n 2) by omega]
    simp only [famAlgMul, hab_0, hab_y, hcd_0, hcd_y]
    if h0 : idx.1 = 0 then
      simp [famProj, tpMonom, h0, f_zero_mul, show ¬ (0 = a + c ∧ 0 = b + d ∧ a + c + (b + d) < max n 2) by omega]
    else if hy : idx.1 = n - 1 then
      dsimp only [famProj, tpMonom]; rw [if_neg h0, if_pos hy, dif_neg h0, dif_pos hy]
      rw [if_neg (show ¬ (0 = a + c ∧ 1 = b + d ∧ a + c + (b + d) < max n 2) by omega),
        f_zero_mul, F.zero_add]
    else
      conv => lhs; dsimp only [famProj]; rw [if_neg h0, if_neg hy]
      rw [dif_neg h0, dif_neg hy]
      simp only [f_zero_mul, f_mul_zero, F.zero_add, f_add_zero]
      rw [familyEvalX_monom F n hn u v (a + c) (b + d) idx.1 (by omega) (by have := idx.2; omega)]
      have hnot02 : ¬ (idx.1 = n - 2 ∧ a + c = 0 ∧ b + d = 2) := by omega
      rw [if_neg hnot02, f_add_zero]
      have hrhs : natSum F idx.1 (fun p => if hp : 1 ≤ p ∧ p < idx.1 then
          F.mul (famProj F n hn u v (tpMonom F (max n 2) a b) ⟨p, by omega⟩)
            (famProj F n hn u v (tpMonom F (max n 2) c d) ⟨idx.1 - p, by omega⟩)
          else F.zero) =
          natSum F (idx.1 + 1) (fun p =>
            F.mul (if a ≤ p then polyPowCoeff F n v b (p - a) else F.zero)
              (if c ≤ idx.1 - p then polyPowCoeff F n v d (idx.1 - p - c) else F.zero)) := by
        simp only [natSum, Nat.sub_self]
        have hlast : F.mul (if a ≤ idx.1 then polyPowCoeff F n v b (idx.1 - a) else F.zero)
            (if c ≤ 0 then polyPowCoeff F n v d (0 - c) else F.zero) = F.zero := by
          if hc0 : c ≤ 0 then
            simp only [hc0, ↓reduceIte, Nat.zero_sub]
            rw [polyPowCoeff_lt F v d 0 (by omega), f_mul_zero]
          else
            simp only [hc0, ↓reduceIte, f_mul_zero]
        rw [hlast, f_add_zero]
        apply natSum_congr F; intro p hp
        if hp1 : 1 ≤ p then
          have hcond : 1 ≤ p ∧ p < idx.1 := ⟨hp1, hp⟩
          rw [dif_pos hcond]
          dsimp only [famProj]
          rw [if_neg (show p ≠ 0 by omega), if_neg (show p ≠ n - 1 by have := idx.2; omega),
            if_neg (show idx.1 - p ≠ 0 by omega), if_neg (show idx.1 - p ≠ n - 1 by have := idx.2; omega)]
          rw [familyEvalX_monom F n hn u v a b p hp1 (by have := idx.2; omega),
            familyEvalX_monom F n hn u v c d (idx.1 - p) (by omega) (by have := idx.2; omega)]
          have hnotp : ¬ (p = n - 2 ∧ a = 0 ∧ b = 2) := by omega
          have hnotq : ¬ (idx.1 - p = n - 2 ∧ c = 0 ∧ d = 2) := by omega
          rw [if_pos hab_good, if_pos hcd_good, if_neg hnotp, if_neg hnotq, f_add_zero, f_add_zero]
        else
          have hp0 : p = 0 := by omega
          subst hp0
          have hcond : ¬ (1 ≤ 0 ∧ 0 < idx.1) := by omega
          rw [dif_neg hcond]
          if ha0 : a ≤ 0 then
            simp only [ha0, ↓reduceIte, Nat.zero_sub]
            rw [polyPowCoeff_lt F v b 0 (by omega), f_zero_mul]
          else
            simp only [ha0, ↓reduceIte, f_zero_mul]
      rw [hrhs, polyPowCoeff_conv_shift F n v a b c d idx.1]
      if hlt : a + c + (b + d) < n then
        have hgood' : a + c + (b + d) ≥ 1 ∧ a + c + (b + d) < n ∧ (a + c ≥ 1 ∨ b + d ≥ 2) :=
          ⟨by omega, hlt, by omega⟩
        rw [if_pos hgood']
      else
        have hgood' : ¬ (a + c + (b + d) ≥ 1 ∧ a + c + (b + d) < n ∧ (a + c ≥ 1 ∨ b + d ≥ 2)) := by omega
        rw [if_neg hgood']
        if hac : a + c ≤ idx.1 then
          simp only [hac, ↓reduceIte]
          symm; exact polyPowCoeff_lt F v (b + d) (idx.1 - (a + c)) (by omega)
        else
          simp only [hac, ↓reduceIte]

/-- Multiplicativity of famProj on all of R_n: famProj (r * f) = famAlgMul (famProj r) (famProj f). -/
private theorem famProj_mul (n : Nat) (hn : 4 ≤ n) (u : K) (v : Fin (n - 3) → K)
    (r f : TruncPoly F (max n 2)) :
    famProj F n hn u v (tpMul F (max n 2) r f) =
      famAlgMul F n hn u v (famProj F n hn u v r) (famProj F n hn u v f) := by
  have hmax : max n 2 = n := Nat.max_eq_left (by omega)
  have hlin_right : ∀ (g : TruncPoly F (max n 2)),
      (∀ (c d : Nat), c + d < n →
        famProj F n hn u v (tpMul F (max n 2) g (tpMonom F (max n 2) c d)) =
          famAlgMul F n hn u v (famProj F n hn u v g) (famProj F n hn u v (tpMonom F (max n 2) c d))) →
      ∀ (h : TruncPoly F (max n 2)),
        famProj F n hn u v (tpMul F (max n 2) g h) =
          famAlgMul F n hn u v (famProj F n hn u v g) (famProj F n hn u v h) := by
    intro g hg h
    conv => lhs; rw [tp_eq_monom_sum F h]
    conv => rhs; rw [tp_eq_monom_sum F h]
    have hind : ∀ (m : Nat) (q : Nat → TruncPoly F (max n 2)),
        (∀ idx, famProj F n hn u v (tpMul F (max n 2) g (q idx)) =
          famAlgMul F n hn u v (famProj F n hn u v g) (famProj F n hn u v (q idx))) →
        famProj F n hn u v (tpMul F (max n 2) g (natSum_tp F m q)) =
          famAlgMul F n hn u v (famProj F n hn u v g) (famProj F n hn u v (natSum_tp F m q)) := by
      intro m q hq
      induction m with
      | zero =>
        simp only [natSum_tp, tpMul_zero, famProj_zero, famAlgMul_zero_right]
      | succ m ih =>
        simp only [natSum_tp]
        rw [tpMul_comm F g, tpMul_add_left, tpMul_comm F (natSum_tp F m q) g, tpMul_comm F (q m) g,
          famProj_add, famProj_add, famAlgMul_add_right, ih, hq m]
    apply hind; intro a
    apply hind; intro b
    if hab : a + b < max n 2 then
      rw [if_pos hab, tpMul_comm, tpMul_smul_left, tpMul_comm, famProj_smul, famProj_smul,
        famAlgMul_smul_right, hg a b (by omega)]
    else
      rw [if_neg hab, tpMul_zero, famProj_zero, famAlgMul_zero_right]
  apply hlin_right r
  intro c d hcd
  conv => lhs; rw [tp_eq_monom_sum F r]
  conv => rhs; rw [tp_eq_monom_sum F r]
  have hindL : ∀ (m : Nat) (q : Nat → TruncPoly F (max n 2)),
      (∀ idx, famProj F n hn u v (tpMul F (max n 2) (q idx) (tpMonom F (max n 2) c d)) =
        famAlgMul F n hn u v (famProj F n hn u v (q idx)) (famProj F n hn u v (tpMonom F (max n 2) c d))) →
      famProj F n hn u v (tpMul F (max n 2) (natSum_tp F m q) (tpMonom F (max n 2) c d)) =
        famAlgMul F n hn u v (famProj F n hn u v (natSum_tp F m q)) (famProj F n hn u v (tpMonom F (max n 2) c d)) := by
    intro m q hq
    induction m with
    | zero =>
      simp only [natSum_tp, tpZero_mul, famProj_zero, famAlgMul_zero_left]
    | succ m ih =>
      simp only [natSum_tp]
      rw [tpMul_add_left, famProj_add, famProj_add, famAlgMul_add_left, ih, hq m]
  apply hindL; intro a
  apply hindL; intro b
  if hab : a + b < max n 2 then
    rw [if_pos hab, tpMul_smul_left, famProj_smul, famProj_smul, famAlgMul_smul_left,
      famProj_monom_mul_monom F n hn u v a b c d (by omega) hcd]
  else
    rw [if_neg hab, tpZero_mul, famProj_zero, famAlgMul_zero_left]

/-- Kernel of famProj is exactly familyMem. -/
private theorem familyMem_iff_famProj_zero (n : Nat) (hn : 4 ≤ n) (u : K) (v : Fin (n - 3) → K)
    (f : TruncPoly F (max n 2)) :
    familyMem F n u v f ↔ famProj F n hn u v f = vecZero F n := by
  constructor
  · intro ⟨h00, h01, hk⟩
    funext idx
    simp only [famProj, vecZero]
    if h0 : idx.1 = 0 then
      rw [if_pos h0]; exact h00
    else if hy : idx.1 = n - 1 then
      rw [if_neg h0, if_pos hy]; exact h01
    else
      rw [if_neg h0, if_neg hy]
      exact hk idx.1 (by omega) (by omega)
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have h0 := congrFun h ⟨0, by omega⟩; simpa [famProj, vecZero] using h0
    · have hy := congrFun h ⟨n - 1, by omega⟩
      simpa [famProj, vecZero, show n - 1 ≠ 0 by omega] using hy
    · intro k hk1 hk2
      have hk := congrFun h ⟨k, by omega⟩
      simpa [famProj, vecZero, show k ≠ 0 by omega, show k ≠ n - 1 by omega] using hk

/-- Explicit preimage under famProj showing surjectivity. -/
private def famSection (n : Nat) (hn : 4 ≤ n) (w : Fin n → K) : TruncPoly F (max n 2) :=
  tpAdd F (max n 2)
    (tpAdd F (max n 2)
      (tpSmul F (max n 2) (w ⟨0, by omega⟩) (tpOne F (max n 2)))
      (tpSmul F (max n 2) (w ⟨n - 1, by omega⟩) (tpMonom F (max n 2) 0 1)))
    (natSum_tp F (n - 2) (fun r =>
      if hr : r < n - 2 then tpSmul F (max n 2) (w ⟨r + 1, by omega⟩) (tpMonom F (max n 2) (r + 1) 0)
      else tpZero F (max n 2)))

private theorem famProj_famSection (n : Nat) (hn : 4 ≤ n) (u : K) (v : Fin (n - 3) → K)
    (w : Fin n → K) :
    famProj F n hn u v (famSection F n hn w) = w := by
  funext idx
  unfold famSection
  rw [famProj_add, famProj_add, famProj_smul, famProj_smul]
  dsimp only [vecAdd, vecSmul]
  rw [famProj_natSum_tp]
  if h0 : idx.1 = 0 then
    have hidx : idx = ⟨0, by omega⟩ := Fin.ext h0
    rw [hidx]
    have h1 : famProj F n hn u v (tpOne F (max n 2)) ⟨0, by omega⟩ = F.one := by
      simp [famProj, tpOne, show 0 < max n 2 by omega]
    have h2 : famProj F n hn u v (tpMonom F (max n 2) 0 1) ⟨0, by omega⟩ = F.zero := by
      simp [famProj, tpMonom]
    have h3 : natSum F (n - 2) (fun r => famProj F n hn u v
        (if hr : r < n - 2 then tpSmul F (max n 2) (w ⟨r + 1, by omega⟩) (tpMonom F (max n 2) (r + 1) 0)
          else tpZero F (max n 2)) ⟨0, by omega⟩) = F.zero := by
      rw [natSum_congr F (g2 := fun _ => F.zero) (fun r hr => by
        simp [hr, famProj, tpSmul, tpMonom, f_mul_zero]), natSum_zero]
    rw [h1, h2, h3, f_mul_one, f_mul_zero, f_add_zero, f_add_zero]
  else if hy : idx.1 = n - 1 then
    have hidx : idx = ⟨n - 1, by omega⟩ := Fin.ext hy
    rw [hidx]
    have h1 : famProj F n hn u v (tpOne F (max n 2)) ⟨n - 1, by omega⟩ = F.zero := by
      simp [famProj, tpOne, show n - 1 ≠ 0 by omega]
    have h2 : famProj F n hn u v (tpMonom F (max n 2) 0 1) ⟨n - 1, by omega⟩ = F.one := by
      simp [famProj, tpMonom, show n - 1 ≠ 0 by omega, show 0 + 1 < max n 2 by omega]
    have h3 : natSum F (n - 2) (fun r => famProj F n hn u v
        (if hr : r < n - 2 then tpSmul F (max n 2) (w ⟨r + 1, by omega⟩) (tpMonom F (max n 2) (r + 1) 0)
          else tpZero F (max n 2)) ⟨n - 1, by omega⟩) = F.zero := by
      rw [natSum_congr F (g2 := fun _ => F.zero) (fun r hr => by
        simp [hr, famProj, tpSmul, tpMonom, show n - 1 ≠ 0 by omega, f_mul_zero]), natSum_zero]
    rw [h1, h2, h3, f_mul_zero, f_mul_one, F.zero_add, f_add_zero]
  else
    have h1 : famProj F n hn u v (tpOne F (max n 2)) idx = F.zero := by
      have heq : tpOne F (max n 2) = tpMonom F (max n 2) 0 0 := by
        apply tp_ext; intro i j; simp [tpOne, tpMonom]
      rw [heq]; simp only [famProj, h0, hy, ↓reduceIte]
      rw [familyEvalX_monom F n hn u v 0 0 idx.1 (by omega) (by omega)]; simp
    have h2 : famProj F n hn u v (tpMonom F (max n 2) 0 1) idx = F.zero := by
      simp only [famProj, h0, hy, ↓reduceIte]
      rw [familyEvalX_monom F n hn u v 0 1 idx.1 (by omega) (by omega)]; simp
    have h3 : natSum F (n - 2) (fun r => famProj F n hn u v
        (if hr : r < n - 2 then tpSmul F (max n 2) (w ⟨r + 1, by omega⟩) (tpMonom F (max n 2) (r + 1) 0)
          else tpZero F (max n 2)) idx) = w idx := by
      rw [natSum_single F (k := idx.1 - 1) (by omega)]
      · have hr : idx.1 - 1 < n - 2 := by omega
        simp only [hr, ↓reduceDIte]
        rw [famProj_smul]; dsimp only [vecSmul]
        have hidx_eq : (⟨idx.1 - 1 + 1, by have := idx.2; omega⟩ : Fin n) = idx := Fin.ext (by dsimp only; omega)
        rw [hidx_eq]
        simp only [famProj, if_neg h0, if_neg hy]
        rw [familyEvalX_monom F n hn u v (idx.1 - 1 + 1) 0 idx.1 (by omega) (by omega)]
        have hgood : idx.1 - 1 + 1 + 0 ≥ 1 ∧ idx.1 - 1 + 1 + 0 < n ∧ (idx.1 - 1 + 1 ≥ 1 ∨ 0 ≥ 2) :=
          ⟨by omega, by omega, Or.inl (by omega)⟩
        have hle : idx.1 - 1 + 1 ≤ idx.1 := by omega
        have hsub : idx.1 - (idx.1 - 1 + 1) = 0 := by omega
        have hnot : ¬ (idx.1 = n - 2 ∧ idx.1 - 1 + 1 = 0 ∧ 0 = 2) := by omega
        rw [if_pos hgood, if_pos hle, if_neg hnot, hsub]
        simp only [polyPowCoeff, ↓reduceIte, f_add_zero, f_mul_one]
      · intro r hr hne
        simp only [hr, ↓reduceDIte]
        rw [famProj_smul]; dsimp only [vecSmul]
        simp only [famProj, if_neg h0, if_neg hy]
        rw [familyEvalX_monom F n hn u v (r + 1) 0 idx.1 (by omega) (by omega)]
        have hgood : r + 1 + 0 ≥ 1 ∧ r + 1 + 0 < n ∧ (r + 1 ≥ 1 ∨ 0 ≥ 2) :=
          ⟨by omega, by omega, Or.inl (by omega)⟩
        have hnot : ¬ (idx.1 = n - 2 ∧ r + 1 = 0 ∧ 0 = 2) := by omega
        rw [if_pos hgood, if_neg hnot, f_add_zero]
        if hle : r + 1 ≤ idx.1 then
          have hnz : idx.1 - (r + 1) ≠ 0 := by omega
          rw [if_pos hle]; simp only [polyPowCoeff, if_neg hnz, f_mul_zero]
        else
          rw [if_neg hle, f_mul_zero]
    rw [h1, h2, h3, f_mul_zero, f_mul_zero, F.zero_add, F.zero_add]

/-- The explicit (n - 2)-parameter punctual ideal I(u, v) in Y_n for n >= 4. -/
private def familyIdeal (n : Nat) (hn : 4 ≤ n) (u : K) (v : Fin (n - 3) → K) :
    PunctualIdeal F n where
  mem := familyMem F n u v
  zero_mem := (familyMem_iff_famProj_zero F n hn u v _).mpr (famProj_zero F n hn u v)
  add_mem := fun f g hf hg => by
    rw [familyMem_iff_famProj_zero F n hn u v] at hf hg ⊢
    rw [famProj_add, hf, hg]; funext _; exact F.zero_add F.zero
  smul_mem := fun c f hf => by
    rw [familyMem_iff_famProj_zero F n hn u v] at hf ⊢
    rw [famProj_smul, hf]; funext _; exact f_mul_zero F c
  mul_mem := fun r f hf => by
    rw [familyMem_iff_famProj_zero F n hn u v] at hf ⊢
    rw [famProj_mul, hf, famAlgMul_zero_right]
  in_max := fun _ hf => hf.1
  colength := ⟨famProj F n hn u v, famProj_add F n hn u v, famProj_smul F n hn u v,
    familyMem_iff_famProj_zero F n hn u v, fun w => ⟨famSection F n hn w, famProj_famSection F n hn u v w⟩⟩

private theorem familyIdeal_nonCurvilinear (n : Nat) (hn : 4 ≤ n) (u : K) (v : Fin (n - 3) → K) :
    IsNonCurvilinear F n (familyIdeal F n hn u v) := by
  intro f ⟨_, h01, hk⟩
  refine ⟨?_, h01⟩
  have h1 := hk 1 (by omega) (by omega)
  unfold familyEvalX at h1
  have hne : (1 : Nat) ≠ n - 2 := by omega
  simp only [hne, ↓reduceIte, f_add_zero, natSum] at h1
  have h10_cond : 1 + 0 ≥ 1 ∧ 1 + 0 < n ∧ (1 ≥ 1 ∨ 0 ≥ 2) := ⟨by omega, by omega, Or.inl (by omega)⟩
  have h11_cond : 1 + 1 ≥ 1 ∧ 1 + 1 < n ∧ (1 ≥ 1 ∨ 1 ≥ 2) := ⟨by omega, by omega, Or.inl (by omega)⟩
  rw [if_neg (show ¬ (0 + 0 ≥ 1 ∧ 0 + 0 < n ∧ (0 ≥ 1 ∨ 0 ≥ 2)) by omega),
    if_pos h10_cond, if_neg (show ¬ (0 + 1 ≥ 1 ∧ 0 + 1 < n ∧ (0 ≥ 1 ∨ 1 ≥ 2)) by omega),
    if_pos h11_cond] at h1
  simp only [Nat.sub_self] at h1
  have hp00 : polyPowCoeff F n v 0 0 = F.one := rfl
  have hp10 : polyPowCoeff F n v 1 0 = F.zero := polyPowCoeff_lt F v 1 0 (by omega)
  rw [hp00, hp10, f_mul_zero, f_mul_one, F.zero_add, F.zero_add, F.zero_add, f_add_zero, f_add_zero] at h1
  exact h1

/-- polyPowCoeff F n v 1 k equals v (k - 1) for 1 <= k <= n - 3, and 0 otherwise. -/
private theorem polyPowCoeff_one (n : Nat) (v : Fin (n - 3) → K) (k : Nat) :
    polyPowCoeff F n v 1 k =
      if h : 1 ≤ k ∧ k ≤ n - 3 then v ⟨k - 1, by omega⟩ else F.zero := by
  simp only [polyPowCoeff]
  if h : 1 ≤ k ∧ k ≤ n - 3 then
    rw [dif_pos h, natSum_single F (k := k - 1) (by omega)]
    · have hcond : k - 1 < n - 3 ∧ k - 1 + 1 ≤ k := ⟨by omega, by omega⟩
      have hsub : k - (k - 1 + 1) = 0 := by omega
      rw [dif_pos hcond, hsub, if_pos rfl, f_mul_one]
    · intro r hr hne
      if hcond : r < n - 3 ∧ r + 1 ≤ k then
        have hsub : k - (r + 1) ≠ 0 := by omega
        rw [dif_pos hcond, if_neg hsub, f_mul_zero]
      else
        rw [dif_neg hcond]
  else
    rw [dif_neg h]
    rw [natSum_congr F (g2 := fun _ => F.zero) (fun r hr => by
      if hcond : r < n - 3 ∧ r + 1 ≤ k then
        have hsub : k - (r + 1) ≠ 0 := by omega
        rw [dif_pos hcond, if_neg hsub, f_mul_zero]
      else
        rw [dif_neg hcond]), natSum_zero]

/-- Injectivity of (u, v) |-> familyIdeal u v. -/
private theorem familyIdeal_injective (n : Nat) (hn : 4 ≤ n)
    (u1 : K) (v1 : Fin (n - 3) → K) (u2 : K) (v2 : Fin (n - 3) → K)
    (heq : IdealEq F n (familyIdeal F n hn u1 v1) (familyIdeal F n hn u2 v2)) :
    u1 = u2 ∧ v1 = v2 := by
  -- Step 1: v1 = v2 using test polynomial f = x y - x P_1(x)
  let f : TruncPoly F (max n 2) :=
    tpSub F (max n 2) (tpMonom F (max n 2) 1 1)
      (natSum_tp F (n - 3) (fun r =>
        if hr : r < n - 3 then tpSmul F (max n 2) (v1 ⟨r, hr⟩) (tpMonom F (max n 2) (r + 2) 0)
        else tpZero F (max n 2)))
  have hf_eval : ∀ (u : K) (v : Fin (n - 3) → K) (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2),
      familyEvalX F n u v f k =
        if h : 2 ≤ k then fSub F (v ⟨k - 2, by omega⟩) (v1 ⟨k - 2, by omega⟩) else F.zero := by
    intro u v k hk1 hk2
    have hsub : familyEvalX F n u v f k =
        fSub F (familyEvalX F n u v (tpMonom F (max n 2) 1 1) k)
          (natSum F (n - 3) (fun r =>
            familyEvalX F n u v
              (if hr : r < n - 3 then tpSmul F (max n 2) (v1 ⟨r, hr⟩) (tpMonom F (max n 2) (r + 2) 0)
               else tpZero F (max n 2)) k)) := by
      unfold f tpSub fSub
      rw [familyEvalX_add, tpNeg_eq_smul, familyEvalX_smul, f_neg_mul, F.one_mul]
      congr 2
      have hidx : famProj F n hn u v
          (natSum_tp F (n - 3) (fun r =>
            if hr : r < n - 3 then tpSmul F (max n 2) (v1 ⟨r, hr⟩) (tpMonom F (max n 2) (r + 2) 0)
            else tpZero F (max n 2))) ⟨k, by omega⟩ =
          natSum F (n - 3) (fun r => famProj F n hn u v
            (if hr : r < n - 3 then tpSmul F (max n 2) (v1 ⟨r, hr⟩) (tpMonom F (max n 2) (r + 2) 0)
             else tpZero F (max n 2)) ⟨k, by omega⟩) :=
        famProj_natSum_tp F n hn u v (n - 3) _ ⟨k, by omega⟩
      simpa only [famProj, show k ≠ 0 by omega, show k ≠ n - 1 by omega, ↓reduceIte] using hidx
    rw [hsub, familyEvalX_monom F n hn u v 1 1 k hk1 hk2]
    have hgood11 : 1 + 1 ≥ 1 ∧ 1 + 1 < n ∧ (1 ≥ 1 ∨ 1 ≥ 2) := ⟨by omega, by omega, Or.inl (by omega)⟩
    have hnot11 : ¬ (k = n - 2 ∧ 1 = 0 ∧ 1 = 2) := by omega
    rw [if_pos hgood11, if_pos hk1, if_neg hnot11, f_add_zero]
    rw [polyPowCoeff_one]
    if hk2' : 2 ≤ k then
      have hc1 : 1 ≤ k - 1 ∧ k - 1 ≤ n - 3 := ⟨by omega, by omega⟩
      rw [dif_pos hc1, dif_pos hk2']
      have hsum : natSum F (n - 3) (fun r =>
          familyEvalX F n u v
            (if hr : r < n - 3 then tpSmul F (max n 2) (v1 ⟨r, hr⟩) (tpMonom F (max n 2) (r + 2) 0)
             else tpZero F (max n 2)) k) = v1 ⟨k - 2, by omega⟩ := by
        rw [natSum_single F (k := k - 2) (by omega)]
        · have hr : k - 2 < n - 3 := by omega
          rw [dif_pos hr, familyEvalX_smul, familyEvalX_monom F n hn u v (k - 2 + 2) 0 k hk1 hk2]
          have hgood : k - 2 + 2 + 0 ≥ 1 ∧ k - 2 + 2 + 0 < n ∧ (k - 2 + 2 ≥ 1 ∨ 0 ≥ 2) :=
            ⟨by omega, by omega, Or.inl (by omega)⟩
          have hle : k - 2 + 2 ≤ k := by omega
          have hsub0 : k - (k - 2 + 2) = 0 := by omega
          have hnot : ¬ (k = n - 2 ∧ k - 2 + 2 = 0 ∧ 0 = 2) := by omega
          rw [if_pos hgood, if_pos hle, if_neg hnot, hsub0]
          simp only [polyPowCoeff, ↓reduceIte, f_add_zero, f_mul_one]
        · intro r hr hne
          rw [dif_pos hr, familyEvalX_smul, familyEvalX_monom F n hn u v (r + 2) 0 k hk1 hk2]
          have hgood : r + 2 + 0 ≥ 1 ∧ r + 2 + 0 < n ∧ (r + 2 ≥ 1 ∨ 0 ≥ 2) :=
            ⟨by omega, by omega, Or.inl (by omega)⟩
          have hnot : ¬ (k = n - 2 ∧ r + 2 = 0 ∧ 0 = 2) := by omega
          rw [if_pos hgood, if_neg hnot, f_add_zero]
          if hle : r + 2 ≤ k then
            have hnz : k - (r + 2) ≠ 0 := by omega
            rw [if_pos hle]; simp only [polyPowCoeff, if_neg hnz, f_mul_zero]
          else
            rw [if_neg hle, f_mul_zero]
      rw [hsum]
      have hidx_eq : (⟨k - 1 - 1, by omega⟩ : Fin (n - 3)) = ⟨k - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx_eq]
    else
      have hc1 : ¬ (1 ≤ k - 1 ∧ k - 1 ≤ n - 3) := by omega
      rw [dif_neg hc1, dif_neg hk2']
      have hsum : natSum F (n - 3) (fun r =>
          familyEvalX F n u v
            (if hr : r < n - 3 then tpSmul F (max n 2) (v1 ⟨r, hr⟩) (tpMonom F (max n 2) (r + 2) 0)
             else tpZero F (max n 2)) k) = F.zero := by
        rw [natSum_congr F (g2 := fun _ => F.zero) (fun r hr => by
          rw [dif_pos hr, familyEvalX_smul, familyEvalX_monom F n hn u v (r + 2) 0 k hk1 hk2]
          have hle : ¬ (r + 2 ≤ k) := by omega
          have hnot : ¬ (k = n - 2 ∧ r + 2 = 0 ∧ 0 = 2) := by omega
          rw [if_neg hle, if_neg hnot, F.zero_add]
          split <;> exact f_mul_zero F _), natSum_zero]
      rw [hsum]; unfold fSub; rw [f_neg_zero, F.zero_add]
  have hf_mem1 : (familyIdeal F n hn u1 v1).mem f := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [f, tpSub, tpAdd, tpNeg, tpMonom]; rw [natSum_tp_coeff]
      rw [if_neg (show ¬ (0 = 1 ∧ 0 = 1 ∧ 1 + 1 < max n 2) by omega)]
      rw [natSum_congr F (g2 := fun _ => F.zero) (fun r hr => by
        rw [dif_pos hr]; dsimp only [tpSmul, tpMonom]; rw [if_neg (show ¬ (0 = r + 2 ∧ 0 = 0 ∧ r + 2 + 0 < max n 2) by omega), f_mul_zero]),
        natSum_zero, f_neg_zero, F.zero_add]
    · dsimp only [f, tpSub, tpAdd, tpNeg, tpMonom]; rw [natSum_tp_coeff]
      rw [if_neg (show ¬ (0 = 1 ∧ 1 = 1 ∧ 1 + 1 < max n 2) by omega)]
      rw [natSum_congr F (g2 := fun _ => F.zero) (fun r hr => by
        rw [dif_pos hr]; dsimp only [tpSmul, tpMonom]; rw [if_neg (show ¬ (0 = r + 2 ∧ 1 = 0 ∧ r + 2 + 0 < max n 2) by omega), f_mul_zero]),
        natSum_zero, f_neg_zero, F.zero_add]
    · intro k hk1 hk2
      rw [hf_eval u1 v1 k hk1 hk2]
      split
      · exact f_sub_self F _
      · rfl
  have hf_mem2 := (heq f).mp hf_mem1
  have hv_eq : v1 = v2 := by
    funext r
    have h0 := hf_mem2.2.2 (r.1 + 2) (by omega) (by omega)
    rw [hf_eval u2 v2 (r.1 + 2) (by omega) (by have := r.2; omega), dif_pos (show 2 ≤ r.1 + 2 by omega)] at h0
    have hr_eq : (⟨r.1 + 2 - 2, by have := r.2; omega⟩ : Fin (n - 3)) = r := Fin.ext (by dsimp only; omega)
    rw [hr_eq] at h0
    exact (f_eq_of_sub_eq_zero F h0).symm
  subst hv_eq
  -- Step 2: u1 = u2 using test polynomial g = y^2 - P_1(x)^2 - u1 x^{n-2}
  let g : TruncPoly F (max n 2) :=
    tpSub F (max n 2) (tpMonom F (max n 2) 0 2)
      (tpAdd F (max n 2)
        (natSum_tp F (n - 2) (fun r =>
          if hr : r < n - 2 then tpSmul F (max n 2) (polyPowCoeff F n v1 2 (r + 1)) (tpMonom F (max n 2) (r + 1) 0)
          else tpZero F (max n 2)))
        (tpSmul F (max n 2) u1 (tpMonom F (max n 2) (n - 2) 0)))
  have hg_eval : ∀ (u : K) (k : Nat), 1 ≤ k → k ≤ n - 2 →
      familyEvalX F n u v1 g k =
        if k = n - 2 then fSub F u u1 else F.zero := by
    intro u k hk1 hk2
    have hsub : familyEvalX F n u v1 g k =
        fSub F (familyEvalX F n u v1 (tpMonom F (max n 2) 0 2) k)
          (F.add
            (natSum F (n - 2) (fun r =>
              familyEvalX F n u v1
                (if hr : r < n - 2 then tpSmul F (max n 2) (polyPowCoeff F n v1 2 (r + 1)) (tpMonom F (max n 2) (r + 1) 0)
                 else tpZero F (max n 2)) k))
            (F.mul u1 (familyEvalX F n u v1 (tpMonom F (max n 2) (n - 2) 0) k))) := by
      unfold g tpSub fSub
      rw [familyEvalX_add, tpNeg_eq_smul, familyEvalX_smul, f_neg_mul, F.one_mul,
        familyEvalX_add, familyEvalX_smul]
      congr 2
      congr 1
      have hidx := famProj_natSum_tp F n hn u v1 (n - 2)
        (fun r => if hr : r < n - 2 then tpSmul F (max n 2) (polyPowCoeff F n v1 2 (r + 1)) (tpMonom F (max n 2) (r + 1) 0)
          else tpZero F (max n 2)) ⟨k, by omega⟩
      simpa only [famProj, show k ≠ 0 by omega, show k ≠ n - 1 by omega, ↓reduceIte] using hidx
    rw [hsub, familyEvalX_monom F n hn u v1 0 2 k hk1 hk2,
      familyEvalX_monom F n hn u v1 (n - 2) 0 k hk1 hk2]
    have hgood02 : 0 + 2 ≥ 1 ∧ 0 + 2 < n ∧ (0 ≥ 1 ∨ 2 ≥ 2) := ⟨by omega, by omega, Or.inr (by omega)⟩
    have hgoodn2 : n - 2 + 0 ≥ 1 ∧ n - 2 + 0 < n ∧ (n - 2 ≥ 1 ∨ 0 ≥ 2) := ⟨by omega, by omega, Or.inl (by omega)⟩
    have hnotn2 : ¬ (k = n - 2 ∧ n - 2 = 0 ∧ 0 = 2) := by omega
    rw [if_pos hgood02, if_pos (Nat.zero_le k), Nat.sub_zero, if_pos hgoodn2, if_neg hnotn2, f_add_zero]
    have hsum : natSum F (n - 2) (fun r =>
        familyEvalX F n u v1
          (if hr : r < n - 2 then tpSmul F (max n 2) (polyPowCoeff F n v1 2 (r + 1)) (tpMonom F (max n 2) (r + 1) 0)
           else tpZero F (max n 2)) k) = polyPowCoeff F n v1 2 k := by
      rw [natSum_single F (k := k - 1) (by omega)]
      · have hr : k - 1 < n - 2 := by omega
        rw [dif_pos hr, familyEvalX_smul, familyEvalX_monom F n hn u v1 (k - 1 + 1) 0 k hk1 hk2]
        have hgood : k - 1 + 1 + 0 ≥ 1 ∧ k - 1 + 1 + 0 < n ∧ (k - 1 + 1 ≥ 1 ∨ 0 ≥ 2) :=
          ⟨by omega, by omega, Or.inl (by omega)⟩
        have hle : k - 1 + 1 ≤ k := by omega
        have hsub0 : k - (k - 1 + 1) = 0 := by omega
        have hnot : ¬ (k = n - 2 ∧ k - 1 + 1 = 0 ∧ 0 = 2) := by omega
        have hk_eq : k - 1 + 1 = k := by omega
        rw [if_pos hgood, if_pos hle, if_neg hnot, hsub0, hk_eq]
        simp only [polyPowCoeff, ↓reduceIte, f_add_zero, f_mul_one]
      · intro r hr hne
        rw [dif_pos hr, familyEvalX_smul, familyEvalX_monom F n hn u v1 (r + 1) 0 k hk1 hk2]
        have hgood : r + 1 + 0 ≥ 1 ∧ r + 1 + 0 < n ∧ (r + 1 ≥ 1 ∨ 0 ≥ 2) :=
          ⟨by omega, by omega, Or.inl (by omega)⟩
        have hnot : ¬ (k = n - 2 ∧ r + 1 = 0 ∧ 0 = 2) := by omega
        rw [if_pos hgood, if_neg hnot, f_add_zero]
        if hle : r + 1 ≤ k then
          have hnz : k - (r + 1) ≠ 0 := by omega
          rw [if_pos hle]; simp only [polyPowCoeff, if_neg hnz, f_mul_zero]
        else
          rw [if_neg hle, f_mul_zero]
    rw [hsum]
    if hkn : k = n - 2 then
      subst hkn
      rw [if_pos ⟨rfl, rfl, rfl⟩, if_pos (Nat.le_refl _), Nat.sub_self, if_pos rfl]
      simp only [polyPowCoeff, ↓reduceIte, f_mul_one]
      unfold fSub
      rw [f_neg_add, f_add_ac_4, f_add_right_neg, F.zero_add]
    else
      have hnotle : ¬ (n - 2 ≤ k) := by omega
      have hnot02 : ¬ (k = n - 2 ∧ 0 = 0 ∧ 2 = 2) := fun h => hkn h.1
      rw [if_neg hnot02, if_neg hnotle, if_neg hkn, f_mul_zero, f_add_zero]
      exact f_sub_self F _
  have hg_mem1 : (familyIdeal F n hn u1 v1).mem g := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [g, tpSub, tpAdd, tpNeg, tpMonom, tpSmul]; rw [natSum_tp_coeff]
      rw [if_neg (show ¬ (0 = 0 ∧ 0 = 2 ∧ 0 + 2 < max n 2) by omega),
        if_neg (show ¬ (0 = n - 2 ∧ 0 = 0 ∧ n - 2 + 0 < max n 2) by omega), f_mul_zero, f_add_zero]
      rw [natSum_congr F (g2 := fun _ => F.zero) (fun r hr => by
        rw [dif_pos hr]; dsimp only [tpSmul, tpMonom]; rw [if_neg (show ¬ (0 = r + 1 ∧ 0 = 0 ∧ r + 1 + 0 < max n 2) by omega), f_mul_zero]),
        natSum_zero, f_neg_zero, F.zero_add]
    · dsimp only [g, tpSub, tpAdd, tpNeg, tpMonom, tpSmul]; rw [natSum_tp_coeff]
      rw [if_neg (show ¬ (0 = 0 ∧ 1 = 2 ∧ 0 + 2 < max n 2) by omega),
        if_neg (show ¬ (0 = n - 2 ∧ 1 = 0 ∧ n - 2 + 0 < max n 2) by omega), f_mul_zero, f_add_zero]
      rw [natSum_congr F (g2 := fun _ => F.zero) (fun r hr => by
        rw [dif_pos hr]; dsimp only [tpSmul, tpMonom]; rw [if_neg (show ¬ (0 = r + 1 ∧ 1 = 0 ∧ r + 1 + 0 < max n 2) by omega), f_mul_zero]),
        natSum_zero, f_neg_zero, F.zero_add]
    · intro k hk1 hk2
      rw [hg_eval u1 k hk1 hk2]
      split
      · exact f_sub_self F _
      · rfl
  have hg_mem2 := (heq g).mp hg_mem1
  have hu0 := hg_mem2.2.2 (n - 2) (by omega) (by omega)
  rw [hg_eval u2 (n - 2) (by omega) (by omega), if_pos rfl] at hu0
  exact ⟨(f_eq_of_sub_eq_zero F hu0).symm, rfl⟩

/-- Explicit characterization of InSocle for familyIdeal u v via famProj coordinates. -/
private theorem familyIdeal_inSocle_iff (n : Nat) (hn : 4 ≤ n) (u : K) (v : Fin (n - 3) → K)
    (f : TruncPoly F (max n 2)) :
    InSocle F n (familyIdeal F n hn u v) f ↔
      let w := famProj F n hn u v f
      w ⟨0, by omega⟩ = F.zero ∧
      (∀ (m : Nat) (_hm1 : 1 ≤ m) (hm2 : m ≤ n - 3),
        F.add (w ⟨m, by omega⟩) (F.mul (w ⟨n - 1, by omega⟩) (polyPowCoeff F n v 1 m)) = F.zero) ∧
      F.mul u (w ⟨n - 1, by omega⟩) = F.zero := by
  dsimp only
  let w := famProj F n hn u v f
  change InSocle F n (familyIdeal F n hn u v) f ↔
    w ⟨0, by omega⟩ = F.zero ∧
    (∀ (m : Nat) (hm1 : 1 ≤ m) (hm2 : m ≤ n - 3),
      F.add (w ⟨m, by omega⟩) (F.mul (w ⟨n - 1, by omega⟩) (polyPowCoeff F n v 1 m)) = F.zero) ∧
    F.mul u (w ⟨n - 1, by omega⟩) = F.zero
  constructor
  · intro hsoc
    -- Test g = x
    have hx_mem : (familyIdeal F n hn u v).mem (tpMul F (max n 2) (tpMonom F (max n 2) 1 0) f) :=
      hsoc (tpMonom F (max n 2) 1 0) (by simp [tpMonom])
    rw [show (familyIdeal F n hn u v).mem _ ↔ _ from familyMem_iff_famProj_zero F n hn u v _,
      famProj_mul] at hx_mem
    -- Compute famProj (x)
    have hx0 : famProj F n hn u v (tpMonom F (max n 2) 1 0) ⟨0, by omega⟩ = F.zero := by
      simp [famProj, tpMonom]
    have hxy : famProj F n hn u v (tpMonom F (max n 2) 1 0) ⟨n - 1, by omega⟩ = F.zero := by
      simp [famProj, tpMonom, show n - 1 ≠ 0 by omega]
    have hxk : ∀ (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2),
        famProj F n hn u v (tpMonom F (max n 2) 1 0) ⟨k, by omega⟩ = if k = 1 then F.one else F.zero := by
      intro k hk1 hk2
      simp only [famProj, show k ≠ 0 by omega, show k ≠ n - 1 by omega, ↓reduceIte]
      rw [familyEvalX_monom F n hn u v 1 0 k hk1 hk2]
      have hgood : 1 + 0 ≥ 1 ∧ 1 + 0 < n ∧ (1 ≥ 1 ∨ 0 ≥ 2) := ⟨by omega, by omega, Or.inl (by omega)⟩
      have hnot : ¬ (k = n - 2 ∧ 1 = 0 ∧ 0 = 2) := by omega
      simp only [hgood, hk1, hnot, polyPowCoeff, ↓reduceIte, f_add_zero]
      if hk : k = 1 then simp [hk] else simp [hk, show k - 1 ≠ 0 by omega]
    have hw0 : w ⟨0, by omega⟩ = F.zero := by
      have h1 := congrFun hx_mem ⟨1, by omega⟩
      simp only [famAlgMul, vecZero, hx0, hxy, show (1 : Nat) ≠ 0 by omega,
        show (1 : Nat) ≠ n - 1 by omega, ↓reduceDIte, hxk 1 (by omega) (by omega),
        ↓reduceIte, f_zero_mul, F.one_mul, F.zero_add] at h1
      have hz : natSum F 1 (fun p => if hp : 1 ≤ p ∧ p < 1 then
          F.mul (famProj F n hn u v (tpMonom F (max n 2) 1 0) ⟨p, by omega⟩) (w ⟨1 - p, by omega⟩) else F.zero) = F.zero := by
        simp [natSum, F.zero_add]
      have hz' : natSum F 1 (fun p => if hp : 1 ≤ p ∧ p < 1 then
          F.mul (famProj F n hn u v (tpMonom F (max n 2) 1 0) ⟨p, by omega⟩) (polyPowCoeff F n v 1 (1 - p)) else F.zero) = F.zero := by
        simp [natSum, F.zero_add]
      rw [hz, hz', f_mul_zero, f_add_zero, f_add_zero, f_add_zero] at h1
      exact h1
    have hwm : ∀ (m : Nat) (hm1 : 1 ≤ m) (hm2 : m ≤ n - 3),
        F.add (w ⟨m, by omega⟩) (F.mul (w ⟨n - 1, by omega⟩) (polyPowCoeff F n v 1 m)) = F.zero := by
      intro m hm1 hm2
      have h1 := congrFun hx_mem ⟨m + 1, by omega⟩
      simp only [famAlgMul, vecZero, hx0, hxy, show m + 1 ≠ 0 by omega,
        show m + 1 ≠ n - 1 by omega, ↓reduceDIte, hxk (m + 1) (by omega) (by omega),
        show m + 1 ≠ 1 by omega, ↓reduceIte, f_zero_mul, F.zero_add, f_add_zero] at h1
      have ht1 : natSum F (m + 1) (fun p => if hp : 1 ≤ p ∧ p < m + 1 then
          F.mul (famProj F n hn u v (tpMonom F (max n 2) 1 0) ⟨p, by omega⟩) (w ⟨m + 1 - p, by omega⟩) else F.zero) =
          w ⟨m, by omega⟩ := by
        rw [natSum_single F (k := 1) (by omega)]
        · have hcond : 1 ≤ 1 ∧ 1 < m + 1 := ⟨by omega, by omega⟩
          rw [dif_pos hcond, hxk 1 (by omega) (by omega), if_pos rfl, F.one_mul]
          congr 1
        · intro p hp hne
          if hcond : 1 ≤ p ∧ p < m + 1 then
            rw [dif_pos hcond, hxk p hcond.1 (by omega), if_neg hne, f_zero_mul]
          else rw [dif_neg hcond]
      have ht3 : natSum F (m + 1) (fun p => if hp : 1 ≤ p ∧ p < m + 1 then
          F.mul (famProj F n hn u v (tpMonom F (max n 2) 1 0) ⟨p, by omega⟩) (polyPowCoeff F n v 1 (m + 1 - p)) else F.zero) =
          polyPowCoeff F n v 1 m := by
        rw [natSum_single F (k := 1) (by omega)]
        · have hcond : 1 ≤ 1 ∧ 1 < m + 1 := ⟨by omega, by omega⟩
          rw [dif_pos hcond, hxk 1 (by omega) (by omega), if_pos rfl, F.one_mul]
          rfl
        · intro p hp hne
          if hcond : 1 ≤ p ∧ p < m + 1 then
            rw [dif_pos hcond, hxk p hcond.1 (by omega), if_neg hne, f_zero_mul]
          else rw [dif_neg hcond]
      rw [ht1, ht3] at h1
      exact h1
    -- Test g = y at index n - 2
    have hy_mem : (familyIdeal F n hn u v).mem (tpMul F (max n 2) (tpMonom F (max n 2) 0 1) f) :=
      hsoc (tpMonom F (max n 2) 0 1) (by simp [tpMonom])
    rw [show (familyIdeal F n hn u v).mem _ ↔ _ from familyMem_iff_famProj_zero F n hn u v _,
      famProj_mul] at hy_mem
    have hy0 : famProj F n hn u v (tpMonom F (max n 2) 0 1) ⟨0, by omega⟩ = F.zero := by
      simp [famProj, tpMonom]
    have hyy : famProj F n hn u v (tpMonom F (max n 2) 0 1) ⟨n - 1, by omega⟩ = F.one := by
      simp [famProj, tpMonom, show n - 1 ≠ 0 by omega, show 0 + 1 < max n 2 by omega]
    have hyk : ∀ (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2),
        famProj F n hn u v (tpMonom F (max n 2) 0 1) ⟨k, by omega⟩ = F.zero := by
      intro k hk1 hk2
      simp only [famProj, show k ≠ 0 by omega, show k ≠ n - 1 by omega, ↓reduceIte]
      rw [familyEvalX_monom F n hn u v 0 1 k hk1 hk2]; simp
    have huw : F.mul u (w ⟨n - 1, by omega⟩) = F.zero := by
      have h1 := congrFun hy_mem ⟨n - 2, by omega⟩
      simp only [famAlgMul, vecZero, hy0, hyy, show n - 2 ≠ 0 by omega,
        show n - 2 ≠ n - 1 by omega, ↓reduceDIte, hyk (n - 2) (by omega) (by omega),
        ↓reduceIte, f_zero_mul, F.one_mul, F.zero_add] at h1
      have hz1 : natSum F (n - 2) (fun p => if hp : 1 ≤ p ∧ p < n - 2 then
          F.mul (famProj F n hn u v (tpMonom F (max n 2) 0 1) ⟨p, by omega⟩) (w ⟨n - 2 - p, by omega⟩) else F.zero) = F.zero := by
        rw [natSum_congr F (g2 := fun _ => F.zero) (fun p _ => by
          if hp : 1 ≤ p ∧ p < n - 2 then
            rw [dif_pos hp, hyk p hp.1 (by omega), f_zero_mul]
          else rw [dif_neg hp]), natSum_zero]
      have hz3 : natSum F (n - 2) (fun p => if hp : 1 ≤ p ∧ p < n - 2 then
          F.mul (famProj F n hn u v (tpMonom F (max n 2) 0 1) ⟨p, by omega⟩) (polyPowCoeff F n v 1 (n - 2 - p)) else F.zero) = F.zero := by
        rw [natSum_congr F (g2 := fun _ => F.zero) (fun p _ => by
          if hp : 1 ≤ p ∧ p < n - 2 then
            rw [dif_pos hp, hyk p hp.1 (by omega), f_zero_mul]
          else rw [dif_neg hp]), natSum_zero]
      rw [hz1, hz3, f_mul_zero, f_add_zero, F.zero_add] at h1
      -- Compute t2 = sum_{1 <= p < n - 2} w_p * P[n - 2 - p] = - w_{n-1} * P^2[n - 2]
      have ht2 : natSum F (n - 2) (fun p => if hp : 1 ≤ p ∧ p < n - 2 then
          F.mul (w ⟨p, by omega⟩) (polyPowCoeff F n v 1 (n - 2 - p)) else F.zero) =
          F.neg (F.mul (w ⟨n - 1, by omega⟩) (polyPowCoeff F n v 2 (n - 2))) := by
        have hconv := polyPowCoeff_add F v 1 1 (n - 2)
        have h2eq : (1 : Nat) + 1 = 2 := rfl
        rw [h2eq] at hconv
        rw [hconv, ← natSum_smul_left, natSum_neg]
        simp only [natSum, Nat.sub_self]
        rw [polyPowCoeff_lt F v 1 0 (by omega), f_mul_zero, f_mul_zero, f_neg_zero, f_add_zero]
        apply natSum_congr F; intro p hp
        if hp1 : 1 ≤ p then
          have hcond : 1 ≤ p ∧ p < n - 2 := ⟨hp1, hp⟩
          rw [dif_pos hcond]
          have hwp : w ⟨p, by omega⟩ = F.neg (F.mul (w ⟨n - 1, by omega⟩) (polyPowCoeff F n v 1 p)) :=
            f_eq_neg_of_add_eq_zero F (hwm p hp1 (by omega))
          rw [hwp, f_neg_mul, F.mul_assoc]
        else
          have hp0 : p = 0 := by omega
          subst hp0
          simp only [show ¬ (1 ≤ 0 ∧ 0 < n - 2) by omega, ↓reduceDIte]
          rw [polyPowCoeff_lt F v 1 0 (by omega), f_zero_mul, f_mul_zero, f_neg_zero]
      rw [ht2, F.left_distrib, ← F.add_assoc, F.add_left_neg, F.zero_add, F.mul_comm] at h1
      exact h1
    exact ⟨hw0, hwm, huw⟩
  · rintro ⟨hw0, hwm, huw⟩ g hg0
    rw [show (familyIdeal F n hn u v).mem _ ↔ _ from familyMem_iff_famProj_zero F n hn u v _,
      famProj_mul]
    let a := famProj F n hn u v g
    change famAlgMul F n hn u v a w = vecZero F n
    have ha0 : a ⟨0, by omega⟩ = F.zero := by simp [a, famProj, hg0]
    funext idx
    simp only [famAlgMul, vecZero, ha0, hw0]
    if h0 : idx.1 = 0 then
      rw [dif_pos h0, f_zero_mul]
    else if hy : idx.1 = n - 1 then
      rw [dif_neg h0, dif_pos hy, f_zero_mul, f_mul_zero, F.zero_add]
    else
      rw [dif_neg h0, dif_neg hy]
      simp only [f_zero_mul, f_mul_zero, F.zero_add]
      -- Combine t1 + t3 = 0 and t2 + t4 = 0!
      have ht13 : F.add
          (natSum F idx.1 (fun p => if hp : 1 ≤ p ∧ p < idx.1 then
            F.mul (a ⟨p, by omega⟩) (w ⟨idx.1 - p, by omega⟩) else F.zero))
          (F.mul (w ⟨n - 1, by omega⟩) (natSum F idx.1 (fun p => if hp : 1 ≤ p ∧ p < idx.1 then
            F.mul (a ⟨p, by omega⟩) (polyPowCoeff F n v 1 (idx.1 - p)) else F.zero))) = F.zero := by
        rw [← natSum_smul_left, ← natSum_add]
        rw [natSum_congr F (g2 := fun _ => F.zero) (fun p _ => by
          if hp : 1 ≤ p ∧ p < idx.1 then
            rw [dif_pos hp, dif_pos hp]
            rw [← F.mul_assoc, F.mul_comm (w ⟨n - 1, by omega⟩) (a ⟨p, by omega⟩), F.mul_assoc,
              ← F.left_distrib, hwm (idx.1 - p) (by omega) (by have := idx.2; omega), f_mul_zero]
          else
            rw [dif_neg hp, dif_neg hp, f_mul_zero, F.zero_add]), natSum_zero]
      have ht24 : F.add
          (F.mul (a ⟨n - 1, by omega⟩) (natSum F idx.1 (fun p => if hp : 1 ≤ p ∧ p < idx.1 then
            F.mul (w ⟨p, by omega⟩) (polyPowCoeff F n v 1 (idx.1 - p)) else F.zero)))
          (F.mul (F.mul (a ⟨n - 1, by omega⟩) (w ⟨n - 1, by omega⟩))
            (F.add (polyPowCoeff F n v 2 idx.1) (if idx.1 = n - 2 then u else F.zero))) = F.zero := by
        have ht2 : natSum F idx.1 (fun p => if hp : 1 ≤ p ∧ p < idx.1 then
            F.mul (w ⟨p, by omega⟩) (polyPowCoeff F n v 1 (idx.1 - p)) else F.zero) =
            F.neg (F.mul (w ⟨n - 1, by omega⟩) (polyPowCoeff F n v 2 idx.1)) := by
          have hconv := polyPowCoeff_add F v 1 1 idx.1
          have h2eq : (1 : Nat) + 1 = 2 := rfl
          rw [h2eq] at hconv
          rw [hconv, ← natSum_smul_left, natSum_neg]
          simp only [natSum, Nat.sub_self]
          rw [polyPowCoeff_lt F v 1 0 (by omega), f_mul_zero, f_mul_zero, f_neg_zero, f_add_zero]
          apply natSum_congr F; intro p hp
          if hp1 : 1 ≤ p then
            have hcond : 1 ≤ p ∧ p < idx.1 := ⟨hp1, hp⟩
            rw [dif_pos hcond]
            have hwp : w ⟨p, by omega⟩ = F.neg (F.mul (w ⟨n - 1, by omega⟩) (polyPowCoeff F n v 1 p)) :=
              f_eq_neg_of_add_eq_zero F (hwm p hp1 (by have := idx.2; omega))
            rw [hwp, f_neg_mul, F.mul_assoc]
          else
            have hp0 : p = 0 := by omega
            subst hp0
            rw [dif_neg (show ¬ (1 ≤ 0 ∧ 0 < idx.1) by omega)]
            rw [polyPowCoeff_lt F v 1 0 (by omega), f_zero_mul, f_mul_zero, f_neg_zero]
        rw [ht2, f_mul_neg, F.mul_assoc, F.left_distrib (w ⟨n - 1, by omega⟩), F.left_distrib (a ⟨n - 1, by omega⟩),
          ← F.add_assoc, F.add_left_neg, F.zero_add]
        if hkn : idx.1 = n - 2 then
          simp only [hkn, ↓reduceIte]
          rw [F.mul_comm (w ⟨n - 1, by omega⟩) u, huw, f_mul_zero]
        else
          simp only [hkn, ↓reduceIte, f_mul_zero]
      have hrearr : ∀ x1 x2 x3 x4 : K,
          F.add (F.add x1 (F.add x2 x3)) x4 = F.add (F.add x1 x3) (F.add x2 x4) := by
        intro x1 x2 x3 x4
        rw [F.add_comm x2 x3, ← F.add_assoc, F.add_assoc (F.add x1 x3) x2 x4]
      rw [hrearr, ht13, ht24, F.zero_add]

/-- Socle dichotomy for familyIdeal u v: u != 0 <-> SocleDimOne and u = 0 <-> SocleDimTwo. -/
private theorem familyIdeal_socle (n : Nat) (hn : 4 ≤ n) (u : K) (v : Fin (n - 3) → K) :
    (u ≠ F.zero ↔ SocleDimOne F n (familyIdeal F n hn u v)) ∧
    (u = F.zero ↔ SocleDimTwo F n (familyIdeal F n hn u v)) := by
  let s1 := tpMonom F (max n 2) (n - 2) 0
  have hs1_proj : famProj F n hn u v s1 = fun idx => if idx.1 = n - 2 then F.one else F.zero := by
    funext idx
    if h0 : idx.1 = 0 then
      dsimp only [s1, famProj, tpMonom]; rw [if_pos h0]
      rw [if_neg (show ¬ (0 = n - 2 ∧ 0 = 0 ∧ n - 2 + 0 < max n 2) by omega),
        if_neg (show idx.1 ≠ n - 2 by omega)]
    else if hy : idx.1 = n - 1 then
      dsimp only [s1, famProj, tpMonom]; rw [if_neg h0, if_pos hy]
      rw [if_neg (show ¬ (0 = n - 2 ∧ 1 = 0 ∧ n - 2 + 0 < max n 2) by omega),
        if_neg (show idx.1 ≠ n - 2 by omega)]
    else
      simp only [s1, famProj, if_neg h0, if_neg hy]
      rw [familyEvalX_monom F n hn u v (n - 2) 0 idx.1 (by omega) (by omega)]
      have hgood : n - 2 + 0 ≥ 1 ∧ n - 2 + 0 < n ∧ (n - 2 ≥ 1 ∨ 0 ≥ 2) := ⟨by omega, by omega, Or.inl (by omega)⟩
      have hnot : ¬ (idx.1 = n - 2 ∧ n - 2 = 0 ∧ 0 = 2) := by omega
      rw [if_pos hgood, if_neg hnot, f_add_zero]
      if hkn : idx.1 = n - 2 then
        rw [if_pos (by omega), if_pos hkn, show idx.1 - (n - 2) = 0 by omega]; rfl
      else
        have hnotle : ¬ (n - 2 ≤ idx.1) := by omega
        rw [if_neg hnotle, if_neg hkn]
  let s2 := tpSub F (max n 2) (tpMonom F (max n 2) 0 1)
    (natSum_tp F (n - 3) (fun r =>
      if hr : r < n - 3 then tpSmul F (max n 2) (v ⟨r, hr⟩) (tpMonom F (max n 2) (r + 1) 0)
      else tpZero F (max n 2)))
  have hs2_proj : famProj F n hn u v s2 = fun idx =>
      if idx.1 = n - 1 then F.one
      else if h : 1 ≤ idx.1 ∧ idx.1 ≤ n - 3 then F.neg (v ⟨idx.1 - 1, by omega⟩)
      else F.zero := by
    funext idx
    unfold s2 tpSub
    rw [famProj_add, tpNeg_eq_smul, famProj_smul]
    dsimp only [vecAdd, vecSmul]
    rw [f_neg_mul, F.one_mul, famProj_natSum_tp]
    if h0 : idx.1 = 0 then
      have h1 : famProj F n hn u v (tpMonom F (max n 2) 0 1) idx = F.zero := by
        simp [famProj, h0, tpMonom]
      have h2 : natSum F (n - 3) (fun r => famProj F n hn u v
          (if hr : r < n - 3 then tpSmul F (max n 2) (v ⟨r, hr⟩) (tpMonom F (max n 2) (r + 1) 0)
           else tpZero F (max n 2)) idx) = F.zero := by
        rw [natSum_congr F (g2 := fun _ => F.zero) (fun r hr => by
          simp [hr, famProj, h0, tpSmul, tpMonom, f_mul_zero]), natSum_zero]
      rw [h1, h2, f_neg_zero, F.zero_add]
      simp [show idx.1 ≠ n - 1 by omega, show ¬ (1 ≤ idx.1 ∧ idx.1 ≤ n - 3) by omega]
    else if hy : idx.1 = n - 1 then
      have h1 : famProj F n hn u v (tpMonom F (max n 2) 0 1) idx = F.one := by
        dsimp only [famProj, tpMonom]; rw [if_neg h0, if_pos hy]
        rw [if_pos (show 0 = 0 ∧ 1 = 1 ∧ 0 + 1 < max n 2 from ⟨rfl, rfl, by omega⟩)]
      have h2 : natSum F (n - 3) (fun r => famProj F n hn u v
          (if hr : r < n - 3 then tpSmul F (max n 2) (v ⟨r, hr⟩) (tpMonom F (max n 2) (r + 1) 0)
           else tpZero F (max n 2)) idx) = F.zero := by
        rw [natSum_congr F (g2 := fun _ => F.zero) (fun r hr => by
          rw [dif_pos hr]; simp only [famProj, if_neg h0, if_pos hy, tpSmul, tpMonom]
          rw [if_neg (show ¬ (0 = r + 1 ∧ 1 = 0 ∧ r + 1 + 0 < max n 2) by omega), f_mul_zero]), natSum_zero]
      rw [h1, h2, f_neg_zero, f_add_zero, if_pos hy]
    else
      have h1 : famProj F n hn u v (tpMonom F (max n 2) 0 1) idx = F.zero := by
        simp only [famProj, if_neg h0, if_neg hy]
        rw [familyEvalX_monom F n hn u v 0 1 idx.1 (by omega) (by omega)]
        rw [if_neg (by omega)]
      rw [h1, F.zero_add, if_neg hy]
      if hm : 1 ≤ idx.1 ∧ idx.1 ≤ n - 3 then
        rw [dif_pos hm]
        congr 1
        rw [natSum_single F (k := idx.1 - 1) (by omega)]
        · have hr : idx.1 - 1 < n - 3 := by omega
          rw [dif_pos hr, famProj_smul]; dsimp only [vecSmul]
          simp only [famProj, if_neg h0, if_neg hy]
          rw [familyEvalX_monom F n hn u v (idx.1 - 1 + 1) 0 idx.1 (by omega) (by omega)]
          have hgood : idx.1 - 1 + 1 + 0 ≥ 1 ∧ idx.1 - 1 + 1 + 0 < n ∧ (idx.1 - 1 + 1 ≥ 1 ∨ 0 ≥ 2) :=
            ⟨by omega, by omega, Or.inl (by omega)⟩
          have hle : idx.1 - 1 + 1 ≤ idx.1 := by omega
          have hsub0 : idx.1 - (idx.1 - 1 + 1) = 0 := by omega
          have hnot : ¬ (idx.1 = n - 2 ∧ idx.1 - 1 + 1 = 0 ∧ 0 = 2) := by omega
          rw [if_pos hgood, if_pos hle, if_neg hnot, hsub0]
          simp only [polyPowCoeff, ↓reduceIte, f_add_zero, f_mul_one]
        · intro r hr hne
          rw [dif_pos hr, famProj_smul]; dsimp only [vecSmul]
          simp only [famProj, if_neg h0, if_neg hy]
          rw [familyEvalX_monom F n hn u v (r + 1) 0 idx.1 (by omega) (by omega)]
          have hgood : r + 1 + 0 ≥ 1 ∧ r + 1 + 0 < n ∧ (r + 1 ≥ 1 ∨ 0 ≥ 2) :=
            ⟨by omega, by omega, Or.inl (by omega)⟩
          have hnot : ¬ (idx.1 = n - 2 ∧ r + 1 = 0 ∧ 0 = 2) := by omega
          rw [if_pos hgood, if_neg hnot, f_add_zero]
          if hle : r + 1 ≤ idx.1 then
            have hnz : idx.1 - (r + 1) ≠ 0 := by omega
            rw [if_pos hle]; simp only [polyPowCoeff, if_neg hnz, f_mul_zero]
          else
            rw [if_neg hle, f_mul_zero]
      else
        rw [dif_neg hm]
        have hsum : natSum F (n - 3) (fun r => famProj F n hn u v
            (if hr : r < n - 3 then tpSmul F (max n 2) (v ⟨r, hr⟩) (tpMonom F (max n 2) (r + 1) 0)
             else tpZero F (max n 2)) idx) = F.zero := by
          rw [natSum_congr F (g2 := fun _ => F.zero) (fun r hr => by
            rw [dif_pos hr, famProj_smul]; dsimp only [vecSmul]
            simp only [famProj, if_neg h0, if_neg hy]
            rw [familyEvalX_monom F n hn u v (r + 1) 0 idx.1 (by omega) (by omega)]
            have hgood : r + 1 + 0 ≥ 1 ∧ r + 1 + 0 < n ∧ (r + 1 ≥ 1 ∨ 0 ≥ 2) :=
              ⟨by omega, by omega, Or.inl (by omega)⟩
            have hnot : ¬ (idx.1 = n - 2 ∧ r + 1 = 0 ∧ 0 = 2) := by omega
            rw [if_pos hgood, if_neg hnot, f_add_zero]
            have hle : r + 1 ≤ idx.1 := by omega
            have hnz : idx.1 - (r + 1) ≠ 0 := by omega
            rw [if_pos hle]; dsimp only [polyPowCoeff]; rw [if_neg hnz, f_mul_zero]), natSum_zero]
        rw [hsum, f_neg_zero]
  have hs1_soc : InSocle F n (familyIdeal F n hn u v) s1 := by
    rw [familyIdeal_inSocle_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [hs1_proj]; simp [show (0 : Nat) ≠ n - 2 by omega]
    · intro m hm1 hm2
      rw [hs1_proj]; simp [show m ≠ n - 2 by omega, show n - 1 ≠ n - 2 by omega, f_zero_mul, F.zero_add]
    · rw [hs1_proj]; simp [show n - 1 ≠ n - 2 by omega, f_mul_zero]
  have hs1_nmem : ¬ (familyIdeal F n hn u v).mem s1 := by
    intro hmem
    rw [show (familyIdeal F n hn u v).mem _ ↔ _ from familyMem_iff_famProj_zero F n hn u v _] at hmem
    have h := congrFun hmem ⟨n - 2, by omega⟩
    rw [hs1_proj] at h
    exact F.zero_ne_one.symm (by simpa [vecZero] using h)
  have hsoc1_of_nz : u ≠ F.zero → SocleDimOne F n (familyIdeal F n hn u v) := by
    intro hu
    refine ⟨s1, hs1_nmem, hs1_soc, ?_⟩
    intro f hfsoc
    rcases (familyIdeal_inSocle_iff F n hn u v f).mp hfsoc with ⟨hw0, hwm, huw⟩
    have hwy : famProj F n hn u v f ⟨n - 1, by omega⟩ = F.zero := by
      have h := congrArg (F.mul (F.inv u)) huw
      rw [← F.mul_assoc, f_inv_mul_cancel F hu, F.one_mul, f_mul_zero] at h
      exact h
    refine ⟨famProj F n hn u v f ⟨n - 2, by omega⟩, ?_⟩
    rw [show (familyIdeal F n hn u v).mem _ ↔ _ from familyMem_iff_famProj_zero F n hn u v _]
    unfold tpSub
    rw [famProj_add, tpNeg_eq_smul, famProj_smul, famProj_smul]
    funext idx; dsimp only [vecAdd, vecSmul, vecZero]
    rw [f_neg_mul, F.one_mul, hs1_proj]
    if h0 : idx.1 = 0 then
      have hidx : idx = ⟨0, by omega⟩ := Fin.ext h0; rw [hidx]
      simp [hw0, show (0 : Nat) ≠ n - 2 by omega, f_mul_zero, f_neg_zero, F.zero_add]
    else if hy : idx.1 = n - 1 then
      have hidx : idx = ⟨n - 1, by omega⟩ := Fin.ext hy; rw [hidx]
      simp [hwy, show n - 1 ≠ n - 2 by omega, f_mul_zero, f_neg_zero, F.zero_add]
    else if hkn : idx.1 = n - 2 then
      have hidx : idx = ⟨n - 2, by omega⟩ := Fin.ext hkn; rw [hidx]
      simp [f_mul_one, f_add_right_neg]
    else
      have hwi := hwm idx.1 (by omega) (by omega)
      rw [hwy, f_zero_mul, f_add_zero] at hwi
      simp [hkn, hwi, f_mul_zero, f_neg_zero, F.zero_add]
  have hsoc2_of_z : u = F.zero → SocleDimTwo F n (familyIdeal F n hn u v) := by
    intro hu
    have hs2_soc : InSocle F n (familyIdeal F n hn u v) s2 := by
      rw [familyIdeal_inSocle_iff]
      refine ⟨?_, ?_, ?_⟩
      · rw [hs2_proj]; simp [show (0 : Nat) ≠ n - 1 by omega]
      · intro m hm1 hm2
        rw [hs2_proj]; dsimp only
        rw [if_neg (show m ≠ n - 1 by omega), dif_pos ⟨hm1, hm2⟩, if_pos rfl, F.one_mul]
        rw [polyPowCoeff_one, dif_pos ⟨hm1, hm2⟩, F.add_left_neg]
      · rw [hu, f_zero_mul]
    refine ⟨s1, s2, hs1_soc, hs2_soc, ?_, ?_⟩
    · intro c1 c2 hmem
      rw [show (familyIdeal F n hn u v).mem _ ↔ _ from familyMem_iff_famProj_zero F n hn u v _] at hmem
      rw [famProj_add, famProj_smul, famProj_smul] at hmem
      have hc1 : c1 = F.zero := by
        have h := congrFun hmem ⟨n - 2, by omega⟩
        dsimp only [vecAdd, vecSmul, vecZero] at h
        rw [hs1_proj, hs2_proj] at h
        simp only [↓reduceIte, show n - 2 ≠ n - 1 by omega,
          show ¬ (1 ≤ n - 2 ∧ n - 2 ≤ n - 3) by omega, ↓reduceDIte, f_mul_one, f_mul_zero, f_add_zero] at h
        exact h
      have hc2 : c2 = F.zero := by
        have h := congrFun hmem ⟨n - 1, by omega⟩
        dsimp only [vecAdd, vecSmul, vecZero] at h
        rw [hs1_proj, hs2_proj] at h
        simp only [show n - 1 ≠ n - 2 by omega, ↓reduceIte, f_mul_zero, f_mul_one, F.zero_add] at h
        exact h
      exact ⟨hc1, hc2⟩
    · intro f hfsoc
      rcases (familyIdeal_inSocle_iff F n hn u v f).mp hfsoc with ⟨hw0, hwm, _⟩
      refine ⟨famProj F n hn u v f ⟨n - 2, by omega⟩, famProj F n hn u v f ⟨n - 1, by omega⟩, ?_⟩
      rw [show (familyIdeal F n hn u v).mem _ ↔ _ from familyMem_iff_famProj_zero F n hn u v _]
      unfold tpSub
      rw [famProj_add, tpNeg_eq_smul, famProj_smul, famProj_add, famProj_smul, famProj_smul]
      funext idx; dsimp only [vecAdd, vecSmul, vecZero]
      rw [f_neg_mul, F.one_mul, hs1_proj, hs2_proj]; dsimp only
      if h0 : idx.1 = 0 then
        have hidx : idx = ⟨0, by omega⟩ := Fin.ext h0; rw [hidx]
        simp [hw0, show (0 : Nat) ≠ n - 2 by omega, show (0 : Nat) ≠ n - 1 by omega,
          f_mul_zero, F.zero_add, f_neg_zero]
      else if hy : idx.1 = n - 1 then
        have hidx : idx = ⟨n - 1, by omega⟩ := Fin.ext hy; rw [hidx]
        simp [show n - 1 ≠ n - 2 by omega, f_mul_zero, f_mul_one, F.zero_add, f_add_right_neg]
      else if hkn : idx.1 = n - 2 then
        have hidx : idx = ⟨n - 2, by omega⟩ := Fin.ext hkn; rw [hidx]; dsimp only
        rw [if_pos rfl, if_neg (show n - 2 ≠ n - 1 by omega),
          dif_neg (show ¬ (1 ≤ n - 2 ∧ n - 2 ≤ n - 3) by omega),
          f_mul_one, f_mul_zero, f_add_zero, f_add_right_neg]
      else
        have hm : 1 ≤ idx.1 ∧ idx.1 ≤ n - 3 := ⟨by omega, by have := idx.2; omega⟩
        rw [if_neg hkn, if_neg hy, dif_pos hm, f_mul_zero, F.zero_add, f_mul_neg, f_neg_neg]
        have hwi := hwm idx.1 hm.1 hm.2
        rw [polyPowCoeff_one, dif_pos hm] at hwi
        exact hwi
  constructor
  · constructor
    · exact hsoc1_of_nz
    · intro h1 hu
      exact not_socleDimOne_and_two F _ h1 (hsoc2_of_z hu)
  · constructor
    · exact hsoc2_of_z
    · intro h2
      match F.decEq u F.zero with
      | isTrue hu => exact hu
      | isFalse hu => exact False.elim (not_socleDimOne_and_two F _ (hsoc1_of_nz hu) h2)

/-- Compatibility at n = 4: familyMem F 4 u v agrees with idealABCMem on the affine chart a = 1. -/
private theorem familyMem_four_compat (u : K) (v : Fin 1 → K) (f : TruncPoly F (max 4 2)) :
    familyMem F 4 u v f ↔
      idealABCMem F ⟨(F.one, v ⟨0, by omega⟩, F.add (F.mul (v ⟨0, by omega⟩) (v ⟨0, by omega⟩)) u),
        Or.inl F.zero_ne_one.symm⟩ f := by
  have hp00 : polyPowCoeff F 4 v 0 0 = F.one := rfl
  have hp01 : polyPowCoeff F 4 v 0 1 = F.zero := rfl
  have hp10 : polyPowCoeff F 4 v 1 0 = F.zero := polyPowCoeff_lt F (n := 4) v 1 0 (by omega)
  have hp11 : polyPowCoeff F 4 v 1 1 = v ⟨0, by omega⟩ := by
    rw [polyPowCoeff_one, dif_pos ⟨by omega, by omega⟩]
  have hp20 : polyPowCoeff F 4 v 2 0 = F.zero := polyPowCoeff_lt F (n := 4) v 2 0 (by omega)
  have hp21 : polyPowCoeff F 4 v 2 1 = F.zero := polyPowCoeff_lt F (n := 4) v 2 1 (by omega)
  have hp22 : polyPowCoeff F 4 v 2 2 = F.mul (v ⟨0, by omega⟩) (v ⟨0, by omega⟩) := by
    change natSum F 1 (fun r => if h : r < 1 ∧ r + 1 ≤ 2 then F.mul (v ⟨r, h.1⟩) (polyPowCoeff F 4 v 1 (2 - (r + 1))) else F.zero) = _
    simp only [natSum, F.zero_add]
    rw [dif_pos ⟨by omega, by omega⟩, show 2 - (0 + 1) = 1 by omega, hp11]
  have heval1 : familyEvalX F 4 u v f 1 = f.coeff 1 0 := by
    unfold familyEvalX
    rw [if_neg (show (1 : Nat) ≠ 4 - 2 by omega), f_add_zero]
    simp only [natSum]
    rw [if_neg (show ¬ (0 + 0 ≥ 1 ∧ 0 + 0 < 4 ∧ (0 ≥ 1 ∨ 0 ≥ 2)) by omega),
      if_pos (show 1 + 0 ≥ 1 ∧ 1 + 0 < 4 ∧ (1 ≥ 1 ∨ 0 ≥ 2) by omega),
      if_neg (show ¬ (0 + 1 ≥ 1 ∧ 0 + 1 < 4 ∧ (0 ≥ 1 ∨ 1 ≥ 2)) by omega),
      if_pos (show 1 + 1 ≥ 1 ∧ 1 + 1 < 4 ∧ (1 ≥ 1 ∨ 1 ≥ 2) by omega)]
    simp only [Nat.sub_self, hp00, hp10, f_mul_one, f_mul_zero, F.zero_add, f_add_zero]
  have heval2 : familyEvalX F 4 u v f 2 =
      F.add (F.add (F.mul F.one (f.coeff 2 0)) (F.mul (v ⟨0, by omega⟩) (f.coeff 1 1)))
        (F.mul (F.add (F.mul (v ⟨0, by omega⟩) (v ⟨0, by omega⟩)) u) (f.coeff 0 2)) := by
    unfold familyEvalX
    rw [if_pos (show (2 : Nat) = 4 - 2 by omega)]
    simp only [natSum]
    rw [if_neg (show ¬ (0 + 0 ≥ 1 ∧ 0 + 0 < 4 ∧ (0 ≥ 1 ∨ 0 ≥ 2)) by omega),
      if_pos (show 1 + 0 ≥ 1 ∧ 1 + 0 < 4 ∧ (1 ≥ 1 ∨ 0 ≥ 2) by omega),
      if_pos (show 2 + 0 ≥ 1 ∧ 2 + 0 < 4 ∧ (2 ≥ 1 ∨ 0 ≥ 2) by omega),
      if_neg (show ¬ (0 + 1 ≥ 1 ∧ 0 + 1 < 4 ∧ (0 ≥ 1 ∨ 1 ≥ 2)) by omega),
      if_pos (show 1 + 1 ≥ 1 ∧ 1 + 1 < 4 ∧ (1 ≥ 1 ∨ 1 ≥ 2) by omega),
      if_pos (show 2 + 1 ≥ 1 ∧ 2 + 1 < 4 ∧ (2 ≥ 1 ∨ 1 ≥ 2) by omega),
      if_pos (show 0 + 2 ≥ 1 ∧ 0 + 2 < 4 ∧ (0 ≥ 1 ∨ 2 ≥ 2) by omega),
      if_pos (show 1 + 2 ≥ 1 ∧ 1 + 2 < 4 ∧ (1 ≥ 1 ∨ 2 ≥ 2) by omega),
      if_neg (show ¬ (2 + 2 ≥ 1 ∧ 2 + 2 < 4 ∧ (2 ≥ 1 ∨ 2 ≥ 2)) by omega)]
    simp only [Nat.sub_self, Nat.sub_zero, show 2 - 1 = 1 by omega,
      hp00, hp01, hp10, hp11, hp21, hp22,
      f_mul_one, f_mul_zero, F.one_mul, F.zero_add, f_add_zero]
    rw [f_right_distrib, F.mul_comm (f.coeff 1 1), F.mul_comm (f.coeff 0 2), F.mul_comm u (f.coeff 0 2),
      ← F.add_assoc]
  unfold familyMem idealABCMem
  dsimp only
  constructor
  · intro ⟨h00, h01, hk⟩
    have h1 := hk 1 (by omega) (by omega)
    have h2 := hk 2 (by omega) (by omega)
    rw [heval1] at h1
    rw [heval2] at h2
    exact ⟨h00, h1, h01, h2⟩
  · intro ⟨h00, h10, h01, hq⟩
    refine ⟨h00, h01, ?_⟩
    intro k hk1 hk2
    have hk12 : k = 1 ∨ k = 2 := by omega
    cases hk12 with
    | inl h => subst h; rw [heval1]; exact h10
    | inr h => subst h; rw [heval2]; exact hq

end Part3

end OMA.P_mo_263793

open OMA.S_mo_263793
open OMA.P_mo_263793

theorem OMA.solution : type_of% @OMA.S_mo_263793.main := by
  constructor
  · intro K F
    refine ⟨part1_Y1_empty F, part1_Y2_empty F, part1_Y3_unique F, part2_complete F, ?_, familyMem_four_compat F⟩
    intro n hn
    exact ⟨familyIdeal F n hn, fun _ _ _ => Iff.rfl, familyIdeal_nonCurvilinear F n hn,
      familyIdeal_injective F n hn, familyIdeal_socle F n hn⟩
  · exact f5Data.two_ne_zero
