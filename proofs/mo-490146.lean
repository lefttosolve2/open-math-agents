import OMAStatements.S_mo_490146

/-!
# Proof of First Non-Zero Eigenvalue of the Laplacian on SO(n) (MathOverflow 490146)

Self-contained constructive proof of `OMA.S_mo_490146.main` with zero extra imports.
-/

namespace OMA.P_mo_490146

open OMA.S_mo_490146

/-! ## Section 1: Elementary Rational Algebra and Order Helpers -/

private theorem rat_sub_self (a : ℚ) : a - a = 0 := by
  rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]

private theorem rat_sub_zero (a : ℚ) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

private theorem rat_zero_sub (a : ℚ) : 0 - a = -a := by
  rw [Rat.sub_eq_add_neg, Rat.zero_add]

private theorem rat_neg_add (a b : ℚ) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    rw [← Rat.add_assoc, Rat.add_assoc a b (-a), Rat.add_comm b (-a),
      ← Rat.add_assoc a (-a) b, Rat.add_neg_cancel, Rat.zero_add, Rat.add_neg_cancel]
  have h2 : -(a + b) + ((a + b) + (-a + -b)) = -(a + b) + 0 := congrArg (-(a + b) + ·) h
  rw [← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add, Rat.add_zero] at h2
  exact h2.symm

private theorem rat_neg_sub (a b : ℚ) : -(a - b) = b - a := by
  rw [Rat.sub_eq_add_neg, rat_neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]

private theorem rat_mul_sub (a b c : ℚ) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

private theorem rat_sub_mul (a b c : ℚ) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

private theorem rat_sub_neg (a b : ℚ) : a - -b = a + b := by
  rw [Rat.sub_eq_add_neg, Rat.neg_neg]

private theorem rat_natCast_one : ((1 : Nat) : ℚ) = 1 := rfl

private theorem rat_two_eq : (2 : ℚ) = 1 + 1 := Rat.intCast_add 1 1

private theorem rat_four_eq : (4 : ℚ) = 2 * 2 := Rat.intCast_mul 2 2

private theorem rat_eight_eq : (8 : ℚ) = 4 * 2 := Rat.intCast_mul 4 2

private theorem rat_eight_mul_two : (8 : ℚ) * 2 = 16 := (Rat.intCast_mul 8 2).symm

private theorem rat_two_mul (a : ℚ) : 2 * a = a + a := by
  rw [rat_two_eq, Rat.add_mul, Rat.one_mul]

private theorem rat_mul_left_cancel {c a b : ℚ} (hc : c ≠ 0) (h : c * a = c * b) : a = b := by
  have h1 : c⁻¹ * (c * a) = c⁻¹ * (c * b) := congrArg (c⁻¹ * ·) h
  rw [← Rat.mul_assoc, ← Rat.mul_assoc, Rat.inv_mul_cancel c hc, Rat.one_mul, Rat.one_mul] at h1
  exact h1

private theorem rat_eq_zero_of_eq_neg {a : ℚ} (h : a = -a) : a = 0 := by
  have h2 : (2 : ℚ) * a = 0 := by
    rw [rat_two_mul]
    conv => lhs; rhs; rw [h]
    exact Rat.add_neg_cancel a
  have hne : (2 : ℚ) ≠ 0 := by decide
  have h3 : (2 : ℚ) * a = (2 : ℚ) * 0 := by rw [h2, Rat.mul_zero]
  exact rat_mul_left_cancel hne h3

private theorem rat_mul_inv (a b : ℚ) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  by_cases ha : a = 0
  · subst ha; simp [Rat.zero_mul, Rat.inv_zero]
  · by_cases hb : b = 0
    · subst hb; simp [Rat.mul_zero, Rat.inv_zero]
    · have hab : a * b ≠ 0 := by
        intro h
        have h1 : a * b = a * 0 := by rw [h, Rat.mul_zero]
        exact hb (rat_mul_left_cancel ha h1)
      apply rat_mul_left_cancel hab
      rw [Rat.mul_inv_cancel (a * b) hab, Rat.mul_assoc, ← Rat.mul_assoc b b⁻¹ a⁻¹,
        Rat.mul_inv_cancel b hb, Rat.one_mul, Rat.mul_inv_cancel a ha]

private theorem rat_add_div (a b c : ℚ) : (a + b) / c = a / c + b / c := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul]

private theorem rat_sub_div (a b c : ℚ) : (a - b) / c = a / c - b / c := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, rat_sub_mul]

private theorem rat_div_div (a b c : ℚ) : (a / b) / c = a / (b * c) := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.mul_assoc, rat_mul_inv, Rat.mul_comm c⁻¹ b⁻¹]

private theorem rat_mul_div_cancel_left (a c : ℚ) (hc : c ≠ 0) :
    (c * a) / c = a := by
  rw [Rat.div_def, Rat.mul_comm c a, Rat.mul_assoc, Rat.mul_inv_cancel c hc, Rat.mul_one]

private theorem rat_four_mul_half : (4 : ℚ) * (1 / 2) = 2 := by
  rw [rat_four_eq, Rat.mul_assoc, Rat.div_def, Rat.one_mul,
    Rat.mul_inv_cancel (2 : ℚ) (by decide), Rat.mul_one]

private theorem rat_half_add_neg_one : (1 / 2 : ℚ) + -1 = -(1 / 2 : ℚ) := by
  apply rat_mul_left_cancel (show (2 : ℚ) ≠ 0 by decide)
  rw [Rat.mul_add, Rat.div_def, Rat.one_mul, Rat.mul_inv_cancel (2 : ℚ) (by decide),
    Rat.mul_neg, Rat.mul_one, Rat.mul_neg, Rat.mul_inv_cancel (2 : ℚ) (by decide),
    rat_two_eq, rat_neg_add, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]

private theorem rat_natCast_eq_intCast (n : Nat) : (n : ℚ) = ((n : Int) : ℚ) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Rat.natCast_add, ih, Int.natCast_add, Rat.intCast_add]
    rfl

private theorem rat_intCast_nonneg_iff (z : Int) : (0 : ℚ) ≤ (z : ℚ) ↔ 0 ≤ z := by
  rw [← Rat.num_nonneg]
  rfl

private theorem rat_intCast_pos_iff (z : Int) : (0 : ℚ) < (z : ℚ) ↔ 0 < z := by
  constructor
  · intro h
    have hle : (0 : ℚ) ≤ (z : ℚ) := (Rat.le_iff_lt_or_eq).2 (Or.inl h)
    have hz : 0 ≤ z := (rat_intCast_nonneg_iff z).1 hle
    have hne : z ≠ 0 := by
      intro h0
      subst h0
      exact Rat.lt_irrefl h
    omega
  · intro h
    have hle : (0 : ℚ) ≤ (z : ℚ) := (rat_intCast_nonneg_iff z).2 (by omega)
    rcases (Rat.le_iff_lt_or_eq).1 hle with hlt | heq
    · exact hlt
    · exfalso
      have h0 : (0 : Int) = z := (Rat.intCast_inj).1 heq
      omega

private theorem rat_intCast_le_iff (a b : Int) : (a : ℚ) ≤ (b : ℚ) ↔ a ≤ b := by
  rw [Rat.le_iff_sub_nonneg, ← Rat.intCast_sub, rat_intCast_nonneg_iff]
  omega

private theorem rat_div_le_div_iff {a b c : ℚ} (hc : 0 < c) : a / c ≤ b / c ↔ a ≤ b := by
  rw [Rat.le_iff_sub_nonneg (a / c) (b / c), Rat.le_iff_sub_nonneg a b, ← rat_sub_div, Rat.div_def]
  have hcinv : 0 < c⁻¹ := (Rat.inv_pos).2 hc
  have hcinv_le : 0 ≤ c⁻¹ := (Rat.le_iff_lt_or_eq).2 (Or.inl hcinv)
  have hc_le : 0 ≤ c := (Rat.le_iff_lt_or_eq).2 (Or.inl hc)
  have hc_ne : c ≠ 0 := by
    intro h0; subst h0; exact Rat.lt_irrefl hc
  constructor
  · intro h
    have h1 := Rat.mul_nonneg h hc_le
    rw [Rat.mul_assoc, Rat.inv_mul_cancel c hc_ne, Rat.mul_one] at h1
    exact h1
  · intro h
    exact Rat.mul_nonneg h hcinv_le

private theorem rat_div_lt_div_iff {a b c : ℚ} (hc : 0 < c) : a / c < b / c ↔ a < b := by
  rw [Rat.lt_iff_sub_pos (a / c) (b / c), Rat.lt_iff_sub_pos a b, ← rat_sub_div, Rat.div_def]
  have hcinv : 0 < c⁻¹ := (Rat.inv_pos).2 hc
  have hc_ne : c ≠ 0 := by
    intro h0; subst h0; exact Rat.lt_irrefl hc
  constructor
  · intro h
    have h1 := Rat.mul_pos h hc
    rw [Rat.mul_assoc, Rat.inv_mul_cancel c hc_ne, Rat.mul_one] at h1
    exact h1
  · intro h
    exact Rat.mul_pos h hcinv

private theorem rat_div_eq_div_iff {a b c : ℚ} (hc : c ≠ 0) : a / c = b / c ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (· * c) h
    rw [Rat.div_mul_cancel hc, Rat.div_mul_cancel hc] at h1
    exact h1
  · intro h; rw [h]

private theorem rat_two_mul_sub_two_pos {n : Nat} (hn : 3 ≤ n) :
    (0 : ℚ) < 2 * ((n : ℚ) - 2) := by
  have h1 : 2 * ((n : ℚ) - 2) = (((2 * ((n : Int) - 2) : Int)) : ℚ) := by
    rw [Rat.intCast_mul, Rat.intCast_sub, rat_natCast_eq_intCast]
    rfl
  rw [h1, rat_intCast_pos_iff]
  omega

private theorem rat_two_mul_sub_two_ne_zero {n : Nat} (hn : 3 ≤ n) :
    2 * ((n : ℚ) - 2) ≠ 0 := by
  intro h
  have hp := rat_two_mul_sub_two_pos hn
  rw [h] at hp
  exact Rat.lt_irrefl hp

/-! ## Section 2: Finite Sum Lemmas over `Fin n` -/

private theorem sumFin_congr {n : Nat} {f g : Fin n → ℚ} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

private theorem sumFin_zero {n : Nat} : sumFin (fun _ : Fin n => (0 : ℚ)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin, ih, Rat.add_zero]

private theorem sumFin_add {n : Nat} (f g : Fin n → ℚ) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin, ih]
    rw [Rat.add_assoc, ← Rat.add_assoc (sumFin (fun i => g i.castSucc)) (f (Fin.last k)),
      Rat.add_comm (sumFin (fun i => g i.castSucc)) (f (Fin.last k)),
      Rat.add_assoc (f (Fin.last k)), ← Rat.add_assoc]

private theorem sumFin_neg {n : Nat} (f : Fin n → ℚ) :
    sumFin (fun i => -f i) = -sumFin f := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin, ih, rat_neg_add]

private theorem sumFin_sub {n : Nat} (f g : Fin n → ℚ) :
    sumFin (fun i => f i - g i) = sumFin f - sumFin g := by
  have h1 : sumFin (fun i => f i - g i) = sumFin (fun i => f i + -g i) :=
    sumFin_congr (fun i => Rat.sub_eq_add_neg (f i) (g i))
  rw [h1, sumFin_add, sumFin_neg, ← Rat.sub_eq_add_neg]

private theorem sumFin_mul_left {n : Nat} (c : ℚ) (f : Fin n → ℚ) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin, ih, Rat.mul_add]

private theorem sumFin_const {n : Nat} (c : ℚ) :
    sumFin (fun _ : Fin n => c) = (n : ℚ) * c := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin, ih]
    rw [Rat.natCast_add, rat_natCast_one, Rat.add_mul, Rat.one_mul]

private theorem sumFin_swap {m n : Nat} (f : Fin m → Fin n → ℚ) :
    sumFin (fun i => sumFin (fun j => f i j)) = sumFin (fun j => sumFin (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    exact sumFin_zero.symm
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i j => f i.castSucc j), ← sumFin_add]

private theorem sumFin_ite_eq {n : Nat} (a : Fin n) (f : Fin n → ℚ) :
    sumFin (fun i => if i = a then f i else 0) = f a := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ k ih =>
    simp only [sumFin]
    by_cases h : Fin.last k = a
    · subst h
      have h0 : sumFin (fun i : Fin k => if i.castSucc = Fin.last k then f i.castSucc else 0) = 0 := by
        trans (sumFin (fun _ : Fin k => (0 : ℚ)))
        · apply sumFin_congr; intro i
          have hne : i.castSucc ≠ Fin.last k := by
            intro heq
            have hv := congrArg Fin.val heq
            simp only [Fin.val_castSucc, Fin.val_last] at hv
            omega
          simp [hne]
        · exact sumFin_zero
      rw [h0, Rat.zero_add, if_pos rfl]
    · have hlt : a.val < k := by
        have := a.isLt
        have hne : a.val ≠ k := fun hv => h (Fin.ext hv.symm)
        omega
      let a' : Fin k := ⟨a.val, hlt⟩
      have ha : a'.castSucc = a := Fin.ext rfl
      have h1 : sumFin (fun i : Fin k => if i.castSucc = a then f i.castSucc else 0) =
          sumFin (fun i : Fin k => if i = a' then f i.castSucc else 0) :=
        sumFin_congr (fun i => by
          by_cases hi : i = a'
          · subst hi; simp [ha]
          · have hne : i.castSucc ≠ a := by
              intro heq; apply hi; apply Fin.ext
              have := congrArg Fin.val heq
              simpa [a'] using this
            simp [hi, hne])
      rw [h1, ih a' (fun i => f i.castSucc), if_neg h, Rat.add_zero, ha]

private theorem sumFin_ite_eq' {n : Nat} (a : Fin n) (f : Fin n → ℚ) :
    sumFin (fun i => if a = i then f i else 0) = f a := by
  have h1 : sumFin (fun i => if a = i then f i else 0) =
      sumFin (fun i => if i = a then f i else 0) :=
    sumFin_congr (fun i => by
      by_cases h : a = i
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (fun h' => h h'.symm)])
  rw [h1]
  exact sumFin_ite_eq a f

private theorem sumFin_lt_add_gt {n : Nat} (f : Fin n → Fin n → ℚ)
    (hdiag : ∀ a, f a a = 0) (hsym : ∀ a b, f b a = f a b) :
    2 * sumFin (fun a => sumFin (fun b => if a.val < b.val then f a b else 0)) =
      sumFin (fun a => sumFin (fun b => f a b)) := by
  have hsplit : ∀ a b : Fin n,
      f a b = (if a.val < b.val then f a b else 0) + (if b.val < a.val then f a b else 0) := by
    intro a b
    by_cases h1 : a.val < b.val
    · have h2 : ¬ b.val < a.val := by omega
      rw [if_pos h1, if_neg h2, Rat.add_zero]
    · by_cases h2 : b.val < a.val
      · rw [if_neg h1, if_pos h2, Rat.zero_add]
      · have heq : a = b := Fin.ext (by omega)
        subst heq
        rw [if_neg h1, Rat.add_zero, hdiag]
  have hsum : sumFin (fun a => sumFin (fun b => f a b)) =
      sumFin (fun a => sumFin (fun b => if a.val < b.val then f a b else 0)) +
      sumFin (fun a => sumFin (fun b => if b.val < a.val then f a b else 0)) := by
    rw [sumFin_congr (fun a => by
      rw [sumFin_congr (fun b => hsplit a b), sumFin_add]), sumFin_add]
  have hswap : sumFin (fun a => sumFin (fun b => if b.val < a.val then f a b else 0)) =
      sumFin (fun a => sumFin (fun b => if a.val < b.val then f a b else 0)) := by
    rw [sumFin_swap]
    exact sumFin_congr (fun a => sumFin_congr (fun b => by
      by_cases h : a.val < b.val
      · rw [if_pos h, if_pos h, hsym]
      · rw [if_neg h, if_neg h]))
  rw [hsum, hswap, rat_two_mul]

/-! ## Section 3: Killing Form of `so(n)` and Basis Orthonormality -/

private theorem skew_diag {n : Nat} {X : Mat n} (hX : IsSkew X) (a : Fin n) : X a a = 0 :=
  rat_eq_zero_of_eq_neg (hX a a)

private theorem matTrace_mul_comm {n : Nat} (A B : Mat n) :
    matTrace (matMul A B) = matTrace (matMul B A) := by
  unfold matTrace matMul
  rw [sumFin_swap]
  exact sumFin_congr (fun i => sumFin_congr (fun j => Rat.mul_comm (A j i) (B i j)))

private theorem matMul_skew_diag_comm {n : Nat} {X Y : Mat n} (hX : IsSkew X) (hY : IsSkew Y)
    (a : Fin n) : matMul Y X a a = matMul X Y a a := by
  unfold matMul
  exact sumFin_congr (fun k => by
    rw [hY a k, hX k a, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.mul_comm])

private theorem matMul_skewBasis_right {n : Nat} (A : Mat n) (a b i j : Fin n) :
    matMul A (skewBasis a b) i j =
      (if j = b then A i a else 0) - (if j = a then A i b else 0) := by
  unfold matMul skewBasis
  have h1 : sumFin (fun k => A i k * ((if k = a ∧ j = b then (1 : ℚ) else 0) -
      (if k = b ∧ j = a then (1 : ℚ) else 0))) =
      sumFin (fun k => A i k * (if k = a ∧ j = b then (1 : ℚ) else 0)) -
      sumFin (fun k => A i k * (if k = b ∧ j = a then (1 : ℚ) else 0)) := by
    rw [← sumFin_sub]
    exact sumFin_congr (fun k => rat_mul_sub _ _ _)
  rw [h1]
  have ht1 : sumFin (fun k => A i k * (if k = a ∧ j = b then (1 : ℚ) else 0)) =
      if j = b then A i a else 0 := by
    by_cases hjb : j = b
    · rw [if_pos hjb]
      trans (sumFin (fun k => if k = a then A i k else 0))
      · apply sumFin_congr; intro k
        by_cases hka : k = a <;> simp [hka, hjb]
      · exact sumFin_ite_eq a (fun k => A i k)
    · rw [if_neg hjb]
      trans (sumFin (fun _ : Fin n => (0 : ℚ)))
      · apply sumFin_congr; intro k; simp [hjb]
      · exact sumFin_zero
  have ht2 : sumFin (fun k => A i k * (if k = b ∧ j = a then (1 : ℚ) else 0)) =
      if j = a then A i b else 0 := by
    by_cases hja : j = a
    · rw [if_pos hja]
      trans (sumFin (fun k => if k = b then A i k else 0))
      · apply sumFin_congr; intro k
        by_cases hkb : k = b <;> simp [hkb, hja]
      · exact sumFin_ite_eq b (fun k => A i k)
    · rw [if_neg hja]
      trans (sumFin (fun _ : Fin n => (0 : ℚ)))
      · apply sumFin_congr; intro k; simp [hja]
      · exact sumFin_zero
  rw [ht1, ht2]

private theorem matMul_skewBasis_left {n : Nat} (a b : Fin n) (A : Mat n) (i j : Fin n) :
    matMul (skewBasis a b) A i j =
      (if i = a then A b j else 0) - (if i = b then A a j else 0) := by
  unfold matMul skewBasis
  have h1 : sumFin (fun k => ((if i = a ∧ k = b then (1 : ℚ) else 0) -
      (if i = b ∧ k = a then (1 : ℚ) else 0)) * A k j) =
      sumFin (fun k => (if i = a ∧ k = b then (1 : ℚ) else 0) * A k j) -
      sumFin (fun k => (if i = b ∧ k = a then (1 : ℚ) else 0) * A k j) := by
    rw [← sumFin_sub]
    exact sumFin_congr (fun k => rat_sub_mul _ _ _)
  rw [h1]
  have ht1 : sumFin (fun k => (if i = a ∧ k = b then (1 : ℚ) else 0) * A k j) =
      if i = a then A b j else 0 := by
    by_cases hia : i = a
    · rw [if_pos hia]
      trans (sumFin (fun k => if k = b then A k j else 0))
      · apply sumFin_congr; intro k
        by_cases hkb : k = b <;> simp [hia, hkb]
      · exact sumFin_ite_eq b (fun k => A k j)
    · rw [if_neg hia]
      trans (sumFin (fun _ : Fin n => (0 : ℚ)))
      · apply sumFin_congr; intro k; simp [hia]
      · exact sumFin_zero
  have ht2 : sumFin (fun k => (if i = b ∧ k = a then (1 : ℚ) else 0) * A k j) =
      if i = b then A a j else 0 := by
    by_cases hib : i = b
    · rw [if_pos hib]
      trans (sumFin (fun k => if k = a then A k j else 0))
      · apply sumFin_congr; intro k
        by_cases hka : k = a <;> simp [hib, hka]
      · exact sumFin_ite_eq a (fun k => A k j)
    · rw [if_neg hib]
      trans (sumFin (fun _ : Fin n => (0 : ℚ)))
      · apply sumFin_congr; intro k; simp [hib]
      · exact sumFin_zero
  rw [ht1, ht2]

private theorem ad_ad_skewBasis_entry {n : Nat} {X Y : Mat n} (hY : IsSkew Y)
    (a b : Fin n) :
    matBracket X (matBracket Y (skewBasis a b)) a b =
      matMul X Y a a + matMul Y X b b - 2 * (X a b * Y b a) -
      (if a = b then matMul X Y a a + matMul Y X a a else 0) := by
  have hYbb : Y b b = 0 := skew_diag hY b
  have hYaa : Y a a = 0 := skew_diag hY a
  have hbr : ∀ i j, matBracket Y (skewBasis a b) i j =
      ((if j = b then Y i a else 0) - (if j = a then Y i b else 0)) -
      ((if i = a then Y b j else 0) - (if i = b then Y a j else 0)) := by
    intro i j
    unfold matBracket matSub
    rw [matMul_skewBasis_right, matMul_skewBasis_left]
  -- First term: (X * [Y, E_{ab}])_{ab}
  have hT1 : matMul X (matBracket Y (skewBasis a b)) a b =
      matMul X Y a a - (if a = b then matMul X Y a a else 0) - X a b * Y b a := by
    unfold matMul
    have hstep : ∀ k : Fin n,
        X a k * matBracket Y (skewBasis a b) k b =
        (X a k * Y k a - (if a = b then X a k * Y k a else 0)) +
        (if k = b then X a k * Y a b else 0) := by
      intro k
      rw [hbr k b, if_pos rfl]
      have h0 : (if k = a then Y b b else 0) = 0 := by rw [hYbb]; split <;> rfl
      rw [h0, rat_zero_sub, rat_sub_neg]
      have hba : (if b = a then Y k b else 0) = (if a = b then Y k a else 0) := by
        by_cases h : a = b
        · subst h; simp
        · have h' : b ≠ a := fun heq => h heq.symm
          simp [h, h']
      rw [hba, Rat.mul_add, rat_mul_sub]
      have hite1 : X a k * (if a = b then Y k a else 0) = if a = b then X a k * Y k a else 0 := by
        split <;> simp
      have hite2 : X a k * (if k = b then Y a b else 0) = if k = b then X a k * Y a b else 0 := by
        split <;> simp
      rw [hite1, hite2]
    rw [sumFin_congr hstep, sumFin_add, sumFin_sub, sumFin_ite_eq b (fun k => X a k * Y a b)]
    have hiteSum : sumFin (fun k => if a = b then X a k * Y k a else 0) =
        if a = b then sumFin (fun k => X a k * Y k a) else 0 := by
      by_cases h : a = b
      · simp [h]
      · simp [h, sumFin_zero]
    rw [hiteSum, hY a b, Rat.mul_neg, ← Rat.sub_eq_add_neg]
  -- Second term: ([Y, E_{ab}] * X)_{ab}
  have hT2 : matMul (matBracket Y (skewBasis a b)) X a b =
      X a b * Y b a - matMul Y X b b + (if a = b then matMul Y X a a else 0) := by
    unfold matMul
    have hstep : ∀ k : Fin n,
        matBracket Y (skewBasis a b) a k * X k b =
        (if k = a then -(Y a b * X k b) else 0) +
        (-(Y b k * X k b) + (if a = b then Y a k * X k b else 0)) := by
      intro k
      rw [hbr a k, if_pos rfl]
      have h0 : (if k = b then Y a a else 0) = 0 := by rw [hYaa]; split <;> rfl
      rw [h0, rat_zero_sub, rat_sub_mul, Rat.neg_mul, rat_sub_mul]
      have hite1 : -((if k = a then Y a b else 0) * X k b) =
          if k = a then -(Y a b * X k b) else 0 := by
        split <;> simp
      have hite2 : (if a = b then Y a k else 0) * X k b =
          if a = b then Y a k * X k b else 0 := by
        split <;> simp
      rw [hite1, hite2, Rat.sub_eq_add_neg, rat_neg_sub, Rat.sub_eq_add_neg]
      ac_rfl
    rw [sumFin_congr hstep, sumFin_add, sumFin_add, sumFin_ite_eq a (fun k => -(Y a b * X k b)),
      sumFin_neg]
    have hiteSum : sumFin (fun k => if a = b then Y a k * X k b else 0) =
        if a = b then sumFin (fun k => Y a k * X k a) else 0 := by
      by_cases h : a = b
      · subst h; simp
      · simp [h, sumFin_zero]
    rw [hiteSum, hY a b, Rat.neg_mul, Rat.neg_neg, Rat.mul_comm (Y b a) (X a b),
      ← Rat.add_assoc, ← Rat.sub_eq_add_neg]
  show matMul X (matBracket Y (skewBasis a b)) a b -
      matMul (matBracket Y (skewBasis a b)) X a b = _
  rw [hT1, hT2]
  set A := matMul X Y a a
  set B := matMul Y X b b
  set C := X a b * Y b a
  set D1 := if a = b then matMul X Y a a else 0
  set D2 := if a = b then matMul Y X a a else 0
  have hD : D1 + D2 = if a = b then matMul X Y a a + matMul Y X a a else 0 := by
    by_cases h : a = b
    · simp [D1, D2, h]
    · simp [D1, D2, h]
  rw [← hD, rat_two_mul]
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
    Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, rat_neg_add, rat_neg_add, rat_neg_add,
    rat_neg_add, Rat.neg_neg]
  ac_rfl

private theorem killingForm_eq {n : Nat} {X Y : Mat n} (hX : IsSkew X) (hY : IsSkew Y) :
    killingForm X Y = ((n : ℚ) - 2) * matTrace (matMul X Y) := by
  let f : Fin n → Fin n → ℚ := fun a b => matBracket X (matBracket Y (skewBasis a b)) a b
  have hf : ∀ a b, f a b =
      matMul X Y a a + matMul Y X b b - 2 * (X a b * Y b a) -
      (if a = b then matMul X Y a a + matMul Y X a a else 0) :=
    fun a b => ad_ad_skewBasis_entry hY a b
  have hdiag : ∀ a, f a a = 0 := by
    intro a
    rw [hf a a, if_pos rfl, skew_diag hX a, Rat.zero_mul, Rat.mul_zero, rat_sub_zero, rat_sub_self]
  have hsym : ∀ a b, f b a = f a b := by
    intro a b
    rw [hf b a, hf a b]
    have h4 : (if b = a then matMul X Y b b + matMul Y X b b else 0) =
        (if a = b then matMul X Y a a + matMul Y X a a else 0) := by
      by_cases h : a = b
      · subst h; simp
      · have h' : b ≠ a := fun heq => h heq.symm
        simp [h, h']
    have h1 : matMul X Y b b = matMul Y X b b := (matMul_skew_diag_comm hX hY b).symm
    have h2 : matMul Y X a a = matMul X Y a a := matMul_skew_diag_comm hX hY a
    have h3 : X b a * Y a b = X a b * Y b a := by
      rw [hX b a, hY a b, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
    rw [h4, h1, h2, h3, Rat.add_comm (matMul Y X b b) (matMul X Y a a)]
  have h2K : 2 * killingForm X Y = sumFin (fun a => sumFin (fun b => f a b)) :=
    sumFin_lt_add_gt f hdiag hsym
  have hS1 : sumFin (fun a => sumFin (fun _ : Fin n => matMul X Y a a)) =
      (n : ℚ) * matTrace (matMul X Y) := by
    rw [sumFin_congr (fun a => sumFin_const (matMul X Y a a)), sumFin_mul_left]
    rfl
  have hS2 : sumFin (fun _ : Fin n => sumFin (fun b => matMul Y X b b)) =
      (n : ℚ) * matTrace (matMul X Y) := by
    rw [sumFin_const, ← matTrace_mul_comm]
    rfl
  have hS3 : sumFin (fun a => sumFin (fun b => 2 * (X a b * Y b a))) =
      2 * matTrace (matMul X Y) := by
    rw [sumFin_congr (fun a => sumFin_mul_left 2 (fun b => X a b * Y b a)), sumFin_mul_left]
    rfl
  have hS4 : sumFin (fun a => sumFin (fun b =>
      if a = b then matMul X Y a a + matMul Y X a a else 0)) =
      2 * matTrace (matMul X Y) := by
    rw [sumFin_congr (fun a => sumFin_ite_eq' a (fun _ => matMul X Y a a + matMul Y X a a)),
      sumFin_add]
    change matTrace (matMul X Y) + matTrace (matMul Y X) = 2 * matTrace (matMul X Y)
    rw [matTrace_mul_comm Y X, rat_two_mul]
  have hsum : sumFin (fun a => sumFin (fun b => f a b)) =
      2 * (((n : ℚ) - 2) * matTrace (matMul X Y)) := by
    rw [sumFin_congr (fun a => by
      rw [sumFin_congr (fun b => hf a b), sumFin_sub, sumFin_sub, sumFin_add]),
      sumFin_sub, sumFin_sub, sumFin_add, hS1, hS2, hS3, hS4]
    set T := matTrace (matMul X Y)
    rw [rat_sub_mul, rat_mul_sub, rat_two_mul ((n : ℚ) * T), ← Rat.mul_assoc]
    have h4 : (2 : ℚ) * 2 * T = 2 * T + 2 * T := by
      rw [Rat.mul_assoc 2 2 T, rat_two_mul (2 * T)]
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
      Rat.add_assoc, ← rat_neg_add, ← h4]
  have hne : (2 : ℚ) ≠ 0 := by decide
  exact rat_mul_left_cancel hne (h2K.trans hsum)

private theorem killingMetric_eq {n : Nat} {X Y : Mat n} (hX : IsSkew X) (hY : IsSkew Y) :
    killingMetric X Y = 2 * ((n : ℚ) - 2) * traceMetric X Y := by
  unfold killingMetric traceMetric
  rw [killingForm_eq hX hY, Rat.mul_comm 2 ((n : ℚ) - 2), Rat.mul_assoc ((n : ℚ) - 2) 2,
    Rat.div_def, ← Rat.mul_assoc 2, Rat.mul_comm 2, Rat.mul_assoc,
    Rat.mul_inv_cancel (2 : ℚ) (by decide), Rat.mul_one, Rat.mul_neg]

private theorem isSkew_skewBasis {n : Nat} (a b : Fin n) : IsSkew (skewBasis a b) := by
  intro i j
  unfold skewBasis
  rw [rat_neg_sub]
  have h1 : (i = a ∧ j = b) ↔ (j = b ∧ i = a) := and_comm
  have h2 : (i = b ∧ j = a) ↔ (j = a ∧ i = b) := and_comm
  simp only [h1, h2]

private theorem traceMetric_skewBasis {n : Nat} {a b c d : Fin n}
    (hab : a.val < b.val) (hcd : c.val < d.val) :
    traceMetric (skewBasis a b) (skewBasis c d) = if a = c ∧ b = d then 1 else 0 := by
  unfold traceMetric matTrace
  have hstep : ∀ i : Fin n,
      matMul (skewBasis a b) (skewBasis c d) i i =
      (if i = a then skewBasis c d b i else 0) - (if i = b then skewBasis c d a i else 0) :=
    fun i => matMul_skewBasis_left a b (skewBasis c d) i i
  rw [sumFin_congr hstep, sumFin_sub, sumFin_ite_eq a (fun i => skewBasis c d b i),
    sumFin_ite_eq b (fun i => skewBasis c d a i)]
  unfold skewBasis
  have hno1 : ¬ (b = c ∧ a = d) := by
    intro ⟨h1, h2⟩
    have hv1 := congrArg Fin.val h1
    have hv2 := congrArg Fin.val h2
    omega
  have hno2 : ¬ (a = d ∧ b = c) := fun ⟨h1, h2⟩ => hno1 ⟨h2, h1⟩
  rw [if_neg hno1, if_neg hno2, rat_zero_sub, rat_sub_zero]
  have heq : (b = d ∧ a = c) ↔ (a = c ∧ b = d) := and_comm
  by_cases h : a = c ∧ b = d
  · rw [if_pos (heq.2 h), if_pos h]
    rw [Rat.sub_eq_add_neg, rat_neg_add, Rat.neg_neg, ← rat_two_eq,
      Rat.div_def, Rat.mul_inv_cancel (2 : ℚ) (by decide)]
  · rw [if_neg (fun h' => h (heq.1 h')), if_neg h]
    rw [Rat.neg_zero, rat_sub_zero, Rat.neg_zero, Rat.div_def, Rat.zero_mul]

/-! ## Section 4: Explicit Negative Casimir Operator on `Q^n` -/

private theorem casimirOpTr_eq (n : Nat) :
    casimirOpTr n = matSmul ((n : ℚ) - 1) (matId n) := by
  funext i j
  unfold casimirOpTr matSmul matId
  let h : Fin n → Fin n → ℚ := fun a b =>
    if a = b then 0 else (if i = a ∧ j = a then (1 : ℚ) else 0) +
      (if i = b ∧ j = b then (1 : ℚ) else 0)
  have hlt : ∀ a b : Fin n, a.val < b.val →
      matMul (skewBasis a b) (skewBasis a b) i j = -h a b := by
    intro a b hab
    have hne : a ≠ b := fun heq => by subst heq; omega
    have hne' : b ≠ a := fun heq => hne heq.symm
    rw [matMul_skewBasis_left]
    unfold skewBasis
    have h1 : (if i = a then (if b = a ∧ j = b then (1 : ℚ) else 0) -
        (if b = b ∧ j = a then (1 : ℚ) else 0) else 0) =
        -(if i = a ∧ j = a then (1 : ℚ) else 0) := by
      simp only [hne', false_and, ↓reduceIte, true_and, rat_zero_sub]
      by_cases hia : i = a <;> by_cases hja : j = a <;> simp [hia, hja]
    have h2 : (if i = b then (if a = a ∧ j = b then (1 : ℚ) else 0) -
        (if a = b ∧ j = a then (1 : ℚ) else 0) else 0) =
        (if i = b ∧ j = b then (1 : ℚ) else 0) := by
      simp only [hne, false_and, ↓reduceIte, true_and, rat_sub_zero]
      by_cases hib : i = b <;> by_cases hjb : j = b <;> simp [hib, hjb]
    rw [h1, h2]
    simp only [h, if_neg hne, Rat.sub_eq_add_neg, rat_neg_add]
  have hneg : -sumFin (fun a => sumFin (fun b =>
      if a.val < b.val then matMul (skewBasis a b) (skewBasis a b) i j else 0)) =
      sumFin (fun a => sumFin (fun b => if a.val < b.val then h a b else 0)) := by
    rw [← sumFin_neg]
    apply sumFin_congr; intro a
    rw [← sumFin_neg]
    apply sumFin_congr; intro b
    by_cases hab : a.val < b.val
    · rw [if_pos hab, if_pos hab, hlt a b hab, Rat.neg_neg]
    · rw [if_neg hab, if_neg hab, Rat.neg_zero]
  rw [hneg]
  have hdiag : ∀ a, h a a = 0 := fun a => if_pos rfl
  have hsym : ∀ a b, h b a = h a b := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp [h]
    · have hba : b ≠ a := fun heq => hab heq.symm
      simp only [h, if_neg hab, if_neg hba, Rat.add_comm]
  have h2C := sumFin_lt_add_gt h hdiag hsym
  have hne2 : (2 : ℚ) ≠ 0 := by decide
  apply rat_mul_left_cancel hne2
  rw [h2C]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, Rat.mul_one]
    have hsplit : ∀ a b : Fin n, h a b =
        (if i = a then (1 : ℚ) else 0) + (if i = b then (1 : ℚ) else 0) -
        (if a = b then (if i = a then (1 : ℚ) else 0) + (if i = b then (1 : ℚ) else 0) else 0) := by
      intro a b
      by_cases hab : a = b
      · subst hab; simp [h]
      · simp [h, hab, rat_sub_zero]
    rw [sumFin_congr (fun a => by
      rw [sumFin_congr (fun b => hsplit a b), sumFin_sub, sumFin_add]),
      sumFin_sub, sumFin_add]
    have hA : sumFin (fun a => sumFin (fun _ : Fin n => if i = a then (1 : ℚ) else 0)) = (n : ℚ) := by
      rw [sumFin_congr (fun a => sumFin_const _), sumFin_mul_left, sumFin_ite_eq' i (fun _ => 1),
        Rat.mul_one]
    have hB : sumFin (fun _ : Fin n => sumFin (fun b => if i = b then (1 : ℚ) else 0)) = (n : ℚ) := by
      rw [sumFin_const, sumFin_ite_eq' i (fun _ => 1), Rat.mul_one]
    have hD : sumFin (fun a => sumFin (fun b =>
        if a = b then (if i = a then (1 : ℚ) else 0) + (if i = b then (1 : ℚ) else 0) else 0)) = 2 := by
      have hD1 : sumFin (fun a => sumFin (fun b =>
          if a = b then (if i = a then (1 : ℚ) else 0) + (if i = b then (1 : ℚ) else 0) else 0)) =
          sumFin (fun a => (if i = a then (1 : ℚ) else 0) + (if i = a then (1 : ℚ) else 0)) :=
        sumFin_congr (fun a => sumFin_ite_eq' a (fun b =>
          (if i = a then (1 : ℚ) else 0) + (if i = b then (1 : ℚ) else 0)))
      rw [hD1, sumFin_add, sumFin_ite_eq' i (fun _ => 1), ← rat_two_eq]
    rw [hA, hB, hD, rat_mul_sub, rat_two_mul, Rat.mul_one]
  · rw [if_neg hij, Rat.mul_zero, Rat.mul_zero]
    have hz : ∀ a b : Fin n, h a b = 0 := by
      intro a b
      by_cases hab : a = b
      · simp [h, hab]
      · have h1 : ¬ (i = a ∧ j = a) := fun ⟨h1, h2⟩ => hij (h1.trans h2.symm)
        have h2 : ¬ (i = b ∧ j = b) := fun ⟨h1, h2⟩ => hij (h1.trans h2.symm)
        simp [h, hab, h1, h2]
    rw [sumFin_congr (fun a => by rw [sumFin_congr (fun b => hz a b), sumFin_zero]), sumFin_zero]

private theorem casimirOpKilling_eq (n : Nat) :
    casimirOpKilling n = matSmul (((n : ℚ) - 1) / (2 * ((n : ℚ) - 2))) (matId n) := by
  unfold casimirOpKilling
  rw [casimirOpTr_eq n]
  funext i j
  unfold matSmul
  rw [Rat.div_def, Rat.div_def, Rat.one_mul, ← Rat.mul_assoc,
    Rat.mul_comm (2 * ((n : ℚ) - 2))⁻¹ ((n : ℚ) - 1)]

/-! ## Section 5: Freudenthal Casimir Minimum Theorem for `SO(n)` -/

private theorem sumFinInt_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFinInt f = sumFinInt g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinInt]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

private theorem sumFinInt_zero {n : Nat} : sumFinInt (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinInt, ih, Int.add_zero]

private theorem sumFinInt_nonneg {n : Nat} {f : Fin n → Int} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ sumFinInt f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumFinInt]
    have h1 := ih (fun i => hf i.castSucc)
    have h2 := hf (Fin.last k)
    omega

private theorem sumFinInt_eq_zero_of_nonneg {n : Nat} {f : Fin n → Int}
    (hf : ∀ i, 0 ≤ f i) (hsum : sumFinInt f = 0) : ∀ i, f i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
    simp only [sumFinInt] at hsum
    have h1 : 0 ≤ sumFinInt (fun i : Fin k => f i.castSucc) :=
      sumFinInt_nonneg (fun i => hf i.castSucc)
    have h2 : 0 ≤ f (Fin.last k) := hf (Fin.last k)
    have hsum1 : sumFinInt (fun i : Fin k => f i.castSucc) = 0 := by omega
    have hlast : f (Fin.last k) = 0 := by omega
    intro i
    by_cases hi : i.val = k
    · have heq : i = Fin.last k := Fin.ext hi
      rw [heq]; exact hlast
    · have hlt : i.val < k := by have := i.isLt; omega
      let i' : Fin k := ⟨i.val, hlt⟩
      have heq : i'.castSucc = i := Fin.ext rfl
      rw [← heq]
      exact ih (fun j => hf j.castSucc) hsum1 i'

private theorem sumFinInt_split_zero {m : Nat} (hm : 0 < m) (f : Fin m → Int) :
    sumFinInt f = f ⟨0, hm⟩ + sumFinInt (fun i : Fin m => if i.val = 0 then 0 else f i) := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [sumFinInt, Int.zero_add]
      have hlast : (Fin.last 0 : Fin 1) = ⟨0, hm⟩ := rfl
      rw [hlast]
      simp
    | succ k' =>
      have hk : 0 < k' + 1 := Nat.succ_pos k'
      change sumFinInt (fun i : Fin (k' + 1) => f i.castSucc) + f (Fin.last (k' + 1)) =
        f ⟨0, hm⟩ + (sumFinInt (fun i : Fin (k' + 1) =>
          if i.castSucc.val = 0 then 0 else f i.castSucc) +
          (if (Fin.last (k' + 1) : Fin (k' + 2)).val = 0 then 0 else f (Fin.last (k' + 1))))
      have hih := ih hk (fun i : Fin (k' + 1) => f i.castSucc)
      have hlast_ne : (Fin.last (k' + 1) : Fin (k' + 2)).val ≠ 0 := by
        simp [Fin.val_last]
      rw [if_neg hlast_ne, hih]
      have h0 : (⟨0, hk⟩ : Fin (k' + 1)).castSucc = (⟨0, hm⟩ : Fin (k' + 2)) := rfl
      rw [h0]
      have htail : sumFinInt (fun i : Fin (k' + 1) =>
          if i.castSucc.val = 0 then 0 else f i.castSucc) =
          sumFinInt (fun i : Fin (k' + 1) => if i.val = 0 then 0 else f i.castSucc) :=
        sumFinInt_congr (fun _ => rfl)
      rw [htail]
      omega

private theorem exists_ne_zero_of_ne {m : Nat} {f : Fin m → Int} (h : f ≠ fun _ => 0) :
    ∃ i : Fin m, f i ≠ 0 := by
  induction m with
  | zero =>
    exfalso; apply h; funext i; exact Fin.elim0 i
  | succ k ih =>
    by_cases hlast : f (Fin.last k) = 0
    · have h' : (fun i : Fin k => f i.castSucc) ≠ (fun _ => 0) := by
        intro heq
        apply h; funext i
        by_cases hi : i.val = k
        · have : i = Fin.last k := Fin.ext hi
          rw [this, hlast]
        · have hlt : i.val < k := by have := i.isLt; omega
          let i' : Fin k := ⟨i.val, hlt⟩
          have : i'.castSucc = i := Fin.ext rfl
          rw [← this]
          exact congrFun heq i'
      rcases ih h' with ⟨i, hi⟩
      exact ⟨i.castSucc, hi⟩
    · exact ⟨Fin.last k, hlast⟩

private theorem isDominantSO_stdWeight {n : Nat} :
    IsDominantSO n (stdWeight n) := by
  constructor
  · intro i j hij
    unfold stdWeight
    have hj0 : j.val ≠ 0 := by omega
    rw [if_neg hj0]
    by_cases hi0 : i.val = 0
    · rw [if_pos hi0]; split <;> omega
    · rw [if_neg hi0]; split <;> omega
  · intro _ i
    unfold stdWeight
    split <;> omega

private theorem stdWeight_ne_zero {n : Nat} (hn : 3 ≤ n) :
    stdWeight n ≠ (fun _ => 0) := by
  intro h
  have hr : 0 < n / 2 := by omega
  have h0 := congrFun h ⟨0, hr⟩
  simp [stdWeight] at h0

private theorem casimirTr_zero (n : Nat) : casimirTr n (fun _ => 0) = 0 := by
  unfold casimirTr
  trans (sumFinInt (fun _ : Fin (n / 2) => (0 : Int)))
  · apply sumFinInt_congr; intro _; simp
  · exact sumFinInt_zero

private theorem casimirTr_stdWeight {n : Nat} (hn : 3 ≤ n) :
    casimirTr n (stdWeight n) = (n : Int) - 1 := by
  have hr : 0 < n / 2 := by omega
  unfold casimirTr
  rw [sumFinInt_split_zero hr]
  have hrest : sumFinInt (fun i : Fin (n / 2) =>
      if i.val = 0 then 0 else stdWeight n i * (stdWeight n i + (n : Int) - 2 * ((i.val : Int) + 1))) = 0 := by
    trans (sumFinInt (fun _ : Fin (n / 2) => (0 : Int)))
    · apply sumFinInt_congr; intro i
      by_cases hi : i.val = 0
      · simp [hi]
      · simp [hi, stdWeight]
    · exact sumFinInt_zero
  rw [hrest, Int.add_zero]
  simp only [stdWeight, ↓reduceIte]
  omega

private theorem casimirKilling_stdWeight {n : Nat} (hn : 3 ≤ n) :
    casimirKilling n (stdWeight n) = ((n : ℚ) - 1) / (2 * ((n : ℚ) - 2)) := by
  unfold casimirKilling
  rw [casimirTr_stdWeight hn, Rat.intCast_sub, rat_natCast_eq_intCast]
  rfl

private theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hp : 0 ≤ x
  · exact Int.mul_nonneg hp hp
  · have h := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h
    exact h

private theorem dominant_term_nonneg {n : Nat} {lam : Fin (n / 2) → Int}
    (hdom : IsDominantSO n lam) (i : Fin (n / 2)) :
    0 ≤ lam i * (lam i + (n : Int) - 2 * ((i.val : Int) + 1)) ∧
    (lam i * (lam i + (n : Int) - 2 * ((i.val : Int) + 1)) = 0 ↔ lam i = 0) := by
  have hi_lt : i.val < n / 2 := i.isLt
  by_cases hlast : i.val + 1 = n / 2 ∧ n % 2 = 0
  · have hterm : lam i * (lam i + (n : Int) - 2 * ((i.val : Int) + 1)) = lam i * lam i := by
      have : lam i + (n : Int) - 2 * ((i.val : Int) + 1) = lam i := by omega
      rw [this]
    rw [hterm]
    constructor
    · exact int_mul_self_nonneg (lam i)
    · constructor
      · intro h
        by_cases h0 : lam i = 0
        · exact h0
        · exfalso
          have hpos : 0 < lam i * lam i := by
            by_cases hp : 0 < lam i
            · exact Int.mul_pos hp hp
            · have hn' : 0 < -lam i := by omega
              have := Int.mul_pos hn' hn'
              have heq : (-lam i) * (-lam i) = lam i * lam i := by
                rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
              omega
          omega
      · intro h; rw [h]; rfl
  · have hrho_pos : 0 < (n : Int) - 2 * ((i.val : Int) + 1) := by omega
    have hlam_nonneg : 0 ≤ lam i := by
      by_cases hodd : n % 2 = 1
      · exact hdom.2 hodd i
      · have heven : n % 2 = 0 := by omega
        have hj_lt : n / 2 - 1 < n / 2 := by omega
        let j : Fin (n / 2) := ⟨n / 2 - 1, hj_lt⟩
        have hij : i.val < j.val := by
          simp only [j]
          omega
        have hrel := hdom.1 i j hij
        have hj_cond : j.val + 1 = n / 2 ∧ n % 2 = 0 := by
          simp only [j]; omega
        rw [if_pos hj_cond] at hrel
        omega
    constructor
    · exact Int.mul_nonneg hlam_nonneg (by omega)
    · constructor
      · intro h
        by_cases h0 : lam i = 0
        · exact h0
        · exfalso
          have hpos : 0 < lam i * (lam i + (n : Int) - 2 * ((i.val : Int) + 1)) :=
            Int.mul_pos (by omega) (by omega)
          omega
      · intro h; rw [h, Int.zero_mul]

private theorem dominant_first_ge_one {n : Nat} (hn : 3 ≤ n) {lam : Fin (n / 2) → Int}
    (hdom : IsDominantSO n lam) (hne : lam ≠ fun _ => 0) :
    1 ≤ lam ⟨0, by omega⟩ := by
  have hr : 0 < n / 2 := by omega
  let i0 : Fin (n / 2) := ⟨0, hr⟩
  show 1 ≤ lam i0
  rcases exists_ne_zero_of_ne hne with ⟨j, hj⟩
  by_cases hj0 : j.val = 0
  · have heq : j = i0 := Fin.ext hj0
    rw [heq] at hj
    have hnn : 0 ≤ lam i0 := by
      by_cases hodd : n % 2 = 1
      · exact hdom.2 hodd i0
      · have heven : n % 2 = 0 := by omega
        have hj_lt : n / 2 - 1 < n / 2 := by omega
        let jlast : Fin (n / 2) := ⟨n / 2 - 1, hj_lt⟩
        have h0lt : i0.val < jlast.val := by simp [i0, jlast]; omega
        have hrel := hdom.1 i0 jlast h0lt
        have hcond : jlast.val + 1 = n / 2 ∧ n % 2 = 0 := by simp [jlast]; omega
        rw [if_pos hcond] at hrel
        omega
    omega
  · have h0lt : i0.val < j.val := by simp [i0]; omega
    have hrel := hdom.1 i0 j h0lt
    by_cases hcond : j.val + 1 = n / 2 ∧ n % 2 = 0
    · rw [if_pos hcond] at hrel
      omega
    · rw [if_neg hcond] at hrel
      have hj_nn : 0 ≤ lam j := by
        by_cases hodd : n % 2 = 1
        · exact hdom.2 hodd j
        · have heven : n % 2 = 0 := by omega
          have hj_lt : n / 2 - 1 < n / 2 := by omega
          let jlast : Fin (n / 2) := ⟨n / 2 - 1, hj_lt⟩
          have hjlt : j.val < jlast.val := by simp [jlast]; omega
          have hrel2 := hdom.1 j jlast hjlt
          have hcond2 : jlast.val + 1 = n / 2 ∧ n % 2 = 0 := by simp [jlast]; omega
          rw [if_pos hcond2] at hrel2
          omega
      omega

private theorem casimirTr_min {n : Nat} (hn : 3 ≤ n) {lam : Fin (n / 2) → Int}
    (hdom : IsDominantSO n lam) (hne : lam ≠ fun _ => 0) :
    (n : Int) - 1 ≤ casimirTr n lam ∧
    (casimirTr n lam = (n : Int) - 1 ↔ lam = stdWeight n) := by
  have hr : 0 < n / 2 := by omega
  let i0 : Fin (n / 2) := ⟨0, hr⟩
  have h1 : 1 ≤ lam i0 := dominant_first_ge_one hn hdom hne
  let term : Fin (n / 2) → Int := fun i => lam i * (lam i + (n : Int) - 2 * ((i.val : Int) + 1))
  have hsplit : casimirTr n lam = term i0 + sumFinInt (fun i => if i.val = 0 then 0 else term i) :=
    sumFinInt_split_zero hr term
  have hrest_nn : 0 ≤ sumFinInt (fun i => if i.val = 0 then 0 else term i) :=
    sumFinInt_nonneg (fun i => by
      by_cases hi : i.val = 0
      · simp [hi]
      · simp only [if_neg hi]; exact (dominant_term_nonneg hdom i).1)
  have hsimp : term i0 = lam i0 * (lam i0 + ((n : Int) - 2)) := by
    simp only [term, i0]
    congr 1
    omega
  have hfirst_ge : (n : Int) - 1 ≤ term i0 := by
    rw [hsimp]
    have hprod : 1 * (1 + ((n : Int) - 2)) ≤ lam i0 * (lam i0 + ((n : Int) - 2)) := by
      have hd1 : 0 ≤ (lam i0 - 1) * (lam i0 + ((n : Int) - 2)) :=
        Int.mul_nonneg (by omega) (by omega)
      have hdiff : lam i0 * (lam i0 + ((n : Int) - 2)) - 1 * (1 + ((n : Int) - 2)) =
          (lam i0 - 1) * (lam i0 + ((n : Int) - 2)) + (lam i0 - 1) := by
        rw [Int.sub_mul, Int.one_mul, Int.one_mul]
        omega
      omega
    omega
  constructor
  · omega
  · constructor
    · intro heq
      have hterm0 : term i0 = (n : Int) - 1 := by omega
      have hrest0 : sumFinInt (fun i => if i.val = 0 then 0 else term i) = 0 := by omega
      have hlam0 : lam i0 = 1 := by
        rw [hsimp] at hterm0
        by_cases hle1 : lam i0 = 1
        · exact hle1
        · exfalso
          have hge2 : 2 ≤ lam i0 := by omega
          have hbig : 2 * (2 + ((n : Int) - 2)) ≤ lam i0 * (lam i0 + ((n : Int) - 2)) := by
            have hd1 : 0 ≤ (lam i0 - 2) * (lam i0 + ((n : Int) - 2)) :=
              Int.mul_nonneg (by omega) (by omega)
            have hdiff : lam i0 * (lam i0 + ((n : Int) - 2)) - 2 * (2 + ((n : Int) - 2)) =
                (lam i0 - 2) * (lam i0 + ((n : Int) - 2)) + 2 * (lam i0 - 2) := by
              rw [Int.sub_mul]
              omega
            omega
          omega
      have hall0 := sumFinInt_eq_zero_of_nonneg (fun i => by
        by_cases hi : i.val = 0
        · simp [hi]
        · simp only [if_neg hi]; exact (dominant_term_nonneg hdom i).1) hrest0
      funext i
      unfold stdWeight
      by_cases hi : i.val = 0
      · rw [if_pos hi]
        have : i = i0 := Fin.ext hi
        rw [this]; exact hlam0
      · rw [if_neg hi]
        have hti := hall0 i
        rw [if_neg hi] at hti
        exact (dominant_term_nonneg hdom i).2.1 hti
    · intro heq
      rw [heq]
      exact casimirTr_stdWeight hn

private theorem casimirKilling_min {n : Nat} (hn : 3 ≤ n) {lam : Fin (n / 2) → Int}
    (hdom : IsDominantSO n lam) (hne : lam ≠ fun _ => 0) :
    ((n : ℚ) - 1) / (2 * ((n : ℚ) - 2)) ≤ casimirKilling n lam ∧
    (casimirKilling n lam = ((n : ℚ) - 1) / (2 * ((n : ℚ) - 2)) ↔ lam = stdWeight n) := by
  have hpos := rat_two_mul_sub_two_pos hn
  have hne0 := rat_two_mul_sub_two_ne_zero hn
  have htr := casimirTr_min hn hdom hne
  have hcast : ((n : ℚ) - 1) = ((((n : Int) - 1 : Int)) : ℚ) := by
    rw [Rat.intCast_sub, rat_natCast_eq_intCast]; rfl
  unfold casimirKilling
  constructor
  · rw [rat_div_le_div_iff hpos, hcast, rat_intCast_le_iff]
    exact htr.1
  · rw [rat_div_eq_div_iff hne0, hcast, Rat.intCast_inj]
    exact htr.2

/-! ## Section 6: Explicit `SO(3)` Spectrum -/

private theorem so3_spectrum (k : Nat) :
    IsDominantSO 3 (fun _ => (k : Int)) ∧
    casimirTr 3 (fun _ => (k : Int)) = (k : Int) * ((k : Int) + 1) ∧
    casimirKilling 3 (fun _ => (k : Int)) = ((k : ℚ) * ((k : ℚ) + 1)) / 2 := by
  have htr : casimirTr 3 (fun _ => (k : Int)) = (k : Int) * ((k : Int) + 1) := by
    change 0 + (k : Int) * ((k : Int) + (3 : Int) - 2 * ((0 : Int) + 1)) = (k : Int) * ((k : Int) + 1)
    rw [Int.zero_add]
    congr 1
    omega
  refine ⟨?_, htr, ?_⟩
  · constructor
    · intro i j hij
      have := i.isLt; have := j.isLt; omega
    · intro _ _
      dsimp
      omega
  · unfold casimirKilling
    rw [htr, Rat.intCast_mul, Rat.intCast_add, ← rat_natCast_eq_intCast]
    have hden : (2 : ℚ) * (((3 : Nat) : ℚ) - 2) = 2 := by
      have h32 : (((3 : Nat) : ℚ) - 2) = (((3 - 2 : Int) : ℚ)) := (Rat.intCast_sub 3 2).symm
      rw [h32]
      exact Rat.mul_one 2
    rw [hden]
    rfl

/-! ## Section 7: `Spin(n)` Spin Representation Comparison and `n = 8` Triality -/

private theorem sumFin_spin_aux (r : Nat) (c : ℚ) :
    sumFin (fun i : Fin r => (1 / 2 : ℚ) * (c - 2 * ((i.val : ℚ) + 1))) =
      ((r : ℚ) * (c - (r : ℚ) - 1)) / 2 := by
  induction r with
  | zero =>
    simp [sumFin]
    rw [Rat.div_def, Rat.zero_mul]
  | succ k ih =>
    simp only [sumFin, Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hhalf : (1 / 2 : ℚ) * (c - 2 * (((k : ℚ) + 1))) = (c - 2 * ((k : ℚ) + 1)) / 2 := by
      rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
    rw [hhalf, ← rat_add_div]
    apply congrArg (· / 2)
    rw [Rat.natCast_add, rat_natCast_one]
    set x : ℚ := (k : ℚ)
    have h1 : (x + 1) * (c - (x + 1) - 1) =
        x * c - x * x - x - x + c - x - 1 - 1 := by
      rw [Rat.add_mul, Rat.one_mul, rat_mul_sub, rat_mul_sub, Rat.mul_add, Rat.mul_one,
        Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
        Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
        Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, rat_neg_add, rat_neg_add]
      ac_rfl
    have h2 : x * (c - x - 1) + (c - 2 * (x + 1)) =
        x * c - x * x - x - x + c - x - 1 - 1 := by
      rw [rat_mul_sub, rat_mul_sub, Rat.mul_one, Rat.mul_add, Rat.mul_one, rat_two_mul x]
      simp only [Rat.sub_eq_add_neg, rat_neg_add, rat_two_eq]
      ac_rfl
    rw [h1, h2]

private theorem casimirTrRat_spinWeight (n : Nat) :
    casimirTrRat n (spinWeight n) = ((n : ℚ) * ((n : ℚ) - 1)) / 8 := by
  unfold casimirTrRat spinWeight
  have h1 : sumFin (fun i : Fin (n / 2) =>
      (1 / 2 : ℚ) * (1 / 2 + (n : ℚ) - 2 * ((i.val : ℚ) + 1))) =
      (((n / 2 : Nat) : ℚ) * ((1 / 2 + (n : ℚ)) - ((n / 2 : Nat) : ℚ) - 1)) / 2 :=
    sumFin_spin_aux (n / 2) (1 / 2 + (n : ℚ))
  rw [h1, rat_eight_eq, ← rat_div_div]
  apply congrArg (· / 2)
  have h4ne : (4 : ℚ) ≠ 0 := by decide
  apply rat_mul_left_cancel h4ne
  rw [Rat.mul_comm 4 (((n : ℚ) * ((n : ℚ) - 1)) / 4), Rat.div_mul_cancel h4ne]
  have hdiv : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
  set r : Nat := n / 2
  have hrem : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hrem with heven | hodd
  · have hn : (n : ℚ) = 2 * (r : ℚ) := by
      have : n = 2 * r := by omega
      rw [this, Rat.natCast_mul]; rfl
    rw [hn]
    set x : ℚ := (r : ℚ)
    have hA : (1 / 2 : ℚ) + 2 * x - x - 1 = x - 1 / 2 := by
      rw [rat_two_mul x, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
      calc (1 / 2 : ℚ) + (x + x) + -x + -1
          = x + (x + -x) + ((1 / 2 : ℚ) + -1) := by ac_rfl
        _ = x + 0 + -(1 / 2 : ℚ) := by rw [Rat.add_neg_cancel, rat_half_add_neg_one]
        _ = x + -(1 / 2 : ℚ) := by rw [Rat.add_zero]
    have h4x : (4 : ℚ) * (x * x) = 2 * x * (2 * x) := by
      rw [rat_four_eq, Rat.mul_assoc, ← Rat.mul_assoc 2 x x, Rat.mul_comm 2 x,
        Rat.mul_assoc x 2 x, ← Rat.mul_assoc, Rat.mul_comm x 2]
    have h4half : (4 : ℚ) * (x * (1 / 2)) = 2 * x := by
      rw [← Rat.mul_assoc, Rat.mul_comm 4 x, Rat.mul_assoc, rat_four_mul_half, Rat.mul_comm]
    rw [hA, rat_mul_sub, rat_mul_sub, rat_mul_sub, Rat.mul_one, h4x, h4half]
  · have hn : (n : ℚ) = 2 * (r : ℚ) + 1 := by
      have : n = 2 * r + 1 := by omega
      rw [this, Rat.natCast_add, Rat.natCast_mul]; rfl
    rw [hn]
    set x : ℚ := (r : ℚ)
    have hA : (1 / 2 : ℚ) + (2 * x + 1) - x - 1 = x + 1 / 2 := by
      rw [rat_two_mul x, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
      calc (1 / 2 : ℚ) + (x + x + 1) + -x + -1
          = x + (x + -x) + (1 + -1) + (1 / 2 : ℚ) := by ac_rfl
        _ = x + 0 + 0 + (1 / 2 : ℚ) := by rw [Rat.add_neg_cancel, Rat.add_neg_cancel]
        _ = x + (1 / 2 : ℚ) := by rw [Rat.add_zero, Rat.add_zero]
    have hB : 2 * x + 1 - 1 = 2 * x := by
      rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
    have h4x : (4 : ℚ) * (x * x) = 2 * x * (2 * x) := by
      rw [rat_four_eq, Rat.mul_assoc, ← Rat.mul_assoc 2 x x, Rat.mul_comm 2 x,
        Rat.mul_assoc x 2 x, ← Rat.mul_assoc, Rat.mul_comm x 2]
    have h4half : (4 : ℚ) * (x * (1 / 2)) = 2 * x := by
      rw [← Rat.mul_assoc, Rat.mul_comm 4 x, Rat.mul_assoc, rat_four_mul_half, Rat.mul_comm]
    rw [hA, hB, Rat.mul_add, Rat.mul_add, Rat.add_mul, Rat.one_mul, h4x, h4half]

private theorem casimirKillingRat_spinWeight (n : Nat) :
    casimirKillingRat n (spinWeight n) =
      ((n : ℚ) * ((n : ℚ) - 1)) / (16 * ((n : ℚ) - 2)) := by
  unfold casimirKillingRat
  rw [casimirTrRat_spinWeight n, rat_div_div, ← Rat.mul_assoc, rat_eight_mul_two]

private theorem spin_comparison (n : Nat) (hn : 3 ≤ n) :
    casimirTrRat n (spinWeight n) = ((n : ℚ) * ((n : ℚ) - 1)) / 8 ∧
    casimirKillingRat n (spinWeight n) =
      ((n : ℚ) * ((n : ℚ) - 1)) / (16 * ((n : ℚ) - 2)) ∧
    (casimirTrRat n (spinWeight n) < (n : ℚ) - 1 ↔ n < 8) ∧
    (casimirTrRat n (spinWeight n) = (n : ℚ) - 1 ↔ n = 8) ∧
    (casimirTrRat n (spinWeight n) > (n : ℚ) - 1 ↔ 8 < n) ∧
    (casimirKillingRat n (spinWeight n) < ((n : ℚ) - 1) / (2 * ((n : ℚ) - 2)) ↔ n < 8) ∧
    (casimirKillingRat n (spinWeight n) = ((n : ℚ) - 1) / (2 * ((n : ℚ) - 2)) ↔ n = 8) ∧
    (casimirKillingRat n (spinWeight n) > ((n : ℚ) - 1) / (2 * ((n : ℚ) - 2)) ↔ 8 < n) := by
  have htr := casimirTrRat_spinWeight n
  have hkil := casimirKillingRat_spinWeight n
  have h8pos : (0 : ℚ) < 8 := by decide
  have h8ne : (8 : ℚ) ≠ 0 := by decide
  have hden_pos := rat_two_mul_sub_two_pos hn
  have hden_ne := rat_two_mul_sub_two_ne_zero hn
  have hstd8 : (n : ℚ) - 1 = (8 * ((n : ℚ) - 1)) / 8 :=
    (rat_mul_div_cancel_left ((n : ℚ) - 1) 8 h8ne).symm
  have hdiff_lt : ((n : ℚ) * ((n : ℚ) - 1)) < 8 * ((n : ℚ) - 1) ↔ n < 8 := by
    rw [Rat.lt_iff_sub_pos, ← rat_sub_mul]
    have hcast : (8 - (n : ℚ)) * ((n : ℚ) - 1) =
        (((8 - (n : Int)) * ((n : Int) - 1) : Int) : ℚ) := by
      rw [Rat.intCast_mul, Rat.intCast_sub, Rat.intCast_sub, rat_natCast_eq_intCast]
      rfl
    rw [hcast, rat_intCast_pos_iff]
    constructor
    · intro h
      by_cases hlt : n < 8
      · exact hlt
      · exfalso
        have hle : ((8 - (n : Int)) * ((n : Int) - 1)) ≤ 0 := by
          have := Int.mul_nonneg (show 0 ≤ (n : Int) - 8 by omega) (show 0 ≤ (n : Int) - 1 by omega)
          have hneg : (8 - (n : Int)) * ((n : Int) - 1) = -(((n : Int) - 8) * ((n : Int) - 1)) := by
            rw [← Int.neg_mul]; congr 1; omega
          omega
        omega
    · intro hlt
      exact Int.mul_pos (by omega) (by omega)
  have hdiff_gt : 8 * ((n : ℚ) - 1) < ((n : ℚ) * ((n : ℚ) - 1)) ↔ 8 < n := by
    rw [Rat.lt_iff_sub_pos, ← rat_sub_mul]
    have hcast : ((n : ℚ) - 8) * ((n : ℚ) - 1) =
        ((((n : Int) - 8) * ((n : Int) - 1) : Int) : ℚ) := by
      rw [Rat.intCast_mul, Rat.intCast_sub, Rat.intCast_sub, rat_natCast_eq_intCast]
      rfl
    rw [hcast, rat_intCast_pos_iff]
    constructor
    · intro h
      by_cases hgt : 8 < n
      · exact hgt
      · exfalso
        have hle : (((n : Int) - 8) * ((n : Int) - 1)) ≤ 0 := by
          have := Int.mul_nonneg (show 0 ≤ 8 - (n : Int) by omega) (show 0 ≤ (n : Int) - 1 by omega)
          have hneg : ((n : Int) - 8) * ((n : Int) - 1) = -((8 - (n : Int)) * ((n : Int) - 1)) := by
            rw [← Int.neg_mul]; congr 1; omega
          omega
        omega
    · intro hgt
      exact Int.mul_pos (by omega) (by omega)
  have hdiff_eq : ((n : ℚ) * ((n : ℚ) - 1)) = 8 * ((n : ℚ) - 1) ↔ n = 8 := by
    have hsub : ((n : ℚ) - 1) ≠ 0 := by
      have hc : ((n : ℚ) - 1) = ((((n : Int) - 1 : Int)) : ℚ) := by
        rw [Rat.intCast_sub, rat_natCast_eq_intCast]; rfl
      rw [hc]
      intro h0
      have h0' : ((((n : Int) - 1 : Int)) : ℚ) = ((0 : Int) : ℚ) := h0
      have h1 : (n : Int) - 1 = 0 := (Rat.intCast_inj).1 h0'
      omega
    constructor
    · intro heq
      have h1 : (n : ℚ) = 8 := by
        rw [Rat.mul_comm (n : ℚ), Rat.mul_comm 8] at heq
        exact rat_mul_left_cancel hsub heq
      have h2 : (n : ℚ) = ((8 : Nat) : ℚ) := h1
      exact (Rat.natCast_inj).1 h2
    · intro heq; subst heq; rfl
  have htr_lt : casimirTrRat n (spinWeight n) < (n : ℚ) - 1 ↔ n < 8 := by
    rw [htr]
    conv => lhs; rhs; rw [hstd8]
    rw [rat_div_lt_div_iff h8pos]
    exact hdiff_lt
  have htr_eq : casimirTrRat n (spinWeight n) = (n : ℚ) - 1 ↔ n = 8 := by
    rw [htr]
    conv => lhs; rhs; rw [hstd8]
    rw [rat_div_eq_div_iff h8ne]
    exact hdiff_eq
  have htr_gt : casimirTrRat n (spinWeight n) > (n : ℚ) - 1 ↔ 8 < n := by
    show (n : ℚ) - 1 < casimirTrRat n (spinWeight n) ↔ 8 < n
    rw [htr]
    conv => lhs; lhs; rw [hstd8]
    rw [rat_div_lt_div_iff h8pos]
    exact hdiff_gt
  refine ⟨htr, hkil, htr_lt, htr_eq, htr_gt, ?_, ?_, ?_⟩
  · unfold casimirKillingRat
    rw [rat_div_lt_div_iff hden_pos]
    exact htr_lt
  · unfold casimirKillingRat
    rw [rat_div_eq_div_iff hden_ne]
    exact htr_eq
  · show ((n : ℚ) - 1) / (2 * ((n : ℚ) - 2)) < casimirKillingRat n (spinWeight n) ↔ 8 < n
    unfold casimirKillingRat
    rw [rat_div_lt_div_iff hden_pos]
    exact htr_gt

/-! ## Section 8: Assembly of `OMA.S_mo_490146.main` -/

private theorem main_proved : type_of% @OMA.S_mo_490146.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n X Y hX hY
    exact ⟨killingForm_eq hX hY, killingMetric_eq hX hY⟩
  · intro n a b c d hab hcd
    exact ⟨isSkew_skewBasis a b, traceMetric_skewBasis hab hcd⟩
  · intro n _hn
    exact ⟨casimirOpTr_eq n, casimirOpKilling_eq n⟩
  · intro n hn
    refine ⟨isDominantSO_stdWeight, stdWeight_ne_zero hn, casimirTr_zero n,
      casimirTr_stdWeight hn, casimirKilling_stdWeight hn, ?_⟩
    intro lam hdom hne
    have htr := casimirTr_min hn hdom hne
    have hkil := casimirKilling_min hn hdom hne
    exact ⟨⟨htr.1, hkil.1⟩, htr.2, hkil.2⟩
  · exact so3_spectrum
  · exact spin_comparison

end OMA.P_mo_490146

theorem OMA.solution : type_of% @OMA.S_mo_490146.main :=
  OMA.P_mo_490146.main_proved
