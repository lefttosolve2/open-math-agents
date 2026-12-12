import OMAStatements.S_mo_430264

namespace OMA.P_mo_430264

open OMA.S_mo_430264

/-! ### Section 1: Elementary Rat & Sum Helpers -/

private theorem rat_sub_self (a : Rat) : a - a = 0 := by
  rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]

private theorem rat_neg_zero : -(0 : Rat) = 0 := by
  have h : (0 : Rat) + -(0 : Rat) = 0 := Rat.add_neg_cancel 0
  rw [Rat.zero_add] at h
  exact h

private theorem rat_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, rat_neg_zero, Rat.add_zero]

private theorem rat_sub_eq_zero_iff (a b : Rat) : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 : (a - b) + b = 0 + b := by rw [h]
    rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.zero_add] at h1
    exact h1
  · intro h
    rw [h, rat_sub_self]

private theorem rat_neg_add_distrib (a b : Rat) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    calc (a + b) + (-a + -b)
        = (a + -a) + (b + -b) := by
            rw [Rat.add_assoc, ← Rat.add_assoc b (-a), Rat.add_comm b (-a),
              Rat.add_assoc (-a) b, ← Rat.add_assoc]
      _ = 0 + 0 := by rw [Rat.add_neg_cancel, Rat.add_neg_cancel]
      _ = 0 := Rat.add_zero 0
  have h2 : -(a + b) + ((a + b) + (-a + -b)) = -(a + b) + 0 := by rw [h]
  rw [← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add, Rat.add_zero] at h2
  exact h2.symm

private theorem rat_neg_neg (a : Rat) : -(-a) = a := by
  have h : -(-a) + (-a + a) = -(-a) + 0 := by rw [Rat.neg_add_cancel]
  rw [← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add, Rat.add_zero] at h
  exact h.symm

private theorem rat_sub_add_cancel (a b : Rat) : (a - b) + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]

private theorem rat_add_sub_cancel (a b : Rat) : (a + b) - b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]

private theorem rat_intCast_add (a b : Int) : ((a + b : Int) : Rat) = (a : Rat) + (b : Rat) :=
  Rat.intCast_add a b

private theorem rat_intCast_neg (a : Int) : ((-a : Int) : Rat) = -(a : Rat) :=
  Rat.intCast_neg a

private theorem rat_two_eq_one_add_one : (2 : Rat) = 1 + 1 := by
  have h : ((1 + 1 : Int) : Rat) = (1 : Rat) + (1 : Rat) := rat_intCast_add 1 1
  exact h

private theorem rat_two_mul_eq_zero (x : Rat) (h : x + x = 0) : x = 0 := by
  have h2 : (2 : Rat) * x = 0 := by
    rw [rat_two_eq_one_add_one, Rat.add_mul, Rat.one_mul]
    exact h
  have hne : (2 : Rat) ≠ 0 := by
    intro h0
    have h1 : (2 : Int) = 0 := Rat.intCast_inj.mp h0
    omega
  have h3 : (2 : Rat)⁻¹ * ((2 : Rat) * x) = (2 : Rat)⁻¹ * 0 := by rw [h2]
  rw [← Rat.mul_assoc, Rat.mul_comm (2 : Rat)⁻¹, Rat.mul_inv_cancel 2 hne,
    Rat.one_mul, Rat.mul_zero] at h3
  exact h3

private theorem rat_nat_succ_ne_zero (n : Nat) : (((n + 1 : Nat) : Int) : Rat) ≠ 0 := by
  intro h
  have h1 : ((n + 1 : Nat) : Int) = 0 := Rat.intCast_inj.mp h
  omega

private theorem rat_mul_div_cancel_left (a b : Rat) (ha : a ≠ 0) : (a * b) / a = b := by
  rw [Rat.div_def, Rat.mul_comm a b, Rat.mul_assoc, Rat.mul_inv_cancel a ha, Rat.mul_one]

private theorem sumRat_congr (n : Nat) {f g : Nat → Rat} (h : ∀ k, k ≤ n → f k = g k) :
    sumRat n f = sumRat n g := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ m ih =>
      simp only [sumRat]
      rw [ih (fun k hk => h k (Nat.le_succ_of_le hk)), h (m + 1) (Nat.le_refl _)]

private theorem sumRat_zero (n : Nat) {f : Nat → Rat} (h : ∀ k, k ≤ n → f k = 0) :
    sumRat n f = 0 := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ m ih =>
      simp only [sumRat, ih (fun k hk => h k (Nat.le_succ_of_le hk)), h (m + 1) (Nat.le_refl _),
        Rat.add_zero]

private theorem sumRat_add (n : Nat) (f g : Nat → Rat) :
    sumRat n (fun k => f k + g k) = sumRat n f + sumRat n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [sumRat, ih]
      rw [Rat.add_assoc, ← Rat.add_assoc (sumRat m g), Rat.add_comm (sumRat m g) (f (m + 1)),
        Rat.add_assoc (f (m + 1)), ← Rat.add_assoc]

private theorem sumRat_neg (n : Nat) (f : Nat → Rat) :
    sumRat n (fun k => -f k) = -sumRat n f := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [sumRat, ih, rat_neg_add_distrib]

private theorem sumRat_mul_left (n : Nat) (c : Rat) (f : Nat → Rat) :
    sumRat n (fun k => c * f k) = c * sumRat n f := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [sumRat, ih, Rat.mul_add]

private theorem sumRat_mul_right (n : Nat) (c : Rat) (f : Nat → Rat) :
    sumRat n (fun k => f k * c) = sumRat n f * c := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [sumRat, ih, Rat.add_mul]

private theorem sumRat_extend (n m : Nat) (hnm : n ≤ m) (f : Nat → Rat)
    (hz : ∀ k, n < k → k ≤ m → f k = 0) :
    sumRat m f = sumRat n f := by
  induction m with
  | zero =>
      have : n = 0 := Nat.eq_zero_of_le_zero hnm
      subst this; rfl
  | succ k ih =>
      if hle : n ≤ k then
        simp only [sumRat]
        rw [hz (k + 1) (Nat.lt_succ_of_le hle) (Nat.le_refl _), Rat.add_zero]
        exact ih hle (fun j hj1 hj2 => hz j hj1 (Nat.le_succ_of_le hj2))
      else
        have heq : n = k + 1 := Nat.le_antisymm hnm (Nat.succ_le_of_lt (Nat.lt_of_not_le hle))
        subst heq; rfl

private theorem sumRat_rev (n : Nat) (f : Nat → Rat) :
    sumRat n (fun k => f (n - k)) = sumRat n f := by
  induction n with
  | zero => rfl
  | succ m ih =>
      have hsplit : ∀ k (g : Nat → Rat), sumRat (k + 1) g = g 0 + sumRat k (fun i => g (i + 1)) := by
        intro k g
        induction k with
        | zero => rfl
        | succ l ihl =>
            simp only [sumRat] at ihl ⊢
            rw [ihl, Rat.add_assoc]
      rw [hsplit m (fun k => f (m + 1 - k))]
      have h1 : m + 1 - 0 = m + 1 := Nat.sub_zero (m + 1)
      rw [h1]
      have h2 : sumRat m (fun i => f (m + 1 - (i + 1))) = sumRat m (fun i => f (m - i)) :=
        sumRat_congr m (fun i _ => by rw [Nat.succ_sub_succ])
      rw [h2, ih, Rat.add_comm]
      rfl

private theorem sumRat_swap (n : Nat) (f : Nat → Nat → Rat) :
    sumRat n (fun i => sumRat (n - i) (fun j => f i j)) =
    sumRat n (fun k => sumRat k (fun i => f i (k - i))) := by
  induction n with
  | zero => rfl
  | succ m ih =>
      have hL : sumRat (m + 1) (fun i => sumRat (m + 1 - i) (fun j => f i j)) =
          sumRat m (fun i => sumRat (m - i) (fun j => f i j)) +
          sumRat (m + 1) (fun i => f i (m + 1 - i)) := by
        simp only [sumRat, Nat.sub_self]
        have hstep : sumRat m (fun i => sumRat (m + 1 - i) (fun j => f i j)) =
            sumRat m (fun i => sumRat (m - i) (fun j => f i j) + f i (m + 1 - i)) := by
          refine sumRat_congr m ?_
          intro i hi
          have hsub : m + 1 - i = (m - i) + 1 := by omega
          rw [hsub]
          rfl
        rw [hstep, sumRat_add, Rat.add_assoc]
      rw [hL, ih]
      rfl

/-! ### Section 2: Part 1 — General QAlgOps Helpers & Connes' Theorems -/

private theorem qalg_add_zero {α : Type} {ops : QAlgOps α} (hA : IsQAlg ops) (a : α) :
    ops.add a ops.zero = a := by
  rw [hA.add_comm, hA.zero_add]

private theorem qalg_neg_add {α : Type} {ops : QAlgOps α} (hA : IsQAlg ops) (a : α) :
    ops.add (ops.neg a) a = ops.zero := by
  rw [hA.add_comm, hA.add_neg]

private theorem qalg_add_left_cancel {α : Type} {ops : QAlgOps α} (hA : IsQAlg ops)
    {a b c : α} (h : ops.add a b = ops.add a c) : b = c := by
  have h1 : ops.add (ops.neg a) (ops.add a b) = ops.add (ops.neg a) (ops.add a c) := by rw [h]
  rw [← hA.add_assoc, ← hA.add_assoc, qalg_neg_add hA, hA.zero_add, hA.zero_add] at h1
  exact h1

private theorem qalg_zero_mul {α : Type} {ops : QAlgOps α} (hA : IsQAlg ops) (a : α) :
    ops.mul ops.zero a = ops.zero := by
  apply qalg_add_left_cancel hA (a := ops.mul ops.zero a)
  rw [← hA.right_distrib, hA.zero_add, qalg_add_zero hA]

private theorem qalg_mul_zero {α : Type} {ops : QAlgOps α} (hA : IsQAlg ops) (a : α) :
    ops.mul a ops.zero = ops.zero := by
  apply qalg_add_left_cancel hA (a := ops.mul a ops.zero)
  rw [← hA.left_distrib, hA.zero_add, qalg_add_zero hA]

private theorem cyc_zero_1 {α : Type} {ops : QAlgOps α} (hA : IsQAlg ops)
    {τ : α → α → α → Rat} (hτ : IsCyclic2Cocycle ops τ) (b c : α) :
    τ ops.zero b c = 0 := by
  have h : τ ops.zero b c = τ ops.zero b c + τ ops.zero b c := by
    conv => lhs; rw [← hA.zero_add ops.zero]
    exact hτ.1 ops.zero ops.zero b c
  have h2 : τ ops.zero b c - τ ops.zero b c = (τ ops.zero b c + τ ops.zero b c) - τ ops.zero b c := by
    rw [← h]
  rw [rat_sub_self, rat_add_sub_cancel] at h2
  exact h2.symm

private theorem cyc_neg_1 {α : Type} {ops : QAlgOps α} (hA : IsQAlg ops)
    {τ : α → α → α → Rat} (hτ : IsCyclic2Cocycle ops τ) (a b c : α) :
    τ (ops.neg a) b c = -τ a b c := by
  have h : τ a b c + τ (ops.neg a) b c = 0 := by
    rw [← hτ.1, hA.add_neg, cyc_zero_1 hA hτ]
  have h2 : -τ a b c + (τ a b c + τ (ops.neg a) b c) = -τ a b c + 0 := by rw [h]
  rw [← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add, Rat.add_zero] at h2
  exact h2

private theorem cyc_neg_2 {α : Type} {ops : QAlgOps α} (hA : IsQAlg ops)
    {τ : α → α → α → Rat} (hτ : IsCyclic2Cocycle ops τ) (a b c : α) :
    τ a (ops.neg b) c = -τ a b c := by
  rw [hτ.2.2.2.2.2.2.1 a (ops.neg b) c, hτ.2.2.2.2.2.2.1 c a (ops.neg b),
    cyc_neg_1 hA hτ, ← hτ.2.2.2.2.2.2.1 c a b, ← hτ.2.2.2.2.2.2.1 a b c]

private theorem cyc_neg_3 {α : Type} {ops : QAlgOps α} (hA : IsQAlg ops)
    {τ : α → α → α → Rat} (hτ : IsCyclic2Cocycle ops τ) (a b c : α) :
    τ a b (ops.neg c) = -τ a b c := by
  rw [hτ.2.2.2.2.2.2.1 a b (ops.neg c), cyc_neg_1 hA hτ, ← hτ.2.2.2.2.2.2.1 a b c]

private theorem cyc_norm_2 {α : Type} {ops : QAlgOps α}
    {τ : α → α → α → Rat} (hτ : IsCyclic2Cocycle ops τ) (hn : IsNormalized2Cocycle ops τ)
    (a b : α) : τ a ops.one b = 0 := by
  rw [hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1]
  exact hn b a

private theorem cyc_norm_3 {α : Type} {ops : QAlgOps α}
    {τ : α → α → α → Rat} (hτ : IsCyclic2Cocycle ops τ) (hn : IsNormalized2Cocycle ops τ)
    (a b : α) : τ a b ops.one = 0 := by
  rw [hτ.2.2.2.2.2.2.1]
  exact hn a b

private theorem connes_curve_constancy {α : Type} (ops : QAlgOps α) (hA : IsQAlg ops)
    (τ : α → α → α → Rat) (hτ : IsCyclic2Cocycle ops τ)
    (e x : α) (he : IsIdempotent ops e) (hx : ops.add (ops.mul e x) (ops.mul x e) = x) :
    τ x e e = 0 ∧ τ x e e + τ e x e + τ e e x = 0 := by
  have hexe : ops.mul (ops.mul e x) e = ops.zero := by
    have h1 : ops.mul (ops.add (ops.mul e x) (ops.mul x e)) e = ops.mul x e := by rw [hx]
    rw [hA.right_distrib, hA.mul_assoc x e e, he] at h1
    apply qalg_add_left_cancel hA (a := ops.mul x e)
    rw [hA.add_comm (ops.mul x e), h1, qalg_add_zero hA]
  have hex : τ (ops.mul e x) e e = 0 := by
    have hb := hτ.2.2.2.2.2.2.2 (ops.mul e x) e e e
    unfold hochschildB2 at hb
    rw [hexe, he, ← hA.mul_assoc e e x, he, cyc_zero_1 hA hτ] at hb
    rw [Rat.sub_eq_add_neg 0, Rat.zero_add, Rat.neg_add_cancel, Rat.sub_eq_add_neg, Rat.zero_add] at hb
    have h2 : -(-(τ (ops.mul e x) e e)) = -(0 : Rat) := by rw [hb]
    rw [rat_neg_neg, rat_neg_zero] at h2
    exact h2
  have hxe : τ (ops.mul x e) e e = 0 := by
    have hb := hτ.2.2.2.2.2.2.2 (ops.mul x e) e e e
    unfold hochschildB2 at hb
    rw [hA.mul_assoc x e e, he, ← hA.mul_assoc e x e, hexe, cyc_zero_1 hA hτ] at hb
    rw [rat_sub_self, Rat.zero_add, rat_sub_zero] at hb
    exact hb
  have hmain : τ x e e = 0 := by
    rw [← hx, hτ.1, hex, hxe, Rat.add_zero]
  refine ⟨hmain, ?_⟩
  have hc1 : τ e x e = τ x e e := by rw [hτ.2.2.2.2.2.2.1 e x e, hτ.2.2.2.2.2.2.1 e e x]
  have hc2 : τ e e x = τ x e e := by rw [hτ.2.2.2.2.2.2.1 e e x]
  rw [hc1, hc2, hmain, Rat.add_zero, Rat.add_zero]

private theorem mvn_invariance {α : Type} (ops : QAlgOps α) (hA : IsQAlg ops)
    (τ : α → α → α → Rat) (hτ : IsCyclic2Cocycle ops τ)
    (a b : α) (haba : ops.mul (ops.mul a b) a = a) (hbab : ops.mul (ops.mul b a) b = b) :
    τ (ops.mul a b) (ops.mul a b) (ops.mul a b) =
    τ (ops.mul b a) (ops.mul b a) (ops.mul b a) := by
  have hfab : ops.mul (ops.mul a b) (ops.mul a b) = ops.mul a b := by
    rw [← hA.mul_assoc (ops.mul a b) a b, haba]
  have hfba : ops.mul (ops.mul b a) (ops.mul b a) = ops.mul b a := by
    rw [← hA.mul_assoc (ops.mul b a) b a, hbab]
  have h1 : τ (ops.mul a b) (ops.mul a b) (ops.mul a b) = τ a b (ops.mul a b) := by
    have hb := hτ.2.2.2.2.2.2.2 a b (ops.mul a b) (ops.mul a b)
    unfold hochschildB2 at hb
    rw [← hA.mul_assoc b a b, hbab, hfab, haba] at hb
    rw [rat_sub_add_cancel] at hb
    exact (rat_sub_eq_zero_iff _ _).mp hb
  have h2 : τ (ops.mul b a) (ops.mul b a) (ops.mul b a) = τ b a (ops.mul b a) := by
    have hb := hτ.2.2.2.2.2.2.2 b a (ops.mul b a) (ops.mul b a)
    unfold hochschildB2 at hb
    rw [← hA.mul_assoc a b a, haba, hfba, hbab] at hb
    rw [rat_sub_add_cancel] at hb
    exact (rat_sub_eq_zero_iff _ _).mp hb
  rw [h1, h2]
  have hb := hτ.2.2.2.2.2.2.2 a b a b
  unfold hochschildB2 at hb
  have hc1 : τ (ops.mul a b) a b = τ a b (ops.mul a b) := by
    rw [hτ.2.2.2.2.2.2.1 (ops.mul a b) a b, hτ.2.2.2.2.2.2.1 b (ops.mul a b) a]
  have hc2 : τ a (ops.mul b a) b = τ b a (ops.mul b a) := by
    rw [hτ.2.2.2.2.2.2.1 a (ops.mul b a) b]
  have hc3 : τ (ops.mul b a) b a = τ b a (ops.mul b a) := by
    rw [hτ.2.2.2.2.2.2.1 (ops.mul b a) b a, hτ.2.2.2.2.2.2.1 a (ops.mul b a) b]
  rw [hc1, hc2, hc3] at hb
  set x := τ a b (ops.mul a b)
  set y := τ b a (ops.mul b a)
  have hdiff : (x - y) + (x - y) = 0 := by
    calc (x - y) + (x - y)
        = (x - y + x) - y := by
            rw [Rat.sub_eq_add_neg (x - y + x), Rat.sub_eq_add_neg x y, ← Rat.add_assoc]
      _ = 0 := hb
  exact (rat_sub_eq_zero_iff x y).mp (rat_two_mul_eq_zero (x - y) hdiff)

private theorem sim_invariance {α : Type} (ops : QAlgOps α) (hA : IsQAlg ops)
    (τ : α → α → α → Rat) (hτ : IsCyclic2Cocycle ops τ)
    (e u v : α) (he : IsIdempotent ops e)
    (_huv : ops.mul u v = ops.one) (hvu : ops.mul v u = ops.one) :
    τ (ops.mul (ops.mul u e) v) (ops.mul (ops.mul u e) v) (ops.mul (ops.mul u e) v) = τ e e e := by
  let a := ops.mul u e
  let b := ops.mul e v
  have hab : ops.mul a b = ops.mul (ops.mul u e) v := by
    dsimp only [a, b]
    rw [← hA.mul_assoc (ops.mul u e) e v, hA.mul_assoc u e e, he]
  have hba : ops.mul b a = e := by
    dsimp only [a, b]
    rw [← hA.mul_assoc (ops.mul e v) u e, hA.mul_assoc e v u, hvu, hA.mul_one, he]
  have haba : ops.mul (ops.mul a b) a = a := by
    rw [hab]
    dsimp only [a]
    rw [hA.mul_assoc (ops.mul u e) v (ops.mul u e), ← hA.mul_assoc v u e, hvu, hA.one_mul,
      hA.mul_assoc u e e, he]
  have hbab : ops.mul (ops.mul b a) b = b := by
    rw [hba]
    dsimp only [b]
    rw [← hA.mul_assoc e e v, he]
  have hm := mvn_invariance ops hA τ hτ a b haba hbab
  rw [hab, hba] at hm
  exact hm

private theorem norm_vanishing_and_complement {α : Type} (ops : QAlgOps α) (hA : IsQAlg ops)
    (τ : α → α → α → Rat) (hτ : IsCyclic2Cocycle ops τ) (hn : IsNormalized2Cocycle ops τ) :
    τ ops.zero ops.zero ops.zero = 0 ∧
    τ ops.one ops.one ops.one = 0 ∧
    (∀ e, IsIdempotent ops e →
      τ (ops.add ops.one (ops.neg e)) (ops.add ops.one (ops.neg e)) (ops.add ops.one (ops.neg e)) =
      -τ e e e) ∧
    (∀ e, IsIdempotent ops e → τ e e e ≠ 0 → e ≠ ops.zero ∧ e ≠ ops.one) := by
  have hz : τ ops.zero ops.zero ops.zero = 0 := cyc_zero_1 hA hτ ops.zero ops.zero
  have ho : τ ops.one ops.one ops.one = 0 := hn ops.one ops.one
  refine ⟨hz, ho, ?_, ?_⟩
  · intro e _
    rw [hτ.1, hn, Rat.zero_add,
      hτ.2.2.1, cyc_norm_2 hτ hn, Rat.zero_add,
      hτ.2.2.2.2.1, cyc_norm_3 hτ hn, Rat.zero_add,
      cyc_neg_1 hA hτ, cyc_neg_2 hA hτ, cyc_neg_3 hA hτ, rat_neg_neg]
  · intro e _ hne
    refine ⟨?_, ?_⟩
    · intro h0; subst h0; exact hne hz
    · intro h1; subst h1; exact hne ho

/-! ### Section 3: Part 2 — Group-Cohomology Cyclic 2-Cocycles & Torsion-Free ℤ² -/

private theorem grp_mul_eq_one_cyc (G : Grp) (a b : G.Carrier) :
    G.mul a b = G.one ↔ G.mul b a = G.one := by
  constructor
  · intro h
    have h1 : G.mul (G.inv a) (G.mul a b) = G.mul (G.inv a) G.one := by rw [h]
    rw [← G.mul_assoc, G.mul_left_inv, G.one_mul, G.mul_one] at h1
    rw [h1, G.mul_left_inv]
  · intro h
    have h1 : G.mul (G.inv b) (G.mul b a) = G.mul (G.inv b) G.one := by rw [h]
    rw [← G.mul_assoc, G.mul_left_inv, G.one_mul, G.mul_one] at h1
    rw [h1, G.mul_left_inv]

private theorem grp_mul_eq_one_inv (G : Grp) (a b : G.Carrier) (h : G.mul a b = G.one) :
    b = G.inv a := by
  have h1 : G.mul (G.inv a) (G.mul a b) = G.mul (G.inv a) G.one := by rw [h]
  rw [← G.mul_assoc, G.mul_left_inv, G.one_mul, G.mul_one] at h1
  exact h1

private theorem groupCyclic2Cocycle_part (G : Grp) (eqDec : DecidableEq G.Carrier)
    (c : G.Carrier → G.Carrier → Rat) (hc : IsNormalizedGroup2Cocycle G c) :
    (∀ g₀ g₁ g₂, groupCyclic2Cocycle G eqDec c g₀ g₁ g₂ =
      groupCyclic2Cocycle G eqDec c g₂ g₀ g₁) ∧
    (∀ g₀ g₁ g₂ g₃,
      groupCyclic2Cocycle G eqDec c (G.mul g₀ g₁) g₂ g₃ -
      groupCyclic2Cocycle G eqDec c g₀ (G.mul g₁ g₂) g₃ +
      groupCyclic2Cocycle G eqDec c g₀ g₁ (G.mul g₂ g₃) -
      groupCyclic2Cocycle G eqDec c (G.mul g₃ g₀) g₁ g₂ = 0) ∧
    (∀ g₁ g₂, groupCyclic2Cocycle G eqDec c G.one g₁ g₂ = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g₀ g₁ g₂
    unfold groupCyclic2Cocycle
    have heqv : G.mul (G.mul g₀ g₁) g₂ = G.one ↔ G.mul (G.mul g₂ g₀) g₁ = G.one := by
      rw [grp_mul_eq_one_cyc G (G.mul g₀ g₁) g₂, ← G.mul_assoc]
    split_ifs with h1 h2 h2
    · have hcoc := hc.1 g₀ g₁ g₂
      have hinv1 : g₂ = G.inv (G.mul g₀ g₁) := grp_mul_eq_one_inv G (G.mul g₀ g₁) g₂ h1
      have h1' : G.mul g₀ (G.mul g₁ g₂) = G.one := by rw [← G.mul_assoc]; exact h1
      have hinv2 : G.mul g₁ g₂ = G.inv g₀ := grp_mul_eq_one_inv G g₀ (G.mul g₁ g₂) h1'
      have h10 : c (G.mul g₀ g₁) g₂ = 0 := by rw [hinv1, hc.2]
      have h20 : c g₀ (G.mul g₁ g₂) = 0 := by rw [hinv2, hc.2]
      rw [h10, Rat.add_zero, h20, Rat.zero_add] at hcoc
      exact hcoc.symm
    · exact False.elim (h2 (heqv.mp h1))
    · exact False.elim (h1 (heqv.mpr h2))
    · rfl
  · intro g₀ g₁ g₂ g₃
    unfold groupCyclic2Cocycle
    have h12 : G.mul (G.mul (G.mul g₀ g₁) g₂) g₃ = G.mul (G.mul g₀ (G.mul g₁ g₂)) g₃ := by
      rw [G.mul_assoc g₀ g₁ g₂]
    have h23 : G.mul (G.mul g₀ (G.mul g₁ g₂)) g₃ = G.mul (G.mul g₀ g₁) (G.mul g₂ g₃) := by
      rw [G.mul_assoc g₀ (G.mul g₁ g₂) g₃, G.mul_assoc g₁ g₂ g₃, ← G.mul_assoc g₀ g₁ (G.mul g₂ g₃)]
    have h34 : G.mul (G.mul (G.mul g₀ g₁) g₂) g₃ = G.one ↔
        G.mul (G.mul (G.mul g₃ g₀) g₁) g₂ = G.one := by
      rw [grp_mul_eq_one_cyc G (G.mul (G.mul g₀ g₁) g₂) g₃, ← G.mul_assoc, ← G.mul_assoc]
    if hA : G.mul (G.mul (G.mul g₀ g₁) g₂) g₃ = G.one then
      have hB : G.mul (G.mul g₀ (G.mul g₁ g₂)) g₃ = G.one := by rw [← h12]; exact hA
      have hC : G.mul (G.mul g₀ g₁) (G.mul g₂ g₃) = G.one := by rw [← h23]; exact hB
      have hD : G.mul (G.mul (G.mul g₃ g₀) g₁) g₂ = G.one := h34.mp hA
      simp only [hA, hB, hC, hD, ↓reduceIte]
      have hcoc := hc.1 g₁ g₂ g₃
      have hsub : (c g₂ g₃ + c g₁ (G.mul g₂ g₃)) - (c g₁ g₂ + c (G.mul g₁ g₂) g₃) = 0 := by
        rw [Rat.add_comm (c g₂ g₃), ← hcoc, rat_sub_self]
      calc c g₂ g₃ - c (G.mul g₁ g₂) g₃ + c g₁ (G.mul g₂ g₃) - c g₁ g₂
          = (c g₂ g₃ + c g₁ (G.mul g₂ g₃)) - (c g₁ g₂ + c (G.mul g₁ g₂) g₃) := by
              rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
                rat_neg_add_distrib]
              rw [Rat.add_assoc (c g₂ g₃), Rat.add_comm (-c (G.mul g₁ g₂) g₃) (c g₁ (G.mul g₂ g₃)),
                ← Rat.add_assoc (c g₂ g₃), Rat.add_assoc (c g₂ g₃ + c g₁ (G.mul g₂ g₃)),
                Rat.add_comm (-c (G.mul g₁ g₂) g₃) (-c g₁ g₂)]
        _ = 0 := hsub
    else
      have hB : G.mul (G.mul g₀ (G.mul g₁ g₂)) g₃ ≠ G.one := fun h => hA (by rw [h12]; exact h)
      have hC : G.mul (G.mul g₀ g₁) (G.mul g₂ g₃) ≠ G.one := fun h => hB (by rw [h23]; exact h)
      have hD : G.mul (G.mul (G.mul g₃ g₀) g₁) g₂ ≠ G.one := fun h => hA (h34.mpr h)
      simp only [hA, hB, hC, hD, ↓reduceIte, rat_sub_self, Rat.add_zero]
  · intro g₁ g₂
    unfold groupCyclic2Cocycle
    split_ifs with h
    · rw [G.one_mul] at h
      have hinv : g₂ = G.inv g₁ := grp_mul_eq_one_inv G g₁ g₂ h
      rw [hinv, hc.2]
    · rfl

private theorem z2Grp_pow (g : z2Grp.Carrier) (n : Nat) :
    grpPow z2Grp g n = ((n : Int) * g.1, (n : Int) * g.2) := by
  induction n with
  | zero =>
      change (0, 0) = ((0 : Int) * g.1, (0 : Int) * g.2)
      rw [Int.zero_mul, Int.zero_mul]
  | succ k ih =>
      simp only [grpPow, z2Grp] at ih ⊢
      rw [ih]
      apply Prod.ext
      · dsimp only
        rw [Int.natCast_succ, Int.add_mul, Int.one_mul, Int.add_comm]
      · dsimp only
        rw [Int.natCast_succ, Int.add_mul, Int.one_mul, Int.add_comm]

private theorem z2Grp_torsionFree : IsTorsionFree z2Grp := by
  intro g n hn hpow
  rw [z2Grp_pow] at hpow
  have h1 : (n : Int) * g.1 = 0 := congrArg Prod.fst hpow
  have h2 : (n : Int) * g.2 = 0 := congrArg Prod.snd hpow
  have hn' : (n : Int) ≠ 0 := by omega
  have hg1 : g.1 = 0 := (Int.mul_eq_zero.mp h1).resolve_left hn'
  have hg2 : g.2 = 0 := (Int.mul_eq_zero.mp h2).resolve_left hn'
  exact Prod.ext hg1 hg2

private theorem z2AreaCocycle_valid : IsNormalizedGroup2Cocycle z2Grp z2AreaCocycle := by
  refine ⟨?_, ?_⟩
  · intro g₁ g₂ g₃
    unfold z2AreaCocycle z2Grp
    dsimp only
    rw [← rat_intCast_add, ← rat_intCast_add]
    congr 1
    have h1 : (g₁.1 + g₂.1) * g₃.2 = g₁.1 * g₃.2 + g₂.1 * g₃.2 := Int.add_mul _ _ _
    have h2 : (g₁.2 + g₂.2) * g₃.1 = g₁.2 * g₃.1 + g₂.2 * g₃.1 := Int.add_mul _ _ _
    have h3 : g₁.1 * (g₂.2 + g₃.2) = g₁.1 * g₂.2 + g₁.1 * g₃.2 := Int.mul_add _ _ _
    have h4 : g₁.2 * (g₂.1 + g₃.1) = g₁.2 * g₂.1 + g₁.2 * g₃.1 := Int.mul_add _ _ _
    omega
  · intro g
    unfold z2AreaCocycle z2Grp
    dsimp only
    have h : g.1 * -g.2 - g.2 * -g.1 = 0 := by
      rw [Int.mul_neg, Int.mul_neg, Int.mul_comm g.2 g.1]; omega
    rw [h]
    rfl

/-! ### Section 4: Part 3 — 2×2 Matrix Algebra & Cocycle Trace Extensions -/

private theorem mat2_ext {α : Type} {X Y : Mat2 α}
    (h00 : X.a00 = Y.a00) (h01 : X.a01 = Y.a01) (h10 : X.a10 = Y.a10) (h11 : X.a11 = Y.a11) :
    X = Y := by
  cases X; cases Y; simp only [Mat2.mk.injEq]; exact ⟨h00, h01, h10, h11⟩

private theorem mat2_add4 {α : Type} {ops : QAlgOps α} (hA : IsQAlg ops) (a b c d : α) :
    ops.add (ops.add a b) (ops.add c d) = ops.add (ops.add a c) (ops.add b d) := by
  rw [hA.add_assoc, ← hA.add_assoc b c d, hA.add_comm b c, hA.add_assoc c b d, ← hA.add_assoc]

private theorem mat2Ops_isQAlg {α : Type} (ops : QAlgOps α) (hA : IsQAlg ops) :
    IsQAlg (mat2Ops ops) where
  add_assoc X Y Z := mat2_ext (hA.add_assoc _ _ _) (hA.add_assoc _ _ _)
    (hA.add_assoc _ _ _) (hA.add_assoc _ _ _)
  add_comm X Y := mat2_ext (hA.add_comm _ _) (hA.add_comm _ _)
    (hA.add_comm _ _) (hA.add_comm _ _)
  zero_add X := mat2_ext (hA.zero_add _) (hA.zero_add _) (hA.zero_add _) (hA.zero_add _)
  add_neg X := mat2_ext (hA.add_neg _) (hA.add_neg _) (hA.add_neg _) (hA.add_neg _)
  mul_assoc X Y Z := by
    apply mat2_ext <;>
    · dsimp only [mat2Ops]
      rw [hA.right_distrib, hA.right_distrib, hA.left_distrib, hA.left_distrib,
        hA.mul_assoc, hA.mul_assoc, hA.mul_assoc, hA.mul_assoc]
      exact mat2_add4 hA _ _ _ _
  one_mul X := by
    apply mat2_ext
    · dsimp only [mat2Ops]; rw [hA.one_mul, qalg_zero_mul hA, qalg_add_zero hA]
    · dsimp only [mat2Ops]; rw [hA.one_mul, qalg_zero_mul hA, qalg_add_zero hA]
    · dsimp only [mat2Ops]; rw [qalg_zero_mul hA, hA.one_mul, hA.zero_add]
    · dsimp only [mat2Ops]; rw [qalg_zero_mul hA, hA.one_mul, hA.zero_add]
  mul_one X := by
    apply mat2_ext
    · dsimp only [mat2Ops]; rw [hA.mul_one, qalg_mul_zero hA, qalg_add_zero hA]
    · dsimp only [mat2Ops]; rw [qalg_mul_zero hA, hA.mul_one, hA.zero_add]
    · dsimp only [mat2Ops]; rw [hA.mul_one, qalg_mul_zero hA, qalg_add_zero hA]
    · dsimp only [mat2Ops]; rw [qalg_mul_zero hA, hA.mul_one, hA.zero_add]
  left_distrib X Y Z := by
    apply mat2_ext <;>
    · dsimp only [mat2Ops]
      rw [hA.left_distrib, hA.left_distrib]
      exact mat2_add4 hA _ _ _ _
  right_distrib X Y Z := by
    apply mat2_ext <;>
    · dsimp only [mat2Ops]
      rw [hA.right_distrib, hA.right_distrib]
      exact mat2_add4 hA _ _ _ _
  smul_add r X Y := mat2_ext (hA.smul_add _ _ _) (hA.smul_add _ _ _)
    (hA.smul_add _ _ _) (hA.smul_add _ _ _)
  add_smul r s X := mat2_ext (hA.add_smul _ _ _) (hA.add_smul _ _ _)
    (hA.add_smul _ _ _) (hA.add_smul _ _ _)
  mul_smul r s X := mat2_ext (hA.mul_smul _ _ _) (hA.mul_smul _ _ _)
    (hA.mul_smul _ _ _) (hA.mul_smul _ _ _)
  one_smul X := mat2_ext (hA.one_smul _) (hA.one_smul _) (hA.one_smul _) (hA.one_smul _)
  smul_mul_left r X Y := by
    apply mat2_ext <;>
    · dsimp only [mat2Ops]
      rw [hA.smul_mul_left, hA.smul_mul_left, ← hA.smul_add]
  smul_mul_right r X Y := by
    apply mat2_ext <;>
    · dsimp only [mat2Ops]
      rw [hA.smul_mul_right, hA.smul_mul_right, ← hA.smul_add]

private theorem mat2Trace0_isHochschild0 {α : Type} (ops : QAlgOps α)
    (τ₀ : α → Rat) (hτ : IsHochschild0Cocycle ops τ₀) :
    IsHochschild0Cocycle (mat2Ops ops) (mat2Trace0 τ₀) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y
    dsimp only [mat2Trace0, mat2Ops]
    rw [hτ.1, hτ.1, Rat.add_assoc, ← Rat.add_assoc (τ₀ Y.a00), Rat.add_comm (τ₀ Y.a00) (τ₀ X.a11),
      Rat.add_assoc (τ₀ X.a11), ← Rat.add_assoc]
  · intro r X
    dsimp only [mat2Trace0, mat2Ops]
    rw [hτ.2.1, hτ.2.1, ← Rat.mul_add]
  · intro X Y
    dsimp only [mat2Trace0, mat2Ops]
    rw [hτ.1, hτ.1, hτ.1, hτ.1]
    have h00 : τ₀ (ops.mul X.a00 Y.a00) = τ₀ (ops.mul Y.a00 X.a00) :=
      (rat_sub_eq_zero_iff _ _).mp (hτ.2.2 X.a00 Y.a00)
    have h01 : τ₀ (ops.mul X.a01 Y.a10) = τ₀ (ops.mul Y.a10 X.a01) :=
      (rat_sub_eq_zero_iff _ _).mp (hτ.2.2 X.a01 Y.a10)
    have h10 : τ₀ (ops.mul X.a10 Y.a01) = τ₀ (ops.mul Y.a01 X.a10) :=
      (rat_sub_eq_zero_iff _ _).mp (hτ.2.2 X.a10 Y.a01)
    have h11 : τ₀ (ops.mul X.a11 Y.a11) = τ₀ (ops.mul Y.a11 X.a11) :=
      (rat_sub_eq_zero_iff _ _).mp (hτ.2.2 X.a11 Y.a11)
    rw [h00, h01, h10, h11]
    have hswap : (τ₀ (ops.mul Y.a00 X.a00) + τ₀ (ops.mul Y.a10 X.a01)) +
        (τ₀ (ops.mul Y.a01 X.a10) + τ₀ (ops.mul Y.a11 X.a11)) =
        (τ₀ (ops.mul Y.a00 X.a00) + τ₀ (ops.mul Y.a01 X.a10)) +
        (τ₀ (ops.mul Y.a10 X.a01) + τ₀ (ops.mul Y.a11 X.a11)) := by
      rw [Rat.add_assoc, ← Rat.add_assoc (τ₀ (ops.mul Y.a10 X.a01)),
        Rat.add_comm (τ₀ (ops.mul Y.a10 X.a01)) (τ₀ (ops.mul Y.a01 X.a10)),
        Rat.add_assoc (τ₀ (ops.mul Y.a01 X.a10)), ← Rat.add_assoc]
    rw [hswap, rat_sub_self]

private theorem sumBool_add (f g : Bool → Rat) :
    sumBool (fun b => f b + g b) = sumBool f + sumBool g := by
  dsimp only [sumBool]
  rw [Rat.add_assoc, ← Rat.add_assoc (g false), Rat.add_comm (g false) (f true),
    Rat.add_assoc (f true), ← Rat.add_assoc]

private theorem sumBool_sub (f g : Bool → Rat) :
    sumBool (fun b => f b - g b) = sumBool f - sumBool g := by
  dsimp only [sumBool]
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, rat_neg_add_distrib,
    Rat.add_assoc, ← Rat.add_assoc (-g false), Rat.add_comm (-g false) (f true),
    Rat.add_assoc (f true), ← Rat.add_assoc]

private theorem sumBool_mul_left (r : Rat) (f : Bool → Rat) :
    sumBool (fun b => r * f b) = r * sumBool f := by
  dsimp only [sumBool]
  rw [Rat.mul_add]

private theorem sumBool_swap (f : Bool → Bool → Rat) :
    sumBool (fun i => sumBool (fun j => f i j)) =
    sumBool (fun j => sumBool (fun i => f i j)) := by
  dsimp only [sumBool]
  rw [Rat.add_assoc, ← Rat.add_assoc (f false true), Rat.add_comm (f false true) (f true false),
    Rat.add_assoc (f true false), ← Rat.add_assoc]

private theorem sumBool_zero (f : Bool → Rat) (h : ∀ b, f b = 0) : sumBool f = 0 := by
  dsimp only [sumBool]
  rw [h false, h true, Rat.add_zero]

private theorem mat2Entry_add {α : Type} (ops : QAlgOps α) (X Y : Mat2 α) (i j : Bool) :
    mat2Entry ((mat2Ops ops).add X Y) i j = ops.add (mat2Entry X i j) (mat2Entry Y i j) := by
  cases i <;> cases j <;> rfl

private theorem mat2Entry_smul {α : Type} (ops : QAlgOps α) (r : Rat) (X : Mat2 α) (i j : Bool) :
    mat2Entry ((mat2Ops ops).smul r X) i j = ops.smul r (mat2Entry X i j) := by
  cases i <;> cases j <;> rfl

private theorem mat2Entry_mul {α : Type} (ops : QAlgOps α) (X Y : Mat2 α) (i j : Bool) :
    mat2Entry ((mat2Ops ops).mul X Y) i j =
      ops.add (ops.mul (mat2Entry X i false) (mat2Entry Y false j))
        (ops.mul (mat2Entry X i true) (mat2Entry Y true j)) := by
  cases i <;> cases j <;> rfl

private theorem mat2Cyclic2_isCyclic2 {α : Type} (ops : QAlgOps α)
    (τ : α → α → α → Rat) (hτ : IsCyclic2Cocycle ops τ) :
    IsCyclic2Cocycle (mat2Ops ops) (mat2Cyclic2 τ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X₁ X₂ Y Z
    dsimp only [mat2Cyclic2]
    simp only [mat2Entry_add, hτ.1, sumBool_add]
  · intro r X Y Z
    dsimp only [mat2Cyclic2]
    simp only [mat2Entry_smul, hτ.2.1, sumBool_mul_left]
  · intro X Y₁ Y₂ Z
    dsimp only [mat2Cyclic2]
    simp only [mat2Entry_add, hτ.2.2.1, sumBool_add]
  · intro r X Y Z
    dsimp only [mat2Cyclic2]
    simp only [mat2Entry_smul, hτ.2.2.2.1, sumBool_mul_left]
  · intro X Y Z₁ Z₂
    dsimp only [mat2Cyclic2]
    simp only [mat2Entry_add, hτ.2.2.2.2.1, sumBool_add]
  · intro r X Y Z
    dsimp only [mat2Cyclic2]
    simp only [mat2Entry_smul, hτ.2.2.2.2.2.1, sumBool_mul_left]
  · intro X Y Z
    dsimp only [mat2Cyclic2]
    calc sumBool (fun i => sumBool (fun j => sumBool (fun k =>
            τ (mat2Entry X i j) (mat2Entry Y j k) (mat2Entry Z k i))))
        = sumBool (fun i => sumBool (fun j => sumBool (fun k =>
            τ (mat2Entry Z k i) (mat2Entry X i j) (mat2Entry Y j k)))) := by
            congr 1; funext i; congr 1; funext j; congr 1; funext k
            exact hτ.2.2.2.2.2.2.1 _ _ _
      _ = sumBool (fun i => sumBool (fun k => sumBool (fun j =>
            τ (mat2Entry Z k i) (mat2Entry X i j) (mat2Entry Y j k)))) := by
            congr 1; funext i; exact sumBool_swap _
      _ = sumBool (fun k => sumBool (fun i => sumBool (fun j =>
            τ (mat2Entry Z k i) (mat2Entry X i j) (mat2Entry Y j k)))) := sumBool_swap _
  · intro X Y Z W
    unfold hochschildB2 mat2Cyclic2
    have t1 : sumBool (fun i => sumBool (fun k => sumBool (fun l =>
        τ (mat2Entry ((mat2Ops ops).mul X Y) i k) (mat2Entry Z k l) (mat2Entry W l i)))) =
        sumBool (fun i => sumBool (fun j => sumBool (fun k => sumBool (fun l =>
          τ (ops.mul (mat2Entry X i j) (mat2Entry Y j k)) (mat2Entry Z k l) (mat2Entry W l i))))) := by
      simp only [mat2Entry_mul, hτ.1]
      congr 1; funext i
      rw [sumBool_swap (fun j k => sumBool (fun l =>
        τ (ops.mul (mat2Entry X i j) (mat2Entry Y j k)) (mat2Entry Z k l) (mat2Entry W l i)))]
      congr 1; funext k
      rw [sumBool_swap (fun j l =>
        τ (ops.mul (mat2Entry X i j) (mat2Entry Y j k)) (mat2Entry Z k l) (mat2Entry W l i))]
      rfl
    have t2 : sumBool (fun i => sumBool (fun j => sumBool (fun l =>
        τ (mat2Entry X i j) (mat2Entry ((mat2Ops ops).mul Y Z) j l) (mat2Entry W l i)))) =
        sumBool (fun i => sumBool (fun j => sumBool (fun k => sumBool (fun l =>
          τ (mat2Entry X i j) (ops.mul (mat2Entry Y j k) (mat2Entry Z k l)) (mat2Entry W l i))))) := by
      simp only [mat2Entry_mul, hτ.2.2.1]
      congr 1; funext i; congr 1; funext j
      rw [sumBool_swap (fun k l =>
        τ (mat2Entry X i j) (ops.mul (mat2Entry Y j k) (mat2Entry Z k l)) (mat2Entry W l i))]
      rfl
    have t3 : sumBool (fun i => sumBool (fun j => sumBool (fun k =>
        τ (mat2Entry X i j) (mat2Entry Y j k) (mat2Entry ((mat2Ops ops).mul Z W) k i)))) =
        sumBool (fun i => sumBool (fun j => sumBool (fun k => sumBool (fun l =>
          τ (mat2Entry X i j) (mat2Entry Y j k) (ops.mul (mat2Entry Z k l) (mat2Entry W l i)))))) := by
      simp only [mat2Entry_mul, hτ.2.2.2.2.1]
      rfl
    have t4 : sumBool (fun l => sumBool (fun j => sumBool (fun k =>
        τ (mat2Entry ((mat2Ops ops).mul W X) l j) (mat2Entry Y j k) (mat2Entry Z k l)))) =
        sumBool (fun i => sumBool (fun j => sumBool (fun k => sumBool (fun l =>
          τ (ops.mul (mat2Entry W l i) (mat2Entry X i j)) (mat2Entry Y j k) (mat2Entry Z k l))))) := by
      simp only [mat2Entry_mul, hτ.1]
      calc sumBool (fun l => sumBool (fun j => sumBool (fun k =>
              sumBool (fun i => τ (ops.mul (mat2Entry W l i) (mat2Entry X i j))
                (mat2Entry Y j k) (mat2Entry Z k l)))))
          = sumBool (fun l => sumBool (fun j => sumBool (fun i => sumBool (fun k =>
              τ (ops.mul (mat2Entry W l i) (mat2Entry X i j))
                (mat2Entry Y j k) (mat2Entry Z k l))))) := by
              congr 1; funext l; congr 1; funext j; exact sumBool_swap _
        _ = sumBool (fun l => sumBool (fun i => sumBool (fun j => sumBool (fun k =>
              τ (ops.mul (mat2Entry W l i) (mat2Entry X i j))
                (mat2Entry Y j k) (mat2Entry Z k l))))) := by
              congr 1; funext l; exact sumBool_swap _
        _ = sumBool (fun i => sumBool (fun l => sumBool (fun j => sumBool (fun k =>
              τ (ops.mul (mat2Entry W l i) (mat2Entry X i j))
                (mat2Entry Y j k) (mat2Entry Z k l))))) := sumBool_swap _
        _ = sumBool (fun i => sumBool (fun j => sumBool (fun l => sumBool (fun k =>
              τ (ops.mul (mat2Entry W l i) (mat2Entry X i j))
                (mat2Entry Y j k) (mat2Entry Z k l))))) := by
              congr 1; funext i; exact sumBool_swap _
        _ = sumBool (fun i => sumBool (fun j => sumBool (fun k => sumBool (fun l =>
              τ (ops.mul (mat2Entry W l i) (mat2Entry X i j))
                (mat2Entry Y j k) (mat2Entry Z k l))))) := by
              congr 1; funext i; congr 1; funext j; exact sumBool_swap _
    rw [t1, t2, t3, t4]
    simp only [← sumBool_sub, ← sumBool_add]
    refine sumBool_zero _ (fun i => sumBool_zero _ (fun j => sumBool_zero _ (fun k =>
      sumBool_zero _ (fun l => hτ.2.2.2.2.2.2.2 _ _ _ _))))

private theorem mat2Cyclic2_isNormalized {α : Type} (ops : QAlgOps α) (hA : IsQAlg ops)
    (τ : α → α → α → Rat) (hτ : IsCyclic2Cocycle ops τ) (hn : IsNormalized2Cocycle ops τ) :
    IsNormalized2Cocycle (mat2Ops ops) (mat2Cyclic2 τ) := by
  intro Y Z
  dsimp only [mat2Cyclic2, mat2Ops, sumBool, mat2Entry]
  rw [hn Y.a00 Z.a00, hn Y.a01 Z.a10, hn Y.a10 Z.a01, hn Y.a11 Z.a11,
    cyc_zero_1 hA hτ, cyc_zero_1 hA hτ, cyc_zero_1 hA hτ, cyc_zero_1 hA hτ,
    Rat.add_zero, Rat.add_zero, Rat.add_zero]

/-! ### Section 5: Part 4a — QPoly Algebra, Derivative & Integral -/

private theorem trimRat_getElem? (l : List Rat) (n : Nat) :
    ((trimRat l)[n]?).getD 0 = (l[n]?).getD 0 := by
  induction l generalizing n with
  | nil => rfl
  | cons a rest ih =>
      dsimp only [trimRat]
      cases hc : (trimRat rest).isEmpty && (a == 0)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases n with
        | zero => rfl
        | succ k => exact ih k
      · simp only [↓reduceIte, List.getElem?_nil, Option.getD_none]
        simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hc
        cases n with
        | zero => simp [hc.2]
        | succ k =>
            have h0 := ih k
            rw [hc.1] at h0
            exact h0

private theorem list_rat_eq_of_trim_and_coeff (l₁ l₂ : List Rat)
    (h1 : trimRat l₁ = l₁) (h2 : trimRat l₂ = l₂)
    (hc : ∀ n : Nat, (l₁[n]?).getD 0 = (l₂[n]?).getD 0) : l₁ = l₂ := by
  have hall_nil : ∀ l : List Rat, trimRat l = l →
      (∀ n : Nat, (l[n]?).getD 0 = 0) → l = [] := by
    intro l htr hall
    have h0 : trimRat l = [] := by
      clear htr
      induction l with
      | nil => rfl
      | cons a rest ih =>
          have ha : a = 0 := hall 0
          have hrest : trimRat rest = [] := ih (fun k => hall (k + 1))
          simp [trimRat, hrest, ha]
    rw [← htr, h0]
  induction l₁ generalizing l₂ with
  | nil => exact (hall_nil l₂ h2 (fun n => (hc n).symm)).symm
  | cons a rest₁ ih =>
      cases l₂ with
      | nil => exact hall_nil (a :: rest₁) h1 hc
      | cons b rest₂ =>
          have hab : a = b := hc 0
          subst hab
          have h1' : trimRat rest₁ = rest₁ := by
            dsimp only [trimRat] at h1
            cases hc1 : (trimRat rest₁).isEmpty && (a == 0)
            · rw [hc1] at h1
              simp only [Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at h1
              exact h1.2
            · rw [hc1] at h1
              simp only [↓reduceIte] at h1
              exact False.elim (List.cons_ne_nil a rest₁ h1.symm)
          have h2' : trimRat rest₂ = rest₂ := by
            dsimp only [trimRat] at h2
            cases hc2 : (trimRat rest₂).isEmpty && (a == 0)
            · rw [hc2] at h2
              simp only [Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at h2
              exact h2.2
            · rw [hc2] at h2
              simp only [↓reduceIte] at h2
              exact False.elim (List.cons_ne_nil a rest₂ h2.symm)
          congr 1
          exact ih rest₂ h1' h2' (fun k => hc (k + 1))

private theorem qpoly_ext {p q : QPoly} (h : ∀ n, polyCoeff p n = polyCoeff q n) : p = q := by
  cases p with | mk c1 t1 =>
  cases q with | mk c2 t2 =>
  congr 1
  exact list_rat_eq_of_trim_and_coeff c1 c2 t1 t2 h

private theorem polyCoeff_polyOfFn (d : Nat) (f : Nat → Rat) (n : Nat) :
    polyCoeff (polyOfFn d f) n = if n ≤ d then f n else 0 := by
  unfold polyCoeff polyOfFn
  rw [trimRat_getElem?]
  if hn : n ≤ d then
    have hlt : n < d + 1 := Nat.lt_succ_of_le hn
    simp [hn, hlt]
  else
    have hge : d + 1 ≤ n := Nat.succ_le_of_lt (Nat.lt_of_not_le hn)
    have hlen : ((List.range (d + 1)).map f).length ≤ n := by simp [hge]
    rw [List.getElem?_eq_none hlen]
    simp [hn]

private theorem polyCoeff_eq_zero_of_ge (p : QPoly) {n : Nat} (hn : p.coeffs.length ≤ n) :
    polyCoeff p n = 0 := by
  unfold polyCoeff
  rw [List.getElem?_eq_none hn]
  rfl

private theorem polyCoeff_zero (n : Nat) : polyCoeff polyZero n = 0 := rfl

private theorem polyCoeff_one (n : Nat) : polyCoeff polyOne n = if n = 0 then 1 else 0 := by
  unfold polyOne
  rw [polyCoeff_polyOfFn]
  cases n <;> simp

private theorem polyCoeff_u (n : Nat) : polyCoeff polyU n = if n = 1 then 1 else 0 := by
  unfold polyU
  rw [polyCoeff_polyOfFn]
  cases n with
  | zero => simp
  | succ k => cases k <;> simp

private theorem polyCoeff_cas (n : Nat) :
    polyCoeff polyCas n = if n = 1 then 1 else if n = 2 then -1 else 0 := by
  unfold polyCas
  rw [polyCoeff_polyOfFn]
  cases n with
  | zero => simp
  | succ k =>
      cases k with
      | zero => simp
      | succ j =>
          cases j <;> simp

private theorem polyCoeff_twoUMinus1 (n : Nat) :
    polyCoeff polyTwoUMinus1 n = if n = 0 then -1 else if n = 1 then 2 else 0 := by
  unfold polyTwoUMinus1
  rw [polyCoeff_polyOfFn]
  cases n with
  | zero => simp
  | succ k => cases k <;> simp

private theorem polyCoeff_add (p q : QPoly) (n : Nat) :
    polyCoeff (polyAdd p q) n = polyCoeff p n + polyCoeff q n := by
  unfold polyAdd
  rw [polyCoeff_polyOfFn]
  if hn : n ≤ max p.coeffs.length q.coeffs.length then
    simp [hn]
  else
    have hp : p.coeffs.length ≤ n := by omega
    have hq : q.coeffs.length ≤ n := by omega
    simp [hn, polyCoeff_eq_zero_of_ge p hp, polyCoeff_eq_zero_of_ge q hq]

private theorem polyCoeff_neg (p : QPoly) (n : Nat) :
    polyCoeff (polyNeg p) n = -polyCoeff p n := by
  unfold polyNeg
  rw [polyCoeff_polyOfFn]
  if hn : n ≤ p.coeffs.length then
    simp [hn]
  else
    have hp : p.coeffs.length ≤ n := by omega
    simp [hn, polyCoeff_eq_zero_of_ge p hp]

private theorem polyCoeff_smul (r : Rat) (p : QPoly) (n : Nat) :
    polyCoeff (polySmul r p) n = r * polyCoeff p n := by
  unfold polySmul
  rw [polyCoeff_polyOfFn]
  if hn : n ≤ p.coeffs.length then
    simp [hn]
  else
    have hp : p.coeffs.length ≤ n := by omega
    simp [hn, polyCoeff_eq_zero_of_ge p hp, Rat.mul_zero]

private theorem polyCoeff_mul (p q : QPoly) (n : Nat) :
    polyCoeff (polyMul p q) n = sumRat n (fun i => polyCoeff p i * polyCoeff q (n - i)) := by
  unfold polyMul
  rw [polyCoeff_polyOfFn]
  if hn : n ≤ p.coeffs.length + q.coeffs.length then
    simp [hn]
  else
    simp only [hn, ↓reduceIte]
    symm
    refine sumRat_zero n ?_
    intro i _
    if hi : p.coeffs.length ≤ i then
      rw [polyCoeff_eq_zero_of_ge p hi, Rat.zero_mul]
    else
      have hq : q.coeffs.length ≤ n - i := by omega
      rw [polyCoeff_eq_zero_of_ge q hq, Rat.mul_zero]

private theorem polyCoeff_deriv (p : QPoly) (n : Nat) :
    polyCoeff (polyDeriv p) n = (((n + 1 : Nat) : Int) : Rat) * polyCoeff p (n + 1) := by
  unfold polyDeriv
  rw [polyCoeff_polyOfFn]
  if hn : n ≤ p.coeffs.length then
    simp [hn]
  else
    have hp : p.coeffs.length ≤ n + 1 := by omega
    simp [hn, polyCoeff_eq_zero_of_ge p hp, Rat.mul_zero]

private theorem polyAdd_assoc (p q r : QPoly) :
    polyAdd (polyAdd p q) r = polyAdd p (polyAdd q r) :=
  qpoly_ext fun n => by simp only [polyCoeff_add, Rat.add_assoc]

private theorem polyAdd_comm (p q : QPoly) : polyAdd p q = polyAdd q p :=
  qpoly_ext fun n => by simp only [polyCoeff_add, Rat.add_comm]

private theorem polyZero_add (p : QPoly) : polyAdd polyZero p = p :=
  qpoly_ext fun n => by simp only [polyCoeff_add, polyCoeff_zero, Rat.zero_add]

private theorem polyAdd_zero (p : QPoly) : polyAdd p polyZero = p := by
  rw [polyAdd_comm, polyZero_add]

private theorem polyAdd_neg (p : QPoly) : polyAdd p (polyNeg p) = polyZero :=
  qpoly_ext fun n => by simp only [polyCoeff_add, polyCoeff_neg, polyCoeff_zero, Rat.add_neg_cancel]

private theorem polyNeg_add (p q : QPoly) :
    polyNeg (polyAdd p q) = polyAdd (polyNeg p) (polyNeg q) :=
  qpoly_ext fun n => by simp only [polyCoeff_neg, polyCoeff_add, rat_neg_add_distrib]

private theorem polyNeg_neg (p : QPoly) : polyNeg (polyNeg p) = p :=
  qpoly_ext fun n => by simp only [polyCoeff_neg, rat_neg_neg]

private theorem polyNeg_zero : polyNeg polyZero = polyZero :=
  qpoly_ext fun n => by simp [polyCoeff_neg, polyCoeff_zero]

private theorem polyMul_comm (p q : QPoly) : polyMul p q = polyMul q p := by
  apply qpoly_ext; intro n
  simp only [polyCoeff_mul]
  rw [← sumRat_rev n (fun i => polyCoeff p i * polyCoeff q (n - i))]
  refine sumRat_congr n ?_
  intro k hk
  have hsub : n - (n - k) = k := by omega
  rw [hsub, Rat.mul_comm]

private theorem polyMul_assoc (p q r : QPoly) :
    polyMul (polyMul p q) r = polyMul p (polyMul q r) := by
  apply qpoly_ext; intro n
  simp only [polyCoeff_mul]
  calc sumRat n (fun k => sumRat k (fun i => polyCoeff p i * polyCoeff q (k - i)) * polyCoeff r (n - k))
      = sumRat n (fun k => sumRat k (fun i => polyCoeff p i * polyCoeff q (k - i) * polyCoeff r (n - k))) := by
          refine sumRat_congr n (fun k _ => (sumRat_mul_right k _ _).symm)
    _ = sumRat n (fun k => sumRat k (fun i =>
          polyCoeff p i * polyCoeff q (k - i) * polyCoeff r (n - (i + (k - i))))) := by
          refine sumRat_congr n (fun k _ => sumRat_congr k (fun i hik => ?_))
          have h1 : i + (k - i) = k := by omega
          rw [h1]
    _ = sumRat n (fun i => sumRat (n - i) (fun j =>
          polyCoeff p i * polyCoeff q j * polyCoeff r (n - (i + j)))) :=
          (sumRat_swap n (fun i j => polyCoeff p i * polyCoeff q j * polyCoeff r (n - (i + j)))).symm
    _ = sumRat n (fun i => polyCoeff p i * sumRat (n - i) (fun j =>
          polyCoeff q j * polyCoeff r (n - i - j))) := by
          refine sumRat_congr n (fun i _ => ?_)
          rw [← sumRat_mul_left]
          refine sumRat_congr (n - i) (fun j _ => ?_)
          have h1 : n - (i + j) = n - i - j := by omega
          rw [h1, Rat.mul_assoc]

private theorem polyOne_mul (p : QPoly) : polyMul polyOne p = p := by
  apply qpoly_ext; intro n
  rw [polyCoeff_mul]
  have h0 : sumRat n (fun i => polyCoeff polyOne i * polyCoeff p (n - i)) =
      sumRat 0 (fun i => polyCoeff polyOne i * polyCoeff p (n - i)) := by
    refine sumRat_extend 0 n (Nat.zero_le n) _ ?_
    intro k hk _
    have hne : k ≠ 0 := by omega
    rw [polyCoeff_one, if_neg hne, Rat.zero_mul]
  rw [h0]
  simp [sumRat, polyCoeff_one]

private theorem polyMul_one (p : QPoly) : polyMul p polyOne = p := by
  rw [polyMul_comm, polyOne_mul]

private theorem polyZero_mul (p : QPoly) : polyMul polyZero p = polyZero := by
  apply qpoly_ext; intro n
  rw [polyCoeff_mul, polyCoeff_zero]
  exact sumRat_zero n (fun _ _ => Rat.zero_mul _)

private theorem polyMul_zero (p : QPoly) : polyMul p polyZero = polyZero := by
  rw [polyMul_comm, polyZero_mul]

private theorem polyLeft_distrib (p q r : QPoly) :
    polyMul p (polyAdd q r) = polyAdd (polyMul p q) (polyMul p r) := by
  apply qpoly_ext; intro n
  simp only [polyCoeff_mul, polyCoeff_add, Rat.mul_add, sumRat_add]

private theorem polyRight_distrib (p q r : QPoly) :
    polyMul (polyAdd p q) r = polyAdd (polyMul p r) (polyMul q r) := by
  rw [polyMul_comm, polyLeft_distrib, polyMul_comm r p, polyMul_comm r q]

private theorem polySmul_add (r : Rat) (p q : QPoly) :
    polySmul r (polyAdd p q) = polyAdd (polySmul r p) (polySmul r q) :=
  qpoly_ext fun n => by simp only [polyCoeff_smul, polyCoeff_add, Rat.mul_add]

private theorem polyAdd_smul (r s : Rat) (p : QPoly) :
    polySmul (r + s) p = polyAdd (polySmul r p) (polySmul s p) :=
  qpoly_ext fun n => by simp only [polyCoeff_smul, polyCoeff_add, Rat.add_mul]

private theorem polyMul_smul (r s : Rat) (p : QPoly) :
    polySmul (r * s) p = polySmul r (polySmul s p) :=
  qpoly_ext fun n => by simp only [polyCoeff_smul, Rat.mul_assoc]

private theorem polyOne_smul (p : QPoly) : polySmul 1 p = p :=
  qpoly_ext fun n => by simp only [polyCoeff_smul, Rat.one_mul]

private theorem polyZero_smul (p : QPoly) : polySmul 0 p = polyZero :=
  qpoly_ext fun n => by simp only [polyCoeff_smul, polyCoeff_zero, Rat.zero_mul]

private theorem polySmul_zero (r : Rat) : polySmul r polyZero = polyZero :=
  qpoly_ext fun n => by simp only [polyCoeff_smul, polyCoeff_zero, Rat.mul_zero]

private theorem polyNeg_smul (r : Rat) (p : QPoly) :
    polySmul (-r) p = polyNeg (polySmul r p) :=
  qpoly_ext fun n => by simp only [polyCoeff_smul, polyCoeff_neg, Rat.neg_mul]

private theorem polySmul_neg (r : Rat) (p : QPoly) :
    polySmul r (polyNeg p) = polyNeg (polySmul r p) :=
  qpoly_ext fun n => by simp only [polyCoeff_smul, polyCoeff_neg, Rat.mul_neg]

private theorem polySmul_comm (r s : Rat) (p : QPoly) :
    polySmul r (polySmul s p) = polySmul s (polySmul r p) := by
  rw [← polyMul_smul, Rat.mul_comm, polyMul_smul]

private theorem polySmul_mul_left (r : Rat) (p q : QPoly) :
    polyMul (polySmul r p) q = polySmul r (polyMul p q) := by
  apply qpoly_ext; intro n
  simp only [polyCoeff_mul, polyCoeff_smul, Rat.mul_assoc, sumRat_mul_left]

private theorem polySmul_mul_right (r : Rat) (p q : QPoly) :
    polyMul p (polySmul r q) = polySmul r (polyMul p q) := by
  rw [polyMul_comm, polySmul_mul_left, polyMul_comm]

private theorem polyNeg_mul (p q : QPoly) : polyMul (polyNeg p) q = polyNeg (polyMul p q) := by
  apply qpoly_ext; intro n
  simp only [polyCoeff_mul, polyCoeff_neg, Rat.neg_mul, sumRat_neg]

private theorem polyMul_neg (p q : QPoly) : polyMul p (polyNeg q) = polyNeg (polyMul p q) := by
  rw [polyMul_comm, polyNeg_mul, polyMul_comm]

private theorem polyPow_add (p : QPoly) (a b : Nat) :
    polyPow p (a + b) = polyMul (polyPow p a) (polyPow p b) := by
  induction a with
  | zero => simp [polyPow, polyOne_mul]
  | succ k ih =>
      have h : k + 1 + b = (k + b) + 1 := by omega
      rw [h, polyPow, ih, polyPow, polyMul_assoc]

private theorem polyDeriv_add (p q : QPoly) :
    polyDeriv (polyAdd p q) = polyAdd (polyDeriv p) (polyDeriv q) :=
  qpoly_ext fun n => by simp only [polyCoeff_deriv, polyCoeff_add, Rat.mul_add]

private theorem polyDeriv_smul (r : Rat) (p : QPoly) :
    polyDeriv (polySmul r p) = polySmul r (polyDeriv p) :=
  qpoly_ext fun n => by
    simp only [polyCoeff_deriv, polyCoeff_smul]
    rw [← Rat.mul_assoc, Rat.mul_comm (((n + 1 : Nat) : Int) : Rat) r, Rat.mul_assoc]

private theorem polyDeriv_zero : polyDeriv polyZero = polyZero :=
  qpoly_ext fun n => by simp [polyCoeff_deriv, polyCoeff_zero, Rat.mul_zero]

private theorem polyDeriv_one : polyDeriv polyOne = polyZero :=
  qpoly_ext fun n => by simp [polyCoeff_deriv, polyCoeff_one, polyCoeff_zero, Rat.mul_zero]

private theorem polyDeriv_u : polyDeriv polyU = polyOne := by
  apply qpoly_ext; intro n
  rw [polyCoeff_deriv, polyCoeff_u, polyCoeff_one]
  cases n with
  | zero =>
      simp only [↓reduceIte, Rat.mul_one]
      rfl
  | succ k =>
      have hne1 : k + 1 + 1 ≠ 1 := by omega
      have hne0 : k + 1 ≠ 0 := by omega
      rw [if_neg hne1, if_neg hne0, Rat.mul_zero]

private theorem polyDeriv_cas : polyDeriv polyCas = polyNeg polyTwoUMinus1 := by
  apply qpoly_ext; intro n
  rw [polyCoeff_deriv, polyCoeff_cas, polyCoeff_neg, polyCoeff_twoUMinus1]
  cases n with
  | zero =>
      simp only [↓reduceIte, Rat.mul_one, rat_neg_neg]
      rfl
  | succ k =>
      cases k with
      | zero =>
          change (((2 : Nat) : Int) : Rat) * (-1) = -(2 : Rat)
          rw [show (((2 : Nat) : Int) : Rat) = (2 : Rat) from rfl,
            Rat.mul_neg, Rat.mul_one]
      | succ j =>
          simp [Rat.mul_zero]

private theorem polyDeriv_mul (p q : QPoly) :
    polyDeriv (polyMul p q) = polyAdd (polyMul (polyDeriv p) q) (polyMul p (polyDeriv q)) := by
  apply qpoly_ext; intro n
  rw [polyCoeff_deriv, polyCoeff_mul, polyCoeff_add, polyCoeff_mul, polyCoeff_mul]
  have h1 : (((n + 1 : Nat) : Int) : Rat) *
      sumRat (n + 1) (fun i => polyCoeff p i * polyCoeff q (n + 1 - i)) =
      sumRat (n + 1) (fun i => ((i : Int) : Rat) * polyCoeff p i * polyCoeff q (n + 1 - i)) +
      sumRat (n + 1) (fun i => polyCoeff p i * (((n + 1 - i : Nat) : Int) : Rat) * polyCoeff q (n + 1 - i)) := by
    rw [← sumRat_mul_left, ← sumRat_add]
    refine sumRat_congr (n + 1) ?_
    intro i hi
    have hsum : ((i : Int) : Rat) + (((n + 1 - i : Nat) : Int) : Rat) = (((n + 1 : Nat) : Int) : Rat) := by
      rw [← rat_intCast_add]
      congr 1; omega
    rw [← hsum, Rat.add_mul, Rat.mul_assoc, Rat.mul_comm (polyCoeff p i) (((n + 1 - i : Nat) : Int) : Rat),
      Rat.mul_assoc]
  rw [h1]
  have hA : sumRat (n + 1) (fun i => ((i : Int) : Rat) * polyCoeff p i * polyCoeff q (n + 1 - i)) =
      sumRat n (fun i => polyCoeff (polyDeriv p) i * polyCoeff q (n - i)) := by
    have hsplit : ∀ k (g : Nat → Rat), sumRat (k + 1) g = g 0 + sumRat k (fun i => g (i + 1)) := by
      intro k g
      induction k with
      | zero => rfl
      | succ l ihl => simp only [sumRat] at ihl ⊢; rw [ihl, Rat.add_assoc]
    rw [hsplit]
    have hz0 : (((0 : Nat) : Int) : Rat) * polyCoeff p 0 * polyCoeff q (n + 1 - 0) = 0 := by
      rw [show (((0 : Nat) : Int) : Rat) = 0 from rfl, Rat.zero_mul, Rat.zero_mul]
    rw [hz0, Rat.zero_add]
    refine sumRat_congr n ?_
    intro i _
    rw [polyCoeff_deriv, Nat.succ_sub_succ]
  have hB : sumRat (n + 1) (fun i => polyCoeff p i * (((n + 1 - i : Nat) : Int) : Rat) * polyCoeff q (n + 1 - i)) =
      sumRat n (fun i => polyCoeff p i * polyCoeff (polyDeriv q) (n - i)) := by
    simp only [sumRat]
    have hz : polyCoeff p (n + 1) * (((n + 1 - (n + 1) : Nat) : Int) : Rat) * polyCoeff q (n + 1 - (n + 1)) = 0 := by
      rw [Nat.sub_self, show (((0 : Nat) : Int) : Rat) = 0 from rfl, Rat.mul_zero, Rat.zero_mul]
    rw [hz, Rat.add_zero]
    refine sumRat_congr n ?_
    intro i hi
    have hsub : n + 1 - i = (n - i) + 1 := by omega
    rw [hsub, polyCoeff_deriv, Rat.mul_assoc]
  rw [hA, hB]

private theorem polyDeriv_pow_cas (m : Nat) :
    polyDeriv (polyPow polyCas (m + 1)) =
      polyNeg (polySmul (((m + 1 : Nat) : Int) : Rat) (polyMul (polyPow polyCas m) polyTwoUMinus1)) := by
  induction m with
  | zero =>
      simp only [polyPow, polyMul_one, polyOne_mul, polyDeriv_cas]
      rw [show (((1 : Nat) : Int) : Rat) = 1 from rfl, polyOne_smul]
  | succ k ih =>
      have hpow : polyPow polyCas (k + 2) = polyMul polyCas (polyPow polyCas (k + 1)) := rfl
      rw [hpow, polyDeriv_mul, polyDeriv_cas, ih]
      rw [polyNeg_mul, polyMul_neg, polySmul_mul_right, ← polyMul_assoc,
        polyMul_comm polyTwoUMinus1 (polyPow polyCas (k + 1))]
      change polyAdd (polyNeg (polyMul (polyPow polyCas (k + 1)) polyTwoUMinus1))
        (polyNeg (polySmul (((k + 1 : Nat) : Int) : Rat)
          (polyMul (polyPow polyCas (k + 1)) polyTwoUMinus1))) = _
      rw [← polyNeg_add]
      congr 1
      have h1 : polyMul (polyPow polyCas (k + 1)) polyTwoUMinus1 =
          polySmul 1 (polyMul (polyPow polyCas (k + 1)) polyTwoUMinus1) := (polyOne_smul _).symm
      conv => lhs; arg 1; rw [h1]
      rw [← polyAdd_smul]
      congr 1
      rw [show (1 : Rat) = ((1 : Int) : Rat) from rfl, ← rat_intCast_add]
      congr 1; omega

private theorem polyInt01_eq_sum (p : QPoly) (M : Nat) (hM : p.coeffs.length ≤ M) :
    polyInt01 p = sumRat M (fun n => polyCoeff p n / (((n + 1 : Nat) : Int) : Rat)) := by
  unfold polyInt01
  symm
  refine sumRat_extend p.coeffs.length M hM _ ?_
  intro k hk _
  have hge : p.coeffs.length ≤ k := Nat.le_of_lt hk
  rw [polyCoeff_eq_zero_of_ge p hge, Rat.div_def, Rat.zero_mul]

private theorem polyInt01_add (p q : QPoly) :
    polyInt01 (polyAdd p q) = polyInt01 p + polyInt01 q := by
  let M := max (polyAdd p q).coeffs.length (max p.coeffs.length q.coeffs.length)
  rw [polyInt01_eq_sum (polyAdd p q) M (Nat.le_max_left _ _),
    polyInt01_eq_sum p M (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)),
    polyInt01_eq_sum q M (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)),
    ← sumRat_add]
  refine sumRat_congr M ?_
  intro k _
  rw [polyCoeff_add, Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul]

private theorem polyInt01_smul (r : Rat) (p : QPoly) :
    polyInt01 (polySmul r p) = r * polyInt01 p := by
  let M := max (polySmul r p).coeffs.length p.coeffs.length
  rw [polyInt01_eq_sum (polySmul r p) M (Nat.le_max_left _ _),
    polyInt01_eq_sum p M (Nat.le_max_right _ _),
    ← sumRat_mul_left]
  refine sumRat_congr M ?_
  intro k _
  rw [polyCoeff_smul, Rat.div_def, Rat.div_def, Rat.mul_assoc]

private theorem polyInt01_zero : polyInt01 polyZero = 0 := by
  unfold polyInt01 polyZero sumRat polyCoeff
  simp [Rat.div_def, Rat.zero_mul]

private theorem polyInt01_one : polyInt01 polyOne = 1 := by
  rw [polyInt01_eq_sum polyOne 1 (by decide)]
  simp only [sumRat, polyCoeff_one, ↓reduceIte]
  rw [if_neg (by omega : ¬ (0 + 1 = 0)), Rat.div_def (0 : Rat), Rat.zero_mul, Rat.add_zero]
  have h1 : (((0 + 1 : Nat) : Int) : Rat) = 1 := rfl
  rw [h1, show (1 : Rat) / 1 = (1 * 1) / 1 by rw [Rat.one_mul]]
  exact rat_mul_div_cancel_left 1 1 (rat_nat_succ_ne_zero 0)

private theorem polyInt01_deriv_eq (q : QPoly) :
    polyInt01 (polyDeriv q) =
      sumRat q.coeffs.length (fun n => polyCoeff q n) - polyCoeff q 0 := by
  let M := max (polyDeriv q).coeffs.length q.coeffs.length
  rw [polyInt01_eq_sum (polyDeriv q) M (Nat.le_max_left _ _)]
  have h1 : sumRat M (fun n => polyCoeff (polyDeriv q) n / (((n + 1 : Nat) : Int) : Rat)) =
      sumRat M (fun n => polyCoeff q (n + 1)) := by
    refine sumRat_congr M ?_
    intro n _
    rw [polyCoeff_deriv, rat_mul_div_cancel_left _ _ (rat_nat_succ_ne_zero n)]
  rw [h1]
  have hsplit : sumRat (M + 1) (fun n => polyCoeff q n) =
      polyCoeff q 0 + sumRat M (fun n => polyCoeff q (n + 1)) := by
    clear h1
    induction M with
    | zero => rfl
    | succ k ih =>
        simp only [sumRat] at ih ⊢
        rw [ih, Rat.add_assoc]
  have h2 : sumRat (M + 1) (fun n => polyCoeff q n) = sumRat q.coeffs.length (fun n => polyCoeff q n) := by
    refine sumRat_extend q.coeffs.length (M + 1) (by omega) _ ?_
    intro k hk _
    exact polyCoeff_eq_zero_of_ge q (Nat.le_of_lt hk)
  rw [h2] at hsplit
  have h3 : sumRat q.coeffs.length (fun n => polyCoeff q n) - polyCoeff q 0 =
      sumRat M (fun n => polyCoeff q (n + 1)) := by
    rw [hsplit, Rat.add_comm, rat_add_sub_cancel]
  exact h3.symm

private theorem polyInt01_deriv_mul_cas (p : QPoly) :
    polyInt01 (polyDeriv (polyMul p polyCas)) = 0 := by
  rw [polyInt01_deriv_eq]
  have h0 : polyCoeff (polyMul p polyCas) 0 = 0 := by
    rw [polyCoeff_mul]
    simp [sumRat, polyCoeff_cas, Rat.mul_zero]
  rw [h0, rat_sub_zero]
  let M := max (polyMul p polyCas).coeffs.length (p.coeffs.length + 2)
  have hext : sumRat (polyMul p polyCas).coeffs.length (fun n => polyCoeff (polyMul p polyCas) n) =
      sumRat M (fun n => polyCoeff (polyMul p polyCas) n) := by
    symm
    refine sumRat_extend _ M (Nat.le_max_left _ _) _ ?_
    intro k hk _
    exact polyCoeff_eq_zero_of_ge _ (Nat.le_of_lt hk)
  rw [hext]
  have hcoeff : ∀ n, polyCoeff (polyMul p polyCas) n =
      (if n = 0 then 0 else polyCoeff p (n - 1)) - (if n ≤ 1 then 0 else polyCoeff p (n - 2)) := by
    intro n
    rw [polyCoeff_mul]
    rw [← sumRat_rev n (fun i => polyCoeff p i * polyCoeff polyCas (n - i))]
    have hrev : sumRat n (fun k => polyCoeff p (n - k) * polyCoeff polyCas (n - (n - k))) =
        sumRat n (fun k => polyCoeff p (n - k) * polyCoeff polyCas k) :=
      sumRat_congr n (fun k hk => by rw [Nat.sub_sub_self hk])
    rw [hrev]
    cases n with
    | zero => simp [sumRat, polyCoeff_cas, Rat.mul_zero]
    | succ k =>
        cases k with
        | zero =>
            simp [sumRat, polyCoeff_cas, Rat.mul_zero, rat_sub_zero]
        | succ j =>
            have h2 : sumRat (j + 2) (fun i => polyCoeff p (j + 2 - i) * polyCoeff polyCas i) =
                sumRat 2 (fun i => polyCoeff p (j + 2 - i) * polyCoeff polyCas i) := by
              refine sumRat_extend 2 (j + 2) (by omega) _ ?_
              intro i hi _
              have hne1 : i ≠ 1 := by omega
              have hne2 : i ≠ 2 := by omega
              rw [polyCoeff_cas, if_neg hne1, if_neg hne2, Rat.mul_zero]
            rw [h2]
            simp only [sumRat, polyCoeff_cas]
            simp [Rat.mul_zero, Rat.mul_neg, Rat.sub_eq_add_neg]
  have hsum : sumRat M (fun n => polyCoeff (polyMul p polyCas) n) =
      polyCoeff p (M - 1) := by
    have htel : ∀ k, sumRat (k + 1) (fun n => polyCoeff (polyMul p polyCas) n) = polyCoeff p k := by
      intro k
      induction k with
      | zero =>
          simp only [sumRat, hcoeff]
          simp [rat_sub_zero]
      | succ j ih =>
          change sumRat (j + 1) (fun n => polyCoeff (polyMul p polyCas) n) +
            polyCoeff (polyMul p polyCas) (j + 2) = polyCoeff p (j + 1)
          rw [ih, hcoeff (j + 2)]
          have h1 : ¬ (j + 2 = 0) := by omega
          have h2 : ¬ (j + 2 ≤ 1) := by omega
          simp only [h1, h2, ↓reduceIte]
          rw [show j + 2 - 1 = j + 1 by omega, show j + 2 - 2 = j by omega]
          rw [Rat.add_comm (polyCoeff p j), rat_sub_add_cancel]
    have hMeq : M = (M - 1) + 1 := by omega
    rw [hMeq]
    exact htel (M - 1)
  rw [hsum]
  exact polyCoeff_eq_zero_of_ge p (by omega)

/-! ### Section 6: SphereElem Algebra -/

private theorem trimPolyList_getElem? (l : List QPoly) (n : Nat) :
    ((trimPolyList l)[n]?).getD polyZero = (l[n]?).getD polyZero := by
  induction l generalizing n with
  | nil => rfl
  | cons a rest ih =>
      dsimp only [trimPolyList]
      cases hc : (trimPolyList rest).isEmpty && a.coeffs.isEmpty
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases n with
        | zero => rfl
        | succ k => exact ih k
      · simp only [↓reduceIte, List.getElem?_nil, Option.getD_none]
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
        cases n with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.getD_some]
            apply qpoly_ext; intro j
            unfold polyCoeff
            rw [hc.2]; rfl
        | succ k =>
            have h0 := ih k
            rw [hc.1] at h0
            exact h0

private theorem list_poly_eq_of_trim_and_coeff (l₁ l₂ : List QPoly)
    (h1 : trimPolyList l₁ = l₁) (h2 : trimPolyList l₂ = l₂)
    (hc : ∀ n : Nat, (l₁[n]?).getD polyZero = (l₂[n]?).getD polyZero) : l₁ = l₂ := by
  have hall_nil : ∀ l : List QPoly, trimPolyList l = l →
      (∀ n : Nat, (l[n]?).getD polyZero = polyZero) → l = [] := by
    intro l htr hall
    have h0 : trimPolyList l = [] := by
      clear htr
      induction l with
      | nil => rfl
      | cons a rest ih =>
          have ha : a = polyZero := hall 0
          have hrest : trimPolyList rest = [] := ih (fun k => hall (k + 1))
          simp [trimPolyList, hrest, ha, polyZero]
    rw [← htr, h0]
  induction l₁ generalizing l₂ with
  | nil => exact (hall_nil l₂ h2 (fun n => (hc n).symm)).symm
  | cons a rest₁ ih =>
      cases l₂ with
      | nil => exact hall_nil (a :: rest₁) h1 hc
      | cons b rest₂ =>
          have hab : a = b := hc 0
          subst hab
          have h1' : trimPolyList rest₁ = rest₁ := by
            dsimp only [trimPolyList] at h1
            cases hc1 : (trimPolyList rest₁).isEmpty && a.coeffs.isEmpty
            · rw [hc1] at h1
              simp only [Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at h1
              exact h1.2
            · rw [hc1] at h1
              simp only [↓reduceIte] at h1
              exact False.elim (List.cons_ne_nil a rest₁ h1.symm)
          have h2' : trimPolyList rest₂ = rest₂ := by
            dsimp only [trimPolyList] at h2
            cases hc2 : (trimPolyList rest₂).isEmpty && a.coeffs.isEmpty
            · rw [hc2] at h2
              simp only [Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at h2
              exact h2.2
            · rw [hc2] at h2
              simp only [↓reduceIte] at h2
              exact False.elim (List.cons_ne_nil a rest₂ h2.symm)
          congr 1
          exact ih rest₂ h1' h2' (fun k => hc (k + 1))

private theorem sphereElem_ext {f g : SphereElem}
    (h : ∀ k : Int, sphereCoeff f k = sphereCoeff g k) : f = g := by
  cases f with | mk n1 z1 p1 nt1 pt1 =>
  cases g with | mk n2 z2 p2 nt2 pt2 =>
  have hz : z1 = z2 := h 0
  have hn : n1 = n2 := list_poly_eq_of_trim_and_coeff n1 n2 nt1 nt2 (fun i => h (Int.negSucc i))
  have hp : p1 = p2 := list_poly_eq_of_trim_and_coeff p1 p2 pt1 pt2 (fun i => h (Int.ofNat (i + 1)))
  subst hz; subst hn; subst hp; rfl

private theorem sphereCoeff_sphereOfFn (B : Nat) (h : Int → QPoly) (k : Int) :
    sphereCoeff (sphereOfFn B h) k = if k.natAbs ≤ B then h k else polyZero := by
  unfold sphereCoeff sphereOfFn
  cases k with
  | ofNat m =>
      cases m with
      | zero => simp
      | succ i =>
          dsimp only
          rw [trimPolyList_getElem?]
          have hnat : (Int.ofNat (i + 1)).natAbs = i + 1 := rfl
          rw [hnat]
          if hi : i + 1 ≤ B then
            have hlt : i < B := by omega
            simp [hi, hlt]
          else
            have hge : B ≤ i := by omega
            have hlen : ((List.range B).map (fun j => h (Int.ofNat (j + 1)))).length ≤ i := by
              simp [hge]
            rw [List.getElem?_eq_none hlen]
            simp [hi]
  | negSucc i =>
      dsimp only
      rw [trimPolyList_getElem?]
      have hnat : (Int.negSucc i).natAbs = i + 1 := rfl
      rw [hnat]
      if hi : i + 1 ≤ B then
        have hlt : i < B := by omega
        simp [hi, hlt]
      else
        have hge : B ≤ i := by omega
        have hlen : ((List.range B).map (fun j => h (Int.negSucc j))).length ≤ i := by
          simp [hge]
        rw [List.getElem?_eq_none hlen]
        simp [hi]

private theorem sphereCoeff_eq_zero_of_gt (f : SphereElem) {k : Int}
    (hk : sphereBound f < k.natAbs) : sphereCoeff f k = polyZero := by
  cases k with
  | ofNat m =>
      cases m with
      | zero =>
          change sphereBound f < 0 at hk
          omega
      | succ i =>
          have hge : f.pos.length ≤ i := by
            have : max f.neg.length f.pos.length < i + 1 := hk
            omega
          change (f.pos[i]?).getD polyZero = polyZero
          rw [List.getElem?_eq_none hge]; rfl
  | negSucc i =>
      have hge : f.neg.length ≤ i := by
        have : max f.neg.length f.pos.length < i + 1 := hk
        omega
      change (f.neg[i]?).getD polyZero = polyZero
      rw [List.getElem?_eq_none hge]; rfl

private theorem sphereCoeff_zero (k : Int) : sphereCoeff sphereZero k = polyZero := by
  cases k with
  | ofNat m => cases m <;> rfl
  | negSucc i => rfl

private theorem sphereCoeff_one (k : Int) :
    sphereCoeff sphereOne k = if k = 0 then polyOne else polyZero := by
  cases k with
  | ofNat m =>
      cases m with
      | zero => rfl
      | succ i =>
          change polyZero = if ((i + 1 : Nat) : Int) = 0 then polyOne else polyZero
          have hne : ((i + 1 : Nat) : Int) ≠ 0 := by omega
          rw [if_neg hne]
  | negSucc i =>
      change polyZero = if Int.negSucc i = 0 then polyOne else polyZero
      have hne : Int.negSucc i ≠ 0 := Int.negSucc_ne_zero i
      rw [if_neg hne]

private theorem sphereCoeff_u (k : Int) :
    sphereCoeff sphereU k = if k = 0 then polyU else polyZero := by
  cases k with
  | ofNat m =>
      cases m with
      | zero => rfl
      | succ i =>
          change polyZero = if ((i + 1 : Nat) : Int) = 0 then polyU else polyZero
          have hne : ((i + 1 : Nat) : Int) ≠ 0 := by omega
          rw [if_neg hne]
  | negSucc i =>
      change polyZero = if Int.negSucc i = 0 then polyU else polyZero
      have hne : Int.negSucc i ≠ 0 := Int.negSucc_ne_zero i
      rw [if_neg hne]

private theorem sphereCoeff_v (k : Int) :
    sphereCoeff sphereV k = if k = 1 then polyOne else polyZero := by
  unfold sphereV
  rw [sphereCoeff_sphereOfFn]
  if hk : k = 1 then
    subst hk; simp
  else
    simp [hk]

private theorem sphereCoeff_w (k : Int) :
    sphereCoeff sphereW k = if k = -1 then polyOne else polyZero := by
  unfold sphereW
  rw [sphereCoeff_sphereOfFn]
  if hk : k = -1 then
    subst hk; simp
  else
    simp [hk]

private theorem sphereCoeff_add (f g : SphereElem) (k : Int) :
    sphereCoeff (sphereAdd f g) k = polyAdd (sphereCoeff f k) (sphereCoeff g k) := by
  unfold sphereAdd
  rw [sphereCoeff_sphereOfFn]
  if hk : k.natAbs ≤ max (sphereBound f) (sphereBound g) then
    simp [hk]
  else
    have hf : sphereBound f < k.natAbs := by omega
    have hg : sphereBound g < k.natAbs := by omega
    simp [hk, sphereCoeff_eq_zero_of_gt f hf, sphereCoeff_eq_zero_of_gt g hg, polyZero_add]

private theorem sphereCoeff_neg (f : SphereElem) (k : Int) :
    sphereCoeff (sphereNeg f) k = polyNeg (sphereCoeff f k) := by
  unfold sphereNeg
  rw [sphereCoeff_sphereOfFn]
  if hk : k.natAbs ≤ sphereBound f then
    simp [hk]
  else
    have hf : sphereBound f < k.natAbs := by omega
    simp [hk, sphereCoeff_eq_zero_of_gt f hf, polyNeg_zero]

private theorem sphereCoeff_smul (r : Rat) (f : SphereElem) (k : Int) :
    sphereCoeff (sphereSmul r f) k = polySmul r (sphereCoeff f k) := by
  unfold sphereSmul
  rw [sphereCoeff_sphereOfFn]
  if hk : k.natAbs ≤ sphereBound f then
    simp [hk]
  else
    have hf : sphereBound f < k.natAbs := by omega
    simp [hk, sphereCoeff_eq_zero_of_gt f hf, polySmul_zero]

private theorem sumPolyRange_go_congr (B : Nat) (f g : Int → QPoly) (idx : Nat)
    (h : ∀ j, j ≤ idx → f ((j : Int) - (B : Int)) = g ((j : Int) - (B : Int))) :
    sumPolyRange.go B f idx = sumPolyRange.go B g idx := by
  induction idx with
  | zero =>
      have h0 := h 0 (Nat.le_refl 0)
      simpa [sumPolyRange.go] using h0
  | succ n ih =>
      simp only [sumPolyRange.go]
      rw [ih (fun j hj => h j (Nat.le_succ_of_le hj))]
      have hn := h (n + 1) (Nat.le_refl _)
      have hcast : ((n + 1 : Nat) : Int) - (B : Int) = ((n : Int) + 1) - (B : Int) := by omega
      rw [hcast] at hn
      rw [hn]

private theorem sumPolyRange_congr (B : Nat) {f g : Int → QPoly}
    (h : ∀ k : Int, k.natAbs ≤ B → f k = g k) :
    sumPolyRange B f = sumPolyRange B g := by
  unfold sumPolyRange
  refine sumPolyRange_go_congr B f g (2 * B) ?_
  intro j hj
  exact h ((j : Int) - (B : Int)) (by omega)

private theorem sumPolyRange_zero (B : Nat) {f : Int → QPoly}
    (h : ∀ k : Int, k.natAbs ≤ B → f k = polyZero) :
    sumPolyRange B f = polyZero := by
  unfold sumPolyRange
  have hgo : ∀ idx, idx ≤ 2 * B → sumPolyRange.go B f idx = polyZero := by
    intro idx
    induction idx with
    | zero =>
        intro _
        exact h (-(B : Int)) (by omega)
    | succ n ih =>
        intro hle
        simp only [sumPolyRange.go]
        rw [ih (by omega), h ((n + 1 : Int) - (B : Int)) (by omega), polyZero_add]
  exact hgo (2 * B) (Nat.le_refl _)

private theorem sumPolyRange_add (B : Nat) (f g : Int → QPoly) :
    sumPolyRange B (fun k => polyAdd (f k) (g k)) =
      polyAdd (sumPolyRange B f) (sumPolyRange B g) := by
  unfold sumPolyRange
  have hgo : ∀ idx, sumPolyRange.go B (fun k => polyAdd (f k) (g k)) idx =
      polyAdd (sumPolyRange.go B f idx) (sumPolyRange.go B g idx) := by
    intro idx
    induction idx with
    | zero => rfl
    | succ n ih =>
        simp only [sumPolyRange.go, ih]
        rw [polyAdd_assoc, ← polyAdd_assoc (sumPolyRange.go B g n),
          polyAdd_comm (sumPolyRange.go B g n), polyAdd_assoc, ← polyAdd_assoc]
  exact hgo (2 * B)

private theorem sumPolyRange_neg (B : Nat) (f : Int → QPoly) :
    sumPolyRange B (fun k => polyNeg (f k)) = polyNeg (sumPolyRange B f) := by
  unfold sumPolyRange
  have hgo : ∀ idx, sumPolyRange.go B (fun k => polyNeg (f k)) idx =
      polyNeg (sumPolyRange.go B f idx) := by
    intro idx
    induction idx with
    | zero => rfl
    | succ n ih => simp only [sumPolyRange.go, ih, polyNeg_add]
  exact hgo (2 * B)

private theorem sumPolyRange_smul (B : Nat) (r : Rat) (f : Int → QPoly) :
    sumPolyRange B (fun k => polySmul r (f k)) = polySmul r (sumPolyRange B f) := by
  unfold sumPolyRange
  have hgo : ∀ idx, sumPolyRange.go B (fun k => polySmul r (f k)) idx =
      polySmul r (sumPolyRange.go B f idx) := by
    intro idx
    induction idx with
    | zero => rfl
    | succ n ih => simp only [sumPolyRange.go, ih, polySmul_add]
  exact hgo (2 * B)

private theorem sumPolyRange_mul_left (B : Nat) (p : QPoly) (f : Int → QPoly) :
    sumPolyRange B (fun k => polyMul p (f k)) = polyMul p (sumPolyRange B f) := by
  unfold sumPolyRange
  have hgo : ∀ idx, sumPolyRange.go B (fun k => polyMul p (f k)) idx =
      polyMul p (sumPolyRange.go B f idx) := by
    intro idx
    induction idx with
    | zero => rfl
    | succ n ih => simp only [sumPolyRange.go, ih, polyLeft_distrib]
  exact hgo (2 * B)

private theorem sumPolyRange_mul_right (B : Nat) (p : QPoly) (f : Int → QPoly) :
    sumPolyRange B (fun k => polyMul (f k) p) = polyMul (sumPolyRange B f) p := by
  unfold sumPolyRange
  have hgo : ∀ idx, sumPolyRange.go B (fun k => polyMul (f k) p) idx =
      polyMul (sumPolyRange.go B f idx) p := by
    intro idx
    induction idx with
    | zero => rfl
    | succ n ih => simp only [sumPolyRange.go, ih, polyRight_distrib]
  exact hgo (2 * B)

private theorem sumPolyRange_swap (B₁ B₂ : Nat) (f : Int → Int → QPoly) :
    sumPolyRange B₁ (fun i => sumPolyRange B₂ (fun j => f i j)) =
    sumPolyRange B₂ (fun j => sumPolyRange B₁ (fun i => f i j)) := by
  unfold sumPolyRange
  have hgo : ∀ idx, sumPolyRange.go B₁ (fun i => sumPolyRange.go B₂ (fun j => f i j) (2 * B₂)) idx =
      sumPolyRange.go B₂ (fun j => sumPolyRange.go B₁ (fun i => f i j) idx) (2 * B₂) := by
    intro idx
    induction idx with
    | zero => rfl
    | succ n ih =>
        simp only [sumPolyRange.go, ih]
        clear ih
        generalize 2 * B₂ = m
        induction m with
        | zero => rfl
        | succ k ihk =>
            simp only [sumPolyRange.go]
            rw [polyAdd_assoc, ← polyAdd_assoc (sumPolyRange.go B₁ _ n),
              polyAdd_comm (sumPolyRange.go B₁ _ n) (sumPolyRange.go B₂ _ k),
              polyAdd_assoc (sumPolyRange.go B₂ _ k), ← polyAdd_assoc, ihk]
  exact hgo (2 * B₁)

private theorem sumPolyRange_single (B : Nat) (k₀ : Int) (hk₀ : k₀.natAbs ≤ B) (f : Int → QPoly)
    (hz : ∀ k : Int, k ≠ k₀ → f k = polyZero) :
    sumPolyRange B f = f k₀ := by
  unfold sumPolyRange
  have hgo : ∀ idx, idx ≤ 2 * B →
      sumPolyRange.go B f idx =
        if k₀ ≤ (idx : Int) - (B : Int) then f k₀ else polyZero := by
    intro idx
    induction idx with
    | zero =>
        intro _
        simp only [sumPolyRange.go]
        if hle : k₀ ≤ ((0 : Nat) : Int) - (B : Int) then
          have heq : k₀ = -(B : Int) := by omega
          rw [if_pos hle, heq]
        else
          have hne : -(B : Int) ≠ k₀ := by omega
          rw [if_neg hle, hz _ hne]
    | succ n ih =>
        intro hle
        simp only [sumPolyRange.go]
        rw [ih (by omega)]
        if hle1 : k₀ ≤ (n : Int) - (B : Int) then
          have hle2 : k₀ ≤ ((n + 1 : Nat) : Int) - (B : Int) := by omega
          have hne : ((n + 1 : Int) - (B : Int)) ≠ k₀ := by omega
          rw [if_pos hle1, if_pos hle2, hz _ hne, polyAdd_zero]
        else
          rw [if_neg hle1, polyZero_add]
          if hle2 : k₀ ≤ ((n + 1 : Nat) : Int) - (B : Int) then
            have heq : (n + 1 : Int) - (B : Int) = k₀ := by omega
            rw [if_pos hle2, heq]
          else
            have hne : (n + 1 : Int) - (B : Int) ≠ k₀ := by omega
            rw [if_neg hle2, hz _ hne]
  have hfinal := hgo (2 * B) (Nat.le_refl _)
  have hle : k₀ ≤ ((2 * B : Nat) : Int) - (B : Int) := by omega
  rw [hfinal, if_pos hle]

private theorem sumPolyRange_extend (B₁ B₂ : Nat) (hB : B₁ ≤ B₂) (f : Int → QPoly)
    (hz : ∀ k : Int, B₁ < k.natAbs → f k = polyZero) :
    sumPolyRange B₂ f = sumPolyRange B₁ f := by
  have hstep : ∀ B, B₁ ≤ B → sumPolyRange (B + 1) f = sumPolyRange B f := by
    intro B hle
    have hshift : ∀ idx, idx ≤ 2 * B →
        sumPolyRange.go (B + 1) f (idx + 1) = sumPolyRange.go B f idx := by
      intro idx
      induction idx with
      | zero =>
          intro _
          change polyAdd (f (-((B + 1 : Nat) : Int))) (f ((0 : Int) + 1 - ((B + 1 : Nat) : Int))) =
            f (-(B : Int))
          have hz1 : f (-((B + 1 : Nat) : Int)) = polyZero := hz _ (by omega)
          have heq : ((0 : Int) + 1 - ((B + 1 : Nat) : Int)) = -(B : Int) := by omega
          rw [hz1, polyZero_add, heq]
      | succ n ih =>
          intro hn
          change polyAdd (sumPolyRange.go (B + 1) f (n + 1)) (f (((n + 1 : Nat) : Int) + 1 - ((B + 1 : Nat) : Int))) =
            polyAdd (sumPolyRange.go B f n) (f ((n : Int) + 1 - (B : Int)))
          rw [ih (by omega)]
          have heq : (((n + 1 : Nat) : Int) + 1 - ((B + 1 : Nat) : Int)) = ((n : Int) + 1 - (B : Int)) := by
            omega
          rw [heq]
    unfold sumPolyRange
    have h2 : 2 * (B + 1) = (2 * B + 1) + 1 := by omega
    rw [h2]
    change polyAdd (sumPolyRange.go (B + 1) f (2 * B + 1))
      (f (((2 * B + 1 : Nat) : Int) + 1 - ((B + 1 : Nat) : Int))) = sumPolyRange.go B f (2 * B)
    rw [hshift (2 * B) (Nat.le_refl _)]
    have hz2 : f (((2 * B + 1 : Nat) : Int) + 1 - ((B + 1 : Nat) : Int)) = polyZero := hz _ (by omega)
    rw [hz2, polyAdd_zero]
  induction B₂ with
  | zero =>
      have : B₁ = 0 := Nat.eq_zero_of_le_zero hB
      subst this; rfl
  | succ k ih =>
      if hle : B₁ ≤ k then
        rw [hstep k hle, ih hle]
      else
        have heq : B₁ = k + 1 := by omega
        subst heq; rfl

private theorem sumPolyRange_shift (B M : Nat) (r : Int) (f : Int → QPoly)
    (h1 : ∀ k : Int, B < k.natAbs → f k = polyZero)
    (h2 : ∀ k : Int, M < (r - k).natAbs → f k = polyZero) :
    sumPolyRange B f = sumPolyRange M (fun l => f (r - l)) := by
  let L := B + M + r.natAbs
  have hL2 : sumPolyRange M (fun l => f (r - l)) = sumPolyRange L (fun l => f (r - l)) :=
    (sumPolyRange_extend M L (by omega) (fun l => f (r - l)) (fun l hl => by
      exact h2 (r - l) (by omega))).symm
  rw [hL2]
  have hgo : ∀ idx, idx ≤ 2 * B →
      sumPolyRange.go B f idx =
        sumPolyRange L (fun l => if (r - l).natAbs ≤ B ∧ r - l ≤ (idx : Int) - (B : Int)
          then f (r - l) else polyZero) := by
    intro idx
    induction idx with
    | zero =>
        intro _
        simp only [sumPolyRange.go]
        have hrl : (r - -(B : Int)).natAbs ≤ L := by omega
        have hs := sumPolyRange_single L (r - -(B : Int)) hrl
          (fun l => if (r - l).natAbs ≤ B ∧ r - l ≤ ((0 : Nat) : Int) - (B : Int) then f (r - l) else polyZero)
          (fun l hne => by
            if hc : (r - l).natAbs ≤ B ∧ r - l ≤ ((0 : Nat) : Int) - (B : Int) then
              exfalso; omega
            else
              rw [if_neg hc])
        rw [hs]
        have hc : (r - (r - -(B : Int))).natAbs ≤ B ∧ r - (r - -(B : Int)) ≤ ((0 : Nat) : Int) - (B : Int) := by
          omega
        rw [if_pos hc]
        have heq : r - (r - -(B : Int)) = -(B : Int) := by omega
        rw [heq]
    | succ n ih =>
        intro hle
        simp only [sumPolyRange.go]
        rw [ih (by omega)]
        let k₀ : Int := (n + 1 : Int) - (B : Int)
        have hrl : (r - k₀).natAbs ≤ L := by omega
        have hs := sumPolyRange_single L (r - k₀) hrl
          (fun l => if r - l = k₀ then f (r - l) else polyZero)
          (fun l hne => by
            have hne' : r - l ≠ k₀ := by omega
            rw [if_neg hne'])
        have heq : r - (r - k₀) = k₀ := by omega
        have hterm : f k₀ = sumPolyRange L (fun l => if r - l = k₀ then f (r - l) else polyZero) := by
          rw [hs, if_pos heq, heq]
        rw [hterm, ← sumPolyRange_add]
        refine sumPolyRange_congr L ?_
        intro l _
        if hc1 : (r - l).natAbs ≤ B ∧ r - l ≤ (n : Int) - (B : Int) then
          have hne : r - l ≠ k₀ := by omega
          have hc2 : (r - l).natAbs ≤ B ∧ r - l ≤ ((n + 1 : Nat) : Int) - (B : Int) := by omega
          rw [if_pos hc1, if_neg hne, if_pos hc2, polyAdd_zero]
        else
          rw [if_neg hc1, polyZero_add]
          if heq' : r - l = k₀ then
            have hc2 : (r - l).natAbs ≤ B ∧ r - l ≤ ((n + 1 : Nat) : Int) - (B : Int) := by omega
            rw [if_pos heq', if_pos hc2]
          else
            have hc2 : ¬ ((r - l).natAbs ≤ B ∧ r - l ≤ ((n + 1 : Nat) : Int) - (B : Int)) := by omega
            rw [if_neg heq', if_neg hc2]
  have hfin := hgo (2 * B) (Nat.le_refl _)
  rw [show sumPolyRange B f = sumPolyRange.go B f (2 * B) from rfl, hfin]
  refine sumPolyRange_congr L ?_
  intro l _
  if hc : (r - l).natAbs ≤ B then
    have hle : r - l ≤ ((2 * B : Nat) : Int) - (B : Int) := by omega
    rw [if_pos ⟨hc, hle⟩]
  else
    have hgt : B < (r - l).natAbs := by omega
    rw [if_neg (fun h => hc h.1), h1 (r - l) hgt]

private theorem sumPolyRange_neg_idx (B : Nat) (f : Int → QPoly)
    (h : ∀ k : Int, B < k.natAbs → f k = polyZero) :
    sumPolyRange B (fun k => f (-k)) = sumPolyRange B f := by
  have h1 := sumPolyRange_shift B B 0 (fun k => f (-k))
    (fun k hk => h (-k) (by omega))
    (fun k hk => h (-k) (by omega))
  rw [h1]
  refine sumPolyRange_congr B ?_
  intro l _
  have heq : -(0 - l) = l := by omega
  rw [heq]

private theorem sumPolyRange_shift_add (B M : Nat) (k : Int) (f : Int → QPoly)
    (h1 : ∀ s : Int, B < s.natAbs → f s = polyZero)
    (h2 : ∀ s : Int, M < (s - k).natAbs → f s = polyZero) :
    sumPolyRange B f = sumPolyRange M (fun l => f (k + l)) := by
  have hs := sumPolyRange_shift B M k f h1 (fun s hs => h2 s (by omega))
  rw [hs, ← sumPolyRange_neg_idx M (fun l => f (k - l)) (fun l hl => h2 (k - l) (by omega))]
  refine sumPolyRange_congr M ?_
  intro l _
  have heq : k - -l = k + l := by omega
  rw [heq]

private theorem polyInt01_sumPolyRange (B : Nat) (f : Int → QPoly)
    (h : ∀ k : Int, k.natAbs ≤ B → polyInt01 (f k) = 0) :
    polyInt01 (sumPolyRange B f) = 0 := by
  unfold sumPolyRange
  have hgo : ∀ idx, idx ≤ 2 * B → polyInt01 (sumPolyRange.go B f idx) = 0 := by
    intro idx
    induction idx with
    | zero =>
        intro _
        exact h (-(B : Int)) (by omega)
    | succ n ih =>
        intro hn
        simp only [sumPolyRange.go]
        rw [polyInt01_add, ih (by omega), h ((n + 1 : Int) - (B : Int)) (by omega), Rat.add_zero]
  exact hgo (2 * B) (Nat.le_refl _)

private theorem sphereBound_sphereOfFn_le (B : Nat) (h : Int → QPoly) :
    sphereBound (sphereOfFn B h) ≤ B := by
  unfold sphereBound sphereOfFn
  have htrim : ∀ l : List QPoly, (trimPolyList l).length ≤ l.length := by
    intro l
    induction l with
    | nil => exact Nat.le_refl 0
    | cons a rest ih =>
        dsimp only [trimPolyList]
        cases (trimPolyList rest).isEmpty && a.coeffs.isEmpty
        · simp; omega
        · simp
  exact Nat.max_le.mpr ⟨Nat.le_trans (htrim _) (by simp), Nat.le_trans (htrim _) (by simp)⟩

private theorem casExp_zero_left (l : Int) : casExp 0 l = 0 := by
  unfold casExp; simp

private theorem casExp_comm (k l : Int) : casExp k l = casExp l k := by
  unfold casExp
  rw [Nat.add_comm k.natAbs l.natAbs, Int.add_comm k l]

private theorem casExp_assoc (k l m : Int) :
    casExp k l + casExp (k + l) m = casExp k (l + m) + casExp l m := by
  unfold casExp
  omega

private theorem sphereCoeff_mul (f g : SphereElem) (r : Int) :
    sphereCoeff (sphereMul f g) r =
      sumPolyRange (sphereBound f) (fun k =>
        polyMul (polyMul (sphereCoeff f k) (sphereCoeff g (r - k)))
          (polyPow polyCas (casExp k (r - k)))) := by
  unfold sphereMul
  rw [sphereCoeff_sphereOfFn]
  if hr : r.natAbs ≤ sphereBound f + sphereBound g then
    simp [hr]
  else
    simp only [hr, ↓reduceIte]
    symm
    refine sumPolyRange_zero (sphereBound f) ?_
    intro k hk
    have hgt : sphereBound g < (r - k).natAbs := by omega
    rw [sphereCoeff_eq_zero_of_gt g hgt, polyMul_zero, polyZero_mul]

private theorem sphereMul_comm (f g : SphereElem) : sphereMul f g = sphereMul g f := by
  apply sphereElem_ext; intro r
  rw [sphereCoeff_mul, sphereCoeff_mul]
  rw [sumPolyRange_shift (sphereBound f) (sphereBound g) r
    (fun k => polyMul (polyMul (sphereCoeff f k) (sphereCoeff g (r - k)))
      (polyPow polyCas (casExp k (r - k))))
    (fun k hk => by rw [sphereCoeff_eq_zero_of_gt f hk, polyZero_mul, polyZero_mul])
    (fun k hk => by rw [sphereCoeff_eq_zero_of_gt g hk, polyMul_zero, polyZero_mul])]
  refine sumPolyRange_congr (sphereBound g) ?_
  intro l _
  have hsub : r - (r - l) = l := by omega
  rw [hsub, polyMul_comm (sphereCoeff f (r - l)) (sphereCoeff g l), casExp_comm (r - l) l]

private theorem sphereMul_assoc (f g h : SphereElem) :
    sphereMul (sphereMul f g) h = sphereMul f (sphereMul g h) := by
  apply sphereElem_ext; intro r
  rw [sphereCoeff_mul, sphereCoeff_mul]
  let Bf := sphereBound f
  let Bg := sphereBound g
  have hBfg : sphereBound (sphereMul f g) ≤ Bf + Bg := sphereBound_sphereOfFn_le (Bf + Bg) _
  have hL : sumPolyRange (sphereBound (sphereMul f g)) (fun s =>
      polyMul (polyMul (sphereCoeff (sphereMul f g) s) (sphereCoeff h (r - s)))
        (polyPow polyCas (casExp s (r - s)))) =
      sumPolyRange (Bf + Bg) (fun s =>
        sumPolyRange Bf (fun k =>
          polyMul (polyMul (polyMul (sphereCoeff f k) (sphereCoeff g (s - k))) (sphereCoeff h (r - s)))
            (polyPow polyCas (casExp k (s - k) + casExp s (r - s))))) := by
    rw [← sumPolyRange_extend (sphereBound (sphereMul f g)) (Bf + Bg) hBfg _
      (fun s hs => by rw [sphereCoeff_eq_zero_of_gt (sphereMul f g) hs, polyZero_mul, polyZero_mul])]
    refine sumPolyRange_congr (Bf + Bg) ?_
    intro s _
    rw [sphereCoeff_mul, ← sumPolyRange_mul_right, ← sumPolyRange_mul_right]
    refine sumPolyRange_congr Bf ?_
    intro k _
    rw [polyMul_assoc (polyMul (sphereCoeff f k) (sphereCoeff g (s - k))),
      polyMul_comm (polyPow polyCas (casExp k (s - k))) (sphereCoeff h (r - s)),
      ← polyMul_assoc (polyMul (sphereCoeff f k) (sphereCoeff g (s - k))),
      polyMul_assoc (polyMul (polyMul (sphereCoeff f k) (sphereCoeff g (s - k))) (sphereCoeff h (r - s))),
      ← polyPow_add]
  rw [hL, sumPolyRange_swap]
  refine sumPolyRange_congr Bf ?_
  intro k hk
  rw [sphereCoeff_mul, ← sumPolyRange_mul_left, ← sumPolyRange_mul_right]
  rw [sumPolyRange_shift_add (Bf + Bg) Bg k
    (fun s => polyMul (polyMul (polyMul (sphereCoeff f k) (sphereCoeff g (s - k))) (sphereCoeff h (r - s)))
      (polyPow polyCas (casExp k (s - k) + casExp s (r - s))))
    (fun s hs => by
      have hgt : Bg < (s - k).natAbs := by omega
      rw [sphereCoeff_eq_zero_of_gt g hgt, polyMul_zero, polyZero_mul, polyZero_mul])
    (fun s hs => by
      rw [sphereCoeff_eq_zero_of_gt g hs, polyMul_zero, polyZero_mul, polyZero_mul])]
  refine sumPolyRange_congr Bg ?_
  intro l _
  have h1 : k + l - k = l := by omega
  have h2 : r - (k + l) = r - k - l := by omega
  have h3 : casExp k l + casExp (k + l) (r - k - l) = casExp k (r - k) + casExp l (r - k - l) := by
    have := casExp_assoc k l (r - k - l)
    have hsum : l + (r - k - l) = r - k := by omega
    rw [hsum] at this
    exact this
  rw [h1, h2, h3, polyPow_add]
  calc polyMul (polyMul (polyMul (sphereCoeff f k) (sphereCoeff g l)) (sphereCoeff h (r - k - l)))
        (polyMul (polyPow polyCas (casExp k (r - k))) (polyPow polyCas (casExp l (r - k - l))))
      = polyMul (polyMul (sphereCoeff f k) (polyMul (sphereCoeff g l) (sphereCoeff h (r - k - l))))
          (polyMul (polyPow polyCas (casExp l (r - k - l))) (polyPow polyCas (casExp k (r - k)))) := by
          rw [polyMul_assoc (sphereCoeff f k), polyMul_comm (polyPow polyCas (casExp k (r - k)))]
    _ = polyMul (polyMul (sphereCoeff f k) (polyMul (polyMul (sphereCoeff g l) (sphereCoeff h (r - k - l)))
          (polyPow polyCas (casExp l (r - k - l))))) (polyPow polyCas (casExp k (r - k))) := by
          rw [← polyMul_assoc, polyMul_assoc (sphereCoeff f k)]

private theorem sphereOps_isQAlg : IsQAlg sphereOps where
  add_assoc f g h := sphereElem_ext fun k => by dsimp only [sphereOps]; simp only [sphereCoeff_add, polyAdd_assoc]
  add_comm f g := sphereElem_ext fun k => by dsimp only [sphereOps]; simp only [sphereCoeff_add, polyAdd_comm]
  zero_add f := sphereElem_ext fun k => by dsimp only [sphereOps]; simp only [sphereCoeff_add, sphereCoeff_zero, polyZero_add]
  add_neg f := sphereElem_ext fun k => by dsimp only [sphereOps]; simp only [sphereCoeff_add, sphereCoeff_neg, sphereCoeff_zero, polyAdd_neg]
  mul_assoc := sphereMul_assoc
  one_mul f := by
    dsimp only [sphereOps]
    apply sphereElem_ext; intro r
    rw [sphereCoeff_mul]
    rw [sumPolyRange_single (sphereBound sphereOne) 0 (by omega) _
      (fun k hk => by rw [sphereCoeff_one, if_neg hk, polyZero_mul, polyZero_mul])]
    simp [sphereCoeff_one, casExp_zero_left, polyPow, polyOne_mul, polyMul_one]
  mul_one f := by
    dsimp only [sphereOps]
    rw [sphereMul_comm]
    apply sphereElem_ext; intro r
    rw [sphereCoeff_mul]
    rw [sumPolyRange_single (sphereBound sphereOne) 0 (by omega) _
      (fun k hk => by rw [sphereCoeff_one, if_neg hk, polyZero_mul, polyZero_mul])]
    simp [sphereCoeff_one, casExp_zero_left, polyPow, polyOne_mul, polyMul_one]
  left_distrib f g h := by
    dsimp only [sphereOps]
    apply sphereElem_ext; intro r
    simp only [sphereCoeff_add, sphereCoeff_mul, polyLeft_distrib, polyRight_distrib, sumPolyRange_add]
  right_distrib f g h := by
    dsimp only [sphereOps]
    rw [sphereMul_comm, sphereMul_comm f h, sphereMul_comm g h]
    apply sphereElem_ext; intro r
    simp only [sphereCoeff_add, sphereCoeff_mul, polyLeft_distrib, polyRight_distrib, sumPolyRange_add]
  smul_add r f g := sphereElem_ext fun k => by dsimp only [sphereOps]; simp only [sphereCoeff_smul, sphereCoeff_add, polySmul_add]
  add_smul r s f := sphereElem_ext fun k => by dsimp only [sphereOps]; simp only [sphereCoeff_smul, sphereCoeff_add, polyAdd_smul]
  mul_smul r s f := sphereElem_ext fun k => by dsimp only [sphereOps]; simp only [sphereCoeff_smul, polyMul_smul]
  one_smul f := sphereElem_ext fun k => by dsimp only [sphereOps]; simp only [sphereCoeff_smul, polyOne_smul]
  smul_mul_left r f g := by
    dsimp only [sphereOps]
    apply sphereElem_ext; intro k
    rw [sphereCoeff_mul, sphereCoeff_smul, sphereCoeff_mul]
    have hB : sphereBound (sphereSmul r f) ≤ sphereBound f := sphereBound_sphereOfFn_le (sphereBound f) _
    rw [← sumPolyRange_extend (sphereBound (sphereSmul r f)) (sphereBound f) hB _
      (fun j hj => by rw [sphereCoeff_eq_zero_of_gt (sphereSmul r f) hj, polyZero_mul, polyZero_mul])]
    rw [← sumPolyRange_smul]
    refine sumPolyRange_congr (sphereBound f) ?_
    intro j _
    rw [sphereCoeff_smul, polySmul_mul_left, polySmul_mul_left]
  smul_mul_right r f g := by
    dsimp only [sphereOps]
    rw [sphereMul_comm, sphereMul_comm f g]
    apply sphereElem_ext; intro k
    rw [sphereCoeff_mul, sphereCoeff_smul, sphereCoeff_mul]
    have hB : sphereBound (sphereSmul r g) ≤ sphereBound g := sphereBound_sphereOfFn_le (sphereBound g) _
    rw [← sumPolyRange_extend (sphereBound (sphereSmul r g)) (sphereBound g) hB _
      (fun j hj => by rw [sphereCoeff_eq_zero_of_gt (sphereSmul r g) hj, polyZero_mul, polyZero_mul])]
    rw [← sumPolyRange_smul]
    refine sumPolyRange_congr (sphereBound g) ?_
    intro j _
    rw [sphereCoeff_smul, polySmul_mul_left, polySmul_mul_left]

/-! ### Section 7: Poisson Bracket Properties & Sphere Cyclic 2-Cocycle -/

private theorem poissonSign_pos {k : Int} (hk : k > 0) (l : Int) :
    poissonSign k l = if l < 0 then (k : Rat) * (-(l : Rat)) else 0 := by
  unfold poissonSign
  have hkpos : decide (k > 0) = true := decide_eq_true hk
  have hkneg : decide (k < 0) = false := decide_eq_false (by omega)
  rw [hkpos, hkneg, Bool.true_and, Bool.false_and]
  simp only [Bool.false_eq_true, ↓reduceIte]
  if hl : l < 0 then
    have hdl : decide (l < 0) = true := decide_eq_true hl
    rw [hdl, if_pos rfl, if_pos hl, ← rat_intCast_neg, ← Rat.intCast_mul]
    congr 1; rw [Int.neg_mul, Int.mul_neg]
  else
    have hdl : decide (l < 0) = false := decide_eq_false hl
    rw [hdl, if_neg (by decide), if_neg hl]

private theorem poissonSign_neg {k : Int} (hk : k < 0) (l : Int) :
    poissonSign k l = if l > 0 then (k : Rat) * (l : Rat) else 0 := by
  unfold poissonSign
  have hkpos : decide (k > 0) = false := decide_eq_false (by omega)
  have hkneg : decide (k < 0) = true := decide_eq_true hk
  rw [hkpos, hkneg, Bool.false_and, Bool.true_and]
  simp only [Bool.false_eq_true, ↓reduceIte]
  if hl : l > 0 then
    have hdl : decide (l > 0) = true := decide_eq_true hl
    rw [hdl, if_pos rfl, if_pos hl, ← Rat.intCast_mul]
  else
    have hdl : decide (l > 0) = false := decide_eq_false hl
    rw [hdl, if_neg (by decide), if_neg hl]

private theorem poissonSign_zero (l : Int) : poissonSign 0 l = 0 := by
  unfold poissonSign
  simp

private theorem poissonSign_skew (k l : Int) : poissonSign l k = -poissonSign k l := by
  if hk1 : k > 0 then
    rw [poissonSign_pos hk1]
    if hl1 : l < 0 then
      rw [if_pos hl1, poissonSign_neg hl1, if_pos hk1, Rat.mul_neg, rat_neg_neg, Rat.mul_comm]
    else if hl2 : l > 0 then
      rw [if_neg hl1, poissonSign_pos hl2, if_neg (by omega : ¬ (k < 0)), rat_neg_zero]
    else
      have hl0 : l = 0 := by omega
      subst hl0
      rw [if_neg hl1, poissonSign_zero, rat_neg_zero]
  else if hk2 : k < 0 then
    rw [poissonSign_neg hk2]
    if hl1 : l > 0 then
      rw [if_pos hl1, poissonSign_pos hl1, if_pos hk2, Rat.mul_neg, Rat.mul_comm]
    else if hl2 : l < 0 then
      rw [if_neg hl1, poissonSign_neg hl2, if_neg (by omega : ¬ (k > 0)), rat_neg_zero]
    else
      have hl0 : l = 0 := by omega
      subst hl0
      rw [if_neg hl1, poissonSign_zero, rat_neg_zero]
  else
    have hk0 : k = 0 := by omega
    subst hk0
    rw [poissonSign_zero, rat_neg_zero]
    if hl1 : l > 0 then
      rw [poissonSign_pos hl1, if_neg (by omega : ¬ ((0 : Int) < 0))]
    else if hl2 : l < 0 then
      rw [poissonSign_neg hl2, if_neg (by omega : ¬ ((0 : Int) > 0))]
    else
      have hl0 : l = 0 := by omega
      subst hl0; exact poissonSign_zero 0

private theorem poissonSign_zero_of_casExp_zero (k l : Int) (h : casExp k l = 0) :
    poissonSign k l = 0 := by
  unfold casExp at h
  if hk1 : k > 0 then
    rw [poissonSign_pos hk1, if_neg (by omega)]
  else if hk2 : k < 0 then
    rw [poissonSign_neg hk2, if_neg (by omega)]
  else
    have hk0 : k = 0 := by omega
    subst hk0; exact poissonSign_zero l

private theorem poissonSign_leibniz_arith (k l m : Int) :
    (k : Rat) * (((casExp l m : Nat) : Int) : Rat) + poissonSign k (l + m) =
      poissonSign k l + poissonSign k m := by
  if hk1 : k > 0 then
    rw [poissonSign_pos hk1, poissonSign_pos hk1, poissonSign_pos hk1]
    have hneg_part : ∀ x : Int, (if x < 0 then (k : Rat) * -(x : Rat) else 0) =
        (k : Rat) * ((if x < 0 then -x else 0 : Int) : Rat) := by
      intro x
      if hx : x < 0 then
        simp [hx]
      else
        simp [hx, Rat.mul_zero]
    rw [hneg_part (l + m), hneg_part l, hneg_part m, ← Rat.mul_add, ← Rat.mul_add]
    congr 1
    rw [← rat_intCast_add, ← rat_intCast_add]
    congr 1
    unfold casExp; omega
  else if hk2 : k < 0 then
    rw [poissonSign_neg hk2, poissonSign_neg hk2, poissonSign_neg hk2]
    have hpos_part : ∀ x : Int, (if x > 0 then (k : Rat) * (x : Rat) else 0) =
        (k : Rat) * ((if x > 0 then x else 0 : Int) : Rat) := by
      intro x
      if hx : x > 0 then
        simp [hx]
      else
        simp [hx, Rat.mul_zero]
    rw [hpos_part (l + m), hpos_part l, hpos_part m, ← Rat.mul_add, ← Rat.mul_add]
    congr 1
    rw [← rat_intCast_add, ← rat_intCast_add]
    congr 1
    unfold casExp; omega
  else
    have hk0 : k = 0 := by omega
    subst hk0
    rw [poissonSign_zero, poissonSign_zero, poissonSign_zero,
      show ((0 : Int) : Rat) = 0 from rfl, Rat.zero_mul, Rat.add_zero]

private theorem spherePoissonTerm_zero_left (q : QPoly) (k l : Int) :
    spherePoissonTerm polyZero q k l = polyZero := by
  unfold spherePoissonTerm; dsimp only
  simp only [polyDeriv_zero, polyZero_mul, polySmul_zero, polyNeg_zero, polyAdd_zero]
  split_ifs <;> simp [polyAdd_zero]

private theorem spherePoissonTerm_zero_right (p : QPoly) (k l : Int) :
    spherePoissonTerm p polyZero k l = polyZero := by
  unfold spherePoissonTerm; dsimp only
  simp only [polyDeriv_zero, polyMul_zero, polySmul_zero, polyNeg_zero, polyAdd_zero, polyZero_mul]
  split_ifs <;> simp [polyAdd_zero]

private theorem poly_add4 (a b c d : QPoly) :
    polyAdd (polyAdd a b) (polyAdd c d) = polyAdd (polyAdd a c) (polyAdd b d) := by
  rw [polyAdd_assoc, ← polyAdd_assoc b c d, polyAdd_comm b c, polyAdd_assoc c b d, ← polyAdd_assoc]

private theorem spherePoissonTerm_add_left (p₁ p₂ q : QPoly) (k l : Int) :
    spherePoissonTerm (polyAdd p₁ p₂) q k l =
      polyAdd (spherePoissonTerm p₁ q k l) (spherePoissonTerm p₂ q k l) := by
  unfold spherePoissonTerm; dsimp only
  simp only [polyDeriv_add, polyRight_distrib, polySmul_add, polyNeg_add]
  rw [poly_add4 (polyMul (polySmul (l : Rat) (polyMul (polyDeriv p₁) q)) (polyPow polyCas (casExp k l)))]
  split_ifs
  · simp [polyAdd_zero]
  · exact poly_add4 _ _ _ _

private theorem spherePoissonTerm_add_right (p q₁ q₂ : QPoly) (k l : Int) :
    spherePoissonTerm p (polyAdd q₁ q₂) k l =
      polyAdd (spherePoissonTerm p q₁ k l) (spherePoissonTerm p q₂ k l) := by
  unfold spherePoissonTerm; dsimp only
  simp only [polyDeriv_add, polyLeft_distrib, polyRight_distrib, polySmul_add, polyNeg_add]
  rw [poly_add4 (polyMul (polySmul (l : Rat) (polyMul (polyDeriv p) q₁)) (polyPow polyCas (casExp k l)))]
  split_ifs
  · simp [polyAdd_zero]
  · exact poly_add4 _ _ _ _

private theorem spherePoissonTerm_smul_left (r : Rat) (p q : QPoly) (k l : Int) :
    spherePoissonTerm (polySmul r p) q k l = polySmul r (spherePoissonTerm p q k l) := by
  unfold spherePoissonTerm; dsimp only
  rw [polyDeriv_smul, polySmul_mul_left, polySmul_mul_left, polySmul_comm (l : Rat) r,
    polySmul_comm (k : Rat) r, ← polySmul_neg, ← polySmul_add, polySmul_mul_left, polySmul_add]
  congr 1
  split_ifs
  · exact (polySmul_zero r).symm
  · rw [polySmul_mul_left, polySmul_mul_left, polySmul_comm (poissonSign k l) r]

private theorem spherePoissonTerm_smul_right (r : Rat) (p q : QPoly) (k l : Int) :
    spherePoissonTerm p (polySmul r q) k l = polySmul r (spherePoissonTerm p q k l) := by
  unfold spherePoissonTerm; dsimp only
  rw [polyDeriv_smul, polySmul_mul_right, polySmul_mul_right, polySmul_comm (l : Rat) r,
    polySmul_comm (k : Rat) r, ← polySmul_neg, ← polySmul_add, polySmul_mul_left, polySmul_add]
  congr 1
  split_ifs
  · exact (polySmul_zero r).symm
  · rw [polySmul_mul_right, polySmul_mul_left, polySmul_comm (poissonSign k l) r]

private theorem spherePoissonTerm_skew (p q : QPoly) (k l : Int) :
    spherePoissonTerm q p l k = polyNeg (spherePoissonTerm p q k l) := by
  unfold spherePoissonTerm; dsimp only
  rw [casExp_comm l k, poissonSign_skew k l, polyMul_comm q p,
    polyMul_comm (polyDeriv q) p, polyMul_comm q (polyDeriv p), polyNeg_add]
  congr 1
  · rw [← polyNeg_mul, polyNeg_add, polyNeg_neg, polyAdd_comm]
  · split_ifs
    · exact polyNeg_zero.symm
    · rw [polyNeg_smul]

private theorem poly_mul5_rearr1 (p q r a b c : QPoly) :
    polyMul (polyMul q (polyMul (polyMul p r) (polyMul a c))) b =
    polyMul (polyMul (polyMul p q) r) (polyMul (polyMul a b) c) := by
  calc polyMul (polyMul q (polyMul (polyMul p r) (polyMul a c))) b
      = polyMul (polyMul (polyMul q (polyMul p r)) (polyMul a c)) b := by
          rw [← polyMul_assoc q]
    _ = polyMul (polyMul (polyMul (polyMul p q) r) (polyMul a c)) b := by
          rw [← polyMul_assoc q p r, polyMul_comm q p]
    _ = polyMul (polyMul (polyMul p q) r) (polyMul (polyMul a c) b) := polyMul_assoc _ _ _
    _ = polyMul (polyMul (polyMul p q) r) (polyMul (polyMul a b) c) := by
          rw [polyMul_assoc a c b, polyMul_comm c b, ← polyMul_assoc a b c]

private theorem poly_mul5_rearr2 (p q r a b c : QPoly) :
    polyMul (polyMul (polyMul (polyMul p q) (polyMul a c)) r) b =
    polyMul (polyMul (polyMul p q) r) (polyMul (polyMul a b) c) := by
  calc polyMul (polyMul (polyMul (polyMul p q) (polyMul a c)) r) b
      = polyMul (polyMul (polyMul p q) (polyMul (polyMul a c) r)) b := by
          rw [polyMul_assoc (polyMul p q)]
    _ = polyMul (polyMul (polyMul p q) (polyMul r (polyMul a c))) b := by
          rw [polyMul_comm (polyMul a c) r]
    _ = polyMul (polyMul (polyMul (polyMul p q) r) (polyMul a c)) b := by
          rw [← polyMul_assoc (polyMul p q) r]
    _ = polyMul (polyMul (polyMul p q) r) (polyMul (polyMul a c) b) := polyMul_assoc _ _ _
    _ = polyMul (polyMul (polyMul p q) r) (polyMul (polyMul a b) c) := by
          rw [polyMul_assoc a c b, polyMul_comm c b, ← polyMul_assoc a b c]

private theorem spherePoissonTerm_leibniz (p q r : QPoly) (k l m : Int) :
    spherePoissonTerm p (polyMul (polyMul q r) (polyPow polyCas (casExp l m))) k (l + m) =
    polyAdd
      (polyMul (polyMul q (spherePoissonTerm p r k m)) (polyPow polyCas (casExp l (k + m))))
      (polyMul (polyMul (spherePoissonTerm p q k l) r) (polyPow polyCas (casExp (k + l) m))) := by
  let M := casExp k (l + m) + casExp l m
  have hM1 : casExp k m + casExp l (k + m) = M := by
    dsimp only [M]; unfold casExp; omega
  have hM2 : casExp k l + casExp (k + l) m = M := casExp_assoc k l m
  let S_term (c : Rat) : QPoly :=
    if M = 0 then polyZero
    else polySmul c (polyMul (polyMul (polyMul p q) r) (polyMul (polyPow polyCas (M - 1)) polyTwoUMinus1))
  have hSadd : ∀ c₁ c₂, polyAdd (S_term c₁) (S_term c₂) = S_term (c₁ + c₂) := by
    intro c₁ c₂
    dsimp only [S_term]
    split_ifs
    · exact polyAdd_zero polyZero
    · exact (polyAdd_smul _ _ _).symm
  let tL := polyMul (polySmul (l : Rat) (polyMul (polyMul (polyDeriv p) q) r)) (polyPow polyCas M)
  let tM := polyMul (polySmul (m : Rat) (polyMul (polyMul (polyDeriv p) q) r)) (polyPow polyCas M)
  let tKq := polyMul (polyNeg (polySmul (k : Rat) (polyMul (polyMul p (polyDeriv q)) r))) (polyPow polyCas M)
  let tKr := polyMul (polyNeg (polySmul (k : Rat) (polyMul (polyMul p q) (polyDeriv r)))) (polyPow polyCas M)
  let D_all := polyAdd (polyAdd tL tM) (polyAdd tKq tKr)
  -- Step 1: LHS = polyAdd D_all (S_term ((k : Rat) * casExp l m + poissonSign k (l + m)))
  have hLHS : spherePoissonTerm p (polyMul (polyMul q r) (polyPow polyCas (casExp l m))) k (l + m) =
      polyAdd D_all (S_term ((k : Rat) * (((casExp l m : Nat) : Int) : Rat) + poissonSign k (l + m))) := by
    unfold spherePoissonTerm; dsimp only
    have hd : polyDeriv (polyMul (polyMul q r) (polyPow polyCas (casExp l m))) =
        polyAdd
          (polyMul (polyAdd (polyMul (polyDeriv q) r) (polyMul q (polyDeriv r))) (polyPow polyCas (casExp l m)))
          (if casExp l m = 0 then polyZero
           else polyNeg (polySmul (((casExp l m : Nat) : Int) : Rat)
             (polyMul (polyMul q r) (polyMul (polyPow polyCas (casExp l m - 1)) polyTwoUMinus1)))) := by
      rw [polyDeriv_mul, polyDeriv_mul]
      refine congrArg (polyAdd _) ?_
      cases hlm : casExp l m with
      | zero => simp only [↓reduceIte, polyPow, polyDeriv_one, polyMul_zero]
      | succ j =>
          simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          rw [polyDeriv_pow_cas j, polyMul_neg, polySmul_mul_right]
    rw [hd, rat_intCast_add l m, polyAdd_smul, polyLeft_distrib p, polySmul_add, polyNeg_add,
      polyRight_distrib, polyRight_distrib, polyRight_distrib]
    have h1 : polyMul (polySmul (l : Rat) (polyMul (polyDeriv p)
        (polyMul (polyMul q r) (polyPow polyCas (casExp l m))))) (polyPow polyCas (casExp k (l + m))) = tL := by
      dsimp only [tL]
      rw [polySmul_mul_left, polySmul_mul_left, ← polyMul_assoc (polyDeriv p),
        ← polyMul_assoc (polyDeriv p), polyMul_assoc (polyMul (polyMul (polyDeriv p) q) r),
        ← polyPow_add, Nat.add_comm (casExp l m)]
    have h2 : polyMul (polySmul (m : Rat) (polyMul (polyDeriv p)
        (polyMul (polyMul q r) (polyPow polyCas (casExp l m))))) (polyPow polyCas (casExp k (l + m))) = tM := by
      dsimp only [tM]
      rw [polySmul_mul_left, polySmul_mul_left, ← polyMul_assoc (polyDeriv p),
        ← polyMul_assoc (polyDeriv p), polyMul_assoc (polyMul (polyMul (polyDeriv p) q) r),
        ← polyPow_add, Nat.add_comm (casExp l m)]
    have h3 : polyMul (polyNeg (polySmul (k : Rat) (polyMul p
        (polyMul (polyAdd (polyMul (polyDeriv q) r) (polyMul q (polyDeriv r)))
          (polyPow polyCas (casExp l m)))))) (polyPow polyCas (casExp k (l + m))) =
        polyAdd tKq tKr := by
      dsimp only [tKq, tKr]
      rw [polyRight_distrib, polyLeft_distrib, polySmul_add, polyNeg_add, polyRight_distrib]
      have hMcomm : casExp l m + casExp k (l + m) = M := Nat.add_comm _ _
      refine congrArg₂ polyAdd ?_ ?_
      · rw [polyNeg_mul, polyNeg_mul, polySmul_mul_left, polySmul_mul_left]
        refine congrArg polyNeg (congrArg (polySmul (k : Rat)) ?_)
        rw [← polyMul_assoc p, ← polyMul_assoc p, polyMul_assoc (polyMul (polyMul p (polyDeriv q)) r),
          ← polyPow_add, hMcomm]
      · rw [polyNeg_mul, polyNeg_mul, polySmul_mul_left, polySmul_mul_left]
        refine congrArg polyNeg (congrArg (polySmul (k : Rat)) ?_)
        rw [← polyMul_assoc p, ← polyMul_assoc p, polyMul_assoc (polyMul (polyMul p q) (polyDeriv r)),
          ← polyPow_add, hMcomm]
    have h4 : polyMul (polyNeg (polySmul (k : Rat) (polyMul p
        (if casExp l m = 0 then polyZero
         else polyNeg (polySmul (((casExp l m : Nat) : Int) : Rat)
           (polyMul (polyMul q r) (polyMul (polyPow polyCas (casExp l m - 1)) polyTwoUMinus1)))))))
        (polyPow polyCas (casExp k (l + m))) =
        S_term ((k : Rat) * (((casExp l m : Nat) : Int) : Rat)) := by
      dsimp only [S_term]
      cases hlm : casExp l m with
      | zero =>
          simp only [↓reduceIte, polyMul_zero, polySmul_zero, polyNeg_zero, polyZero_mul]
          split_ifs
          · rfl
          · rw [show (((0 : Nat) : Int) : Rat) = 0 from rfl, Rat.mul_zero, polyZero_smul]
      | succ j =>
          have hMne : M ≠ 0 := by dsimp only [M]; omega
          simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, hMne]
          have hsub : M - 1 = j + casExp k (l + m) := by dsimp only [M]; omega
          rw [polyMul_neg, polySmul_mul_right, polySmul_neg, polyNeg_neg, ← polyMul_smul,
            polySmul_mul_left, hsub, polyPow_add]
          refine congrArg (polySmul _) ?_
          calc polyMul (polyMul p (polyMul (polyMul q r) (polyMul (polyPow polyCas j) polyTwoUMinus1)))
                (polyPow polyCas (casExp k (l + m)))
              = polyMul (polyMul (polyMul (polyMul p q) r) (polyMul (polyPow polyCas j) polyTwoUMinus1))
                (polyPow polyCas (casExp k (l + m))) := by
                  rw [← polyMul_assoc p, ← polyMul_assoc p]
            _ = polyMul (polyMul (polyMul p q) r)
                (polyMul (polyMul (polyPow polyCas j) polyTwoUMinus1) (polyPow polyCas (casExp k (l + m)))) :=
                  polyMul_assoc _ _ _
            _ = polyMul (polyMul (polyMul p q) r)
                (polyMul (polyMul (polyPow polyCas j) (polyPow polyCas (casExp k (l + m)))) polyTwoUMinus1) := by
                  rw [polyMul_assoc (polyPow polyCas j), polyMul_comm polyTwoUMinus1,
                    ← polyMul_assoc (polyPow polyCas j)]
    have h5 : (if casExp k (l + m) = 0 then polyZero
       else polySmul (poissonSign k (l + m))
         (polyMul (polyMul p (polyMul (polyMul q r) (polyPow polyCas (casExp l m))))
           (polyMul (polyPow polyCas (casExp k (l + m) - 1)) polyTwoUMinus1))) =
        S_term (poissonSign k (l + m)) := by
      dsimp only [S_term]
      cases hklm : casExp k (l + m) with
      | zero =>
          simp only [↓reduceIte]
          split_ifs
          · rfl
          · rw [poissonSign_zero_of_casExp_zero k (l + m) hklm, polyZero_smul]
      | succ j =>
          have hMne : M ≠ 0 := by dsimp only [M]; omega
          simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, hMne]
          have hsub : M - 1 = casExp l m + j := by dsimp only [M]; omega
          rw [hsub, polyPow_add]
          refine congrArg (polySmul _) ?_
          calc polyMul (polyMul p (polyMul (polyMul q r) (polyPow polyCas (casExp l m))))
                (polyMul (polyPow polyCas j) polyTwoUMinus1)
              = polyMul (polyMul (polyMul (polyMul p q) r) (polyPow polyCas (casExp l m)))
                (polyMul (polyPow polyCas j) polyTwoUMinus1) := by
                  rw [← polyMul_assoc p, ← polyMul_assoc p]
            _ = polyMul (polyMul (polyMul p q) r)
                (polyMul (polyPow polyCas (casExp l m)) (polyMul (polyPow polyCas j) polyTwoUMinus1)) :=
                  polyMul_assoc _ _ _
            _ = polyMul (polyMul (polyMul p q) r)
                (polyMul (polyMul (polyPow polyCas (casExp l m)) (polyPow polyCas j)) polyTwoUMinus1) := by
                  rw [← polyMul_assoc (polyPow polyCas (casExp l m))]
    rw [h1, h2, h3, h4, h5, ← hSadd]
    dsimp only [D_all]
    rw [polyAdd_assoc (polyAdd tL tM), polyAdd_assoc (polyAdd tL tM), polyAdd_assoc (polyAdd tKq tKr)]
  -- Step 2: RHS = polyAdd D_all (S_term (poissonSign k m + poissonSign k l))
  have hRHS : polyAdd
      (polyMul (polyMul q (spherePoissonTerm p r k m)) (polyPow polyCas (casExp l (k + m))))
      (polyMul (polyMul (spherePoissonTerm p q k l) r) (polyPow polyCas (casExp (k + l) m))) =
      polyAdd D_all (S_term (poissonSign k l + poissonSign k m)) := by
    have hR1 : polyMul (polyMul q (spherePoissonTerm p r k m)) (polyPow polyCas (casExp l (k + m))) =
        polyAdd (polyAdd tM tKr) (S_term (poissonSign k m)) := by
      unfold spherePoissonTerm; dsimp only
      rw [polyLeft_distrib q, polyRight_distrib]
      refine congrArg₂ polyAdd ?_ ?_
      · dsimp only [tM, tKr]
        rw [polyRight_distrib, polyLeft_distrib q, polyRight_distrib]
        refine congrArg₂ polyAdd ?_ ?_
        · rw [polySmul_mul_left, polySmul_mul_right, polySmul_mul_left, polySmul_mul_left]
          refine congrArg (polySmul _) ?_
          rw [← polyMul_assoc q, polyMul_assoc (polyMul q _), ← polyPow_add, hM1,
            ← polyMul_assoc q, polyMul_comm q (polyDeriv p)]
        · rw [polyNeg_mul, polyMul_neg, polyNeg_mul, polyNeg_mul,
            polySmul_mul_left, polySmul_mul_right, polySmul_mul_left, polySmul_mul_left]
          refine congrArg polyNeg (congrArg (polySmul _) ?_)
          rw [← polyMul_assoc q, polyMul_assoc (polyMul q _), ← polyPow_add, hM1,
            ← polyMul_assoc q, polyMul_comm q p]
      · dsimp only [S_term]
        cases hkm : casExp k m with
        | zero =>
            simp only [↓reduceIte, polyMul_zero, polyZero_mul]
            split_ifs
            · rfl
            · rw [poissonSign_zero_of_casExp_zero k m hkm, polyZero_smul]
        | succ j =>
            have hMne : M ≠ 0 := by omega
            simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel, hMne]
            have hsub : M - 1 = j + casExp l (k + m) := by omega
            rw [polySmul_mul_right, polySmul_mul_left, hsub, polyPow_add]
            refine congrArg (polySmul _) ?_
            exact poly_mul5_rearr1 p q r (polyPow polyCas j) (polyPow polyCas (casExp l (k + m))) polyTwoUMinus1
    have hR2 : polyMul (polyMul (spherePoissonTerm p q k l) r) (polyPow polyCas (casExp (k + l) m)) =
        polyAdd (polyAdd tL tKq) (S_term (poissonSign k l)) := by
      unfold spherePoissonTerm; dsimp only
      rw [polyRight_distrib _ _ r, polyRight_distrib]
      refine congrArg₂ polyAdd ?_ ?_
      · dsimp only [tL, tKq]
        rw [polyRight_distrib, polyRight_distrib _ _ r, polyRight_distrib]
        refine congrArg₂ polyAdd ?_ ?_
        · rw [polySmul_mul_left, polySmul_mul_left, polySmul_mul_left, polySmul_mul_left]
          refine congrArg (polySmul _) ?_
          rw [polyMul_assoc (polyMul (polyDeriv p) q), polyMul_comm (polyPow polyCas (casExp k l)) r,
            ← polyMul_assoc (polyMul (polyDeriv p) q), polyMul_assoc (polyMul (polyMul (polyDeriv p) q) r),
            ← polyPow_add, hM2]
        · rw [polyNeg_mul, polyNeg_mul, polyNeg_mul, polyNeg_mul,
            polySmul_mul_left, polySmul_mul_left, polySmul_mul_left, polySmul_mul_left]
          refine congrArg polyNeg (congrArg (polySmul _) ?_)
          rw [polyMul_assoc (polyMul p (polyDeriv q)), polyMul_comm (polyPow polyCas (casExp k l)) r,
            ← polyMul_assoc (polyMul p (polyDeriv q)), polyMul_assoc (polyMul (polyMul p (polyDeriv q)) r),
            ← polyPow_add, hM2]
      · dsimp only [S_term]
        cases hkl : casExp k l with
        | zero =>
            simp only [↓reduceIte, polyZero_mul]
            split_ifs
            · rfl
            · rw [poissonSign_zero_of_casExp_zero k l hkl, polyZero_smul]
        | succ j =>
            have hMne : M ≠ 0 := by omega
            simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel, hMne]
            have hsub : M - 1 = j + casExp (k + l) m := by omega
            rw [polySmul_mul_left, polySmul_mul_left, hsub, polyPow_add]
            refine congrArg (polySmul _) ?_
            exact poly_mul5_rearr2 p q r (polyPow polyCas j) (polyPow polyCas (casExp (k + l) m)) polyTwoUMinus1
    rw [hR1, hR2, poly_add4, hSadd, Rat.add_comm (poissonSign k m)]
    refine congrArg (fun x => polyAdd x _) ?_
    dsimp only [D_all]
    rw [poly_add4, polyAdd_comm tM tL, polyAdd_comm tKr tKq]
  rw [hLHS, hRHS, poissonSign_leibniz_arith]

private theorem sphereCoeff_poisson (f g : SphereElem) (r : Int) :
    sphereCoeff (spherePoisson f g) r =
      sumPolyRange (sphereBound f) (fun k =>
        spherePoissonTerm (sphereCoeff f k) (sphereCoeff g (r - k)) k (r - k)) := by
  unfold spherePoisson
  rw [sphereCoeff_sphereOfFn]
  if hr : r.natAbs ≤ sphereBound f + sphereBound g then
    simp [hr]
  else
    simp only [hr, ↓reduceIte]
    symm
    refine sumPolyRange_zero (sphereBound f) ?_
    intro k hk
    have hgt : sphereBound g < (r - k).natAbs := by omega
    rw [sphereCoeff_eq_zero_of_gt g hgt, spherePoissonTerm_zero_right]

private theorem spherePoisson_add_left (f₁ f₂ g : SphereElem) :
    spherePoisson (sphereAdd f₁ f₂) g = sphereAdd (spherePoisson f₁ g) (spherePoisson f₂ g) := by
  apply sphereElem_ext; intro r
  rw [sphereCoeff_poisson, sphereCoeff_add, sphereCoeff_poisson, sphereCoeff_poisson]
  let B := max (sphereBound f₁) (sphereBound f₂)
  have hB12 : sphereBound (sphereAdd f₁ f₂) ≤ B := sphereBound_sphereOfFn_le B _
  rw [← sumPolyRange_extend (sphereBound (sphereAdd f₁ f₂)) B hB12 _
        (fun k hk => by rw [sphereCoeff_eq_zero_of_gt (sphereAdd f₁ f₂) hk, spherePoissonTerm_zero_left]),
      ← sumPolyRange_extend (sphereBound f₁) B (Nat.le_max_left _ _) _
        (fun k hk => by rw [sphereCoeff_eq_zero_of_gt f₁ hk, spherePoissonTerm_zero_left]),
      ← sumPolyRange_extend (sphereBound f₂) B (Nat.le_max_right _ _) _
        (fun k hk => by rw [sphereCoeff_eq_zero_of_gt f₂ hk, spherePoissonTerm_zero_left]),
      ← sumPolyRange_add]
  refine sumPolyRange_congr B ?_
  intro k _
  rw [sphereCoeff_add, spherePoissonTerm_add_left]

private theorem spherePoisson_add_right (f g₁ g₂ : SphereElem) :
    spherePoisson f (sphereAdd g₁ g₂) = sphereAdd (spherePoisson f g₁) (spherePoisson f g₂) := by
  apply sphereElem_ext; intro r
  simp only [sphereCoeff_poisson, sphereCoeff_add, spherePoissonTerm_add_right, sumPolyRange_add]

private theorem spherePoisson_smul_left (c : Rat) (f g : SphereElem) :
    spherePoisson (sphereSmul c f) g = sphereSmul c (spherePoisson f g) := by
  apply sphereElem_ext; intro r
  rw [sphereCoeff_poisson, sphereCoeff_smul, sphereCoeff_poisson]
  have hB : sphereBound (sphereSmul c f) ≤ sphereBound f := sphereBound_sphereOfFn_le (sphereBound f) _
  rw [← sumPolyRange_extend (sphereBound (sphereSmul c f)) (sphereBound f) hB _
    (fun k hk => by rw [sphereCoeff_eq_zero_of_gt (sphereSmul c f) hk, spherePoissonTerm_zero_left]),
    ← sumPolyRange_smul]
  refine sumPolyRange_congr (sphereBound f) ?_
  intro k _
  rw [sphereCoeff_smul, spherePoissonTerm_smul_left]

private theorem spherePoisson_smul_right (c : Rat) (f g : SphereElem) :
    spherePoisson f (sphereSmul c g) = sphereSmul c (spherePoisson f g) := by
  apply sphereElem_ext; intro r
  rw [sphereCoeff_poisson, sphereCoeff_smul, sphereCoeff_poisson, ← sumPolyRange_smul]
  refine sumPolyRange_congr (sphereBound f) ?_
  intro k _
  rw [sphereCoeff_smul, spherePoissonTerm_smul_right]

private theorem spherePoisson_skew (f g : SphereElem) :
    spherePoisson g f = sphereNeg (spherePoisson f g) := by
  apply sphereElem_ext; intro r
  rw [sphereCoeff_poisson, sphereCoeff_neg, sphereCoeff_poisson, ← sumPolyRange_neg]
  rw [sumPolyRange_shift (sphereBound g) (sphereBound f) r
    (fun l => spherePoissonTerm (sphereCoeff g l) (sphereCoeff f (r - l)) l (r - l))
    (fun l hl => by rw [sphereCoeff_eq_zero_of_gt g hl, spherePoissonTerm_zero_left])
    (fun l hl => by rw [sphereCoeff_eq_zero_of_gt f hl, spherePoissonTerm_zero_right])]
  refine sumPolyRange_congr (sphereBound f) ?_
  intro k _
  have hsub : r - (r - k) = k := by omega
  rw [hsub, spherePoissonTerm_skew]

private theorem spherePoisson_leibniz (f g h : SphereElem) :
    spherePoisson f (sphereMul g h) =
      sphereAdd (sphereMul g (spherePoisson f h)) (sphereMul (spherePoisson f g) h) := by
  apply sphereElem_ext; intro r
  rw [sphereCoeff_poisson, sphereCoeff_add, sphereCoeff_mul, sphereCoeff_mul]
  let Bf := sphereBound f
  let Bg := sphereBound g
  -- Expand LHS
  have hL : sumPolyRange Bf (fun k =>
      spherePoissonTerm (sphereCoeff f k) (sphereCoeff (sphereMul g h) (r - k)) k (r - k)) =
      sumPolyRange Bf (fun k => sumPolyRange Bg (fun l =>
        spherePoissonTerm (sphereCoeff f k)
          (polyMul (polyMul (sphereCoeff g l) (sphereCoeff h (r - k - l)))
            (polyPow polyCas (casExp l (r - k - l)))) k (l + (r - k - l)))) := by
    refine sumPolyRange_congr Bf ?_
    intro k _
    rw [sphereCoeff_mul]
    have hlin : ∀ (B' : Nat) (F : Int → QPoly) (k₁ k₂ : Int) (p : QPoly),
        spherePoissonTerm p (sumPolyRange B' F) k₁ k₂ =
        sumPolyRange B' (fun l => spherePoissonTerm p (F l) k₁ k₂) := by
      intro B' F k₁ k₂ p
      unfold sumPolyRange
      generalize 2 * B' = idx
      induction idx with
      | zero => rfl
      | succ n ih => simp only [sumPolyRange.go, spherePoissonTerm_add_right, ih]
    rw [hlin]
    refine sumPolyRange_congr Bg ?_
    intro l _
    have hsum : l + (r - k - l) = r - k := by omega
    rw [hsum]
  rw [hL]
  have hsplit : sumPolyRange Bf (fun k => sumPolyRange Bg (fun l =>
      spherePoissonTerm (sphereCoeff f k)
        (polyMul (polyMul (sphereCoeff g l) (sphereCoeff h (r - k - l)))
          (polyPow polyCas (casExp l (r - k - l)))) k (l + (r - k - l)))) =
      polyAdd
        (sumPolyRange Bf (fun k => sumPolyRange Bg (fun l =>
          polyMul (polyMul (sphereCoeff g l)
            (spherePoissonTerm (sphereCoeff f k) (sphereCoeff h (r - k - l)) k (r - k - l)))
            (polyPow polyCas (casExp l (k + (r - k - l)))))))
        (sumPolyRange Bf (fun k => sumPolyRange Bg (fun l =>
          polyMul (polyMul (spherePoissonTerm (sphereCoeff f k) (sphereCoeff g l) k l)
            (sphereCoeff h (r - k - l)))
            (polyPow polyCas (casExp (k + l) (r - k - l)))))) := by
    rw [← sumPolyRange_add]
    refine sumPolyRange_congr Bf ?_
    intro k _
    rw [← sumPolyRange_add]
    refine sumPolyRange_congr Bg ?_
    intro l _
    exact spherePoissonTerm_leibniz _ _ _ _ _ _
  rw [hsplit]
  congr 1
  · -- Term 1: g * {f, h}
    rw [sumPolyRange_swap]
    refine sumPolyRange_congr Bg ?_
    intro l _
    rw [sphereCoeff_poisson, ← sumPolyRange_mul_left, ← sumPolyRange_mul_right]
    refine sumPolyRange_congr Bf ?_
    intro k _
    have h1 : r - l - k = r - k - l := by omega
    have h2 : k + (r - k - l) = r - l := by omega
    rw [h1, h2]
  · -- Term 2: {f, g} * h
    have hBfg : sphereBound (spherePoisson f g) ≤ Bf + Bg := sphereBound_sphereOfFn_le (Bf + Bg) _
    rw [← sumPolyRange_extend (sphereBound (spherePoisson f g)) (Bf + Bg) hBfg _
      (fun s hs => by rw [sphereCoeff_eq_zero_of_gt (spherePoisson f g) hs, polyZero_mul, polyZero_mul])]
    have hR : sumPolyRange (Bf + Bg) (fun s =>
        polyMul (polyMul (sphereCoeff (spherePoisson f g) s) (sphereCoeff h (r - s)))
          (polyPow polyCas (casExp s (r - s)))) =
        sumPolyRange Bf (fun k => sumPolyRange (Bf + Bg) (fun s =>
          polyMul (polyMul (spherePoissonTerm (sphereCoeff f k) (sphereCoeff g (s - k)) k (s - k))
            (sphereCoeff h (r - s))) (polyPow polyCas (casExp s (r - s))))) := by
      rw [sumPolyRange_swap]
      refine sumPolyRange_congr (Bf + Bg) ?_
      intro s _
      rw [sphereCoeff_poisson, ← sumPolyRange_mul_right, ← sumPolyRange_mul_right]
    rw [hR]
    refine sumPolyRange_congr Bf ?_
    intro k hk
    rw [sumPolyRange_shift_add (Bf + Bg) Bg k
      (fun s => polyMul (polyMul (spherePoissonTerm (sphereCoeff f k) (sphereCoeff g (s - k)) k (s - k))
        (sphereCoeff h (r - s))) (polyPow polyCas (casExp s (r - s))))
      (fun s hs => by
        have hgt : Bg < (s - k).natAbs := by omega
        rw [sphereCoeff_eq_zero_of_gt g hgt, spherePoissonTerm_zero_right, polyZero_mul, polyZero_mul])
      (fun s hs => by
        rw [sphereCoeff_eq_zero_of_gt g hs, spherePoissonTerm_zero_right, polyZero_mul, polyZero_mul])]
    refine sumPolyRange_congr Bg ?_
    intro l _
    have h1 : k + l - k = l := by omega
    have h2 : r - (k + l) = r - k - l := by omega
    rw [h1, h2]

private theorem polyInt01_poissonTerm_diag (p q : QPoly) (k : Int) :
    polyInt01 (spherePoissonTerm p q k (-k)) = 0 := by
  unfold spherePoissonTerm; dsimp only
  have hcas : casExp k (-k) = k.natAbs := by
    unfold casExp; omega
  rw [hcas]
  if hk0 : k = 0 then
    subst hk0
    simp [polyZero_smul, polyNeg_zero, polyAdd_zero, polyZero_mul, polyInt01_zero]
  else
    have hne : k.natAbs ≠ 0 := by omega
    have hpred : k.natAbs = (k.natAbs - 1) + 1 := by omega
    rw [if_neg hne]
    -- Show the whole polynomial is a scalar multiple of polyDeriv (polyMul (polyMul p q) (polyPow polyCas k.natAbs))!
    have hpow : polyPow polyCas k.natAbs = polyMul (polyPow polyCas (k.natAbs - 1)) polyCas := by
      conv => lhs; rw [hpred]
      rw [polyPow, polyMul_comm]
    have hd : polyDeriv (polyMul (polyMul p q) (polyPow polyCas k.natAbs)) =
        polyAdd
          (polyMul (polyAdd (polyMul (polyDeriv p) q) (polyMul p (polyDeriv q))) (polyPow polyCas k.natAbs))
          (polyNeg (polySmul ((k.natAbs : Int) : Rat)
            (polyMul (polyMul p q) (polyMul (polyPow polyCas (k.natAbs - 1)) polyTwoUMinus1)))) := by
      rw [polyDeriv_mul, polyDeriv_mul]
      refine congrArg (polyAdd _) ?_
      conv => lhs; arg 2; arg 1; rw [hpred]
      rw [polyDeriv_pow_cas (k.natAbs - 1), polyMul_neg, polySmul_mul_right, ← hpred]
    have hps : poissonSign k (-k) = (k : Rat) * ((k.natAbs : Int) : Rat) := by
      if hkpos : k > 0 then
        rw [poissonSign_pos hkpos (-k), if_pos (by omega : -k < 0), rat_intCast_neg, rat_neg_neg]
        congr 1; congr 1; omega
      else
        have hkneg : k < 0 := by omega
        rw [poissonSign_neg hkneg (-k), if_pos (by omega : -k > 0)]
        congr 1; congr 1; omega
    have hform : polyAdd
        (polyMul (polyAdd (polySmul ((-k : Int) : Rat) (polyMul (polyDeriv p) q))
          (polyNeg (polySmul (k : Rat) (polyMul p (polyDeriv q))))) (polyPow polyCas k.natAbs))
        (polySmul (poissonSign k (-k))
          (polyMul (polyMul p q) (polyMul (polyPow polyCas (k.natAbs - 1)) polyTwoUMinus1))) =
        polySmul (-(k : Rat)) (polyDeriv (polyMul (polyMul p q) (polyPow polyCas k.natAbs))) := by
      rw [hd, polySmul_add]
      refine congrArg₂ polyAdd ?_ ?_
      · rw [rat_intCast_neg, polyNeg_smul, ← polyNeg_add, polyNeg_mul,
          ← polySmul_add, polySmul_mul_left, polyNeg_smul]
      · rw [hps, polySmul_neg, polyNeg_smul, polyNeg_neg, ← polyMul_smul]
    rw [hform, polyInt01_smul, hpow, ← polyMul_assoc, polyInt01_deriv_mul_cas, Rat.mul_zero]

/-! ### Section 8: Sphere Trace, Cyclic 2-Cocycle, Bott vs Trivial Idempotent & Main Proof -/

private theorem sphereAdd_assoc (f g h : SphereElem) :
    sphereAdd (sphereAdd f g) h = sphereAdd f (sphereAdd g h) := sphereOps_isQAlg.add_assoc f g h

private theorem sphereAdd_comm (f g : SphereElem) :
    sphereAdd f g = sphereAdd g f := sphereOps_isQAlg.add_comm f g

private theorem sphereZero_add (f : SphereElem) :
    sphereAdd sphereZero f = f := sphereOps_isQAlg.zero_add f

private theorem sphereAdd_zero (f : SphereElem) :
    sphereAdd f sphereZero = f := qalg_add_zero sphereOps_isQAlg f

private theorem sphereAdd_neg (f : SphereElem) :
    sphereAdd f (sphereNeg f) = sphereZero := sphereOps_isQAlg.add_neg f

private theorem sphereNeg_add (f g : SphereElem) :
    sphereNeg (sphereAdd f g) = sphereAdd (sphereNeg f) (sphereNeg g) :=
  sphereElem_ext fun k => by simp only [sphereCoeff_neg, sphereCoeff_add, polyNeg_add]

private theorem sphereNeg_neg (f : SphereElem) :
    sphereNeg (sphereNeg f) = f :=
  sphereElem_ext fun k => by simp only [sphereCoeff_neg, polyNeg_neg]

private theorem sphereNeg_zero : sphereNeg sphereZero = sphereZero :=
  sphereElem_ext fun k => by simp only [sphereCoeff_neg, sphereCoeff_zero, polyNeg_zero]

private theorem sphereOne_mul (f : SphereElem) :
    sphereMul sphereOne f = f := sphereOps_isQAlg.one_mul f

private theorem sphereMul_one (f : SphereElem) :
    sphereMul f sphereOne = f := sphereOps_isQAlg.mul_one f

private theorem sphereZero_mul (f : SphereElem) :
    sphereMul sphereZero f = sphereZero := qalg_zero_mul sphereOps_isQAlg f

private theorem sphereMul_zero (f : SphereElem) :
    sphereMul f sphereZero = sphereZero := qalg_mul_zero sphereOps_isQAlg f

private theorem sphereLeft_distrib (f g h : SphereElem) :
    sphereMul f (sphereAdd g h) = sphereAdd (sphereMul f g) (sphereMul f h) :=
  sphereOps_isQAlg.left_distrib f g h

private theorem sphereRight_distrib (f g h : SphereElem) :
    sphereMul (sphereAdd f g) h = sphereAdd (sphereMul f h) (sphereMul g h) :=
  sphereOps_isQAlg.right_distrib f g h

private theorem sphereSmul_mul_left (c : Rat) (f g : SphereElem) :
    sphereMul (sphereSmul c f) g = sphereSmul c (sphereMul f g) :=
  sphereOps_isQAlg.smul_mul_left c f g

private theorem sphereSmul_mul_right (c : Rat) (f g : SphereElem) :
    sphereMul f (sphereSmul c g) = sphereSmul c (sphereMul f g) :=
  sphereOps_isQAlg.smul_mul_right c f g

private theorem sphereNeg_eq_smul (f : SphereElem) : sphereNeg f = sphereSmul (-1) f :=
  sphereElem_ext fun k => by rw [sphereCoeff_neg, sphereCoeff_smul, polyNeg_smul, polyOne_smul]

private theorem sphereNeg_mul (f g : SphereElem) :
    sphereMul (sphereNeg f) g = sphereNeg (sphereMul f g) := by
  rw [sphereNeg_eq_smul f, sphereSmul_mul_left, ← sphereNeg_eq_smul]

private theorem sphereMul_neg (f g : SphereElem) :
    sphereMul f (sphereNeg g) = sphereNeg (sphereMul f g) := by
  rw [sphereMul_comm, sphereNeg_mul, sphereMul_comm]

private theorem polyInt01_neg (p : QPoly) : polyInt01 (polyNeg p) = -polyInt01 p := by
  have h : polyNeg p = polySmul (-1) p := by
    rw [polyNeg_smul, polyOne_smul]
  rw [h, polyInt01_smul, Rat.neg_mul, Rat.one_mul]

private theorem sphereTrace0_add (f g : SphereElem) :
    sphereTrace0 (sphereAdd f g) = sphereTrace0 f + sphereTrace0 g := by
  change polyInt01 (sphereCoeff (sphereAdd f g) 0) = polyInt01 (sphereCoeff f 0) + polyInt01 (sphereCoeff g 0)
  rw [sphereCoeff_add, polyInt01_add]

private theorem sphereTrace0_neg (f : SphereElem) :
    sphereTrace0 (sphereNeg f) = -sphereTrace0 f := by
  change polyInt01 (sphereCoeff (sphereNeg f) 0) = -polyInt01 (sphereCoeff f 0)
  rw [sphereCoeff_neg, polyInt01_neg]

private theorem sphereTrace0_smul (c : Rat) (f : SphereElem) :
    sphereTrace0 (sphereSmul c f) = c * sphereTrace0 f := by
  change polyInt01 (sphereCoeff (sphereSmul c f) 0) = c * polyInt01 (sphereCoeff f 0)
  rw [sphereCoeff_smul, polyInt01_smul]

private theorem sphereTrace0_zero : sphereTrace0 sphereZero = 0 := by
  change polyInt01 (sphereCoeff sphereZero 0) = 0
  rw [sphereCoeff_zero, polyInt01_zero]

private theorem sphereTrace0_one : sphereTrace0 sphereOne = 1 := by
  change polyInt01 (sphereCoeff sphereOne 0) = 1
  rw [sphereCoeff_one, if_pos rfl, polyInt01_one]

private theorem sphereTrace0_poisson_zero (f g : SphereElem) :
    sphereTrace0 (spherePoisson f g) = 0 := by
  change polyInt01 (sphereCoeff (spherePoisson f g) 0) = 0
  rw [sphereCoeff_poisson]
  refine polyInt01_sumPolyRange (sphereBound f) _ ?_
  intro k _
  have hsub : (0 : Int) - k = -k := by omega
  rw [hsub]
  exact polyInt01_poissonTerm_diag (sphereCoeff f k) (sphereCoeff g (-k)) k

private theorem sphereTrace0_isHochschild0 : IsHochschild0Cocycle sphereOps sphereTrace0 := by
  refine ⟨sphereTrace0_add, sphereTrace0_smul, ?_⟩
  intro f g
  change sphereTrace0 (sphereMul f g) - sphereTrace0 (sphereMul g f) = 0
  rw [sphereMul_comm, rat_sub_self]

private theorem sphereCyclic2_isCyclic2 : IsCyclic2Cocycle sphereOps sphereCyclic2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f₁ f₂ g h
    simp only [sphereCyclic2, sphereOps, sphereRight_distrib, sphereTrace0_add]
  · intro c f g h
    simp only [sphereCyclic2, sphereOps, sphereSmul_mul_left, sphereTrace0_smul]
  · intro f g₁ g₂ h
    simp only [sphereCyclic2, sphereOps, spherePoisson_add_left, sphereLeft_distrib, sphereTrace0_add]
  · intro c f g h
    simp only [sphereCyclic2, sphereOps, spherePoisson_smul_left, sphereSmul_mul_right, sphereTrace0_smul]
  · intro f g h₁ h₂
    simp only [sphereCyclic2, sphereOps, spherePoisson_add_right, sphereLeft_distrib, sphereTrace0_add]
  · intro c f g h
    simp only [sphereCyclic2, sphereOps, spherePoisson_smul_right, sphereSmul_mul_right, sphereTrace0_smul]
  · intro f g h
    have h0 := sphereTrace0_poisson_zero g (sphereMul f h)
    rw [spherePoisson_leibniz, sphereTrace0_add, spherePoisson_skew f g,
      sphereNeg_mul, sphereTrace0_neg, sphereMul_comm (spherePoisson f g) h] at h0
    change sphereCyclic2 f g h + -sphereCyclic2 h f g = 0 at h0
    have h1 := congrArg (fun x => x + sphereCyclic2 h f g) h0
    rw [Rat.add_assoc, Rat.add_comm (-sphereCyclic2 h f g), Rat.add_neg_cancel,
      Rat.add_zero, Rat.zero_add] at h1
    exact h1
  · intro f g h k
    change sphereCyclic2 (sphereMul f g) h k - sphereCyclic2 f (sphereMul g h) k +
      sphereCyclic2 f g (sphereMul h k) - sphereCyclic2 (sphereMul k f) g h = 0
    have hA : sphereCyclic2 f (sphereMul g h) k =
        sphereCyclic2 (sphereMul f g) h k + sphereTrace0 (sphereMul (sphereMul f h) (spherePoisson g k)) := by
      unfold sphereCyclic2
      have hp : spherePoisson (sphereMul g h) k =
          sphereAdd (sphereMul g (spherePoisson h k)) (sphereMul (spherePoisson g k) h) := by
        rw [spherePoisson_skew k (sphereMul g h), spherePoisson_leibniz, sphereNeg_add,
          spherePoisson_skew h k, spherePoisson_skew g k, sphereMul_neg, sphereNeg_mul,
          sphereNeg_neg, sphereNeg_neg]
      have hp' : spherePoisson (sphereMul g h) k =
          sphereAdd (sphereMul g (spherePoisson h k)) (sphereMul h (spherePoisson g k)) := by
        rw [hp, sphereMul_comm (spherePoisson g k) h]
      rw [hp', sphereLeft_distrib, sphereTrace0_add, ← sphereMul_assoc, ← sphereMul_assoc]
    have hB : sphereCyclic2 f g (sphereMul h k) =
        sphereTrace0 (sphereMul (sphereMul f h) (spherePoisson g k)) + sphereCyclic2 (sphereMul k f) g h := by
      unfold sphereCyclic2
      rw [spherePoisson_leibniz, sphereLeft_distrib, sphereTrace0_add, ← sphereMul_assoc,
        sphereMul_comm (spherePoisson g h) k, ← sphereMul_assoc, sphereMul_comm f k]
    rw [hA, hB]
    have hcancel : ∀ a b c : Rat, a - (a + b) + (b + c) - c = 0 := by
      intro a b c
      simp only [Rat.sub_eq_add_neg, rat_neg_add_distrib]
      calc a + (-a + -b) + (b + c) + -c
          = ((a + -a) + (-b + b)) + (c + -c) := by
              rw [← Rat.add_assoc a (-a), Rat.add_assoc (a + -a) (-b) (b + c),
                ← Rat.add_assoc (-b) b c, ← Rat.add_assoc (a + -a) (-b + b) c,
                Rat.add_assoc ((a + -a) + (-b + b)) c (-c)]
        _ = 0 := by
              rw [Rat.add_neg_cancel, Rat.add_comm (-b) b, Rat.add_neg_cancel,
                Rat.add_neg_cancel, Rat.add_zero, Rat.add_zero]
    exact hcancel _ _ _

private theorem sphereCyclic2_isNormalized : IsNormalized2Cocycle sphereOps sphereCyclic2 := by
  intro g h
  change sphereTrace0 (sphereMul sphereOne (spherePoisson g h)) = 0
  rw [sphereOne_mul]
  exact sphereTrace0_poisson_zero g h

/-! Concrete algebraic identities for the Bott and trivial idempotents on the 2-sphere -/

private theorem polyMul_u_u_sub :
    polyAdd polyU (polyNeg (polyMul polyU polyU)) = polyCas := by
  apply qpoly_ext; intro n
  rw [polyCoeff_add, polyCoeff_neg, polyCoeff_mul, polyCoeff_u, polyCoeff_cas]
  have hmu : sumRat n (fun i => polyCoeff polyU i * polyCoeff polyU (n - i)) =
      if n = 2 then 1 else 0 := by
    if hn0 : n = 0 then
      subst hn0; simp [sumRat, polyCoeff_u]
    else if hn1 : n = 1 then
      subst hn1; simp [sumRat, polyCoeff_u]
    else
      have hge1 : 1 ≤ n := by omega
      have hsum : sumRat n (fun i => polyCoeff polyU i * polyCoeff polyU (n - i)) =
          polyCoeff polyU 1 * polyCoeff polyU (n - 1) := by
        have hstep : ∀ k, 1 ≤ k →
            sumRat k (fun i => polyCoeff polyU i * polyCoeff polyU (n - i)) =
              polyCoeff polyU 1 * polyCoeff polyU (n - 1) := by
          intro k hk
          induction k with
          | zero => omega
          | succ m ih =>
              cases m with
              | zero =>
                  simp only [sumRat, polyCoeff_u, ↓reduceIte]
                  rw [if_neg (by omega : ¬ (0 = 1)), Rat.zero_mul, Rat.zero_add]
              | succ l =>
                  change sumRat (l + 1) (fun i => polyCoeff polyU i * polyCoeff polyU (n - i)) +
                    polyCoeff polyU (l + 2) * polyCoeff polyU (n - (l + 2)) =
                    polyCoeff polyU 1 * polyCoeff polyU (n - 1)
                  rw [ih (by omega), polyCoeff_u (l + 2), if_neg (by omega : ¬ (l + 2 = 1)),
                    Rat.zero_mul, Rat.add_zero]
        exact hstep n hge1
      rw [hsum, polyCoeff_u, if_pos rfl, Rat.one_mul, polyCoeff_u]
      if hn2 : n = 2 then
        subst hn2; simp
      else
        have hne : n - 1 ≠ 1 := by omega
        simp [hn2, hne]
  rw [hmu]
  if hn1 : n = 1 then
    subst hn1; simp
  else if hn2 : n = 2 then
    subst hn2; simp
  else
    simp [hn1, hn2]

private theorem sphereMul_v_w :
    sphereMul sphereV sphereW = sphereAdd sphereU (sphereNeg (sphereMul sphereU sphereU)) := by
  apply sphereElem_ext; intro r
  rw [sphereCoeff_mul, sphereCoeff_add, sphereCoeff_neg, sphereCoeff_mul]
  have h1 : sumPolyRange (sphereBound sphereV) (fun k =>
      polyMul (polyMul (sphereCoeff sphereV k) (sphereCoeff sphereW (r - k)))
        (polyPow polyCas (casExp k (r - k)))) =
      polyMul (polyMul (sphereCoeff sphereV 1) (sphereCoeff sphereW (r - 1)))
        (polyPow polyCas (casExp 1 (r - 1))) := by
    refine sumPolyRange_single (sphereBound sphereV) 1 (by decide) _ ?_
    intro k hk
    rw [sphereCoeff_v, if_neg hk, polyZero_mul, polyZero_mul]
  have h2 : sumPolyRange (sphereBound sphereU) (fun k =>
      polyMul (polyMul (sphereCoeff sphereU k) (sphereCoeff sphereU (r - k)))
        (polyPow polyCas (casExp k (r - k)))) =
      polyMul (polyMul (sphereCoeff sphereU 0) (sphereCoeff sphereU (r - 0)))
        (polyPow polyCas (casExp 0 (r - 0))) := by
    refine sumPolyRange_single (sphereBound sphereU) 0 (by decide) _ ?_
    intro k hk
    rw [sphereCoeff_u, if_neg hk, polyZero_mul, polyZero_mul]
  rw [h1, h2, sphereCoeff_v, if_pos rfl, sphereCoeff_w, sphereCoeff_u, sphereCoeff_u,
    if_pos rfl, sphereCoeff_u]
  if hr : r = 0 then
    subst hr
    have hsub : (0 : Int) - 1 = -1 := by omega
    have hcas1 : casExp 1 (-1) = 1 := by unfold casExp; omega
    have hcas0 : casExp 0 0 = 0 := by unfold casExp; omega
    rw [hsub, Int.sub_zero, if_pos rfl, if_pos rfl, hcas1, hcas0,
      polyOne_mul, polyOne_mul, polyPow, polyPow, polyMul_one, polyPow, polyMul_one]
    exact polyMul_u_u_sub.symm
  else
    have hne : r - 1 ≠ -1 := by omega
    rw [if_neg hne, if_neg hr, if_neg (by omega : r - 0 ≠ 0)]
    simp [polyMul_zero, polyZero_mul, polyNeg_zero, polyAdd_zero]

private theorem spherePoisson_self (f : SphereElem) : spherePoisson f f = sphereZero := by
  have h := spherePoisson_skew f f
  apply sphereElem_ext; intro k
  apply qpoly_ext; intro n
  have hk := congrArg (fun x => polyCoeff (sphereCoeff x k) n) h
  rw [sphereCoeff_neg, polyCoeff_neg] at hk
  rw [sphereCoeff_zero, polyCoeff_zero]
  apply rat_two_mul_eq_zero
  conv => lhs; arg 2; rw [hk]
  exact Rat.add_neg_cancel _

private theorem spherePoisson_one_left (f : SphereElem) : spherePoisson sphereOne f = sphereZero := by
  apply sphereElem_ext; intro r
  rw [sphereCoeff_poisson, sphereCoeff_zero]
  refine sumPolyRange_zero (sphereBound sphereOne) ?_
  intro k _
  if hk : k = 0 then
    subst hk
    rw [sphereCoeff_one, if_pos rfl]
    unfold spherePoissonTerm; dsimp only
    have hcas : casExp 0 (r - 0) = 0 := by unfold casExp; omega
    rw [hcas, if_pos rfl, polyDeriv_one, polyZero_mul, polySmul_zero,
      show ((0 : Int) : Rat) = 0 from rfl, polyZero_smul, polyNeg_zero, polyAdd_zero, polyAdd_zero, polyZero_mul]
  else
    rw [sphereCoeff_one, if_neg hk, spherePoissonTerm_zero_left]

private theorem spherePoisson_one_right (f : SphereElem) : spherePoisson f sphereOne = sphereZero := by
  rw [spherePoisson_skew, spherePoisson_one_left, sphereNeg_zero]

private theorem spherePoisson_u_v : spherePoisson sphereU sphereV = sphereV := by
  apply sphereElem_ext; intro r
  rw [sphereCoeff_poisson]
  have h1 : sumPolyRange (sphereBound sphereU) (fun k =>
      spherePoissonTerm (sphereCoeff sphereU k) (sphereCoeff sphereV (r - k)) k (r - k)) =
      spherePoissonTerm (sphereCoeff sphereU 0) (sphereCoeff sphereV (r - 0)) 0 (r - 0) := by
    refine sumPolyRange_single (sphereBound sphereU) 0 (by decide) _ ?_
    intro k hk
    rw [sphereCoeff_u, if_neg hk, spherePoissonTerm_zero_left]
  rw [h1, sphereCoeff_u, if_pos rfl, sphereCoeff_v, sphereCoeff_v, Int.sub_zero]
  if hr : r = 1 then
    subst hr
    simp only [↓reduceIte]
    unfold spherePoissonTerm; dsimp only
    have hcas : casExp 0 1 = 0 := by unfold casExp; omega
    rw [hcas, if_pos rfl, polyDeriv_u, polyDeriv_one, polyMul_one, polyMul_zero,
      polySmul_zero, polyNeg_zero, polyAdd_zero, polyAdd_zero,
      show ((1 : Int) : Rat) = 1 from rfl, polyOne_smul, polyPow, polyMul_one]
  else
    rw [if_neg hr, spherePoissonTerm_zero_right]

private theorem spherePoisson_w_u : spherePoisson sphereW sphereU = sphereW := by
  apply sphereElem_ext; intro r
  rw [sphereCoeff_poisson]
  have h1 : sumPolyRange (sphereBound sphereW) (fun k =>
      spherePoissonTerm (sphereCoeff sphereW k) (sphereCoeff sphereU (r - k)) k (r - k)) =
      spherePoissonTerm (sphereCoeff sphereW (-1)) (sphereCoeff sphereU (r - (-1))) (-1) (r - (-1)) := by
    refine sumPolyRange_single (sphereBound sphereW) (-1) (by decide) _ ?_
    intro k hk
    rw [sphereCoeff_w, if_neg hk, spherePoissonTerm_zero_left]
  rw [h1, sphereCoeff_w, if_pos rfl, sphereCoeff_u, sphereCoeff_w]
  if hr : r = -1 then
    subst hr
    simp only [show ((-1 : Int) - -1 = 0) by omega, ↓reduceIte]
    unfold spherePoissonTerm; dsimp only
    have hcas : casExp (-1) 0 = 0 := by unfold casExp; omega
    rw [hcas, if_pos rfl, polyDeriv_one, polyDeriv_u, polyZero_mul, polySmul_zero,
      polyOne_mul, show ((-1 : Int) : Rat) = -1 from rfl, polyNeg_smul, polyOne_smul,
      polyNeg_neg, polyZero_add, polyPow, polyMul_one, polyAdd_zero]
  else
    have hne : r - -1 ≠ 0 := by omega
    rw [if_neg hne, if_neg hr, spherePoissonTerm_zero_right]

private theorem spherePoisson_v_w :
    spherePoisson sphereV sphereW = sphereAdd (sphereSmul 2 sphereU) (sphereNeg sphereOne) := by
  apply sphereElem_ext; intro r
  rw [sphereCoeff_poisson, sphereCoeff_add, sphereCoeff_smul, sphereCoeff_neg,
    sphereCoeff_u, sphereCoeff_one]
  have h1 : sumPolyRange (sphereBound sphereV) (fun k =>
      spherePoissonTerm (sphereCoeff sphereV k) (sphereCoeff sphereW (r - k)) k (r - k)) =
      spherePoissonTerm (sphereCoeff sphereV 1) (sphereCoeff sphereW (r - 1)) 1 (r - 1) := by
    refine sumPolyRange_single (sphereBound sphereV) 1 (by decide) _ ?_
    intro k hk
    rw [sphereCoeff_v, if_neg hk, spherePoissonTerm_zero_left]
  rw [h1, sphereCoeff_v, if_pos rfl, sphereCoeff_w]
  if hr : r = 0 then
    subst hr
    simp only [show ((0 : Int) - 1 = -1) by omega, ↓reduceIte]
    unfold spherePoissonTerm; dsimp only
    have hcas : casExp 1 (-1) = 1 := by unfold casExp; omega
    have hps : poissonSign 1 (-1) = 1 := by
      rw [poissonSign_pos (by omega : (1 : Int) > 0) (-1), if_pos (by omega : (-1 : Int) < 0)]
      rw [show ((1 : Int) : Rat) = 1 from rfl, show ((-1 : Int) : Rat) = -1 from rfl,
        rat_neg_neg, Rat.mul_one]
    rw [hcas, hps, if_neg (by omega : ¬ (1 = 0)), polyDeriv_one, polyZero_mul, polyMul_zero,
      polySmul_zero, polySmul_zero, polyNeg_zero, polyAdd_zero, polyZero_mul, polyZero_add,
      polyOne_smul, polyOne_mul, show (1 - 1 : Nat) = 0 from rfl, polyPow, polyOne_mul, polyOne_mul]
    apply qpoly_ext; intro n
    rw [polyCoeff_twoUMinus1, polyCoeff_add, polyCoeff_smul, polyCoeff_neg, polyCoeff_u, polyCoeff_one]
    cases n with
    | zero => simp [Rat.mul_zero]
    | succ k =>
        cases k with
        | zero => simp
        | succ j => simp [Rat.mul_zero]
  else
    have hne : r - 1 ≠ -1 := by omega
    rw [if_neg hne, if_neg hr, if_neg hr, spherePoissonTerm_zero_right, polySmul_zero, polyNeg_zero, polyAdd_zero]

private theorem bottIdem_isIdem : IsIdempotent (mat2Ops sphereOps) bottIdem := by
  unfold IsIdempotent mat2Ops bottIdem
  dsimp only [sphereOps]
  have h00 : sphereAdd (sphereMul sphereU sphereU) (sphereMul sphereV sphereW) = sphereU := by
    rw [sphereMul_v_w, sphereAdd_comm (sphereMul sphereU sphereU), sphereAdd_assoc,
      sphereAdd_comm (sphereNeg (sphereMul sphereU sphereU)), sphereAdd_neg, sphereAdd_zero]
  have h01 : sphereAdd (sphereMul sphereU sphereV)
      (sphereMul sphereV (sphereAdd sphereOne (sphereNeg sphereU))) = sphereV := by
    rw [sphereLeft_distrib, sphereMul_one, sphereMul_neg, sphereMul_comm sphereV sphereU,
      ← sphereAdd_assoc, sphereAdd_comm (sphereMul sphereU sphereV) sphereV,
      sphereAdd_assoc, sphereAdd_neg, sphereAdd_zero]
  have h10 : sphereAdd (sphereMul sphereW sphereU)
      (sphereMul (sphereAdd sphereOne (sphereNeg sphereU)) sphereW) = sphereW := by
    rw [sphereRight_distrib, sphereOne_mul, sphereNeg_mul, sphereMul_comm sphereU sphereW,
      ← sphereAdd_assoc, sphereAdd_comm (sphereMul sphereW sphereU) sphereW,
      sphereAdd_assoc, sphereAdd_neg, sphereAdd_zero]
  have h11 : sphereAdd (sphereMul sphereW sphereV)
      (sphereMul (sphereAdd sphereOne (sphereNeg sphereU)) (sphereAdd sphereOne (sphereNeg sphereU))) =
      sphereAdd sphereOne (sphereNeg sphereU) := by
    rw [sphereMul_comm sphereW sphereV, sphereMul_v_w, sphereLeft_distrib, sphereRight_distrib,
      sphereRight_distrib, sphereOne_mul, sphereMul_one, sphereNeg_mul, sphereMul_neg,
      sphereMul_neg, sphereOne_mul, sphereNeg_neg]
    rw [← sphereAdd_assoc (sphereAdd sphereU (sphereNeg (sphereMul sphereU sphereU)))
      (sphereAdd sphereOne (sphereNeg sphereU)),
      sphereAdd_comm (sphereAdd sphereU (sphereNeg (sphereMul sphereU sphereU)))
        (sphereAdd sphereOne (sphereNeg sphereU)),
      sphereAdd_assoc (sphereAdd sphereOne (sphereNeg sphereU))]
    have hcancel : sphereAdd (sphereAdd sphereU (sphereNeg (sphereMul sphereU sphereU)))
        (sphereAdd (sphereNeg sphereU) (sphereMul sphereU sphereU)) = sphereZero := by
      rw [sphereAdd_assoc, ← sphereAdd_assoc (sphereNeg (sphereMul sphereU sphereU)),
        sphereAdd_comm (sphereNeg (sphereMul sphereU sphereU)) (sphereNeg sphereU),
        sphereAdd_assoc (sphereNeg sphereU), sphereAdd_comm (sphereNeg (sphereMul sphereU sphereU)),
        sphereAdd_neg, sphereAdd_zero, sphereAdd_neg]
    rw [hcancel, sphereAdd_zero]
  rw [h00, h01, h10, h11]

private theorem trivIdem_isIdem : IsIdempotent (mat2Ops sphereOps) trivIdem := by
  unfold IsIdempotent mat2Ops trivIdem
  dsimp only [sphereOps]
  simp only [sphereOne_mul, sphereZero_mul, sphereMul_zero, sphereAdd_zero]

private theorem mat2Trace0_bottIdem : mat2Trace0 sphereTrace0 bottIdem = 1 := by
  unfold mat2Trace0 bottIdem
  rw [sphereTrace0_add, sphereTrace0_neg, sphereTrace0_one,
    Rat.add_comm 1 (-sphereTrace0 sphereU), ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]

private theorem mat2Trace0_trivIdem : mat2Trace0 sphereTrace0 trivIdem = 1 := by
  unfold mat2Trace0 trivIdem
  rw [sphereTrace0_one, sphereTrace0_zero, Rat.add_zero]

private theorem mat2Cyclic2_trivIdem :
    mat2Cyclic2 sphereCyclic2 trivIdem trivIdem trivIdem = 0 := by
  unfold mat2Cyclic2 sumBool mat2Entry trivIdem sphereCyclic2
  simp only [sphereZero_mul, spherePoisson_one_left, spherePoisson_self, sphereMul_zero,
    sphereTrace0_zero, Rat.add_zero]

private theorem mat2Cyclic2_bottIdem :
    mat2Cyclic2 sphereCyclic2 bottIdem bottIdem bottIdem = 1 := by
  let u := sphereU
  let v := sphereV
  let w := sphereW
  let omu := sphereAdd sphereOne (sphereNeg sphereU)
  have hcyc : ∀ a b c, sphereCyclic2 a b c = sphereTrace0 (sphereMul a (spherePoisson b c)) :=
    fun _ _ _ => rfl
  have h1 : sphereCyclic2 u u u = 0 := by
    rw [hcyc, spherePoisson_self, sphereMul_zero, sphereTrace0_zero]
  have h8 : sphereCyclic2 omu omu omu = 0 := by
    rw [hcyc, spherePoisson_self, sphereMul_zero, sphereTrace0_zero]
  have h2 : sphereCyclic2 u v w =
      sphereTrace0 (sphereMul u (sphereAdd (sphereSmul 2 u) (sphereNeg sphereOne))) := by
    rw [hcyc, spherePoisson_v_w]
  have h3 : sphereCyclic2 v w u =
      sphereTrace0 (sphereAdd u (sphereNeg (sphereMul u u))) := by
    rw [hcyc, spherePoisson_w_u, sphereMul_v_w]
  have h4 : sphereCyclic2 v omu w =
      sphereTrace0 (sphereAdd u (sphereNeg (sphereMul u u))) := by
    rw [hcyc]
    have hp : spherePoisson omu w = w := by
      dsimp only [omu]
      rw [spherePoisson_add_left, spherePoisson_one_left, sphereZero_add,
        sphereNeg_eq_smul u, spherePoisson_smul_left, spherePoisson_skew w u, spherePoisson_w_u,
        ← sphereNeg_eq_smul, sphereNeg_neg]
    rw [hp, sphereMul_v_w]
  have h5 : sphereCyclic2 w u v =
      sphereTrace0 (sphereAdd u (sphereNeg (sphereMul u u))) := by
    rw [hcyc, spherePoisson_u_v, sphereMul_comm w v, sphereMul_v_w]
  have h6 : sphereCyclic2 w v omu =
      sphereTrace0 (sphereAdd u (sphereNeg (sphereMul u u))) := by
    rw [hcyc]
    have hp : spherePoisson v omu = v := by
      dsimp only [omu]
      rw [spherePoisson_add_right, spherePoisson_one_right, sphereZero_add,
        sphereNeg_eq_smul u, spherePoisson_smul_right, spherePoisson_skew u v, spherePoisson_u_v,
        ← sphereNeg_eq_smul, sphereNeg_neg]
    rw [hp, sphereMul_comm w v, sphereMul_v_w]
  have h7 : sphereCyclic2 omu w v =
      sphereTrace0 (sphereMul omu (sphereNeg (sphereAdd (sphereSmul 2 u) (sphereNeg sphereOne)))) := by
    rw [hcyc, spherePoisson_skew v w, spherePoisson_v_w]
  unfold mat2Cyclic2 sumBool mat2Entry bottIdem
  change (((sphereCyclic2 u u u + sphereCyclic2 u v w) +
    (sphereCyclic2 v w u + sphereCyclic2 v omu w)) +
    ((sphereCyclic2 w u v + sphereCyclic2 w v omu) +
    (sphereCyclic2 omu w v + sphereCyclic2 omu omu omu))) = 1
  rw [h1, h8, Rat.zero_add, Rat.add_zero, h2, h3, h4, h5, h6, h7]
  simp only [← sphereTrace0_add]
  have hsum_eq_one :
      sphereAdd
        (sphereAdd
          (sphereMul u (sphereAdd (sphereSmul 2 u) (sphereNeg sphereOne)))
          (sphereAdd (sphereAdd u (sphereNeg (sphereMul u u)))
                     (sphereAdd u (sphereNeg (sphereMul u u)))))
        (sphereAdd
          (sphereAdd (sphereAdd u (sphereNeg (sphereMul u u)))
                     (sphereAdd u (sphereNeg (sphereMul u u))))
          (sphereMul omu (sphereNeg (sphereAdd (sphereSmul 2 u) (sphereNeg sphereOne))))) =
      sphereOne := by
    have hA : sphereMul u (sphereAdd (sphereSmul 2 u) (sphereNeg sphereOne)) =
        sphereAdd (sphereSmul 2 (sphereMul u u)) (sphereNeg u) := by
      rw [sphereLeft_distrib, sphereSmul_mul_right, sphereMul_neg, sphereMul_one]
    have hB : sphereMul omu (sphereNeg (sphereAdd (sphereSmul 2 u) (sphereNeg sphereOne))) =
        sphereAdd (sphereAdd sphereOne (sphereNeg (sphereSmul 3 u))) (sphereSmul 2 (sphereMul u u)) := by
      dsimp only [omu]
      rw [sphereNeg_add, sphereNeg_neg, sphereLeft_distrib, sphereRight_distrib, sphereRight_distrib,
        sphereOne_mul, sphereMul_one, sphereNeg_mul, sphereMul_neg, sphereNeg_mul, sphereNeg_neg,
        sphereSmul_mul_right, sphereMul_one]
      apply sphereElem_ext; intro k
      apply qpoly_ext; intro n
      simp only [sphereCoeff_add, sphereCoeff_neg, sphereCoeff_smul,
        polyCoeff_add, polyCoeff_neg, polyCoeff_smul]
      generalize polyCoeff (sphereCoeff u k) n = x
      generalize polyCoeff (sphereCoeff (sphereMul u u) k) n = y
      generalize polyCoeff (sphereCoeff sphereOne k) n = z
      have h3eq : (3 : Rat) = 2 + 1 := by
        change ((2 + 1 : Int) : Rat) = ((2 : Int) : Rat) + ((1 : Int) : Rat)
        exact rat_intCast_add 2 1
      have h3 : -(2 : Rat) * x + -x = -(3 : Rat) * x := by
        rw [h3eq, rat_neg_add_distrib, Rat.add_mul, Rat.neg_mul, Rat.neg_mul, Rat.one_mul]
      calc (-(2 * x) + 2 * y) + (z + -x)
          = (z + (-(2 * x) + -x)) + 2 * y := by
              rw [Rat.add_comm z (-x), ← Rat.add_assoc (-(2 * x) + 2 * y) (-x) z,
                Rat.add_assoc (-(2 * x)) (2 * y) (-x), Rat.add_comm (2 * y) (-x),
                ← Rat.add_assoc (-(2 * x)) (-x) (2 * y),
                Rat.add_comm ((-(2 * x) + -x) + 2 * y) z,
                ← Rat.add_assoc z (-(2 * x) + -x) (2 * y)]
        _ = (z + -(3 * x)) + 2 * y := by
              rw [← Rat.neg_mul, h3, ← Rat.neg_mul]
    rw [hA, hB]
    apply sphereElem_ext; intro k
    apply qpoly_ext; intro n
    simp only [sphereCoeff_add, sphereCoeff_neg, sphereCoeff_smul,
      polyCoeff_add, polyCoeff_neg, polyCoeff_smul]
    generalize polyCoeff (sphereCoeff u k) n = x
    generalize polyCoeff (sphereCoeff (sphereMul u u) k) n = y
    generalize polyCoeff (sphereCoeff sphereOne k) n = z
    have hy4 : 2 * y + (-y + -y) = 0 := by
      rw [rat_two_eq_one_add_one, Rat.add_mul, Rat.one_mul,
        Rat.add_assoc y y (-y + -y), ← Rat.add_assoc y (-y) (-y), Rat.add_neg_cancel,
        Rat.zero_add, Rat.add_neg_cancel]
    have h4a : (4 : Rat) = 1 + 3 := by
      change ((1 + 3 : Int) : Rat) = ((1 : Int) : Rat) + ((3 : Int) : Rat)
      exact rat_intCast_add 1 3
    have h4b : (4 : Rat) = (1 + 1) + (1 + 1) := by
      have h22 : (4 : Rat) = 2 + 2 := by
        change ((2 + 2 : Int) : Rat) = ((2 : Int) : Rat) + ((2 : Int) : Rat)
        exact rat_intCast_add 2 2
      rw [h22, rat_two_eq_one_add_one]
    have hx4 : (x + x) + (x + x) + (-x + -(3 * x)) = 0 := by
      have h31 : -x + -(3 * x) = -(4 * x) := by
        rw [h4a, Rat.add_mul, Rat.one_mul, rat_neg_add_distrib]
      have h22 : (x + x) + (x + x) = 4 * x := by
        rw [h4b, Rat.add_mul, Rat.add_mul, Rat.one_mul]
      rw [h31, h22, Rat.add_neg_cancel]
    have hpair : (x + -y) + (x + -y) = (x + x) + (-y + -y) := by
      rw [Rat.add_assoc x (-y), ← Rat.add_assoc (-y) x (-y), Rat.add_comm (-y) x,
        Rat.add_assoc x (-y) (-y), ← Rat.add_assoc]
    have hr1 : (2 * y + -x) + ((x + x) + (-y + -y)) = (x + x) + -x := by
      rw [Rat.add_assoc (2 * y) (-x), Rat.add_comm (-x) ((x + x) + (-y + -y)),
        Rat.add_assoc (x + x) (-y + -y) (-x), Rat.add_comm (-y + -y) (-x),
        ← Rat.add_assoc (x + x) (-x) (-y + -y),
        ← Rat.add_assoc (2 * y) ((x + x) + -x) (-y + -y),
        Rat.add_comm (2 * y) ((x + x) + -x), Rat.add_assoc ((x + x) + -x) (2 * y) (-y + -y),
        hy4, Rat.add_zero]
    have hr2 : ((x + x) + (-y + -y)) + ((z + -(3 * x)) + 2 * y) = z + ((x + x) + -(3 * x)) := by
      rw [Rat.add_comm (z + -(3 * x)) (2 * y), ← Rat.add_assoc ((x + x) + (-y + -y)) (2 * y),
        Rat.add_assoc (x + x) (-y + -y) (2 * y), Rat.add_comm (-y + -y) (2 * y), hy4, Rat.add_zero,
        Rat.add_comm (x + x) (z + -(3 * x)), Rat.add_assoc z (-(3 * x)) (x + x),
        Rat.add_comm (-(3 * x)) (x + x)]
    rw [hpair, hr1, hr2, Rat.add_comm ((x + x) + -x), Rat.add_assoc z]
    have hxx : ((x + x) + -(3 * x)) + ((x + x) + -x) = (x + x) + (x + x) + (-x + -(3 * x)) := by
      rw [Rat.add_assoc (x + x) (-(3 * x)) ((x + x) + -x),
        ← Rat.add_assoc (-(3 * x)) (x + x) (-x), Rat.add_comm (-(3 * x)) (x + x),
        Rat.add_assoc (x + x) (-(3 * x)) (-x), Rat.add_comm (-(3 * x)) (-x),
        ← Rat.add_assoc (x + x) (x + x) (-x + -(3 * x))]
    rw [hxx, hx4, Rat.add_zero]
  rw [hsum_eq_one, sphereTrace0_one]

private theorem bottIdem_ne_zero : bottIdem ≠ (mat2Ops sphereOps).zero := by
  intro h
  have h1 := congrArg (mat2Trace0 sphereTrace0) h
  rw [mat2Trace0_bottIdem] at h1
  have h0 : mat2Trace0 sphereTrace0 (mat2Ops sphereOps).zero = 0 := by
    unfold mat2Trace0 mat2Ops
    dsimp only [sphereOps]
    rw [sphereTrace0_zero, Rat.add_zero]
  rw [h0] at h1
  exact (by decide : (1 : Rat) ≠ 0) h1

private theorem bottIdem_ne_one : bottIdem ≠ (mat2Ops sphereOps).one := by
  have hAlg := mat2Ops_isQAlg sphereOps sphereOps_isQAlg
  have hCyc := mat2Cyclic2_isCyclic2 sphereOps sphereCyclic2 sphereCyclic2_isCyclic2
  have hNorm := mat2Cyclic2_isNormalized sphereOps sphereOps_isQAlg sphereCyclic2 sphereCyclic2_isCyclic2 sphereCyclic2_isNormalized
  have hnt := (norm_vanishing_and_complement (mat2Ops sphereOps) hAlg (mat2Cyclic2 sphereCyclic2) hCyc hNorm).2.2.2
    bottIdem bottIdem_isIdem (by rw [mat2Cyclic2_bottIdem]; decide)
  exact hnt.2

private theorem bottIdem_not_mvn_trivIdem :
    ¬ ∃ a b : Mat2 SphereElem,
      (mat2Ops sphereOps).mul ((mat2Ops sphereOps).mul a b) a = a ∧
      (mat2Ops sphereOps).mul ((mat2Ops sphereOps).mul b a) b = b ∧
      (mat2Ops sphereOps).mul a b = bottIdem ∧
      (mat2Ops sphereOps).mul b a = trivIdem := by
  rintro ⟨a, b, haba, hbab, hab, hba⟩
  have hAlg := mat2Ops_isQAlg sphereOps sphereOps_isQAlg
  have hCyc := mat2Cyclic2_isCyclic2 sphereOps sphereCyclic2 sphereCyclic2_isCyclic2
  have hinv := mvn_invariance (mat2Ops sphereOps) hAlg (mat2Cyclic2 sphereCyclic2) hCyc a b haba hbab
  rw [hab, hba, mat2Cyclic2_bottIdem, mat2Cyclic2_trivIdem] at hinv
  exact (by decide : (1 : Rat) ≠ 0) hinv

/-! ### Main Theorem Assembly -/

private theorem main_proof :
    ((∀ {α : Type} (ops : QAlgOps α), IsQAlg ops →
        ∀ (τ : α → α → α → Rat), IsCyclic2Cocycle ops τ →
        ∀ e x, IsIdempotent ops e →
          ops.add (ops.mul e x) (ops.mul x e) = x →
          τ x e e = 0 ∧ τ x e e + τ e x e + τ e e x = 0) ∧
     (∀ {α : Type} (ops : QAlgOps α), IsQAlg ops →
        ∀ (τ : α → α → α → Rat), IsCyclic2Cocycle ops τ →
        ∀ a b,
          ops.mul (ops.mul a b) a = a →
          ops.mul (ops.mul b a) b = b →
          τ (ops.mul a b) (ops.mul a b) (ops.mul a b) =
          τ (ops.mul b a) (ops.mul b a) (ops.mul b a)) ∧
     (∀ {α : Type} (ops : QAlgOps α), IsQAlg ops →
        ∀ (τ : α → α → α → Rat), IsCyclic2Cocycle ops τ →
        ∀ e u v, IsIdempotent ops e →
          ops.mul u v = ops.one → ops.mul v u = ops.one →
          τ (ops.mul (ops.mul u e) v) (ops.mul (ops.mul u e) v) (ops.mul (ops.mul u e) v) =
          τ e e e) ∧
     (∀ {α : Type} (ops : QAlgOps α), IsQAlg ops →
        ∀ (τ : α → α → α → Rat), IsCyclic2Cocycle ops τ →
        IsNormalized2Cocycle ops τ →
        τ ops.zero ops.zero ops.zero = 0 ∧
        τ ops.one ops.one ops.one = 0 ∧
        (∀ e, IsIdempotent ops e →
          τ (ops.add ops.one (ops.neg e)) (ops.add ops.one (ops.neg e)) (ops.add ops.one (ops.neg e)) =
          -τ e e e) ∧
        (∀ e, IsIdempotent ops e → τ e e e ≠ 0 → e ≠ ops.zero ∧ e ≠ ops.one))) ∧
    ((∀ (G : Grp) (eqDec : DecidableEq G.Carrier) (c : G.Carrier → G.Carrier → Rat),
        IsNormalizedGroup2Cocycle G c →
        (∀ g₀ g₁ g₂, groupCyclic2Cocycle G eqDec c g₀ g₁ g₂ =
          groupCyclic2Cocycle G eqDec c g₂ g₀ g₁) ∧
        (∀ g₀ g₁ g₂ g₃,
          groupCyclic2Cocycle G eqDec c (G.mul g₀ g₁) g₂ g₃ -
          groupCyclic2Cocycle G eqDec c g₀ (G.mul g₁ g₂) g₃ +
          groupCyclic2Cocycle G eqDec c g₀ g₁ (G.mul g₂ g₃) -
          groupCyclic2Cocycle G eqDec c (G.mul g₃ g₀) g₁ g₂ = 0) ∧
        (∀ g₁ g₂, groupCyclic2Cocycle G eqDec c G.one g₁ g₂ = 0)) ∧
     IsTorsionFree z2Grp ∧
     IsNormalizedGroup2Cocycle z2Grp z2AreaCocycle ∧
     z2AreaCocycle (1, 0) (0, 1) = 1) ∧
    (∀ {α : Type} (ops : QAlgOps α), IsQAlg ops →
      IsQAlg (mat2Ops ops) ∧
      (∀ τ₀, IsHochschild0Cocycle ops τ₀ → IsHochschild0Cocycle (mat2Ops ops) (mat2Trace0 τ₀)) ∧
      (∀ τ, IsCyclic2Cocycle ops τ → IsCyclic2Cocycle (mat2Ops ops) (mat2Cyclic2 τ)) ∧
      (∀ τ, IsCyclic2Cocycle ops τ → IsNormalized2Cocycle ops τ → IsNormalized2Cocycle (mat2Ops ops) (mat2Cyclic2 τ))) ∧
    (IsQAlg sphereOps ∧
      IsHochschild0Cocycle sphereOps sphereTrace0 ∧
      IsCyclic2Cocycle sphereOps sphereCyclic2 ∧
      IsNormalized2Cocycle sphereOps sphereCyclic2 ∧
      IsIdempotent (mat2Ops sphereOps) bottIdem ∧
      IsIdempotent (mat2Ops sphereOps) trivIdem ∧
      mat2Trace0 sphereTrace0 bottIdem = 1 ∧
      mat2Trace0 sphereTrace0 trivIdem = 1 ∧
      mat2Cyclic2 sphereCyclic2 bottIdem bottIdem bottIdem = 1 ∧
      mat2Cyclic2 sphereCyclic2 trivIdem trivIdem trivIdem = 0 ∧
      bottIdem ≠ (mat2Ops sphereOps).zero ∧
      bottIdem ≠ (mat2Ops sphereOps).one ∧
      (¬ ∃ a b : Mat2 SphereElem,
        (mat2Ops sphereOps).mul ((mat2Ops sphereOps).mul a b) a = a ∧
        (mat2Ops sphereOps).mul ((mat2Ops sphereOps).mul b a) b = b ∧
        (mat2Ops sphereOps).mul a b = bottIdem ∧
        (mat2Ops sphereOps).mul b a = trivIdem)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨fun ops hA τ hτ => connes_curve_constancy ops hA τ hτ,
      fun ops hA τ hτ => mvn_invariance ops hA τ hτ,
      fun ops hA τ hτ => sim_invariance ops hA τ hτ,
      fun ops hA τ hτ => norm_vanishing_and_complement ops hA τ hτ⟩
  · refine ⟨groupCyclic2Cocycle_part, z2Grp_torsionFree, z2AreaCocycle_valid, ?_⟩
    unfold z2AreaCocycle
    rfl
  · intro α ops hA
    exact ⟨mat2Ops_isQAlg ops hA,
      fun τ₀ h0 => mat2Trace0_isHochschild0 ops τ₀ h0,
      fun τ hτ => mat2Cyclic2_isCyclic2 ops τ hτ,
      fun τ hτ hn => mat2Cyclic2_isNormalized ops hA τ hτ hn⟩
  · exact ⟨sphereOps_isQAlg, sphereTrace0_isHochschild0, sphereCyclic2_isCyclic2,
      sphereCyclic2_isNormalized, bottIdem_isIdem, trivIdem_isIdem,
      mat2Trace0_bottIdem, mat2Trace0_trivIdem, mat2Cyclic2_bottIdem, mat2Cyclic2_trivIdem,
      bottIdem_ne_zero, bottIdem_ne_one, bottIdem_not_mvn_trivIdem⟩

end OMA.P_mo_430264

theorem OMA.solution : type_of% @OMA.S_mo_430264.main :=
  OMA.P_mo_430264.main_proof
