import OMAStatements.S_mo_95204

/-!
# Proof of MathOverflow 95204: Structure of $\mathbb{Z}[c_1(\mathcal{O}_V(1))]$

Purely constructive proof (`[propext, Quot.sound]`, zero `Classical.choice`, zero extra imports)
of `OMA.S_mo_95204.main`:
1. Proves the exact single-degree support formula for $h^j \cap [V]$, nilpotency $h^{d+1} = 0$,
   ring homomorphism laws for `evalOp S : TruncPoly d → End(A_*(V))` (via truncated Cauchy
   convolution), torsion-freeness of $h^j \cap [V]$ from $\deg(h^d \cap [V]) > 0$, and
   injectivity of both `evalOp S` and evaluation on $[V]$.
2. Proves that any proper pushforward `F` satisfying Fulton's projection formula intertwines
   `evalOp` with `padPoly` and preserves positivity of $\deg(h^d \cap [V])$.
3. Constructs the explicit smooth quadric surface $Q \cong \mathbb{P}^1 \times \mathbb{P}^1 \subset \mathbb{P}^3$
   (`d = 2`, `deg(Q) = 2`, $A_1(Q) = \mathbb{Z}^2$ with $L_1 - L_2 \in \ker(c_1)$).
4. Constructs the explicit degree-$1$ projective space family $\mathbb{P}^d$ for all $d \ge 0$.
-/

namespace OMA.P_mo_95204

open OMA.S_mo_95204

/-! ## Section 1: Additive Group, Scaling, and Finite-Sum Helpers -/

private theorem add_hom_zero {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A → B) (hf : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 := by
  have h1 : f 0 + f 0 = f 0 + 0 := by rw [← hf 0 0, zero_add, add_zero]
  have h2 := congrArg (fun x => -f 0 + x) h1
  simpa only [← add_assoc, neg_add_cancel, zero_add] using h2

private theorem add_hom_neg {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A → B) (hf : ∀ x y, f (x + y) = f x + f y) (x : A) : f (-x) = -f x := by
  have h1 : f (-x) + f x = 0 := by rw [← hf (-x) x, neg_add_cancel, add_hom_zero f hf]
  have h2 := congrArg (fun u => u + -f x) h1
  simpa only [add_assoc, add_neg_cancel, add_zero, zero_add] using h2

private theorem add_neg_rev' {A : Type} [AddCommGroup A] (x y : A) : -(x + y) = -x + -y := by
  have h1 : (-x + -y) + (x + y) = 0 := by
    rw [add_assoc (-x), ← add_assoc (-y) x y, add_comm (-y) x, add_assoc x (-y) y,
      neg_add_cancel, add_zero, neg_add_cancel]
  have h2 := congrArg (fun u => u + -(x + y)) h1
  simpa only [add_assoc, add_neg_cancel, add_zero, zero_add] using h2.symm

private theorem neg_neg' {A : Type} [AddCommGroup A] (x : A) : - -x = x := by
  have h1 : x + -x = 0 := add_neg_cancel x
  have h2 := congrArg (fun u => u + - -x) h1
  rw [add_assoc, add_neg_cancel, add_zero, zero_add] at h2
  exact h2.symm

private theorem eq_rec_trans {α : Type} {P : α → Type} {a b c : α}
    (h1 : a = b) (h2 : b = c) (x : P a) :
    h2 ▸ (h1 ▸ x) = (h1.trans h2) ▸ x := by
  cases h1; cases h2; rfl

private theorem eq_rec_intScale {α : Type} {P : α → Type} [∀ a, AddCommGroup (P a)]
    {a b : α} (h : a = b) (m : Int) (x : P a) :
    intScale m (h ▸ x) = h ▸ (intScale m x) := by
  cases h; rfl

private theorem eq_rec_zero {α : Type} {P : α → Type} [∀ a, AddCommGroup (P a)]
    {a b : α} (h : a = b) : h ▸ (0 : P a) = (0 : P b) := by
  cases h; rfl

private theorem eq_rec_const {α β : Type} {a b : α} (h : a = b) (x : β) :
    Eq.rec (motive := fun _ _ => β) x h = x := by
  cases h; rfl

private theorem neg_zero' {A : Type} [AddCommGroup A] : -(0 : A) = 0 := by
  have h := add_neg_cancel (0 : A)
  rw [zero_add] at h
  exact h

private theorem add4_swap {A : Type} [AddCommGroup A] (a b c d : A) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [add_assoc a b (c + d), ← add_assoc b c d, add_comm b c, add_assoc c b d, ← add_assoc a c (b + d)]

private theorem natScale_zero_arg {G : Type} [AddCommGroup G] (n : Nat) :
    natScale n (0 : G) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => change natScale k (0 : G) + 0 = 0; rw [ih, add_zero]

private theorem natScale_add_left {G : Type} [AddCommGroup G] (m n : Nat) (x : G) :
    natScale (m + n) x = natScale m x + natScale n x := by
  induction n with
  | zero => change natScale m x = natScale m x + 0; rw [add_zero]
  | succ k ih =>
    change natScale (m + k) x + x = natScale m x + (natScale k x + x)
    rw [ih, add_assoc]

private theorem natScale_add_right {G : Type} [AddCommGroup G] (n : Nat) (x y : G) :
    natScale n (x + y) = natScale n x + natScale n y := by
  induction n with
  | zero => exact (add_zero (0 : G)).symm
  | succ k ih =>
    change natScale k (x + y) + (x + y) = (natScale k x + x) + (natScale k y + y)
    rw [ih, add4_swap]

private theorem natScale_neg_arg {G : Type} [AddCommGroup G] (n : Nat) (x : G) :
    natScale n (-x) = -natScale n x := by
  induction n with
  | zero => exact neg_zero'.symm
  | succ k ih =>
    change natScale k (-x) + -x = -(natScale k x + x)
    rw [ih, add_neg_rev']

private theorem natScale_mul {G : Type} [AddCommGroup G] (m n : Nat) (x : G) :
    natScale (m * n) x = natScale m (natScale n x) := by
  induction m with
  | zero => simp [natScale]
  | succ k ih =>
    rw [Nat.succ_mul, natScale_add_left, ih]
    rfl

private theorem natScale_hom {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A → B) (hf : ∀ x y, f (x + y) = f x + f y) (n : Nat) (x : A) :
    f (natScale n x) = natScale n (f x) := by
  induction n with
  | zero => exact add_hom_zero f hf
  | succ k ih =>
    change f (natScale k x + x) = natScale k (f x) + f x
    rw [hf, ih]

private theorem intScale_zero {G : Type} [AddCommGroup G] (x : G) : intScale 0 x = 0 := rfl

private theorem intScale_one {G : Type} [AddCommGroup G] (x : G) : intScale 1 x = x := by
  change (0 : G) + x = x
  exact zero_add x

private theorem intScale_zero_arg {G : Type} [AddCommGroup G] (m : Int) :
    intScale m (0 : G) = 0 := by
  cases m with
  | ofNat n => exact natScale_zero_arg n
  | negSucc n => change -natScale (n + 1) (0 : G) = 0; rw [natScale_zero_arg, neg_zero']

private theorem intScale_neg_left {G : Type} [AddCommGroup G] (m : Int) (x : G) :
    intScale (-m) x = -intScale m x := by
  cases m with
  | ofNat n =>
    cases n with
    | zero => exact neg_zero'.symm
    | succ k => rfl
  | negSucc n =>
    change natScale (n + 1) x = - -natScale (n + 1) x
    exact (neg_neg' _).symm

private theorem intScale_neg_arg {G : Type} [AddCommGroup G] (m : Int) (x : G) :
    intScale m (-x) = -intScale m x := by
  cases m with
  | ofNat n => exact natScale_neg_arg n x
  | negSucc n =>
    change -natScale (n + 1) (-x) = - -natScale (n + 1) x
    rw [natScale_neg_arg]

private theorem intScale_add_right {G : Type} [AddCommGroup G] (m : Int) (x y : G) :
    intScale m (x + y) = intScale m x + intScale m y := by
  cases m with
  | ofNat n => exact natScale_add_right n x y
  | negSucc n =>
    change -natScale (n + 1) (x + y) = -natScale (n + 1) x + -natScale (n + 1) y
    rw [natScale_add_right, add_neg_rev']

private theorem natScale_sub_eq {G : Type} [AddCommGroup G] (a b : Nat) (x : G) :
    intScale ((a : Int) - (b : Int)) x = natScale a x + -natScale b x := by
  by_cases h : b ≤ a
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hsub : ((b + k : Nat) : Int) - (b : Int) = (k : Int) := by omega
    rw [hsub]
    change natScale k x = natScale (b + k) x + -natScale b x
    rw [natScale_add_left, add_comm (natScale b x), add_assoc, add_neg_cancel, add_zero]
  · have hlt : a < b := Nat.lt_of_not_ge h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlt
    have hsub : (a : Int) - ((a + 1 + k : Nat) : Int) = Int.negSucc k := by omega
    rw [hsub]
    change -natScale (k + 1) x = natScale a x + -natScale (a + 1 + k) x
    have heq : a + 1 + k = a + (k + 1) := by omega
    rw [heq, natScale_add_left a (k + 1) x, add_neg_rev', ← add_assoc, add_neg_cancel, zero_add]

private theorem intScale_add_left {G : Type} [AddCommGroup G] (m n : Int) (x : G) :
    intScale (m + n) x = intScale m x + intScale n x := by
  cases m with
  | ofNat a =>
    cases n with
    | ofNat b =>
      change natScale (a + b) x = natScale a x + natScale b x
      exact natScale_add_left a b x
    | negSucc b =>
      have h : (Int.ofNat a) + (Int.negSucc b) = (a : Int) - ((b + 1 : Nat) : Int) := by
        change (a : Int) + Int.negSucc b = (a : Int) - ((b + 1 : Nat) : Int); omega
      rw [h]
      exact natScale_sub_eq a (b + 1) x
  | negSucc a =>
    cases n with
    | ofNat b =>
      have h : (Int.negSucc a) + (Int.ofNat b) = (b : Int) - ((a + 1 : Nat) : Int) := by
        change Int.negSucc a + (b : Int) = (b : Int) - ((a + 1 : Nat) : Int); omega
      rw [h, natScale_sub_eq b (a + 1) x, add_comm]
      rfl
    | negSucc b =>
      have h : (Int.negSucc a) + (Int.negSucc b) = Int.negSucc (a + b + 1) := by omega
      rw [h]
      change -natScale (a + b + 1 + 1) x = -natScale (a + 1) x + -natScale (b + 1) x
      have heq : a + b + 1 + 1 = (a + 1) + (b + 1) := by omega
      rw [heq, natScale_add_left, add_neg_rev']

private theorem intScale_mul {G : Type} [AddCommGroup G] (m n : Int) (x : G) :
    intScale (m * n) x = intScale m (intScale n x) := by
  cases m with
  | ofNat a =>
    cases n with
    | ofNat b =>
      change natScale (a * b) x = natScale a (natScale b x)
      exact natScale_mul a b x
    | negSucc b =>
      have h : Int.ofNat a * Int.negSucc b = -((a * (b + 1) : Nat) : Int) := by
        rw [show Int.ofNat a = (a : Int) from rfl, Int.negSucc_eq, Int.mul_neg, Int.natCast_mul, Int.natCast_add]; rfl
      rw [h, intScale_neg_left]
      change -natScale (a * (b + 1)) x = natScale a (-natScale (b + 1) x)
      rw [natScale_neg_arg, natScale_mul]
  | negSucc a =>
    cases n with
    | ofNat b =>
      have h : Int.negSucc a * Int.ofNat b = -(((a + 1) * b : Nat) : Int) := by
        rw [show Int.ofNat b = (b : Int) from rfl, Int.negSucc_eq, Int.neg_mul, Int.natCast_mul, Int.natCast_add]; rfl
      rw [h, intScale_neg_left]
      change -natScale ((a + 1) * b) x = -natScale (a + 1) (natScale b x)
      rw [natScale_mul]
    | negSucc b =>
      have h : Int.negSucc a * Int.negSucc b = (((a + 1) * (b + 1) : Nat) : Int) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.neg_mul_neg, Int.natCast_mul, Int.natCast_add, Int.natCast_add]; rfl
      rw [h]
      change natScale ((a + 1) * (b + 1)) x = -natScale (a + 1) (-natScale (b + 1) x)
      rw [natScale_neg_arg, neg_neg', natScale_mul]

private theorem intScale_hom {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A → B) (hf : ∀ x y, f (x + y) = f x + f y) (m : Int) (x : A) :
    f (intScale m x) = intScale m (f x) := by
  cases m with
  | ofNat n => exact natScale_hom f hf n x
  | negSucc n =>
    change f (-natScale (n + 1) x) = -natScale (n + 1) (f x)
    rw [add_hom_neg f hf, natScale_hom f hf]

private theorem deg_intScale {d : Nat} (S : ProjectiveChowSystem d) (m : Int) (x : S.A 0) :
    S.deg (intScale m x) = m * S.deg x := by
  have hzero : S.deg 0 = 0 := by
    have h1 : S.deg 0 + S.deg 0 = S.deg 0 + 0 := by rw [← S.deg_add 0 0, zero_add, Int.add_zero]
    omega
  have hneg : ∀ u : S.A 0, S.deg (-u) = -S.deg u := by
    intro u
    have h1 : S.deg (-u) + S.deg u = 0 := by rw [← S.deg_add (-u) u, neg_add_cancel, hzero]
    omega
  have hnat : ∀ (n : Nat) (u : S.A 0), S.deg (natScale n u) = (n : Int) * S.deg u := by
    intro n u
    induction n with
    | zero => rw [show natScale 0 u = 0 from rfl, hzero]; omega
    | succ k ih =>
      change S.deg (natScale k u + u) = ((k + 1 : Nat) : Int) * S.deg u
      rw [S.deg_add, ih, Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
  cases m with
  | ofNat n => exact hnat n x
  | negSucc n =>
    change S.deg (-natScale (n + 1) x) = Int.negSucc n * S.deg x
    rw [hneg, hnat (n + 1) x]
    have h1 : Int.negSucc n = -((n + 1 : Nat) : Int) := by omega
    rw [h1, Int.neg_mul]

/-! ## Section 2: `TotalCycle`, `sumTotal`, `hMap`, and `hPow` Properties -/

private theorem totalAdd_zero_left {d : Nat} (S : ProjectiveChowSystem d) (x : TotalCycle S) :
    totalAdd S (totalZero S) x = x := by
  funext k; exact zero_add (x k)

private theorem totalAdd_zero_right {d : Nat} (S : ProjectiveChowSystem d) (x : TotalCycle S) :
    totalAdd S x (totalZero S) = x := by
  funext k; exact add_zero (x k)

private theorem totalAdd_assoc {d : Nat} (S : ProjectiveChowSystem d) (x y z : TotalCycle S) :
    totalAdd S (totalAdd S x y) z = totalAdd S x (totalAdd S y z) := by
  funext k; exact add_assoc (x k) (y k) (z k)

private theorem totalAdd_comm {d : Nat} (S : ProjectiveChowSystem d) (x y : TotalCycle S) :
    totalAdd S x y = totalAdd S y x := by
  funext k; exact add_comm (x k) (y k)

private theorem totalIntScale_zero {d : Nat} (S : ProjectiveChowSystem d) (x : TotalCycle S) :
    totalIntScale S 0 x = totalZero S := by
  funext k; exact intScale_zero (x k)

private theorem totalIntScale_one {d : Nat} (S : ProjectiveChowSystem d) (x : TotalCycle S) :
    totalIntScale S 1 x = x := by
  funext k; exact intScale_one (x k)

private theorem totalIntScale_zero_arg {d : Nat} (S : ProjectiveChowSystem d) (m : Int) :
    totalIntScale S m (totalZero S) = totalZero S := by
  funext k; exact intScale_zero_arg m

private theorem totalIntScale_add_left {d : Nat} (S : ProjectiveChowSystem d)
    (m n : Int) (x : TotalCycle S) :
    totalIntScale S (m + n) x = totalAdd S (totalIntScale S m x) (totalIntScale S n x) := by
  funext k; exact intScale_add_left m n (x k)

private theorem totalIntScale_add_right {d : Nat} (S : ProjectiveChowSystem d)
    (m : Int) (x y : TotalCycle S) :
    totalIntScale S m (totalAdd S x y) = totalAdd S (totalIntScale S m x) (totalIntScale S m y) := by
  funext k; exact intScale_add_right m (x k) (y k)

private theorem totalIntScale_mul {d : Nat} (S : ProjectiveChowSystem d)
    (m n : Int) (x : TotalCycle S) :
    totalIntScale S (m * n) x = totalIntScale S m (totalIntScale S n x) := by
  funext k; exact intScale_mul m n (x k)

private theorem sumTotal_congr {d : Nat} (S : ProjectiveChowSystem d) (m : Nat)
    (f g : Nat → TotalCycle S) (h : ∀ i, i < m → f i = g i) :
    sumTotal S m f = sumTotal S m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change totalAdd S (sumTotal S k f) (f k) = totalAdd S (sumTotal S k g) (g k)
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private theorem sumTotal_zero {d : Nat} (S : ProjectiveChowSystem d) (m : Nat) :
    sumTotal S m (fun _ => totalZero S) = totalZero S := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change totalAdd S (sumTotal S k (fun _ => totalZero S)) (totalZero S) = totalZero S
    rw [ih, totalAdd_zero_right]

private theorem sumTotal_add {d : Nat} (S : ProjectiveChowSystem d) (m : Nat)
    (f g : Nat → TotalCycle S) :
    sumTotal S m (fun i => totalAdd S (f i) (g i)) =
    totalAdd S (sumTotal S m f) (sumTotal S m g) := by
  induction m with
  | zero => exact (totalAdd_zero_right S (totalZero S)).symm
  | succ k ih =>
    change totalAdd S (sumTotal S k (fun i => totalAdd S (f i) (g i))) (totalAdd S (f k) (g k)) =
      totalAdd S (totalAdd S (sumTotal S k f) (f k)) (totalAdd S (sumTotal S k g) (g k))
    rw [ih]
    funext j; exact add4_swap _ _ _ _

private theorem sumTotal_intScale {d : Nat} (S : ProjectiveChowSystem d) (m : Nat)
    (c : Int) (f : Nat → TotalCycle S) :
    totalIntScale S c (sumTotal S m f) = sumTotal S m (fun i => totalIntScale S c (f i)) := by
  induction m with
  | zero => exact totalIntScale_zero_arg S c
  | succ k ih =>
    change totalIntScale S c (totalAdd S (sumTotal S k f) (f k)) =
      totalAdd S (sumTotal S k (fun i => totalIntScale S c (f i))) (totalIntScale S c (f k))
    rw [totalIntScale_add_right, ih]

private theorem sumTotal_sumInt {d : Nat} (S : ProjectiveChowSystem d) (m : Nat)
    (c : Nat → Int) (x : TotalCycle S) :
    totalIntScale S (sumInt m c) x = sumTotal S m (fun i => totalIntScale S (c i) x) := by
  induction m with
  | zero => exact totalIntScale_zero S x
  | succ k ih =>
    change totalIntScale S (sumInt k c + c k) x =
      totalAdd S (sumTotal S k (fun i => totalIntScale S (c i) x)) (totalIntScale S (c k) x)
    rw [totalIntScale_add_left, ih]

private theorem sumTotal_single {d : Nat} (S : ProjectiveChowSystem d) (m j : Nat)
    (hj : j < m) (f : Nat → TotalCycle S) (hzero : ∀ i, i < m → i ≠ j → f i = totalZero S) :
    sumTotal S m f = f j := by
  induction m with
  | zero => omega
  | succ k ih =>
    change totalAdd S (sumTotal S k f) (f k) = f j
    by_cases hjk : j = k
    · subst hjk
      have hz : sumTotal S j f = totalZero S := by
        rw [sumTotal_congr S j f (fun _ => totalZero S)
          (fun i hi => hzero i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi))]
        exact sumTotal_zero S j
      rw [hz, totalAdd_zero_left]
    · have hj' : j < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjk
      rw [ih hj' (fun i hi hne => hzero i (Nat.lt_succ_of_lt hi) hne),
        hzero k (Nat.lt_succ_self k) (Ne.symm hjk), totalAdd_zero_right]

private theorem sumTotal_eval_coord {d : Nat} (S : ProjectiveChowSystem d) (m : Nat)
    (f : Nat → TotalCycle S) (k : Fin (d + 1)) (j : Nat) (hj : j < m)
    (hzero : ∀ i, i < m → i ≠ j → f i k = 0) :
    sumTotal S m f k = f j k := by
  induction m with
  | zero => omega
  | succ n ih =>
    change sumTotal S n f k + f n k = f j k
    by_cases hjn : j = n
    · subst hjn
      have hz : ∀ t, t ≤ j → sumTotal S t f k = 0 := by
        intro t ht
        induction t with
        | zero => rfl
        | succ r ihr =>
          change sumTotal S r f k + f r k = 0
          rw [ihr (Nat.le_of_succ_le ht),
            hzero r (Nat.lt_succ_of_lt ht) (Nat.ne_of_lt ht), add_zero]
      rw [hz j (Nat.le_refl j), zero_add]
    · have hj' : j < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjn
      rw [ih hj' (fun i hi hne => hzero i (Nat.lt_succ_of_lt hi) hne),
        hzero n (Nat.lt_succ_self n) (Ne.symm hjn), add_zero]

private theorem sumTotal_swap {d : Nat} (S : ProjectiveChowSystem d) (m n : Nat)
    (f : Nat → Nat → TotalCycle S) :
    sumTotal S m (fun i => sumTotal S n (fun j => f i j)) =
    sumTotal S n (fun j => sumTotal S m (fun i => f i j)) := by
  induction m with
  | zero => exact (sumTotal_zero S n).symm
  | succ k ih =>
    change totalAdd S (sumTotal S k (fun i => sumTotal S n (fun j => f i j)))
      (sumTotal S n (fun j => f k j)) =
      sumTotal S n (fun j => totalAdd S (sumTotal S k (fun i => f i j)) (f k j))
    rw [ih, sumTotal_add]

private theorem hMap_zero {d : Nat} (S : ProjectiveChowSystem d) :
    hMap S (totalZero S) = totalZero S := by
  funext k
  unfold hMap totalZero
  by_cases hk : k.val + 1 < d + 1
  · rw [dif_pos hk]; exact add_hom_zero (S.c1 k.val) (S.c1_add k.val)
  · rw [dif_neg hk]

private theorem hMap_add {d : Nat} (S : ProjectiveChowSystem d) (x y : TotalCycle S) :
    hMap S (totalAdd S x y) = totalAdd S (hMap S x) (hMap S y) := by
  funext k
  unfold hMap totalAdd; dsimp only
  by_cases hk : k.val + 1 < d + 1
  · rw [dif_pos hk, dif_pos hk, dif_pos hk]; exact S.c1_add k.val _ _
  · rw [dif_neg hk, dif_neg hk, dif_neg hk]; exact (add_zero (0 : S.A k.val)).symm

private theorem hMap_intScale {d : Nat} (S : ProjectiveChowSystem d) (m : Int) (x : TotalCycle S) :
    hMap S (totalIntScale S m x) = totalIntScale S m (hMap S x) := by
  funext k
  unfold hMap totalIntScale; dsimp only
  by_cases hk : k.val + 1 < d + 1
  · rw [dif_pos hk, dif_pos hk]; exact intScale_hom (S.c1 k.val) (S.c1_add k.val) m _
  · rw [dif_neg hk, dif_neg hk]; exact (intScale_zero_arg m).symm

private theorem hPow_zero_arg {d : Nat} (S : ProjectiveChowSystem d) (j : Nat) :
    hPow S j (totalZero S) = totalZero S := by
  induction j with
  | zero => rfl
  | succ n ih => change hMap S (hPow S n (totalZero S)) = totalZero S; rw [ih, hMap_zero]

private theorem hPow_add_arg {d : Nat} (S : ProjectiveChowSystem d) (j : Nat)
    (x y : TotalCycle S) :
    hPow S j (totalAdd S x y) = totalAdd S (hPow S j x) (hPow S j y) := by
  induction j with
  | zero => rfl
  | succ n ih =>
    change hMap S (hPow S n (totalAdd S x y)) = totalAdd S (hMap S (hPow S n x)) (hMap S (hPow S n y))
    rw [ih, hMap_add]

private theorem hPow_intScale {d : Nat} (S : ProjectiveChowSystem d) (j : Nat)
    (m : Int) (x : TotalCycle S) :
    hPow S j (totalIntScale S m x) = totalIntScale S m (hPow S j x) := by
  induction j with
  | zero => rfl
  | succ n ih =>
    change hMap S (hPow S n (totalIntScale S m x)) = totalIntScale S m (hMap S (hPow S n x))
    rw [ih, hMap_intScale]

private theorem hPow_sumTotal {d : Nat} (S : ProjectiveChowSystem d) (j m : Nat)
    (f : Nat → TotalCycle S) :
    hPow S j (sumTotal S m f) = sumTotal S m (fun i => hPow S j (f i)) := by
  induction m with
  | zero => exact hPow_zero_arg S j
  | succ n ih =>
    change hPow S j (totalAdd S (sumTotal S n f) (f n)) =
      totalAdd S (sumTotal S n (fun i => hPow S j (f i))) (hPow S j (f n))
    rw [hPow_add_arg, ih]

private theorem hPow_add {d : Nat} (S : ProjectiveChowSystem d) (i j : Nat) (x : TotalCycle S) :
    hPow S (i + j) x = hPow S i (hPow S j x) := by
  induction i with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih =>
    rw [Nat.succ_add]
    change hMap S (hPow S (n + j) x) = hMap S (hPow S n (hPow S j x))
    rw [ih]

private theorem hPow_eq_zero_of_ge {d : Nat} (S : ProjectiveChowSystem d) (j : Nat)
    (x : TotalCycle S) (k : Fin (d + 1)) (hk : d + 1 ≤ k.val + j) :
    hPow S j x k = 0 := by
  induction j generalizing k with
  | zero => omega
  | succ n ih =>
    change hMap S (hPow S n x) k = 0
    unfold hMap
    by_cases hk1 : k.val + 1 < d + 1
    · rw [dif_pos hk1, ih ⟨k.val + 1, hk1⟩ (show d + 1 ≤ k.val + 1 + n by omega)]
      exact add_hom_zero (S.c1 k.val) (S.c1_add k.val)
    · rw [dif_neg hk1]

private theorem hPow_nilpotent {d : Nat} (S : ProjectiveChowSystem d) (x : TotalCycle S) :
    hPow S (d + 1) x = totalZero S := by
  funext k
  exact hPow_eq_zero_of_ge S (d + 1) x k (by omega)

private theorem hPow_ge_nilpotent {d : Nat} (S : ProjectiveChowSystem d) (j : Nat)
    (hj : d + 1 ≤ j) (x : TotalCycle S) : hPow S j x = totalZero S := by
  funext k
  exact hPow_eq_zero_of_ge S j x k (by omega)

/-- Exact single-degree support of `h^j ∩ [V]` in degree `d - j`. -/
private theorem hPow_fundTotal_eq {d : Nat} (S : ProjectiveChowSystem d) (j : Nat) (hj : j ≤ d)
    (k : Fin (d + 1)) :
    hPow S j (fundTotal S) k =
    if h : k.val = d - j then h.symm ▸ S.iterC1Fund j hj else 0 := by
  induction j generalizing k with
  | zero =>
    change fundTotal S k = if h : k.val = d - 0 then h.symm ▸ S.iterC1Fund 0 (Nat.zero_le d) else 0
    unfold fundTotal
    rw [S.iterC1Fund_zero]
    rfl
  | succ n ih =>
    change hMap S (hPow S n (fundTotal S)) k =
      if h : k.val = d - (n + 1) then h.symm ▸ S.iterC1Fund (n + 1) hj else 0
    unfold hMap
    by_cases hk1 : k.val + 1 < d + 1
    · rw [dif_pos hk1, ih (Nat.le_of_succ_le hj) ⟨k.val + 1, hk1⟩]
      by_cases hkn : k.val = d - (n + 1)
      · have hkn' : (⟨k.val + 1, hk1⟩ : Fin (d + 1)).val = d - n := by dsimp only; omega
        rw [dif_pos hkn, dif_pos hkn', S.iterC1Fund_succ n hj]
        have hstep : ∀ {a b : Nat} (hab : a = b) (x : S.A (a + 1)),
            hab ▸ S.c1 a x = S.c1 b (congrArg (· + 1) hab ▸ x) := by
          intro a b hab x; cases hab; rfl
        rw [hstep hkn.symm, eq_rec_trans]
      · have hkn' : k.val + 1 ≠ d - n := by omega
        rw [dif_neg hkn, dif_neg hkn']
        exact add_hom_zero (S.c1 k.val) (S.c1_add k.val)
    · have hkn : k.val ≠ d - (n + 1) := by omega
      rw [dif_neg hk1, dif_neg hkn]

private theorem hPow_fundTotal_zero_deg_pos {d : Nat} (S : ProjectiveChowSystem d) :
    0 < S.deg (hPow S d (fundTotal S) ⟨0, Nat.zero_lt_succ d⟩) := by
  rw [hPow_fundTotal_eq S d (Nat.le_refl d) ⟨0, Nat.zero_lt_succ d⟩]
  have h0 : (0 : Nat) = d - d := (Nat.sub_self d).symm
  rw [dif_pos h0]
  exact S.deg_pos

/-! ## Section 3: Part 1 — Ring Homomorphism and Injectivity of `evalOp S` -/

private theorem evalOp_one {d : Nat} (S : ProjectiveChowSystem d) (x : TotalCycle S) :
    evalOp S tpOne x = x := by
  unfold evalOp
  rw [sumTotal_single S (d + 1) 0 (Nat.zero_lt_succ d)]
  · rw [dif_pos (Nat.zero_lt_succ d)]
    change totalIntScale S (if (0 : Nat) = 0 then 1 else 0) x = x
    rw [if_pos rfl, totalIntScale_one]
  · intro i hi hne
    rw [dif_pos hi]
    change totalIntScale S (if i = 0 then 1 else 0) (hPow S i x) = totalZero S
    rw [if_neg hne, totalIntScale_zero]

private theorem evalOp_T {d : Nat} (S : ProjectiveChowSystem d) (x : TotalCycle S) :
    evalOp S tpT x = hMap S x := by
  cases d with
  | zero =>
    unfold evalOp
    change totalAdd S (totalZero S) (if h : 0 < 1 then totalIntScale S (tpT ⟨0, h⟩) x else totalZero S) = hMap S x
    rw [dif_pos (by decide), totalAdd_zero_left]
    change totalIntScale S (if (0 : Nat) = 1 then 1 else 0) x = hMap S x
    rw [if_neg (by decide), totalIntScale_zero]
    funext k
    unfold hMap totalZero
    have hk : ¬ (k.val + 1 < 1) := by omega
    rw [dif_neg hk]
  | succ m =>
    unfold evalOp
    rw [sumTotal_single S (m + 2) 1 (by omega)]
    · rw [dif_pos (by omega)]
      change totalIntScale S (if (1 : Nat) = 1 then 1 else 0) (hMap S x) = hMap S x
      rw [if_pos rfl, totalIntScale_one]
    · intro i hi hne
      rw [dif_pos hi]
      change totalIntScale S (if i = 1 then 1 else 0) (hPow S i x) = totalZero S
      rw [if_neg hne, totalIntScale_zero]

private theorem evalOp_add {d : Nat} (S : ProjectiveChowSystem d)
    (P Q : TruncPoly d) (x : TotalCycle S) :
    evalOp S (tpAdd P Q) x = totalAdd S (evalOp S P x) (evalOp S Q x) := by
  unfold evalOp tpAdd
  rw [← sumTotal_add]
  apply sumTotal_congr
  intro i hi
  rw [dif_pos hi, dif_pos hi, dif_pos hi, totalIntScale_add_left]

private theorem sumTotal_triangular_reorg {d : Nat} (S : ProjectiveChowSystem d)
    (M : Nat) (F : Nat → Nat → TotalCycle S) :
    sumTotal S M (fun k => sumTotal S (k + 1) (fun i => F i (k - i))) =
    sumTotal S M (fun i => sumTotal S M (fun j => if i + j < M then F i j else totalZero S)) := by
  induction M with
  | zero => rfl
  | succ n ih =>
    change totalAdd S (sumTotal S n (fun k => sumTotal S (k + 1) (fun i => F i (k - i))))
      (sumTotal S (n + 1) (fun i => F i (n - i))) =
      sumTotal S (n + 1) (fun i => sumTotal S (n + 1) (fun j => if i + j < n + 1 then F i j else totalZero S))
    rw [ih]
    -- Split the RHS outer sum at i = n and split each inner sum into (i + j < n) + (i + j = n)
    have hrhs_inner : ∀ i, i < n + 1 →
        sumTotal S (n + 1) (fun j => if i + j < n + 1 then F i j else totalZero S) =
        totalAdd S
          (sumTotal S n (fun j => if i + j < n then F i j else totalZero S))
          (F i (n - i)) := by
      intro i hi
      have hsplit : ∀ j, j < n + 1 →
          (if i + j < n + 1 then F i j else totalZero S) =
          totalAdd S
            (if i + j < n then F i j else totalZero S)
            (if j = n - i then F i (n - i) else totalZero S) := by
        intro j hj
        by_cases hlt : i + j < n
        · have hlt1 : i + j < n + 1 := Nat.lt_succ_of_lt hlt
          have hne : j ≠ n - i := by omega
          rw [if_pos hlt1, if_pos hlt, if_neg hne, totalAdd_zero_right]
        · by_cases heq : i + j = n
          · have hlt1 : i + j < n + 1 := by omega
            have hjeq : j = n - i := by omega
            rw [if_pos hlt1, if_neg hlt, if_pos hjeq, totalAdd_zero_left, hjeq]
          · have hge : ¬ (i + j < n + 1) := by omega
            have hne : j ≠ n - i := by omega
            rw [if_neg hge, if_neg hlt, if_neg hne, totalAdd_zero_right]
      rw [sumTotal_congr S (n + 1) _ _ hsplit, sumTotal_add]
      have hpart1 : sumTotal S (n + 1) (fun j => if i + j < n then F i j else totalZero S) =
          sumTotal S n (fun j => if i + j < n then F i j else totalZero S) := by
        change totalAdd S (sumTotal S n (fun j => if i + j < n then F i j else totalZero S))
          (if i + n < n then F i n else totalZero S) = _
        rw [if_neg (by omega), totalAdd_zero_right]
      have hpart2 : sumTotal S (n + 1) (fun j => if j = n - i then F i (n - i) else totalZero S) =
          F i (n - i) := by
        rw [sumTotal_single S (n + 1) (n - i) (by omega)]
        · rw [if_pos rfl]
        · intro j _ hne; rw [if_neg hne]
      rw [hpart1, hpart2]
    rw [sumTotal_congr S (n + 1) _ _ hrhs_inner, sumTotal_add]
    have hfirst : sumTotal S (n + 1) (fun i => sumTotal S n (fun j => if i + j < n then F i j else totalZero S)) =
        sumTotal S n (fun i => sumTotal S n (fun j => if i + j < n then F i j else totalZero S)) := by
      change totalAdd S (sumTotal S n (fun i => sumTotal S n (fun j => if i + j < n then F i j else totalZero S)))
        (sumTotal S n (fun j => if n + j < n then F n j else totalZero S)) = _
      have hz : sumTotal S n (fun j => if n + j < n then F n j else totalZero S) = totalZero S := by
        rw [sumTotal_congr S n _ (fun _ => totalZero S) (fun j _ => if_neg (by omega))]
        exact sumTotal_zero S n
      rw [hz, totalAdd_zero_right]
    rw [hfirst]

private theorem evalOp_mul {d : Nat} (S : ProjectiveChowSystem d)
    (P Q : TruncPoly d) (x : TotalCycle S) :
    evalOp S (tpMul P Q) x = evalOp S P (evalOp S Q x) := by
  -- Expand LHS into triangular double sum
  have hlhs : evalOp S (tpMul P Q) x =
      sumTotal S (d + 1) (fun k => sumTotal S (k + 1) (fun i =>
        if hi : i < d + 1 then
          if hki : k - i < d + 1 then
            totalIntScale S (P ⟨i, hi⟩ * Q ⟨k - i, hki⟩) (hPow S (i + (k - i)) x)
          else totalZero S
        else totalZero S)) := by
    unfold evalOp tpMul
    apply sumTotal_congr
    intro k hk
    rw [dif_pos hk, sumTotal_sumInt]
    apply sumTotal_congr
    intro i hi
    dsimp only at hi
    have hi' : i < d + 1 := by omega
    have hki : k - i < d + 1 := by omega
    have hki_fin : (⟨k, hk⟩ : Fin (d + 1)).val - i < d + 1 := hki
    rw [dif_pos hi', dif_pos hki_fin, dif_pos hi', dif_pos hki]
    have hik : i + (k - i) = k := by omega
    rw [hik]
  -- Reorganize LHS by sumTotal_triangular_reorg
  let F : Nat → Nat → TotalCycle S := fun i j =>
    if hi : i < d + 1 then
      if hj : j < d + 1 then
        totalIntScale S (P ⟨i, hi⟩ * Q ⟨j, hj⟩) (hPow S (i + j) x)
      else totalZero S
    else totalZero S
  rw [hlhs, sumTotal_triangular_reorg S (d + 1) F]
  -- Expand RHS into square double sum and show terms with i + j >= d + 1 vanish
  unfold evalOp
  apply sumTotal_congr
  intro i hi
  rw [dif_pos hi, hPow_sumTotal, sumTotal_intScale]
  apply sumTotal_congr
  intro j hj
  rw [dif_pos hj, hPow_intScale, ← totalIntScale_mul, ← hPow_add]
  dsimp only [F]
  rw [dif_pos hi, dif_pos hj]
  by_cases hij : i + j < d + 1
  · rw [if_pos hij]
  · rw [if_neg hij, hPow_ge_nilpotent S (i + j) (by omega) x, totalIntScale_zero_arg]

private theorem hPow_fundTotal_torsion_free {d : Nat} (S : ProjectiveChowSystem d)
    (j : Fin (d + 1)) (m : Int)
    (h : totalIntScale S m (hPow S j.val (fundTotal S)) = totalZero S) : m = 0 := by
  have h1 := congrArg (hPow S (d - j.val)) h
  rw [hPow_intScale, ← hPow_add, show d - j.val + j.val = d by omega, hPow_zero_arg] at h1
  have h0 := congrArg (fun u : TotalCycle S => S.deg (u ⟨0, Nat.zero_lt_succ d⟩)) h1
  change S.deg (intScale m (hPow S d (fundTotal S) ⟨0, Nat.zero_lt_succ d⟩)) = S.deg 0 at h0
  have hdeg0 : S.deg 0 = 0 := by
    have hz : S.deg 0 + S.deg 0 = S.deg 0 + 0 := by rw [← S.deg_add 0 0, zero_add, Int.add_zero]
    omega
  rw [deg_intScale, hdeg0] at h0
  have hpos := hPow_fundTotal_zero_deg_pos S
  have hne : S.deg (hPow S d (fundTotal S) ⟨0, Nat.zero_lt_succ d⟩) ≠ 0 := by omega
  rcases Int.mul_eq_zero.mp h0 with hm | hd
  · exact hm
  · exact absurd hd hne

private theorem evalOp_fundTotal_coord {d : Nat} (S : ProjectiveChowSystem d)
    (P : TruncPoly d) (j : Fin (d + 1)) :
    evalOp S P (fundTotal S) ⟨d - j.val, by omega⟩ =
    intScale (P j) (S.iterC1Fund j.val (Nat.lt_succ_iff.mp j.isLt)) := by
  unfold evalOp
  rw [sumTotal_eval_coord S (d + 1) _ ⟨d - j.val, by omega⟩ j.val j.isLt]
  · rw [dif_pos j.isLt]
    change intScale (P j) (hPow S j.val (fundTotal S) ⟨d - j.val, by omega⟩) = _
    rw [hPow_fundTotal_eq S j.val (Nat.lt_succ_iff.mp j.isLt) ⟨d - j.val, by omega⟩, dif_pos rfl]
  · intro i hi hne
    rw [dif_pos hi]
    change intScale (P ⟨i, hi⟩) (hPow S i (fundTotal S) ⟨d - j.val, by omega⟩) = 0
    have hne' : ¬ ((⟨d - j.val, by omega⟩ : Fin (d + 1)).val = d - i) := by dsimp only; omega
    rw [hPow_fundTotal_eq S i (Nat.lt_succ_iff.mp hi) ⟨d - j.val, by omega⟩,
      dif_neg hne', intScale_zero_arg]

private theorem evalOp_fundTotal_inj {d : Nat} (S : ProjectiveChowSystem d)
    (P Q : TruncPoly d) (h : evalOp S P (fundTotal S) = evalOp S Q (fundTotal S)) : P = Q := by
  funext j
  have hcoord := congrArg (fun u : TotalCycle S => u ⟨d - j.val, by omega⟩) h
  rw [evalOp_fundTotal_coord S P j, evalOp_fundTotal_coord S Q j] at hcoord
  have hdiff : totalIntScale S (P j - Q j) (hPow S j.val (fundTotal S)) = totalZero S := by
    funext k
    change intScale (P j - Q j) (hPow S j.val (fundTotal S) k) = 0
    rw [hPow_fundTotal_eq S j.val (Nat.lt_succ_iff.mp j.isLt) k]
    by_cases hk : k.val = d - j.val
    · rw [dif_pos hk, eq_rec_intScale]
      have hsub : intScale (P j - Q j) (S.iterC1Fund j.val (Nat.lt_succ_iff.mp j.isLt)) = 0 := by
        rw [show P j - Q j = P j + -(Q j) by omega, intScale_add_left, intScale_neg_left,
          hcoord, add_neg_cancel]
      rw [hsub, eq_rec_zero]
    · rw [dif_neg hk, intScale_zero_arg]
  have h0 := hPow_fundTotal_torsion_free S j (P j - Q j) hdiff
  omega

private theorem part1_main (d : Nat) (S : ProjectiveChowSystem d) :
    (∀ x, hPow S (d + 1) x = totalZero S) ∧
    (hPow S d (fundTotal S) ≠ totalZero S) ∧
    (∀ x, evalOp S tpOne x = x) ∧
    (∀ x, evalOp S tpT x = hMap S x) ∧
    (∀ P Q x, evalOp S (tpAdd P Q) x = totalAdd S (evalOp S P x) (evalOp S Q x)) ∧
    (∀ P Q x, evalOp S (tpMul P Q) x = evalOp S P (evalOp S Q x)) ∧
    (∀ P Q, (∀ x, evalOp S P x = evalOp S Q x) → P = Q) ∧
    (∀ P Q, evalOp S P (fundTotal S) = evalOp S Q (fundTotal S) → P = Q) ∧
    (∀ (j : Fin (d + 1)) (m : Int),
      totalIntScale S m (hPow S j.val (fundTotal S)) = totalZero S → m = 0) := by
  refine ⟨hPow_nilpotent S, ?_, evalOp_one S, evalOp_T S, evalOp_add S, evalOp_mul S,
    fun P Q h => evalOp_fundTotal_inj S P Q (h (fundTotal S)),
    evalOp_fundTotal_inj S, hPow_fundTotal_torsion_free S⟩
  intro h
  have h0 := hPow_fundTotal_torsion_free S ⟨d, Nat.lt_succ_self d⟩ 1 (by
    rw [totalIntScale_one]; exact h)
  omega

/-! ## Section 4: Part 2 — Proper Pushforward and Projection Formula -/

private theorem pushTotal_zero {d n : Nat} {hdn : d ≤ n}
    {S : ProjectiveChowSystem d} {T : ProjectiveChowSystem n}
    (F : ProperPushforward hdn S T) :
    pushTotal F (totalZero S) = totalZero T := by
  funext k
  unfold pushTotal totalZero
  by_cases hk : k.val < d + 1
  · rw [dif_pos hk]; exact add_hom_zero (F.push k.val) (F.push_add k.val)
  · rw [dif_neg hk]

private theorem pushTotal_add {d n : Nat} {hdn : d ≤ n}
    {S : ProjectiveChowSystem d} {T : ProjectiveChowSystem n}
    (F : ProperPushforward hdn S T) (x y : TotalCycle S) :
    pushTotal F (totalAdd S x y) = totalAdd T (pushTotal F x) (pushTotal F y) := by
  funext k
  unfold pushTotal totalAdd; dsimp only
  by_cases hk : k.val < d + 1
  · rw [dif_pos hk, dif_pos hk, dif_pos hk]; exact F.push_add k.val _ _
  · rw [dif_neg hk, dif_neg hk, dif_neg hk]; exact (add_zero (0 : T.A k.val)).symm

private theorem pushTotal_intScale {d n : Nat} {hdn : d ≤ n}
    {S : ProjectiveChowSystem d} {T : ProjectiveChowSystem n}
    (F : ProperPushforward hdn S T) (m : Int) (x : TotalCycle S) :
    pushTotal F (totalIntScale S m x) = totalIntScale T m (pushTotal F x) := by
  funext k
  unfold pushTotal totalIntScale; dsimp only
  by_cases hk : k.val < d + 1
  · rw [dif_pos hk, dif_pos hk]; exact intScale_hom (F.push k.val) (F.push_add k.val) m _
  · rw [dif_neg hk, dif_neg hk]; exact (intScale_zero_arg m).symm

private theorem pushTotal_hMap {d n : Nat} {hdn : d ≤ n}
    {S : ProjectiveChowSystem d} {T : ProjectiveChowSystem n}
    (F : ProperPushforward hdn S T) (x : TotalCycle S) :
    pushTotal F (hMap S x) = hMap T (pushTotal F x) := by
  funext k
  unfold pushTotal hMap; dsimp only
  by_cases hk : k.val < d + 1
  · rw [dif_pos hk]
    by_cases hk1 : k.val + 1 < d + 1
    · have hk1n : k.val + 1 < n + 1 := by omega
      rw [dif_pos hk1, dif_pos hk1n, dif_pos hk1]
      exact F.push_c1 k.val _
    · rw [dif_neg hk1]
      by_cases hk1n : k.val + 1 < n + 1
      · rw [dif_pos hk1n, dif_neg hk1]
        rw [add_hom_zero (F.push k.val) (F.push_add k.val),
          add_hom_zero (T.c1 k.val) (T.c1_add k.val)]
      · rw [dif_neg hk1n]
        exact add_hom_zero (F.push k.val) (F.push_add k.val)
  · rw [dif_neg hk]
    by_cases hk1n : k.val + 1 < n + 1
    · have hk1 : ¬ (k.val + 1 < d + 1) := by omega
      rw [dif_pos hk1n, dif_neg hk1]
      exact (add_hom_zero (T.c1 k.val) (T.c1_add k.val)).symm
    · rw [dif_neg hk1n]

private theorem pushTotal_hPow {d n : Nat} {hdn : d ≤ n}
    {S : ProjectiveChowSystem d} {T : ProjectiveChowSystem n}
    (F : ProperPushforward hdn S T) (j : Nat) (x : TotalCycle S) :
    pushTotal F (hPow S j x) = hPow T j (pushTotal F x) := by
  induction j with
  | zero => rfl
  | succ m ih =>
    change pushTotal F (hMap S (hPow S m x)) = hMap T (hPow T m (pushTotal F x))
    rw [pushTotal_hMap, ih]

private theorem pushTotal_sumTotal {d n : Nat} {hdn : d ≤ n}
    {S : ProjectiveChowSystem d} {T : ProjectiveChowSystem n}
    (F : ProperPushforward hdn S T) (m : Nat) (f : Nat → TotalCycle S) :
    pushTotal F (sumTotal S m f) = sumTotal T m (fun i => pushTotal F (f i)) := by
  induction m with
  | zero => exact pushTotal_zero F
  | succ k ih =>
    change pushTotal F (totalAdd S (sumTotal S k f) (f k)) =
      totalAdd T (sumTotal T k (fun i => pushTotal F (f i))) (pushTotal F (f k))
    rw [pushTotal_add, ih]

private theorem sumTotal_pad_zero {n : Nat} (T : ProjectiveChowSystem n)
    (a b : Nat) (hab : a ≤ b) (f : Nat → TotalCycle T)
    (hzero : ∀ i, a ≤ i → i < b → f i = totalZero T) :
    sumTotal T b f = sumTotal T a f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction k with
  | zero => rfl
  | succ r ih =>
    change totalAdd T (sumTotal T (a + r) f) (f (a + r)) = sumTotal T a f
    rw [ih (fun i hi1 hi2 => hzero i hi1 (Nat.lt_succ_of_lt hi2)),
      hzero (a + r) (Nat.le_add_right a r) (Nat.lt_succ_self (a + r)), totalAdd_zero_right]

private theorem part2_main (d n : Nat) (hdn : d ≤ n)
    (S : ProjectiveChowSystem d) (T : ProjectiveChowSystem n)
    (F : ProperPushforward hdn S T) :
    (∀ P x, pushTotal F (evalOp S P x) = evalOp T (padPoly P) (pushTotal F x)) ∧
    (0 < T.deg (F.push 0 (hPow S d (fundTotal S) ⟨0, Nat.zero_lt_succ d⟩))) := by
  constructor
  · intro P x
    unfold evalOp padPoly
    rw [pushTotal_sumTotal, sumTotal_pad_zero T (d + 1) (n + 1) (Nat.succ_le_succ hdn)]
    · apply sumTotal_congr
      intro i hi
      have hin : i < n + 1 := by omega
      rw [dif_pos hi, dif_pos hin, dif_pos hi, pushTotal_intScale, pushTotal_hPow]
    · intro i hi1 hi2
      have hni : ¬ (i < d + 1) := by omega
      rw [dif_pos hi2, dif_neg hni, totalIntScale_zero]
  · rw [F.push_deg]
    exact hPow_fundTotal_zero_deg_pos S

/-! ## Section 5: Parts 3 & 4 — Smooth Quadric Surface `Q ⊂ ℙ³` and `ℙ^d` Family Witnesses -/

private abbrev mkAddCommGroup {G : Type} (zero : G) (add : G → G → G) (neg : G → G)
    (add_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (zero_add : ∀ a, add zero a = a)
    (add_zero : ∀ a, add a zero = a)
    (add_comm : ∀ a b, add a b = add b a)
    (neg_add_cancel : ∀ a, add (neg a) a = zero) : AddCommGroup G :=
  letI : Zero G := ⟨zero⟩
  letI : Add G := ⟨add⟩
  letI : Neg G := ⟨neg⟩
  { add := add, add_assoc := add_assoc, zero := zero, zero_add := zero_add,
    add_zero := add_zero, nsmul := nsmulRec, add_comm := add_comm,
    neg := neg, zsmul := zsmulRec, neg_add_cancel := neg_add_cancel }

private instance instACGInt : AddCommGroup Int :=
  mkAddCommGroup 0 Int.add Int.neg
    Int.add_assoc Int.zero_add Int.add_zero Int.add_comm Int.add_left_neg

private instance instACGInt2 : AddCommGroup (Int × Int) :=
  mkAddCommGroup (0, 0)
    (fun a b => (a.1 + b.1, a.2 + b.2))
    (fun a => (-a.1, -a.2))
    (fun _ _ _ => Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _))
    (fun _ => Prod.ext (Int.zero_add _) (Int.zero_add _))
    (fun _ => Prod.ext (Int.add_zero _) (Int.add_zero _))
    (fun _ _ => Prod.ext (Int.add_comm _ _) (Int.add_comm _ _))
    (fun _ => Prod.ext (Int.add_left_neg _) (Int.add_left_neg _))

private def quadricA : Nat → Type
  | 1 => Int × Int
  | _ => Int

private abbrev quadricInstA : ∀ k, AddCommGroup (quadricA k)
  | 0 => instACGInt
  | 1 => instACGInt2
  | _ + 2 => instACGInt

private def quadricC1 : ∀ k, quadricA (k + 1) → quadricA k
  | 0, x => x.1 + x.2
  | 1, x => (x, x)
  | _ + 2, _ => (0 : Int)

private def quadricIter : (j : Nat) → (hj : j ≤ 2) → quadricA (2 - j)
  | 0, _ => (1 : Int)
  | 1, _ => ((1 : Int), (1 : Int))
  | 2, _ => (2 : Int)
  | n + 3, hj => absurd hj (by omega)

/-- Smooth quadric surface `Q ≅ ℙ¹ × ℙ¹ ⊂ ℙ³` (`d = 2`, `deg(Q) = 2`, `A₁(Q) = ℤ L₁ ⊕ ℤ L₂`). -/
private def quadricSystem : ProjectiveChowSystem 2 where
  A := quadricA
  instA := quadricInstA
  fund := (1 : Int)
  c1 := quadricC1
  c1_add k x y := by
    match k with
    | 0 => change (x.1 + y.1) + (x.2 + y.2) = (x.1 + x.2) + (y.1 + y.2); omega
    | 1 => rfl
    | _ + 2 => change (0 : Int) = 0 + 0; rfl
  deg x := x
  deg_add _ _ := rfl
  iterC1Fund := quadricIter
  iterC1Fund_zero := rfl
  iterC1Fund_succ j hj := by
    match j with
    | 0 => rfl
    | 1 => rfl
    | n + 2 => omega
  deg_pos := by change (0 : Int) < 2; decide

private theorem part3_main :
    ∃ (S : ProjectiveChowSystem 2),
      S.deg (hPow S 2 (fundTotal S) ⟨0, by decide⟩) = 2 ∧
      (∃ α : S.A 1, α ≠ 0 ∧ S.c1 0 α = 0) ∧
      (∀ P Q, (∀ x, evalOp S P x = evalOp S Q x) → P = Q) := by
  refine ⟨quadricSystem, ?_, ?_, (part1_main 2 quadricSystem).2.2.2.2.2.2.1⟩
  · rw [hPow_fundTotal_eq quadricSystem 2 (Nat.le_refl 2) ⟨0, by decide⟩, dif_pos rfl]
    rfl
  · refine ⟨((1 : Int), (-1 : Int)), ?_, rfl⟩
    intro h
    have h1 : (1 : Int) = 0 := congrArg Prod.fst h
    omega

/-- Projective space `ℙ^d` Chow system (`deg(ℙ^d) = 1`, `A_k(ℙ^d) = ℤ`). -/
private def pnSystem (d : Nat) : ProjectiveChowSystem d where
  A _ := Int
  instA _ := instACGInt
  fund := (1 : Int)
  c1 _ x := x
  c1_add _ _ _ := rfl
  deg x := x
  deg_add _ _ := rfl
  iterC1Fund _ _ := (1 : Int)
  iterC1Fund_zero := rfl
  iterC1Fund_succ j hj := (eq_rec_const _ (1 : Int)).symm
  deg_pos := by
    change (0 : Int) < Eq.rec (motive := fun _ _ => Int) (1 : Int) (Nat.sub_self d)
    rw [eq_rec_const]
    decide

private theorem part4_main (d : Nat) :
    ∃ (S : ProjectiveChowSystem d),
      S.deg (hPow S d (fundTotal S) ⟨0, Nat.zero_lt_succ d⟩) = 1 ∧
      (∀ P Q, (∀ x, evalOp S P x = evalOp S Q x) → P = Q) := by
  refine ⟨pnSystem d, ?_, (part1_main d (pnSystem d)).2.2.2.2.2.2.1⟩
  rw [hPow_fundTotal_eq (pnSystem d) d (Nat.le_refl d) ⟨0, Nat.zero_lt_succ d⟩]
  have h0 : (0 : Nat) = d - d := (Nat.sub_self d).symm
  rw [dif_pos h0]
  exact eq_rec_const h0.symm (1 : Int)

/-! ## Section 6: Assembly of `OMA.S_mo_95204.main` -/

private theorem main_proved : type_of% @OMA.S_mo_95204.main :=
  ⟨part1_main, part2_main, part3_main, part4_main⟩

end OMA.P_mo_95204

theorem OMA.solution : type_of% @OMA.S_mo_95204.main :=
  OMA.P_mo_95204.main_proved
