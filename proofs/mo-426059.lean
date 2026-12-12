import OMAStatements.S_mo_426059

open OMA.S_mo_426059

namespace OMA.P_mo_426059

/-! ### Basic Integral Domain & Finite Sum Lemmas -/

private theorem dom_add_zero (K : IDomain) (a : K.carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem dom_add_right_neg (K : IDomain) (a : K.carrier) : K.add a (K.neg a) = K.zero := by
  rw [K.add_comm, K.add_left_neg]

private theorem dom_mul_one (K : IDomain) (a : K.carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private theorem dom_right_distrib (K : IDomain) (a b c : K.carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

private theorem dom_mul_zero (K : IDomain) (a : K.carrier) : K.mul a K.zero = K.zero := by
  have h1 : K.add (K.mul a K.zero) (K.mul a K.zero) = K.mul a K.zero := by
    rw [← K.left_distrib, K.zero_add]
  have h2 := congrArg (K.add (K.neg (K.mul a K.zero))) h1
  rw [← K.add_assoc, K.add_left_neg, K.zero_add] at h2
  exact h2

private theorem dom_zero_mul (K : IDomain) (a : K.carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, dom_mul_zero]

private theorem dom_neg_unique (K : IDomain) {a b : K.carrier}
    (h : K.add b a = K.zero) : b = K.neg a := by
  have h1 := congrArg (fun t => K.add t (K.neg a)) h
  rw [K.add_assoc, dom_add_right_neg, dom_add_zero, K.zero_add] at h1
  exact h1

private theorem dom_neg_zero (K : IDomain) : K.neg K.zero = K.zero := by
  symm
  exact dom_neg_unique K (K.zero_add K.zero)

private theorem dom_mul_neg (K : IDomain) (a b : K.carrier) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  apply dom_neg_unique K
  rw [← K.left_distrib, K.add_left_neg, dom_mul_zero]

private theorem dom_neg_mul (K : IDomain) (a b : K.carrier) :
    K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, dom_mul_neg, K.mul_comm]

private theorem dom_sub_eq_zero (K : IDomain) {a b : K.carrier}
    (h : K.add a (K.neg b) = K.zero) : a = b := by
  have h1 := congrArg (fun t => K.add t b) h
  rw [K.add_assoc, K.add_left_neg, dom_add_zero, K.zero_add] at h1
  exact h1

private theorem dom_neg_ne_zero (K : IDomain) {a : K.carrier} (ha : a ≠ K.zero) :
    K.neg a ≠ K.zero := by
  intro h
  have h1 := congrArg (fun t => K.add t a) h
  rw [K.add_left_neg, K.zero_add] at h1
  exact ha h1.symm

private def domPow (K : IDomain) (a : K.carrier) : Nat → K.carrier
  | 0 => K.one
  | k + 1 => K.mul (domPow K a k) a

private theorem domPow_eq_zero (K : IDomain) (a : K.carrier) (k : Nat) :
    domPow K a (k + 1) = K.zero → a = K.zero := by
  induction k with
  | zero =>
    intro h
    change K.mul K.one a = K.zero at h
    rw [K.one_mul] at h
    exact h
  | succ k ih =>
    intro h
    change K.mul (domPow K a (k + 1)) a = K.zero at h
    rcases K.mul_eq_zero _ _ h with h1 | h2
    · exact ih h1
    · exact h2

private theorem domSumFin_congr (K : IDomain) {n : Nat} {f g : Fin n → K.carrier}
    (h : ∀ i, f i = g i) : domSumFin K n f = domSumFin K n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change K.add (domSumFin K n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (f ⟨n, Nat.lt_succ_self n⟩) =
      K.add (domSumFin K n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (g ⟨n, Nat.lt_succ_self n⟩)
    rw [ih (fun i => h _), h _]

private theorem domSumFin_zero (K : IDomain) (n : Nat) (f : Fin n → K.carrier)
    (hf : ∀ i, f i = K.zero) : domSumFin K n f = K.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change K.add (domSumFin K n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (f ⟨n, Nat.lt_succ_self n⟩) = K.zero
    rw [ih _ (fun i => hf _), hf _, K.zero_add]

private theorem domSumFin_single (K : IDomain) (n : Nat) (f : Fin n → K.carrier)
    (k : Fin n) (hf : ∀ i : Fin n, i.val ≠ k.val → f i = K.zero) :
    domSumFin K n f = f k := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ k.isLt)
  | succ n ih =>
    change K.add (domSumFin K n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (f ⟨n, Nat.lt_succ_self n⟩) = f k
    match Nat.decEq k.val n with
    | isTrue hkn =>
      have hRest : domSumFin K n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = K.zero := by
        apply domSumFin_zero
        intro i
        exact hf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (fun h => Nat.ne_of_lt i.isLt (h.trans hkn))
      rw [hRest, K.zero_add]
      exact congrArg f (Fin.ext hkn.symm)
    | isFalse hkn =>
      have hLt : k.val < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) hkn
      have hLast : f ⟨n, Nat.lt_succ_self n⟩ = K.zero :=
        hf ⟨n, Nat.lt_succ_self n⟩ (fun h => hkn h.symm)
      rw [hLast, dom_add_zero]
      exact ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨k.val, hLt⟩
        (fun i hi => hf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ hi)

private theorem domSumFin_add (K : IDomain) (n : Nat) (f g : Fin n → K.carrier) :
    domSumFin K n (fun i => K.add (f i) (g i)) = K.add (domSumFin K n f) (domSumFin K n g) := by
  induction n with
  | zero => exact (K.zero_add K.zero).symm
  | succ n ih =>
    change K.add (domSumFin K n (fun i => K.add (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
        (K.add (f ⟨n, Nat.lt_succ_self n⟩) (g ⟨n, Nat.lt_succ_self n⟩)) =
      K.add (K.add (domSumFin K n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (f ⟨n, Nat.lt_succ_self n⟩))
        (K.add (domSumFin K n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (g ⟨n, Nat.lt_succ_self n⟩))
    rw [ih]
    rw [K.add_assoc, ← K.add_assoc (domSumFin K n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)),
        K.add_comm (domSumFin K n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
          (f ⟨n, Nat.lt_succ_self n⟩),
        K.add_assoc (f ⟨n, Nat.lt_succ_self n⟩), ← K.add_assoc]

private theorem domSumFin_neg (K : IDomain) (n : Nat) (f : Fin n → K.carrier) :
    domSumFin K n (fun i => K.neg (f i)) = K.neg (domSumFin K n f) := by
  apply dom_neg_unique K
  rw [← domSumFin_add]
  exact domSumFin_zero K n _ (fun i => K.add_left_neg (f i))

/-! ### Part 1: Truncated Polynomial Algebras `K[t]/(t^m)` and Surjection Criterion -/

private def truncZero (K : IDomain) (m : Nat) : TruncPoly K m := fun _ => K.zero

private def truncT (K : IDomain) (m : Nat) : TruncPoly K m :=
  fun i => if i.val = 1 then K.one else K.zero

private def truncPow (K : IDomain) (m : Nat) (p : TruncPoly K m) : Nat → TruncPoly K m
  | 0 => truncOne K m
  | k + 1 => truncMul K m (truncPow K m p k) p

private def truncSum (K : IDomain) (m : Nat) : (n : Nat) → (Fin n → TruncPoly K m) → TruncPoly K m
  | 0, _ => truncZero K m
  | n + 1, f => truncAdd K m (truncSum K m n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                             (f ⟨n, Nat.lt_succ_self n⟩)

private theorem truncSum_eval (K : IDomain) (m n : Nat) (f : Fin n → TruncPoly K m) (r : Fin m) :
    truncSum K m n f r = domSumFin K n (fun i => f i r) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change K.add (truncSum K m n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) r)
        (f ⟨n, Nat.lt_succ_self n⟩ r) =
      K.add (domSumFin K n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ r))
        (f ⟨n, Nat.lt_succ_self n⟩ r)
    rw [ih]

private theorem truncHom_zero (K : IDomain) {n m : Nat} (φ : TruncAlgHom K n m) :
    φ.toFun (truncZero K n) = truncZero K m := by
  have hZ : truncZero K n = truncSmul K n K.zero (truncOne K n) := by
    funext i; exact (dom_zero_mul K _).symm
  rw [hZ, φ.map_smul, φ.map_one]
  funext i
  exact dom_zero_mul K _

private theorem truncHom_pow (K : IDomain) {n m : Nat} (φ : TruncAlgHom K n m)
    (p : TruncPoly K n) (k : Nat) :
    φ.toFun (truncPow K n p k) = truncPow K m (φ.toFun p) k := by
  induction k with
  | zero => exact φ.map_one
  | succ k ih =>
    change φ.toFun (truncMul K n (truncPow K n p k) p) =
      truncMul K m (truncPow K m (φ.toFun p) k) (φ.toFun p)
    rw [φ.map_mul, ih]

private theorem truncHom_sum (K : IDomain) {n m l : Nat} (φ : TruncAlgHom K n m)
    (f : Fin l → TruncPoly K n) :
    φ.toFun (truncSum K n l f) = truncSum K m l (fun i => φ.toFun (f i)) := by
  induction l with
  | zero => exact truncHom_zero K φ
  | succ l ih =>
    change φ.toFun (truncAdd K n (truncSum K n l (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (f ⟨l, Nat.lt_succ_self l⟩)) =
      truncAdd K m (truncSum K m l (fun i => φ.toFun (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
        (φ.toFun (f ⟨l, Nat.lt_succ_self l⟩))
    rw [φ.map_add, ih]

private theorem truncPow_T (K : IDomain) (n : Nat) (k : Nat) (r : Fin n) :
    truncPow K n (truncT K n) k r = if r.val = k then K.one else K.zero := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    change domSumFin K (r.val + 1) (fun j =>
      K.mul (truncPow K n (truncT K n) k ⟨j.val, Nat.lt_of_lt_of_le j.isLt r.isLt⟩)
            (truncT K n ⟨r.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le r.val j.val) r.isLt⟩)) =
      if r.val = k + 1 then K.one else K.zero
    match Nat.decEq r.val (k + 1) with
    | isTrue hr =>
      rw [if_pos hr]
      have hkLt : k < r.val + 1 := by rw [hr]; exact Nat.lt_succ_of_lt (Nat.lt_succ_self k)
      rw [domSumFin_single K (r.val + 1) _ ⟨k, hkLt⟩]
      · rw [ih, if_pos rfl]
        have hSub : r.val - k = 1 := by rw [hr]; exact Nat.add_sub_cancel_left k 1
        change K.mul K.one (if r.val - k = 1 then K.one else K.zero) = K.one
        rw [hSub, if_pos rfl, K.one_mul]
      · intro j hj
        rw [ih, if_neg hj, dom_zero_mul]
    | isFalse hr =>
      rw [if_neg hr]
      apply domSumFin_zero
      intro j
      rw [ih]
      match Nat.decEq j.val k with
      | isTrue hjk =>
        rw [if_pos hjk]
        have hSubNe : r.val - j.val ≠ 1 := by
          intro h1
          have hLe : j.val ≤ r.val := Nat.le_of_lt_succ j.isLt
          have hEq : r.val = j.val + 1 := by
            have := Nat.add_sub_of_le hLe
            rw [h1] at this
            exact this.symm
          exact hr (hEq.trans (congrArg Nat.succ hjk))
        change K.mul K.one (if r.val - j.val = 1 then K.one else K.zero) = K.zero
        rw [if_neg hSubNe, dom_mul_zero]
      | isFalse hjk =>
        rw [if_neg hjk, dom_zero_mul]

private theorem trunc_expand (K : IDomain) (n : Nat) (p : TruncPoly K n) :
    p = truncSum K n n (fun j => truncSmul K n (p j) (truncPow K n (truncT K n) j.val)) := by
  funext r
  rw [truncSum_eval]
  symm
  rw [domSumFin_single K n _ r]
  · change K.mul (p r) (truncPow K n (truncT K n) r.val r) = p r
    rw [truncPow_T, if_pos rfl, dom_mul_one]
  · intro j hj
    change K.mul (p j) (truncPow K n (truncT K n) j.val r) = K.zero
    rw [truncPow_T, if_neg (fun h => hj h.symm), dom_mul_zero]

private theorem truncPow_zero_coeff (K : IDomain) (m : Nat) (hm : 0 < m)
    (u : TruncPoly K m) (k : Nat) :
    truncPow K m u k ⟨0, hm⟩ = domPow K (u ⟨0, hm⟩) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change K.add K.zero (K.mul (truncPow K m u k ⟨0, hm⟩) (u ⟨0, hm⟩)) =
      K.mul (domPow K (u ⟨0, hm⟩) k) (u ⟨0, hm⟩)
    rw [K.zero_add, ih]

private theorem truncPow_vanish_below (K : IDomain) (m : Nat) (hm : 0 < m)
    (u : TruncPoly K m) (hu0 : u ⟨0, hm⟩ = K.zero) :
    ∀ (k : Nat) (r : Fin m), r.val < k → truncPow K m u k r = K.zero := by
  intro k
  induction k with
  | zero => intro r hr; exact False.elim (Nat.not_lt_zero _ hr)
  | succ k ih =>
    intro r hr
    change domSumFin K (r.val + 1) (fun j =>
      K.mul (truncPow K m u k ⟨j.val, Nat.lt_of_lt_of_le j.isLt r.isLt⟩)
            (u ⟨r.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le r.val j.val) r.isLt⟩)) = K.zero
    apply domSumFin_zero
    intro j
    match Nat.decLt j.val k with
    | isTrue hjk =>
      rw [ih ⟨j.val, Nat.lt_of_lt_of_le j.isLt r.isLt⟩ hjk, dom_zero_mul]
    | isFalse hjk =>
      have hkLe : k ≤ j.val := Nat.le_of_not_lt hjk
      have hjLe : j.val ≤ r.val := Nat.le_of_lt_succ j.isLt
      have hrLe : r.val ≤ k := Nat.le_of_lt_succ hr
      have hrEqj : r.val = j.val := Nat.le_antisymm (Nat.le_trans hrLe hkLe) hjLe
      have hSub : r.val - j.val = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_eq hrEqj)
      have huZero : u ⟨r.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le r.val j.val) r.isLt⟩ = K.zero := by
        have hFin : (⟨r.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le r.val j.val) r.isLt⟩ : Fin m) = ⟨0, hm⟩ :=
          Fin.ext hSub
        rw [hFin, hu0]
      rw [huZero, dom_mul_zero]

private theorem truncPow_diag_coeff (K : IDomain) (m : Nat) (hm : 1 < m)
    (u : TruncPoly K m) (hu0 : u ⟨0, Nat.lt_trans (Nat.zero_lt_one) hm⟩ = K.zero) :
    ∀ (k : Nat) (hk : k < m), truncPow K m u k ⟨k, hk⟩ = domPow K (u ⟨1, hm⟩) k := by
  have hm0 : 0 < m := Nat.lt_trans Nat.zero_lt_one hm
  intro k
  induction k with
  | zero => intro hk; rfl
  | succ k ih =>
    intro hk
    change domSumFin K (k + 2) (fun j =>
      K.mul (truncPow K m u k ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)
            (u ⟨k + 1 - j.val, Nat.lt_of_le_of_lt (Nat.sub_le (k + 1) j.val) hk⟩)) =
      K.mul (domPow K (u ⟨1, hm⟩) k) (u ⟨1, hm⟩)
    rw [domSumFin_single K (k + 2) _ ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩]
    · have hkLt : k < m := Nat.lt_trans (Nat.lt_succ_self k) hk
      rw [ih hkLt]
      have hSub : k + 1 - k = 1 := Nat.add_sub_cancel_left k 1
      have hFin : (⟨k + 1 - k, Nat.lt_of_le_of_lt (Nat.sub_le (k + 1) k) hk⟩ : Fin m) = ⟨1, hm⟩ :=
        Fin.ext hSub
      rw [hFin]
    · intro j hj
      match Nat.decLt j.val k with
      | isTrue hjk =>
        rw [truncPow_vanish_below K m hm0 u hu0 k _ hjk, dom_zero_mul]
      | isFalse hjk =>
        have hkLtJ : k < j.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hjk) (fun h => hj h.symm)
        have hjEq : j.val = k + 1 := Nat.le_antisymm (Nat.le_of_lt_succ j.isLt) hkLtJ
        have hSub : k + 1 - j.val = 0 := by rw [hjEq]; exact Nat.sub_self (k + 1)
        have hFin : (⟨k + 1 - j.val, Nat.lt_of_le_of_lt (Nat.sub_le (k + 1) j.val) hk⟩ : Fin m) = ⟨0, hm0⟩ :=
          Fin.ext hSub
        rw [hFin, hu0, dom_mul_zero]

private theorem trunc_surj_iff (K : IDomain) (d m : Nat) :
    (∃ φ : TruncAlgHom K (d + 1) m, ∀ y : TruncPoly K m, ∃ x : TruncPoly K (d + 1), φ.toFun x = y) ↔
    m ≤ d + 1 := by
  constructor
  · intro ⟨φ, hSurj⟩
    match Nat.decLe m (d + 1) with
    | isTrue hLe => exact hLe
    | isFalse hNotLe =>
      have hGt : d + 1 < m := Nat.lt_of_not_le hNotLe
      have hm1 : 1 < m := Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.zero_le d)) hGt
      have hm0 : 0 < m := Nat.lt_trans Nat.zero_lt_one hm1
      let t := truncT K (d + 1)
      let u := φ.toFun t
      have hTpowZero : truncPow K (d + 1) t (d + 1) = truncZero K (d + 1) := by
        funext r
        rw [truncPow_T, if_neg (Nat.ne_of_lt r.isLt)]
        rfl
      have hUpowZero : truncPow K m u (d + 1) = truncZero K m := by
        rw [← truncHom_pow K φ t (d + 1), hTpowZero, truncHom_zero]
      have hu0 : u ⟨0, hm0⟩ = K.zero := by
        apply domPow_eq_zero K (u ⟨0, hm0⟩) d
        rw [← truncPow_zero_coeff K m hm0 u (d + 1), hUpowZero]
        rfl
      have hu1 : u ⟨1, hm1⟩ = K.zero := by
        apply domPow_eq_zero K (u ⟨1, hm1⟩) d
        rw [← truncPow_diag_coeff K m hm1 u hu0 (d + 1) hGt, hUpowZero]
        rfl
      rcases hSurj (truncT K m) with ⟨p, hp⟩
      have hExp := congrArg φ.toFun (trunc_expand K (d + 1) p)
      rw [hp, truncHom_sum] at hExp
      have hAt1 := congrFun hExp ⟨1, hm1⟩
      rw [truncSum_eval] at hAt1
      have hAllZero : domSumFin K (d + 1) (fun j =>
          φ.toFun (truncSmul K (d + 1) (p j) (truncPow K (d + 1) t j.val)) ⟨1, hm1⟩) = K.zero := by
        apply domSumFin_zero
        intro j
        rw [φ.map_smul, truncHom_pow]
        change K.mul (p j) (truncPow K m u j.val ⟨1, hm1⟩) = K.zero
        match j.val with
        | 0 =>
          change K.mul (p j) (truncOne K m ⟨1, hm1⟩) = K.zero
          change K.mul (p j) (if (1 : Nat) = 0 then K.one else K.zero) = K.zero
          rw [if_neg (by decide), dom_mul_zero]
        | 1 =>
          have hU1 : truncPow K m u 1 ⟨1, hm1⟩ = K.zero := by
            rw [truncPow_diag_coeff K m hm1 u hu0 1 hm1]
            change K.mul K.one (u ⟨1, hm1⟩) = K.zero
            rw [K.one_mul, hu1]
          rw [hU1, dom_mul_zero]
        | k + 2 =>
          rw [truncPow_vanish_below K m hm0 u hu0 (k + 2) ⟨1, hm1⟩
              (Nat.succ_lt_succ (Nat.zero_lt_succ k)), dom_mul_zero]
      rw [hAllZero] at hAt1
      change K.one = K.zero at hAt1
      exact False.elim (K.one_ne_zero hAt1)
  · intro hLe
    refine ⟨{ toFun := fun p i => p ⟨i.val, Nat.lt_of_lt_of_le i.isLt hLe⟩
              map_one := rfl
              map_add := fun _ _ => rfl
              map_mul := fun _ _ => rfl
              map_smul := fun _ _ => rfl }, ?_⟩
    intro y
    refine ⟨fun i => match Nat.decLt i.val m with
                      | isTrue h => y ⟨i.val, h⟩
                      | isFalse _ => K.zero, ?_⟩
    funext i
    dsimp only
    match h : Nat.decLt i.val m with
    | isTrue _ => rfl
    | isFalse hNot => exact False.elim (hNot i.isLt)

/-! ### Part 2: Formal Power Series Ideal Property & Contact Equivalence Invariance -/

private theorem hasOrderGe_psMul_right (K : IDomain) (a q : PS1 K) (d : Nat)
    (hq : HasOrderGe K q d) : HasOrderGe K (psMul K a q) d := by
  intro r hr
  change domSumFin K (r.succ) (fun j => K.mul (a j.val) (q (r - j.val))) = K.zero
  apply domSumFin_zero
  intro j
  rw [hq (r - j.val) (Nat.lt_of_le_of_lt (Nat.sub_le r j.val) hr), dom_mul_zero]

private theorem hasOrderGe_domSumFin (K : IDomain) (k d : Nat) (g : Fin k → PS1 K)
    (hg : ∀ i, HasOrderGe K (g i) d) :
    HasOrderGe K (fun r => domSumFin K k (fun i => g i r)) d := by
  intro r hr
  apply domSumFin_zero
  intro i
  exact hg i r hr

private theorem contact_equiv_preserves_order (K : IDomain) (n k : Nat)
    (f g : CurveGermMap K n k) (hCE : ContactEquiv K f g) (d : Nat) :
    HasCurveOfOrderGe K f d ↔ HasCurveOfOrderGe K g d := by
  rcases hCE with ⟨Φ, Φinv, hLeft, hRight, hMat⟩
  constructor
  · intro ⟨γ, hγ⟩
    refine ⟨Φ γ, ?_⟩
    rcases (hMat γ).1 with ⟨A, hA⟩
    intro j
    rw [hA j]
    apply hasOrderGe_domSumFin
    intro i
    exact hasOrderGe_psMul_right K (A j i) (f γ.val i) d (hγ i)
  · intro ⟨η, hη⟩
    refine ⟨Φinv η, ?_⟩
    rcases (hMat (Φinv η)).2 with ⟨B, hB⟩
    intro i
    rw [hB i, hRight η]
    apply hasOrderGe_domSumFin
    intro j
    exact hasOrderGe_psMul_right K (B i j) (g η.val j) d (hη j)

/-! ### Part 3: Concrete Analysis of `f(x, y) = (x - y^2, x y)` and Whitney Cusp `g(u, v) = (u, v^3 + u v)` -/

private theorem psMul_zero_coeff (K : IDomain) (p q : PS1 K) :
    psMul K p q 0 = K.mul (p 0) (q 0) := by
  change K.add K.zero (K.mul (p 0) (q 0)) = K.mul (p 0) (q 0)
  exact K.zero_add _

private theorem psMul_one_coeff (K : IDomain) (p q : PS1 K) :
    psMul K p q 1 = K.add (K.mul (p 0) (q 1)) (K.mul (p 1) (q 0)) := by
  change K.add (K.add K.zero (K.mul (p 0) (q 1))) (K.mul (p 1) (q 0)) = _
  rw [K.zero_add]

private theorem psMul_two_coeff (K : IDomain) (p q : PS1 K) :
    psMul K p q 2 = K.add (K.add (K.mul (p 0) (q 2)) (K.mul (p 1) (q 1))) (K.mul (p 2) (q 0)) := by
  change K.add (K.add (K.add K.zero (K.mul (p 0) (q 2))) (K.mul (p 1) (q 1))) (K.mul (p 2) (q 0)) = _
  rw [K.zero_add]

private theorem psMul_three_coeff (K : IDomain) (p q : PS1 K) :
    psMul K p q 3 =
      K.add (K.add (K.add (K.mul (p 0) (q 3)) (K.mul (p 1) (q 2))) (K.mul (p 2) (q 1)))
            (K.mul (p 3) (q 0)) := by
  change K.add (K.add (K.add (K.add K.zero (K.mul (p 0) (q 3))) (K.mul (p 1) (q 2)))
      (K.mul (p 2) (q 1))) (K.mul (p 3) (q 0)) = _
  rw [K.zero_add]

private theorem psAdd_assoc (K : IDomain) (p q r : PS1 K) :
    psAdd K (psAdd K p q) r = psAdd K p (psAdd K q r) := by
  funext i; exact K.add_assoc (p i) (q i) (r i)

private theorem psAdd_comm (K : IDomain) (p q : PS1 K) :
    psAdd K p q = psAdd K q p := by
  funext i; exact K.add_comm (p i) (q i)

private theorem psAdd_zero_right (K : IDomain) (p : PS1 K) :
    psAdd K p (fun _ => K.zero) = p := by
  funext i; exact dom_add_zero K (p i)

private theorem psAdd_left_neg (K : IDomain) (p : PS1 K) :
    psAdd K (psNeg K p) p = fun _ => K.zero := by
  funext i; exact K.add_left_neg (p i)

private theorem psAdd_right_neg (K : IDomain) (p : PS1 K) :
    psAdd K p (psNeg K p) = fun _ => K.zero := by
  funext i; exact dom_add_right_neg K (p i)

private theorem psMul_add_left (K : IDomain) (a b c : PS1 K) :
    psMul K (psAdd K a b) c = psAdd K (psMul K a c) (psMul K b c) := by
  funext r
  change domSumFin K (r.succ) (fun j => K.mul (K.add (a j.val) (b j.val)) (c (r - j.val))) =
    K.add (domSumFin K (r.succ) (fun j => K.mul (a j.val) (c (r - j.val))))
          (domSumFin K (r.succ) (fun j => K.mul (b j.val) (c (r - j.val))))
  rw [← domSumFin_add]
  apply domSumFin_congr
  intro j
  exact dom_right_distrib K (a j.val) (b j.val) (c (r - j.val))

private theorem psMul_neg_left (K : IDomain) (a b : PS1 K) :
    psMul K (psNeg K a) b = psNeg K (psMul K a b) := by
  funext r
  change domSumFin K (r.succ) (fun j => K.mul (K.neg (a j.val)) (b (r - j.val))) =
    K.neg (domSumFin K (r.succ) (fun j => K.mul (a j.val) (b (r - j.val))))
  rw [← domSumFin_neg]
  apply domSumFin_congr
  intro j
  exact dom_neg_mul K (a j.val) (b (r - j.val))

private def psZero (K : IDomain) : PS1 K := fun _ => K.zero

private def psOne (K : IDomain) : PS1 K := fun r => if r = 0 then K.one else K.zero

private theorem psMul_one_left (K : IDomain) (p : PS1 K) :
    psMul K (psOne K) p = p := by
  funext r
  change domSumFin K (r.succ) (fun j => K.mul (psOne K j.val) (p (r - j.val))) = p r
  rw [domSumFin_single K (r.succ) _ ⟨0, Nat.zero_lt_succ r⟩]
  · change K.mul K.one (p (r - 0)) = p r
    rw [Nat.sub_zero, K.one_mul]
  · intro j hj
    change K.mul (if j.val = 0 then K.one else K.zero) (p (r - j.val)) = K.zero
    rw [if_neg hj, dom_zero_mul]

private theorem psMul_zero_left (K : IDomain) (p : PS1 K) :
    psMul K (psZero K) p = psZero K := by
  funext r
  apply domSumFin_zero
  intro j
  exact dom_zero_mul K _

private theorem exampleF_order_exact (K : IDomain) :
    (∃ γ : RegCurve K 2,
       γ.val = curveT2T K ∧
       GermOrderGeAlong K (exampleF K) γ 3 ∧
       exampleF K γ.val ⟨1, by decide⟩ 3 = K.one) ∧
    ¬ HasCurveOfOrderGe K (exampleF K) 4 := by
  constructor
  · let γ : RegCurve K 2 :=
      ⟨curveT2T K,
       ⟨fun i => by
          rcases i with ⟨v, hv⟩
          match v with
          | 0 => rfl
          | 1 => rfl
          | _ + 2 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv))),
        ⟨⟨1, by decide⟩, K.one_ne_zero⟩⟩⟩
    refine ⟨γ, rfl, ?_, ?_⟩
    · intro j r hr
      rcases j with ⟨jv, hjv⟩
      match jv with
      | 0 =>
        match r with
        | 0 =>
          change K.add K.zero (K.neg (psMul K (curveT2T K ⟨1, by decide⟩) (curveT2T K ⟨1, by decide⟩) 0)) = K.zero
          rw [psMul_zero_coeff]
          change K.add K.zero (K.neg (K.mul K.zero K.zero)) = K.zero
          rw [dom_zero_mul, dom_neg_zero, K.zero_add]
        | 1 =>
          change K.add K.zero (K.neg (psMul K (curveT2T K ⟨1, by decide⟩) (curveT2T K ⟨1, by decide⟩) 1)) = K.zero
          rw [psMul_one_coeff]
          change K.add K.zero (K.neg (K.add (K.mul K.zero K.one) (K.mul K.one K.zero))) = K.zero
          rw [dom_zero_mul, dom_mul_zero, K.zero_add, K.zero_add, dom_neg_zero]
        | 2 =>
          change K.add K.one (K.neg (psMul K (curveT2T K ⟨1, by decide⟩) (curveT2T K ⟨1, by decide⟩) 2)) = K.zero
          rw [psMul_two_coeff]
          change K.add K.one (K.neg (K.add (K.add (K.mul K.zero K.zero) (K.mul K.one K.one)) (K.mul K.zero K.zero))) = K.zero
          rw [dom_zero_mul, K.one_mul, K.zero_add, dom_add_zero, dom_add_right_neg]
        | _ + 3 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hr))))
      | 1 =>
        match r with
        | 0 =>
          change psMul K (curveT2T K ⟨0, by decide⟩) (curveT2T K ⟨1, by decide⟩) 0 = K.zero
          rw [psMul_zero_coeff]
          exact dom_zero_mul K _
        | 1 =>
          change psMul K (curveT2T K ⟨0, by decide⟩) (curveT2T K ⟨1, by decide⟩) 1 = K.zero
          rw [psMul_one_coeff]
          change K.add (K.mul K.zero K.one) (K.mul K.zero K.zero) = K.zero
          rw [dom_zero_mul, dom_zero_mul, K.zero_add]
        | 2 =>
          change psMul K (curveT2T K ⟨0, by decide⟩) (curveT2T K ⟨1, by decide⟩) 2 = K.zero
          rw [psMul_two_coeff]
          change K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.one)) (K.mul K.one K.zero) = K.zero
          rw [dom_zero_mul, dom_zero_mul, dom_mul_zero, K.zero_add, K.zero_add]
        | _ + 3 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hr))))
      | _ + 2 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hjv)))
    · change psMul K (curveT2T K ⟨0, by decide⟩) (curveT2T K ⟨1, by decide⟩) 3 = K.one
      rw [psMul_three_coeff]
      change K.add (K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.mul K.one K.one)) (K.mul K.zero K.zero) = K.one
      rw [dom_zero_mul, K.zero_add, K.one_mul, K.zero_add, dom_add_zero]
  · intro ⟨⟨v, hv0, ⟨iReg, hiReg⟩⟩, hOrd⟩
    let x := v ⟨0, by decide⟩
    let y := v ⟨1, by decide⟩
    have hx0 : x 0 = K.zero := hv0 ⟨0, by decide⟩
    have hy0 : y 0 = K.zero := hv0 ⟨1, by decide⟩
    have hf1_1 : K.add (x 1) (K.neg (psMul K y y 1)) = K.zero := by
      have h := hOrd ⟨0, by decide⟩ 1 (by decide)
      exact h
    rw [psMul_one_coeff, hy0, dom_zero_mul, dom_mul_zero, K.zero_add, dom_neg_zero, dom_add_zero] at hf1_1
    have hy1_ne : y 1 ≠ K.zero := by
      rcases iReg with ⟨iv, hiv⟩
      match iv with
      | 0 => exact False.elim (hiReg hf1_1)
      | 1 => exact hiReg
      | _ + 2 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hiv)))
    have hf1_2 : K.add (x 2) (K.neg (psMul K y y 2)) = K.zero := by
      have h := hOrd ⟨0, by decide⟩ 2 (by decide)
      exact h
    rw [psMul_two_coeff, hy0, dom_zero_mul, dom_mul_zero, K.zero_add, dom_add_zero] at hf1_2
    have hx2 : x 2 = K.mul (y 1) (y 1) := dom_sub_eq_zero K hf1_2
    have hf2_3 : psMul K x y 3 = K.zero := hOrd ⟨1, by decide⟩ 3 (by decide)
    rw [psMul_three_coeff, hx0, hy0, hf1_1, hx2,
        dom_zero_mul, dom_zero_mul, dom_mul_zero, K.zero_add, K.zero_add, dom_add_zero] at hf2_3
    rcases K.mul_eq_zero _ _ hf2_3 with hSq | hY
    · rcases K.mul_eq_zero _ _ hSq with hY1 | hY2
      · exact hy1_ne hY1
      · exact hy1_ne hY2
    · exact hy1_ne hY

private theorem exampleF_contact_whitneyG (K : IDomain) :
    ContactEquiv K (exampleF K) (whitneyG K) := by
  let phiRaw : (Fin 2 → PS1 K) → (Fin 2 → PS1 K) := fun γ i =>
    match i.val with
    | 0 => psAdd K (γ ⟨0, by decide⟩) (psNeg K (psMul K (γ ⟨1, by decide⟩) (γ ⟨1, by decide⟩)))
    | _ => γ ⟨1, by decide⟩
  let phiInvRaw : (Fin 2 → PS1 K) → (Fin 2 → PS1 K) := fun η i =>
    match i.val with
    | 0 => psAdd K (η ⟨0, by decide⟩) (psMul K (η ⟨1, by decide⟩) (η ⟨1, by decide⟩))
    | _ => η ⟨1, by decide⟩
  let Φ : RegCurve K 2 → RegCurve K 2 := fun ⟨γ, h0, h1⟩ =>
    ⟨phiRaw γ,
     ⟨fun i => by
        rcases i with ⟨iv, hiv⟩
        match iv with
        | 0 =>
          change K.add (γ ⟨0, by decide⟩ 0) (K.neg (psMul K (γ ⟨1, by decide⟩) (γ ⟨1, by decide⟩) 0)) = K.zero
          rw [psMul_zero_coeff, h0 ⟨0, by decide⟩, h0 ⟨1, by decide⟩, dom_zero_mul, dom_neg_zero, K.zero_add]
        | 1 => exact h0 ⟨1, by decide⟩
        | _ + 2 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hiv))),
      by
        rcases h1 with ⟨iReg, hiReg⟩
        refine ⟨iReg, ?_⟩
        rcases iReg with ⟨iv, hiv⟩
        match iv with
        | 0 =>
          change K.add (γ ⟨0, by decide⟩ 1) (K.neg (psMul K (γ ⟨1, by decide⟩) (γ ⟨1, by decide⟩) 1)) ≠ K.zero
          rw [psMul_one_coeff, h0 ⟨1, by decide⟩, dom_zero_mul, dom_mul_zero, K.zero_add, dom_neg_zero, dom_add_zero]
          exact hiReg
        | 1 => exact hiReg
        | _ + 2 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hiv)))⟩⟩
  let Φinv : RegCurve K 2 → RegCurve K 2 := fun ⟨η, h0, h1⟩ =>
    ⟨phiInvRaw η,
     ⟨fun i => by
        rcases i with ⟨iv, hiv⟩
        match iv with
        | 0 =>
          change K.add (η ⟨0, by decide⟩ 0) (psMul K (η ⟨1, by decide⟩) (η ⟨1, by decide⟩) 0) = K.zero
          rw [psMul_zero_coeff, h0 ⟨0, by decide⟩, h0 ⟨1, by decide⟩, dom_zero_mul, K.zero_add]
        | 1 => exact h0 ⟨1, by decide⟩
        | _ + 2 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hiv))),
      by
        rcases h1 with ⟨iReg, hiReg⟩
        refine ⟨iReg, ?_⟩
        rcases iReg with ⟨iv, hiv⟩
        match iv with
        | 0 =>
          change K.add (η ⟨0, by decide⟩ 1) (psMul K (η ⟨1, by decide⟩) (η ⟨1, by decide⟩) 1) ≠ K.zero
          rw [psMul_one_coeff, h0 ⟨1, by decide⟩, dom_zero_mul, dom_mul_zero, K.zero_add, dom_add_zero]
          exact hiReg
        | 1 => exact hiReg
        | _ + 2 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hiv)))⟩⟩
  refine ⟨Φ, Φinv, ?_, ?_, ?_⟩
  · intro ⟨γ, h0, h1⟩
    apply Subtype.ext
    funext i
    rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 =>
      change psAdd K (psAdd K (γ ⟨0, by decide⟩) (psNeg K (psMul K (γ ⟨1, by decide⟩) (γ ⟨1, by decide⟩))))
          (psMul K (γ ⟨1, by decide⟩) (γ ⟨1, by decide⟩)) = γ ⟨0, by decide⟩
      rw [psAdd_assoc, psAdd_left_neg, psAdd_zero_right]
    | 1 => rfl
    | _ + 2 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hiv)))
  · intro ⟨η, h0, h1⟩
    apply Subtype.ext
    funext i
    rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 =>
      change psAdd K (psAdd K (η ⟨0, by decide⟩) (psMul K (η ⟨1, by decide⟩) (η ⟨1, by decide⟩)))
          (psNeg K (psMul K (η ⟨1, by decide⟩) (η ⟨1, by decide⟩))) = η ⟨0, by decide⟩
      rw [psAdd_assoc, psAdd_right_neg, psAdd_zero_right]
    | 1 => rfl
    | _ + 2 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hiv)))
  · intro ⟨γ, h0, h1⟩
    have hEqComp : ∀ j : Fin 2, whitneyG K (Φ ⟨γ, h0, h1⟩).val j = exampleF K γ j := by
      intro j
      rcases j with ⟨jv, hjv⟩
      match jv with
      | 0 => rfl
      | 1 =>
        let x := γ ⟨0, by decide⟩
        let y := γ ⟨1, by decide⟩
        change psAdd K (psMul K (psMul K y y) y) (psMul K (psAdd K x (psNeg K (psMul K y y))) y) =
          psMul K x y
        rw [psMul_add_left, psMul_neg_left,
            psAdd_comm K (psMul K x y) (psNeg K (psMul K (psMul K y y) y)),
            ← psAdd_assoc, psAdd_right_neg]
        funext r; exact K.zero_add _
      | _ + 2 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hjv)))
    let idMat : Fin 2 → Fin 2 → PS1 K := fun j i =>
      if j.val = i.val then psOne K else psZero K
    have hId : ∀ (h : Fin 2 → PS1 K) (j : Fin 2),
        h j = fun r => domSumFin K 2 (fun i => psMul K (idMat j i) (h i) r) := by
      intro h j
      funext r
      symm
      rw [domSumFin_single K 2 _ j]
      · change psMul K (if j.val = j.val then psOne K else psZero K) (h j) r = h j r
        rw [if_pos rfl, psMul_one_left]
      · intro i hi
        have hNe : j.val ≠ i.val := fun hEq => hi hEq.symm
        change psMul K (if j.val = i.val then psOne K else psZero K) (h i) r = K.zero
        rw [if_neg hNe, psMul_zero_left]
        rfl
    refine ⟨⟨idMat, fun j => by rw [hEqComp j]; exact hId (exampleF K γ) j⟩,
            ⟨idMat, fun i => by rw [← hEqComp i]; exact hId (whitneyG K (Φ ⟨γ, h0, h1⟩).val) i⟩⟩

private theorem whitneyG_fold_curve (K : IDomain)
    (h3 : K.add K.one (K.add K.one K.one) ≠ K.zero) :
    ∃ η : RegCurve K 2,
      η.val = foldCurveEta K ∧
      GermOrderGeAlong K (whitneyG K) η 2 ∧
      ¬ GermOrderGeAlong K (whitneyG K) η 3 := by
  let η : RegCurve K 2 :=
    ⟨foldCurveEta K,
     ⟨fun i => by
        rcases i with ⟨iv, hiv⟩
        match iv with
        | 0 => rfl
        | 1 => rfl
        | _ + 2 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hiv))),
      ⟨⟨1, by decide⟩, K.one_ne_zero⟩⟩⟩
  refine ⟨η, rfl, ?_, ?_⟩
  · intro j r hr
    rcases j with ⟨jv, hjv⟩
    match jv with
    | 0 =>
      match r with
      | 0 => rfl
      | 1 => rfl
      | _ + 2 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hr)))
    | 1 =>
      let u := foldCurveEta K ⟨0, by decide⟩
      let v := foldCurveEta K ⟨1, by decide⟩
      match r with
      | 0 =>
        change K.add (psMul K (psMul K v v) v 0) (psMul K u v 0) = K.zero
        rw [psMul_zero_coeff, psMul_zero_coeff, psMul_zero_coeff]
        change K.add (K.mul (K.mul K.zero K.zero) K.zero) (K.mul K.zero K.zero) = K.zero
        rw [dom_zero_mul, dom_zero_mul, K.zero_add]
      | 1 =>
        change K.add (psMul K (psMul K v v) v 1) (psMul K u v 1) = K.zero
        rw [psMul_one_coeff, psMul_one_coeff, psMul_zero_coeff, psMul_one_coeff]
        change K.add (K.add (K.mul (K.mul K.zero K.zero) K.one)
            (K.mul (K.add (K.mul K.zero K.one) (K.mul K.one K.zero)) K.zero))
          (K.add (K.mul K.zero K.one) (K.mul K.zero K.zero)) = K.zero
        rw [dom_zero_mul, dom_zero_mul, dom_mul_zero, K.zero_add, K.zero_add]
      | _ + 2 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hr)))
    | _ + 2 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hjv)))
  · intro hOrd3
    have hAt2 : whitneyG K η.val ⟨0, by decide⟩ 2 = K.zero :=
      hOrd3 ⟨0, by decide⟩ 2 (by decide)
    change K.neg (K.add K.one (K.add K.one K.one)) = K.zero at hAt2
    exact dom_neg_ne_zero K h3 hAt2

private theorem int_whitneyG_summary :
    HasCurveOfOrderGe intDomain (whitneyG intDomain) 3 ∧
    ¬ HasCurveOfOrderGe intDomain (whitneyG intDomain) 4 ∧
    ∃ η : RegCurve intDomain 2,
      η.val = foldCurveEta intDomain ∧
      GermOrderGeAlong intDomain (whitneyG intDomain) η 2 ∧
      ¬ GermOrderGeAlong intDomain (whitneyG intDomain) η 3 := by
  have hCE := exampleF_contact_whitneyG intDomain
  have hEx := exampleF_order_exact intDomain
  refine ⟨?_, ?_, ?_⟩
  · rcases hEx.1 with ⟨γ, _, hOrd3, _⟩
    exact (contact_equiv_preserves_order intDomain 2 2 _ _ hCE 3).mp ⟨γ, hOrd3⟩
  · intro h4
    exact hEx.2 ((contact_equiv_preserves_order intDomain 2 2 _ _ hCE 4).mpr h4)
  · exact whitneyG_fold_curve intDomain (by decide : (1 + (1 + 1) : Int) ≠ 0)

end OMA.P_mo_426059

theorem OMA.solution : type_of% @OMA.S_mo_426059.main := by
  refine ⟨OMA.P_mo_426059.trunc_surj_iff,
          OMA.P_mo_426059.contact_equiv_preserves_order,
          OMA.P_mo_426059.exampleF_order_exact,
          OMA.P_mo_426059.exampleF_contact_whitneyG,
          OMA.P_mo_426059.whitneyG_fold_curve,
          OMA.P_mo_426059.int_whitneyG_summary⟩
