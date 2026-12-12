import OMAStatements.S_mo_158205

open OMA.S_mo_158205

namespace OMA.P_mo_158205

/-! ## Section 1: Field, vector space, and `finSum` algebra -/

section FieldAlg

variable (k : FieldStruct)

theorem f_add_zero (a : k.Carrier) : k.add a k.zero = a := by
  rw [k.add_comm, k.zero_add]

theorem f_add_right_neg (a : k.Carrier) : k.add a (k.neg a) = k.zero := by
  rw [k.add_comm, k.add_left_neg]

theorem f_add_left_cancel {a b c : k.Carrier} (h : k.add a b = k.add a c) : b = c := by
  have h1 := congrArg (k.add (k.neg a)) h
  rw [← k.add_assoc, ← k.add_assoc, k.add_left_neg, k.zero_add, k.zero_add] at h1
  exact h1

theorem f_neg_eq_of_add_eq_zero {a b : k.Carrier} (h : k.add a b = k.zero) : a = k.neg b := by
  apply f_add_left_cancel k (a := b)
  rw [k.add_comm b a, h, f_add_right_neg]

theorem f_neg_neg (a : k.Carrier) : k.neg (k.neg a) = a := by
  apply f_add_left_cancel k (a := k.neg a)
  rw [f_add_right_neg, k.add_left_neg]

theorem f_neg_zero : k.neg k.zero = k.zero :=
  (f_neg_eq_of_add_eq_zero k (k.zero_add k.zero)).symm

theorem f_mul_one (a : k.Carrier) : k.mul a k.one = a := by
  rw [k.mul_comm, k.one_mul]

theorem f_right_distrib (a b c : k.Carrier) :
    k.mul (k.add a b) c = k.add (k.mul a c) (k.mul b c) := by
  rw [k.mul_comm, k.left_distrib, k.mul_comm c a, k.mul_comm c b]

theorem f_mul_zero (a : k.Carrier) : k.mul a k.zero = k.zero := by
  apply f_add_left_cancel k (a := k.mul a k.zero)
  rw [← k.left_distrib, k.zero_add, f_add_zero]

theorem f_zero_mul (a : k.Carrier) : k.mul k.zero a = k.zero := by
  rw [k.mul_comm, f_mul_zero]

theorem f_mul_neg (a b : k.Carrier) : k.mul a (k.neg b) = k.neg (k.mul a b) := by
  apply f_neg_eq_of_add_eq_zero k
  rw [← k.left_distrib, k.add_left_neg, f_mul_zero]

theorem f_neg_mul (a b : k.Carrier) : k.mul (k.neg a) b = k.neg (k.mul a b) := by
  rw [k.mul_comm, f_mul_neg, k.mul_comm]

theorem f_neg_one_mul_neg_one : k.mul (k.neg k.one) (k.neg k.one) = k.one := by
  rw [f_neg_mul, f_mul_neg, k.one_mul, f_neg_neg]

theorem f_inv_mul_cancel {a : k.Carrier} (ha : a ≠ k.zero) : k.mul (k.inv a) a = k.one := by
  rw [k.mul_comm, k.mul_inv_cancel a ha]

theorem fieldOfNat_add (m n : Nat) :
    fieldOfNat k (m + n) = k.add (fieldOfNat k m) (fieldOfNat k n) := by
  induction n with
  | zero => rw [Nat.add_zero]; exact (f_add_zero k _).symm
  | succ n ih =>
    rw [Nat.add_succ, fieldOfNat, fieldOfNat, ih, k.add_assoc]

theorem fieldOfNat_mul (m n : Nat) :
    fieldOfNat k (m * n) = k.mul (fieldOfNat k m) (fieldOfNat k n) := by
  induction n with
  | zero => rw [Nat.mul_zero]; exact (f_mul_zero k _).symm
  | succ n ih =>
    rw [Nat.mul_succ, fieldOfNat_add, fieldOfNat, k.left_distrib, ih, f_mul_one]

theorem signK_zero : signK k 0 = k.one := rfl

theorem signK_succ (m : Nat) : signK k (m + 1) = k.neg (signK k m) := by
  unfold signK
  by_cases h : m % 2 = 0
  · have h1 : (m + 1) % 2 ≠ 0 := by omega
    rw [if_pos h, if_neg h1]
  · have h1 : (m + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h1, f_neg_neg]

theorem signK_add (m n : Nat) : signK k (m + n) = k.mul (signK k m) (signK k n) := by
  induction n with
  | zero => rw [Nat.add_zero, signK_zero, f_mul_one]
  | succ n ih => rw [Nat.add_succ, signK_succ, signK_succ, f_mul_neg, ih]

theorem signK_mul_self (m : Nat) : k.mul (signK k m) (signK k m) = k.one := by
  unfold signK
  split
  · exact k.one_mul k.one
  · exact f_neg_one_mul_neg_one k

theorem signK_mod_eq {m n : Nat} (h : m % 2 = n % 2) : signK k m = signK k n := by
  unfold signK; rw [h]

end FieldAlg

section VecAlg

variable {k : FieldStruct} (V : KVec k)

theorem v_add_zero (x : V.Carrier) : V.add x V.zero = x := by
  rw [V.add_comm, V.zero_add]

theorem v_add_right_neg (x : V.Carrier) : V.add x (V.neg x) = V.zero := by
  rw [V.add_comm, V.add_left_neg]

theorem v_add_left_cancel {x y z : V.Carrier} (h : V.add x y = V.add x z) : y = z := by
  have h1 := congrArg (V.add (V.neg x)) h
  rw [← V.add_assoc, ← V.add_assoc, V.add_left_neg, V.zero_add, V.zero_add] at h1
  exact h1

theorem v_neg_eq_of_add_eq_zero {x y : V.Carrier} (h : V.add x y = V.zero) : x = V.neg y := by
  apply v_add_left_cancel V (x := y)
  rw [V.add_comm y x, h, v_add_right_neg]

theorem v_neg_neg (x : V.Carrier) : V.neg (V.neg x) = x := by
  apply v_add_left_cancel V (x := V.neg x)
  rw [v_add_right_neg, V.add_left_neg]

theorem v_neg_zero : V.neg V.zero = V.zero :=
  (v_neg_eq_of_add_eq_zero V (V.zero_add V.zero)).symm

theorem v_neg_add (x y : V.Carrier) : V.neg (V.add x y) = V.add (V.neg x) (V.neg y) := by
  symm; apply v_neg_eq_of_add_eq_zero V
  rw [V.add_assoc, ← V.add_assoc (V.neg y), V.add_comm (V.neg y) x, V.add_assoc x,
    V.add_left_neg, v_add_zero, V.add_left_neg]

theorem v_zero_smul (x : V.Carrier) : V.smul k.zero x = V.zero := by
  apply v_add_left_cancel V (x := V.smul k.zero x)
  rw [← V.add_smul, k.zero_add, v_add_zero]

theorem v_smul_zero (c : k.Carrier) : V.smul c V.zero = V.zero := by
  apply v_add_left_cancel V (x := V.smul c V.zero)
  rw [← V.smul_add, V.zero_add, v_add_zero]

theorem v_neg_smul (c : k.Carrier) (x : V.Carrier) : V.smul (k.neg c) x = V.neg (V.smul c x) := by
  apply v_neg_eq_of_add_eq_zero V
  rw [← V.add_smul, k.add_left_neg, v_zero_smul]

theorem v_smul_neg (c : k.Carrier) (x : V.Carrier) : V.smul c (V.neg x) = V.neg (V.smul c x) := by
  apply v_neg_eq_of_add_eq_zero V
  rw [← V.smul_add, V.add_left_neg, v_smul_zero]

theorem v_neg_one_smul (x : V.Carrier) : V.smul (k.neg k.one) x = V.neg x := by
  rw [v_neg_smul, V.one_smul]

theorem v_eq_of_sub_eq_zero {x y : V.Carrier} (h : V.add x (V.neg y) = V.zero) : x = y := by
  have h1 := congrArg (fun z => V.add z y) h
  rw [V.add_assoc, V.add_left_neg, v_add_zero, V.zero_add] at h1
  exact h1

theorem v_add_four (a b c d : V.Carrier) :
    V.add (V.add a b) (V.add c d) = V.add (V.add a c) (V.add b d) := by
  rw [V.add_assoc, ← V.add_assoc b, V.add_comm b c, V.add_assoc c, ← V.add_assoc]

theorem finSum_congr {n : Nat} {f g : Fin n → V.Carrier} (h : ∀ i, f i = g i) :
    finSum V f = finSum V g :=
  congrArg (finSum V) (funext h)

theorem finSum_zero {n : Nat} : finSum V (fun _ : Fin n => V.zero) = V.zero := by
  induction n with
  | zero => rfl
  | succ n ih => exact Eq.trans (congrArg (V.add V.zero) ih) (V.zero_add V.zero)

theorem finSum_add {n : Nat} (f g : Fin n → V.Carrier) :
    finSum V (fun i => V.add (f i) (g i)) = V.add (finSum V f) (finSum V g) := by
  induction n with
  | zero => exact (V.zero_add V.zero).symm
  | succ n ih =>
    simp only [finSum]
    rw [ih, v_add_four]

theorem finSum_neg {n : Nat} (f : Fin n → V.Carrier) :
    finSum V (fun i => V.neg (f i)) = V.neg (finSum V f) := by
  induction n with
  | zero => exact (v_neg_zero V).symm
  | succ n ih =>
    simp only [finSum]
    rw [ih, v_neg_add]

theorem finSum_smul {n : Nat} (c : k.Carrier) (f : Fin n → V.Carrier) :
    finSum V (fun i => V.smul c (f i)) = V.smul c (finSum V f) := by
  induction n with
  | zero => exact (v_smul_zero V c).symm
  | succ n ih =>
    simp only [finSum]
    rw [ih, V.smul_add]

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → V.Carrier) :
    finSum V (fun i => finSum V (fun j => f i j)) =
      finSum V (fun j => finSum V (fun i => f i j)) := by
  induction m with
  | zero => simp only [finSum]; exact (finSum_zero V).symm
  | succ m ih =>
    simp only [finSum]
    rw [ih, ← finSum_add]

theorem finSum_const (n : Nat) (x : V.Carrier) :
    finSum V (fun _ : Fin n => x) = V.smul (fieldOfNat k n) x := by
  induction n with
  | zero => exact (v_zero_smul V x).symm
  | succ n ih =>
    simp only [finSum, fieldOfNat]
    rw [ih, V.add_smul, V.one_smul, V.add_comm]

theorem finSum_cast {m n : Nat} (h : m = n) (f : Fin m → V.Carrier) :
    finSum V f = finSum V (fun i : Fin n => f (i.cast h.symm)) := by
  subst h; rfl

theorem map_finSum {W : KVec k} (L : LinMap V W) {n : Nat} (f : Fin n → V.Carrier) :
    L.toFun (finSum V f) = finSum W (fun i => L.toFun (f i)) := by
  induction n with
  | zero => exact L.map_zero
  | succ n ih =>
    simp only [finSum]
    rw [L.map_add, ih]

theorem faceMap_zero {n : Nat} (j : Fin n) : faceMap (0 : Fin (n + 1)) j = j.succ := by
  apply Fin.ext; unfold faceMap; simp

theorem faceMap_succ_zero {n : Nat} (i : Fin (n + 1)) :
    faceMap i.succ (0 : Fin (n + 1)) = 0 := by
  apply Fin.ext; unfold faceMap; simp

theorem faceMap_succ_succ {n : Nat} (i : Fin (n + 1)) (j : Fin n) :
    faceMap i.succ j.succ = (faceMap i j).succ := by
  apply Fin.ext; unfold faceMap
  by_cases h : j.val < i.val
  · simp [h]
  · simp [h]

theorem finSum_remove {n : Nat} (j : Fin (n + 1)) (f : Fin (n + 1) → V.Carrier) :
    finSum V f = V.add (f j) (finSum V (fun i : Fin n => f (faceMap j i))) := by
  induction n with
  | zero =>
    have hj : j = 0 := Fin.ext (by omega)
    subst hj; rfl
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      exact congrArg (V.add (f 0)) (finSum_congr V (fun i => by rw [faceMap_zero]))
    | succ j' =>
      change V.add (f 0) (finSum V (fun i => f i.succ)) =
        V.add (f j'.succ) (V.add (f (faceMap j'.succ 0)) (finSum V (fun i => f (faceMap j'.succ i.succ))))
      rw [ih j' (fun i => f i.succ)]
      have h0 : f (faceMap j'.succ 0) = f 0 := by rw [faceMap_succ_zero]
      rw [h0]
      have hrest : finSum V (fun i : Fin n => f (faceMap j'.succ i.succ)) =
          finSum V (fun i : Fin n => f (faceMap j' i).succ) := by
        apply finSum_congr; intro i; rw [faceMap_succ_succ]
      rw [hrest, ← V.add_assoc, V.add_comm (f 0), V.add_assoc]

def prodEquiv (m n : Nat) : Fin m × Fin n ≃ Fin (m * n) where
  toFun p := ⟨p.1.val * n + p.2.val, by
    have h1 := p.1.isLt; have h2 := p.2.isLt
    have h3 : (p.1.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n h1
    rw [Nat.add_mul, Nat.one_mul] at h3; omega⟩
  invFun k :=
    have hn : 0 < n := by
      cases n with
      | zero => exact absurd k.isLt (by simp)
      | succ _ => exact Nat.succ_pos _
    (⟨k.val / n, (Nat.div_lt_iff_lt_mul hn).mpr k.isLt⟩,
     ⟨k.val % n, Nat.mod_lt k.val hn⟩)
  left_inv p := by
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) p.2.isLt
    apply Prod.ext <;> apply Fin.ext
    · dsimp only
      rw [Nat.mul_comm p.1.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
    · dsimp only
      rw [Nat.mul_comm p.1.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv k := by
    have hn : 0 < n := by
      cases n with
      | zero => exact absurd k.isLt (by simp)
      | succ _ => exact Nat.succ_pos _
    apply Fin.ext; dsimp only
    rw [Nat.mul_comm (k.val / n) n]; exact Nat.div_add_mod k.val n

theorem finSum_append {m n : Nat} (f : Fin (m + n) → V.Carrier) :
    finSum V f = V.add (finSum V (fun i : Fin m => f (Fin.castAdd n i)))
      (finSum V (fun j : Fin n => f (Fin.natAdd m j))) := by
  induction m with
  | zero =>
    simp only [finSum]
    rw [V.zero_add, finSum_cast V (Nat.zero_add n)]
    apply finSum_congr; intro j; congr 1; apply Fin.ext; simp
  | succ m ih =>
    have hs : m + 1 + n = (m + n) + 1 := Nat.succ_add m n
    rw [finSum_cast V hs]
    simp only [finSum]
    rw [ih (fun i : Fin (m + n) => f (i.succ.cast hs.symm)), ← V.add_assoc]
    have h1 : V.add (f ((0 : Fin (m + n + 1)).cast hs.symm))
        (finSum V (fun i : Fin m => f ((Fin.castAdd n i).succ.cast hs.symm))) =
        V.add (f (Fin.castAdd n (0 : Fin (m + 1))))
        (finSum V (fun i : Fin m => f (Fin.castAdd n i.succ))) := by
      apply congrArg₂ V.add
      · exact congrArg f (Fin.ext (by simp))
      · apply finSum_congr; intro i; exact congrArg f (Fin.ext (by simp))
    have h2 : finSum V (fun j : Fin n => f ((Fin.natAdd m j).succ.cast hs.symm)) =
        finSum V (fun j : Fin n => f (Fin.natAdd (m + 1) j)) := by
      apply finSum_congr; intro j; congr 1; apply Fin.ext; simp; omega
    exact congrArg₂ V.add h1 h2

theorem finSum_prodEquiv (m n : Nat) (f : Fin m → Fin n → V.Carrier) :
    finSum V (fun p : Fin (m * n) => f ((prodEquiv m n).symm p).1 ((prodEquiv m n).symm p).2) =
      finSum V (fun i : Fin m => finSum V (fun j : Fin n => f i j)) := by
  induction m with
  | zero => rw [finSum_cast V (Nat.zero_mul n)]; rfl
  | succ m ih =>
    have hmul : (m + 1) * n = n + m * n := by rw [Nat.succ_mul, Nat.add_comm]
    rw [finSum_cast V hmul, finSum_append]
    simp only [finSum]
    congr 1
    · apply finSum_congr; intro j
      have h1 : (prodEquiv (m + 1) n).symm ((Fin.castAdd (m * n) j).cast hmul.symm) = (0, j) := by
        apply (prodEquiv (m + 1) n).injective
        rw [Equiv.apply_symm_apply]
        apply Fin.ext; simp [prodEquiv]
      rw [h1]
    · rw [← ih (fun i j => f i.succ j)]
      apply finSum_congr; intro p
      rcases hp : (prodEquiv m n).symm p with ⟨i, j⟩
      have hp' : p = prodEquiv m n (i, j) := (Equiv.symm_apply_eq _).mp hp
      have h2 : (prodEquiv (m + 1) n).symm ((Fin.natAdd n p).cast hmul.symm) = (i.succ, j) := by
        apply (prodEquiv (m + 1) n).injective
        rw [Equiv.apply_symm_apply, hp']
        apply Fin.ext; simp [prodEquiv, Nat.succ_mul]; omega
      rw [h2]

end VecAlg

/-! ## Section 2: `faceMap`, `permSignK`, `cycleZero`, `extendPerm`, `facePerm`, `permEquiv` -/

theorem faceMap_ne {n : Nat} (i : Fin (n + 1)) (j : Fin n) : faceMap i j ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  unfold faceMap at hv
  split at hv <;> dsimp only at hv <;> omega

theorem faceMap_inj {n : Nat} (i : Fin (n + 1)) {j₁ j₂ : Fin n}
    (h : faceMap i j₁ = faceMap i j₂) : j₁ = j₂ := by
  have hv := congrArg Fin.val h
  unfold faceMap at hv
  split at hv <;> split at hv <;> dsimp only at hv <;> exact Fin.ext (by omega)

def facePreimage {n : Nat} (i x : Fin (n + 1)) (h : x ≠ i) : Fin n :=
  if hlt : x.val < i.val then
    ⟨x.val, by omega⟩
  else
    ⟨x.val - 1, by
      have hne : x.val ≠ i.val := fun he => h (Fin.ext he)
      omega⟩

theorem faceMap_facePreimage {n : Nat} (i x : Fin (n + 1)) (h : x ≠ i) :
    faceMap i (facePreimage i x h) = x := by
  apply Fin.ext
  unfold faceMap facePreimage
  by_cases hlt : x.val < i.val
  · simp [hlt]
  · have hne : x.val ≠ i.val := fun he => h (Fin.ext he)
    have hge : ¬ (x.val - 1 < i.val) := by omega
    simp [hlt, hge]; omega

def pairSwap (n : Nat) : Fin (n + 2) × Fin (n + 1) ≃ Fin (n + 2) × Fin (n + 1) where
  toFun p :=
    if h : p.2.val < p.1.val then
      (⟨p.2.val, Nat.lt_trans p.2.isLt (Nat.lt_succ_self _)⟩,
       ⟨p.1.val - 1, by omega⟩)
    else
      (⟨p.2.val + 1, Nat.succ_lt_succ p.2.isLt⟩,
       ⟨p.1.val, by omega⟩)
  invFun p :=
    if h : p.2.val < p.1.val then
      (⟨p.2.val, Nat.lt_trans p.2.isLt (Nat.lt_succ_self _)⟩,
       ⟨p.1.val - 1, by omega⟩)
    else
      (⟨p.2.val + 1, Nat.succ_lt_succ p.2.isLt⟩,
       ⟨p.1.val, by omega⟩)
  left_inv p := by
    rcases p with ⟨i, j⟩
    dsimp only
    by_cases h : j.val < i.val
    · have h2 : ¬ (i.val - 1 < j.val) := by omega
      simp only [h, ↓reduceDIte, h2]
      apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega
    · have h2 : i.val < j.val + 1 := by omega
      simp only [h, ↓reduceDIte, h2]
      apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega
  right_inv p := by
    rcases p with ⟨i, j⟩
    dsimp only
    by_cases h : j.val < i.val
    · have h2 : ¬ (i.val - 1 < j.val) := by omega
      simp only [h, ↓reduceDIte, h2]
      apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega
    · have h2 : i.val < j.val + 1 := by omega
      simp only [h, ↓reduceDIte, h2]
      apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega

theorem faceMap_val {n : Nat} (i : Fin (n + 1)) (j : Fin n) :
    (faceMap i j).val = if j.val < i.val then j.val else j.val + 1 := by
  unfold faceMap; split <;> rfl

theorem faceMap_pairSwap (n : Nat) (p : Fin (n + 2) × Fin (n + 1)) (m : Fin n) :
    faceMap (pairSwap n p).1 (faceMap (pairSwap n p).2 m) = faceMap p.1 (faceMap p.2 m) := by
  rcases p with ⟨i, j⟩
  apply Fin.ext
  rw [faceMap_val, faceMap_val, faceMap_val, faceMap_val]
  unfold pairSwap; dsimp only [Equiv.coe_fn_mk]
  by_cases h : j.val < i.val
  · simp only [dif_pos h]
    split <;> split <;> split <;> (try split) <;> omega
  · simp only [dif_neg h]
    split <;> split <;> split <;> (try split) <;> omega

theorem parity_pairSwap (n : Nat) (p : Fin (n + 2) × Fin (n + 1)) :
    ((pairSwap n p).1.val + (pairSwap n p).2.val) % 2 = (p.1.val + p.2.val + 1) % 2 := by
  rcases p with ⟨i, j⟩
  unfold pairSwap; dsimp only [Equiv.coe_fn_mk]
  by_cases h : j.val < i.val
  · rw [dif_pos h]; dsimp only; omega
  · rw [dif_neg h]; dsimp only; omega

def adjSwap {n : Nat} (m : Nat) (hm : m + 1 < n) : Fin n ≃ Fin n where
  toFun x :=
    if x.val = m then ⟨m + 1, hm⟩
    else if x.val = m + 1 then ⟨m, Nat.lt_of_succ_lt hm⟩
    else x
  invFun x :=
    if x.val = m then ⟨m + 1, hm⟩
    else if x.val = m + 1 then ⟨m, Nat.lt_of_succ_lt hm⟩
    else x
  left_inv x := by
    dsimp only
    by_cases h1 : x.val = m
    · simp only [h1, ↓reduceIte, Nat.add_eq_left, Nat.one_ne_zero]
      exact Fin.ext h1.symm
    · by_cases h2 : x.val = m + 1
      · rw [if_neg h1, if_pos h2]; dsimp only; rw [if_pos rfl]
        exact Fin.ext h2.symm
      · simp [h1, h2]
  right_inv x := by
    dsimp only
    by_cases h1 : x.val = m
    · simp only [h1, ↓reduceIte, Nat.add_eq_left, Nat.one_ne_zero]
      exact Fin.ext h1.symm
    · by_cases h2 : x.val = m + 1
      · rw [if_neg h1, if_pos h2]; dsimp only; rw [if_pos rfl]
        exact Fin.ext h2.symm
      · simp [h1, h2]

theorem finCount_congr {n : Nat} {p q : Fin n → Bool} (h : ∀ i, p i = q i) :
    finCount p = finCount q :=
  congrArg finCount (funext h)

theorem finCount_zero {n : Nat} : finCount (fun _ : Fin n => false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finCount, ih]

theorem finCount_single {n : Nat} (a : Fin n) :
    finCount (fun i : Fin n => decide (i = a)) = 1 := by
  induction n with
  | zero => exact a.elim0
  | succ n ih =>
    simp only [finCount]
    cases a using Fin.cases with
    | zero =>
      have h0 : finCount (fun i : Fin n => decide (i.succ = (0 : Fin (n + 1)))) = 0 := by
        rw [finCount_congr (q := fun _ => false) (fun i => by simp [Fin.succ_ne_zero]), finCount_zero]
      simp [h0]
    | succ a' =>
      have hne : (0 : Fin (n + 1)) ≠ a'.succ := (Fin.succ_ne_zero a').symm
      simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      rw [finCount_congr (q := fun i => decide (i = a')) (fun i => by simp [Fin.succ_inj]), ih a']

theorem finCount_add_ite {n : Nat} (p : Fin n → Bool) (a : Fin n) (hp : p a = false) :
    finCount (fun i => if i = a then true else p i) = finCount p + 1 := by
  induction n with
  | zero => exact a.elim0
  | succ n ih =>
    simp only [finCount]
    cases a using Fin.cases with
    | zero =>
      simp only [↓reduceIte, hp, Bool.false_eq_true]
      have hrest : finCount (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then true else p i.succ) =
          finCount (fun i : Fin n => p i.succ) := by
        apply finCount_congr; intro i; simp [Fin.succ_ne_zero]
      rw [hrest]; omega
    | succ a' =>
      have hne : (0 : Fin (n + 1)) ≠ a'.succ := (Fin.succ_ne_zero a').symm
      simp only [hne, ↓reduceIte]
      have hrest : finCount (fun i : Fin n => if i.succ = a'.succ then true else p i.succ) =
          finCount (fun i : Fin n => if i = a' then true else p i.succ) := by
        apply finCount_congr; intro i; simp [Fin.succ_inj]
      rw [hrest, ih (fun i => p i.succ) a' hp]; omega

theorem finCount_eq_zero_iff {n : Nat} (p : Fin n → Bool) :
    finCount p = 0 ↔ ∀ i : Fin n, p i = false := by
  induction n with
  | zero => exact ⟨fun _ i => i.elim0, fun _ => rfl⟩
  | succ n ih =>
    simp only [finCount]
    constructor
    · intro h i
      cases h0 : p 0
      · simp only [h0, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h
        cases i using Fin.cases with
        | zero => exact h0
        | succ i' => exact (ih _).mp h i'
      · simp only [h0, ↓reduceIte] at h; omega
    · intro h
      rw [h 0, (ih _).mpr (fun i => h i.succ)]
      rfl

theorem foldl_add_shift {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f x), ih (f x), Nat.add_assoc]

theorem foldl_congr {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x = g x) :
    l.foldl (fun acc x => acc + f x) 0 = l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift xs f (f x), foldl_add_shift xs g (g x), h x (List.Mem.head _),
      ih (fun y hy => h y (List.Mem.tail _ hy))]

theorem foldl_eq_zero_iff {α : Type} (l : List α) (f : α → Nat) :
    l.foldl (fun acc x => acc + f x) 0 = 0 ↔ ∀ x ∈ l, f x = 0 := by
  induction l with
  | nil => exact ⟨fun _ _ h => (by cases h), fun _ => rfl⟩
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift]
    constructor
    · intro h y hy
      cases hy with
      | head => omega
      | tail _ hy' => exact (ih.mp (by omega)) y hy'
    · intro h
      rw [h x (List.Mem.head _), ih.mpr (fun y hy => h y (List.Mem.tail _ hy))]

theorem foldl_add_one_at {α : Type} [DecidableEq α] (l : List α) (a : α) (f g : α → Nat)
    (hmem : a ∈ l) (hnodup : l.Nodup)
    (ha : g a = f a + 1) (hne : ∀ x ∈ l, x ≠ a → g x = f x) :
    l.foldl (fun acc x => acc + g x) 0 = l.foldl (fun acc x => acc + f x) 0 + 1 := by
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift xs g (g x), foldl_add_shift xs f (f x)]
    have hnd := List.nodup_cons.mp hnodup
    by_cases hxa : x = a
    · subst hxa
      rw [ha, foldl_congr xs g f (fun y hy => hne y (List.Mem.tail _ hy) (fun h => hnd.1 (h ▸ hy)))]
      omega
    · have hmem' : a ∈ xs := by
        cases hmem with
        | head => exact absurd rfl hxa
        | tail _ h => exact h
      rw [hne x (List.Mem.head _) hxa,
        ih hmem' hnd.2 (fun y hy => hne y (List.Mem.tail _ hy))]
      omega

theorem invCount_trans_adjSwap_lt {n : Nat} (π : Fin n ≃ Fin n) (m : Nat) (hm : m + 1 < n)
    (hlt : (π.symm ⟨m, Nat.lt_of_succ_lt hm⟩).val < (π.symm ⟨m + 1, hm⟩).val) :
    invCount (π.trans (adjSwap m hm)) = invCount π + 1 := by
  let a := π.symm ⟨m, Nat.lt_of_succ_lt hm⟩
  let b := π.symm ⟨m + 1, hm⟩
  let π' := π.trans (adjSwap m hm)
  have hπa : (π a).val = m := congrArg Fin.val (π.apply_symm_apply _)
  have hπb : (π b).val = m + 1 := congrArg Fin.val (π.apply_symm_apply _)
  have hπ'a : (π' a).val = m + 1 := by
    dsimp only [π', Equiv.trans_apply, adjSwap, Equiv.coe_fn_mk]; simp [hπa]
  have hπ'b : (π' b).val = m := by
    dsimp only [π', Equiv.trans_apply, adjSwap, Equiv.coe_fn_mk]; simp [hπb]
  have hfix : ∀ x : Fin n, x ≠ a → x ≠ b → (π' x).val = (π x).val := by
    intro x hxa hxb
    have h1 : (π x).val ≠ m := fun he => hxa (π.injective (by rw [π.apply_symm_apply]; exact Fin.ext he))
    have h2 : (π x).val ≠ m + 1 := fun he => hxb (π.injective (by rw [π.apply_symm_apply]; exact Fin.ext he))
    dsimp only [π', Equiv.trans_apply, adjSwap, Equiv.coe_fn_mk]
    simp [h1, h2]
  have hpair : ∀ i j : Fin n, i ≠ a ∨ j ≠ b →
      decide (i.val < j.val ∧ (π' j).val < (π' i).val) =
      decide (i.val < j.val ∧ (π j).val < (π i).val) := by
    intro i j hij
    by_cases hltij : i.val < j.val
    · have hne : (π' j).val < (π' i).val ↔ (π j).val < (π i).val := by
        by_cases hia : i = a
        · subst hia
          have hjb : j ≠ b := hij.resolve_left (fun h => h rfl)
          have hja : j ≠ a := fun h => by subst h; omega
          rw [hπa, hπ'a, hfix j hja hjb]
          have h1 : (π j).val ≠ m := fun he => hja (π.injective (by rw [π.apply_symm_apply]; exact Fin.ext he))
          have h2 : (π j).val ≠ m + 1 := fun he => hjb (π.injective (by rw [π.apply_symm_apply]; exact Fin.ext he))
          omega
        · by_cases hib : i = b
          · subst hib
            have hja : j ≠ a := fun h => by subst h; omega
            have hjb : j ≠ b := fun h => by subst h; omega
            rw [hπb, hπ'b, hfix j hja hjb]
            have h1 : (π j).val ≠ m := fun he => hja (π.injective (by rw [π.apply_symm_apply]; exact Fin.ext he))
            have h2 : (π j).val ≠ m + 1 := fun he => hjb (π.injective (by rw [π.apply_symm_apply]; exact Fin.ext he))
            omega
          · rw [hfix i hia hib]
            have h1 : (π i).val ≠ m := fun he => hia (π.injective (by rw [π.apply_symm_apply]; exact Fin.ext he))
            have h2 : (π i).val ≠ m + 1 := fun he => hib (π.injective (by rw [π.apply_symm_apply]; exact Fin.ext he))
            by_cases hja : j = a
            · subst hja; rw [hπa, hπ'a]; omega
            · by_cases hjb : j = b
              · subst hjb; rw [hπb, hπ'b]; omega
              · rw [hfix j hja hjb]
      simp [hltij, hne]
    · simp [hltij]
  unfold invCount
  apply foldl_add_one_at (List.finRange n) a _ _ (List.mem_finRange a) (List.nodup_finRange n)
  · have hp : decide (a.val < b.val ∧ (π b).val < (π a).val) = false := by
      simp [hπa, hπb]
    rw [← finCount_add_ite _ b hp]
    apply finCount_congr; intro j
    by_cases hjb : j = b
    · subst hjb
      rw [if_pos rfl]
      change decide (a.val < b.val ∧ (π' b).val < (π' a).val) = true
      rw [hπ'a, hπ'b]; exact decide_eq_true ⟨hlt, Nat.lt_succ_self m⟩
    · rw [if_neg hjb]; exact hpair a j (Or.inr hjb)
  · intro i _ hia
    apply finCount_congr; intro j
    exact hpair i j (Or.inl hia)

theorem invCount_trans_adjSwap_parity {n : Nat} (π : Fin n ≃ Fin n) (m : Nat) (hm : m + 1 < n) :
    invCount (π.trans (adjSwap m hm)) % 2 = (invCount π + 1) % 2 := by
  let a := π.symm ⟨m, Nat.lt_of_succ_lt hm⟩
  let b := π.symm ⟨m + 1, hm⟩
  have hab : a.val ≠ b.val := by
    intro h
    have h1 := congrArg π (Fin.ext h)
    simp only [a, b, Equiv.apply_symm_apply] at h1
    have h2 := congrArg Fin.val h1; dsimp only at h2; omega
  by_cases hlt : a.val < b.val
  · rw [invCount_trans_adjSwap_lt π m hm hlt]
  · have hgt : b.val < a.val := by omega
    have hinv : (π.trans (adjSwap m hm)).trans (adjSwap m hm) = π := by
      apply Equiv.ext; intro x; exact (adjSwap m hm).left_inv (π x)
    have hsymm1 : (π.trans (adjSwap m hm)).symm ⟨m, Nat.lt_of_succ_lt hm⟩ = b := by
      apply (π.trans (adjSwap m hm)).injective
      rw [Equiv.apply_symm_apply]
      dsimp only [Equiv.trans_apply, adjSwap, Equiv.coe_fn_mk, b]
      rw [π.apply_symm_apply]; simp
    have hsymm2 : (π.trans (adjSwap m hm)).symm ⟨m + 1, hm⟩ = a := by
      apply (π.trans (adjSwap m hm)).injective
      rw [Equiv.apply_symm_apply]
      dsimp only [Equiv.trans_apply, adjSwap, Equiv.coe_fn_mk, a]
      rw [π.apply_symm_apply]; simp
    have hlt' : ((π.trans (adjSwap m hm)).symm ⟨m, Nat.lt_of_succ_lt hm⟩).val <
        ((π.trans (adjSwap m hm)).symm ⟨m + 1, hm⟩).val := by
      rw [hsymm1, hsymm2]; exact hgt
    have heq := invCount_trans_adjSwap_lt (π.trans (adjSwap m hm)) m hm hlt'
    rw [hinv] at heq
    omega

theorem permSignK_trans_adjSwap (k : FieldStruct) {n : Nat} (π : Fin n ≃ Fin n)
    (m : Nat) (hm : m + 1 < n) :
    permSignK k (π.trans (adjSwap m hm)) = k.neg (permSignK k π) := by
  unfold permSignK
  rw [signK_mod_eq k (invCount_trans_adjSwap_parity π m hm), signK_succ]

theorem invCount_refl (n : Nat) : invCount (Equiv.refl (Fin n)) = 0 := by
  unfold invCount
  rw [foldl_eq_zero_iff]; intro i _
  rw [finCount_eq_zero_iff]; intro j
  simp only [Equiv.refl_apply]; exact decide_eq_false (by omega)

theorem permSignK_refl (k : FieldStruct) (n : Nat) : permSignK k (Equiv.refl (Fin n)) = k.one := by
  unfold permSignK; rw [invCount_refl]; rfl

theorem eq_refl_of_strictMono {n : Nat} (π : Fin n ≃ Fin n)
    (hmono : ∀ i j : Fin n, i.val < j.val → (π i).val < (π j).val) :
    π = Equiv.refl (Fin n) := by
  have hge : ∀ i : Fin n, i.val ≤ (π i).val := by
    intro i
    rcases i with ⟨v, hv⟩
    induction v with
    | zero => exact Nat.zero_le _
    | succ v ih =>
      have h1 := ih (Nat.lt_of_succ_lt hv)
      have h2 := hmono ⟨v, Nat.lt_of_succ_lt hv⟩ ⟨v + 1, hv⟩ (Nat.lt_succ_self v)
      dsimp only at h1 h2 ⊢; omega
  have hle : ∀ i : Fin n, (π i).val ≤ i.val := by
    intro i
    have hinv_mono : ∀ a b : Fin n, a.val < b.val → (π.symm a).val < (π.symm b).val := by
      intro a b hab
      by_cases h : (π.symm a).val < (π.symm b).val
      · exact h
      · have hne : (π.symm a).val ≠ (π.symm b).val := fun he =>
          (Nat.ne_of_lt hab) (congrArg Fin.val (π.symm.injective (Fin.ext he)))
        have hlt2 := hmono (π.symm b) (π.symm a) (by omega)
        rw [π.apply_symm_apply, π.apply_symm_apply] at hlt2
        omega
    have hge_symm : ∀ a : Fin n, a.val ≤ (π.symm a).val := by
      intro a
      rcases a with ⟨v, hv⟩
      induction v with
      | zero => exact Nat.zero_le _
      | succ v ih =>
        have h1 := ih (Nat.lt_of_succ_lt hv)
        have h2 := hinv_mono ⟨v, Nat.lt_of_succ_lt hv⟩ ⟨v + 1, hv⟩ (Nat.lt_succ_self v)
        dsimp only at h1 h2 ⊢; omega
    have h1 := hge_symm (π i)
    rw [π.symm_apply_apply] at h1
    exact h1
  apply Equiv.ext; intro i
  exact Fin.ext (Nat.le_antisymm (hle i) (hge i))

theorem exists_adj_descent {n : Nat} (π : Fin n ≃ Fin n) (hne : π ≠ Equiv.refl (Fin n)) :
    ∃ (m : Nat) (hm : m + 1 < n),
      (π.symm ⟨m + 1, hm⟩).val < (π.symm ⟨m, Nat.lt_of_succ_lt hm⟩).val := by
  have hall : ¬ ∀ (m : Nat) (hm : m + 1 < n),
      (π.symm ⟨m, Nat.lt_of_succ_lt hm⟩).val < (π.symm ⟨m + 1, hm⟩).val := by
    intro h
    have hmono : ∀ a b : Fin n, a.val < b.val → (π.symm a).val < (π.symm b).val := by
      intro a b hab
      rcases b with ⟨bv, hbv⟩
      induction bv with
      | zero => dsimp only at hab; omega
      | succ bv ih =>
        dsimp only at hab
        by_cases he : a.val = bv
        · have ha : a = ⟨bv, Nat.lt_of_succ_lt hbv⟩ := Fin.ext he
          rw [ha]; exact h bv hbv
        · exact Nat.lt_trans (ih (Nat.lt_of_succ_lt hbv) (by dsimp only; omega)) (h bv hbv)
    have hsymm : π.symm = Equiv.refl (Fin n) := eq_refl_of_strictMono π.symm hmono
    apply hne
    apply Equiv.ext; intro x
    have h1 := congrArg (fun e => e (π x)) hsymm
    simpa using h1.symm
  -- Find minimal m constructively by scanning Fin n
  have hscan : ∀ (k : Nat) (hk : k ≤ n),
      (∀ (m : Nat) (hm : m + 1 < k),
        (π.symm ⟨m, Nat.lt_of_succ_lt (Nat.lt_of_lt_of_le hm hk)⟩).val <
        (π.symm ⟨m + 1, Nat.lt_of_lt_of_le hm hk⟩).val) ∨
      (∃ (m : Nat) (hm : m + 1 < n),
        (π.symm ⟨m + 1, hm⟩).val < (π.symm ⟨m, Nat.lt_of_succ_lt hm⟩).val) := by
    intro k hk
    induction k with
    | zero => left; intro m hm; omega
    | succ k ih =>
      rcases ih (Nat.le_of_succ_le hk) with hok | hex
      · cases k with
        | zero => left; intro m hm; omega
        | succ k' =>
          by_cases hcmp : (π.symm ⟨k', Nat.lt_of_succ_lt hk⟩).val < (π.symm ⟨k' + 1, hk⟩).val
          · left; intro m hm
            by_cases hmk : m = k'
            · subst hmk; exact hcmp
            · exact hok m (by omega)
          · right
            have hne' : (π.symm ⟨k', Nat.lt_of_succ_lt hk⟩).val ≠ (π.symm ⟨k' + 1, hk⟩).val := by
              intro he
              have h1 := congrArg Fin.val (π.symm.injective (Fin.ext he))
              dsimp only at h1; omega
            exact ⟨k', hk, by omega⟩
      · right; exact hex
  rcases hscan n (Nat.le_refl n) with hok | hex
  · exact absurd hok hall
  · exact hex

theorem perm_adjSwap_induction {n : Nat} (P : (Fin n ≃ Fin n) → Prop)
    (hrefl : P (Equiv.refl (Fin n)))
    (hstep : ∀ (π : Fin n ≃ Fin n) (m : Nat) (hm : m + 1 < n),
      P π → P (π.trans (adjSwap m hm))) :
    ∀ π : Fin n ≃ Fin n, P π := by
  intro π
  suffices h : ∀ c : Nat, ∀ τ : Fin n ≃ Fin n, invCount τ = c → P τ from h (invCount π) π rfl
  intro c
  induction c with
  | zero =>
    intro τ h0
    have hmono : ∀ i j : Fin n, i.val < j.val → (τ i).val < (τ j).val := by
      intro i j hij
      unfold invCount at h0
      have hi := (foldl_eq_zero_iff _ _).mp h0 i (List.mem_finRange i)
      have hj := (finCount_eq_zero_iff _).mp hi j
      have hne : (τ i).val ≠ (τ j).val := fun he =>
        (Nat.ne_of_lt hij) (congrArg Fin.val (τ.injective (Fin.ext he)))
      simp only [decide_eq_false_iff_not] at hj
      omega
    rw [eq_refl_of_strictMono τ hmono]
    exact hrefl
  | succ c ih =>
    intro τ hc
    have hne : τ ≠ Equiv.refl (Fin n) := by
      intro heq; subst heq; rw [invCount_refl] at hc; omega
    rcases exists_adj_descent τ hne with ⟨m, hm, hdesc⟩
    let τ' := τ.trans (adjSwap m hm)
    have hinv : τ'.trans (adjSwap m hm) = τ := by
      apply Equiv.ext; intro x; exact (adjSwap m hm).left_inv (τ x)
    have hsymm1 : τ'.symm ⟨m, Nat.lt_of_succ_lt hm⟩ = τ.symm ⟨m + 1, hm⟩ := by
      apply τ'.injective; rw [Equiv.apply_symm_apply]
      dsimp only [τ', Equiv.trans_apply, adjSwap, Equiv.coe_fn_mk]
      rw [τ.apply_symm_apply]; simp
    have hsymm2 : τ'.symm ⟨m + 1, hm⟩ = τ.symm ⟨m, Nat.lt_of_succ_lt hm⟩ := by
      apply τ'.injective; rw [Equiv.apply_symm_apply]
      dsimp only [τ', Equiv.trans_apply, adjSwap, Equiv.coe_fn_mk]
      rw [τ.apply_symm_apply]; simp
    have hlt' : (τ'.symm ⟨m, Nat.lt_of_succ_lt hm⟩).val < (τ'.symm ⟨m + 1, hm⟩).val := by
      rw [hsymm1, hsymm2]; exact hdesc
    have hcount := invCount_trans_adjSwap_lt τ' m hm hlt'
    rw [hinv, hc] at hcount
    have hc' : invCount τ' = c := by omega
    rw [← hinv]
    exact hstep τ' m hm (ih τ' hc')

theorem permSignK_trans (k : FieldStruct) {n : Nat} (π₁ π₂ : Fin n ≃ Fin n) :
    permSignK k (π₁.trans π₂) = k.mul (permSignK k π₁) (permSignK k π₂) := by
  induction π₂ using perm_adjSwap_induction with
  | hrefl => rw [Equiv.trans_refl, permSignK_refl, f_mul_one]
  | hstep τ m hm ih =>
    rw [← Equiv.trans_assoc, permSignK_trans_adjSwap, permSignK_trans_adjSwap, ih, f_mul_neg]

theorem permSignK_symm (k : FieldStruct) {n : Nat} (π : Fin n ≃ Fin n) :
    permSignK k π.symm = permSignK k π := by
  have h := permSignK_trans k π π.symm
  rw [Equiv.self_trans_symm, permSignK_refl] at h
  have h2 := congrArg (k.mul (permSignK k π)) h
  rw [← k.mul_assoc, permSignK, signK_mul_self, k.one_mul, f_mul_one] at h2
  exact h2.symm

def cycleZeroAux (n : Nat) : (m : Nat) → m ≤ n → Fin (n + 1) ≃ Fin (n + 1)
  | 0, _ => Equiv.refl _
  | m + 1, hm => (cycleZeroAux n m (Nat.le_of_succ_le hm)).trans (adjSwap m (Nat.succ_lt_succ hm))

def cycleZero {n : Nat} (i : Fin (n + 1)) : Fin (n + 1) ≃ Fin (n + 1) :=
  cycleZeroAux n i.val (Nat.le_of_lt_succ i.isLt)

theorem cycleZeroAux_zero (n m : Nat) (hm : m ≤ n) :
    cycleZeroAux n m hm 0 = ⟨m, Nat.lt_succ_of_le hm⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp only [cycleZeroAux, Equiv.trans_apply, adjSwap, Equiv.coe_fn_mk]
    rw [ih (Nat.le_of_succ_le hm)]; simp

theorem cycleZero_zero {n : Nat} (i : Fin (n + 1)) : cycleZero i 0 = i := by
  unfold cycleZero; rw [cycleZeroAux_zero]

theorem cycleZeroAux_succ (n m : Nat) (hm : m ≤ n) (j : Fin n) :
    cycleZeroAux n m hm j.succ = faceMap ⟨m, Nat.lt_succ_of_le hm⟩ j := by
  induction m with
  | zero =>
    dsimp only [cycleZeroAux, Equiv.refl_apply]
    exact (faceMap_zero j).symm
  | succ m ih =>
    dsimp only [cycleZeroAux, Equiv.trans_apply]
    rw [ih (Nat.le_of_succ_le hm)]
    apply Fin.ext
    unfold adjSwap faceMap; dsimp only
    by_cases h1 : j.val < m
    · have h2 : j.val < m + 1 := by omega
      have h3 : j.val ≠ m := by omega
      have h4 : j.val ≠ m + 1 := by omega
      simp [h1, h2, h3, h4]
    · by_cases h2 : j.val = m
      · simp [h2]
      · have h3 : ¬ (j.val < m + 1) := by omega
        have h4 : j.val + 1 ≠ m := by omega
        simp [h1, h2, h3, h4]

theorem cycleZero_succ {n : Nat} (i : Fin (n + 1)) (j : Fin n) :
    cycleZero i j.succ = faceMap i j := by
  unfold cycleZero; exact cycleZeroAux_succ n i.val (Nat.le_of_lt_succ i.isLt) j

theorem permSignK_cycleZeroAux (k : FieldStruct) (n m : Nat) (hm : m ≤ n) :
    permSignK k (cycleZeroAux n m hm) = signK k m := by
  induction m with
  | zero => exact permSignK_refl k (n + 1)
  | succ m ih =>
    dsimp only [cycleZeroAux]
    rw [permSignK_trans_adjSwap, ih (Nat.le_of_succ_le hm), signK_succ]

theorem permSignK_cycleZero (k : FieldStruct) {n : Nat} (i : Fin (n + 1)) :
    permSignK k (cycleZero i) = signK k i.val :=
  permSignK_cycleZeroAux k n i.val (Nat.le_of_lt_succ i.isLt)

def extendPerm {n : Nat} (τ : Fin n ≃ Fin n) : Fin (n + 1) ≃ Fin (n + 1) where
  toFun := Fin.cases 0 (fun j => (τ j).succ)
  invFun := Fin.cases 0 (fun j => (τ.symm j).succ)
  left_inv x := by cases x using Fin.cases <;> simp
  right_inv x := by cases x using Fin.cases <;> simp

theorem invCount_extendPerm {n : Nat} (τ : Fin n ≃ Fin n) :
    invCount (extendPerm τ) = invCount τ := by
  unfold invCount
  rw [List.finRange_succ]
  simp only [List.foldl_cons, Nat.zero_add]
  have hz : finCount (fun j : Fin (n + 1) =>
      decide ((0 : Fin (n + 1)).val < j.val ∧ (extendPerm τ j).val < (extendPerm τ 0).val)) = 0 := by
    rw [finCount_eq_zero_iff]; intro j
    simp [extendPerm]
  rw [hz, List.foldl_map]
  apply foldl_congr; intro i _
  simp only [finCount]
  have h0 : ¬ (i.succ.val < (0 : Fin (n + 1)).val ∧ (extendPerm τ 0).val < (extendPerm τ i.succ).val) := by
    simp
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
  apply finCount_congr; intro j
  simp [extendPerm]

theorem permSignK_extendPerm (k : FieldStruct) {n : Nat} (τ : Fin n ≃ Fin n) :
    permSignK k (extendPerm τ) = permSignK k τ := by
  unfold permSignK; rw [invCount_extendPerm]

def facePerm {n : Nat} (π : Fin (n + 1) ≃ Fin (n + 1)) (i : Fin (n + 1)) : Fin n ≃ Fin n :=
  let ψ := ((cycleZero i).trans π).trans (cycleZero (π i)).symm
  have hψ0 : ψ 0 = 0 := by
    dsimp only [ψ, Equiv.trans_apply]
    rw [cycleZero_zero]; exact (cycleZero (π i)).symm_apply_eq.mpr (cycleZero_zero (π i)).symm
  have hψs0 : ψ.symm 0 = 0 := by
    apply ψ.injective; rw [Equiv.apply_symm_apply, hψ0]
  { toFun := fun j =>
      have hne : ψ j.succ ≠ 0 := fun h =>
        Fin.succ_ne_zero j (ψ.injective (h.trans hψ0.symm))
      ⟨(ψ j.succ).val - 1, by
        have hpos : 0 < (ψ j.succ).val := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
        have hlt := (ψ j.succ).isLt; omega⟩
    invFun := fun j =>
      have hne : ψ.symm j.succ ≠ 0 := fun h =>
        Fin.succ_ne_zero j (ψ.symm.injective (h.trans hψs0.symm))
      ⟨(ψ.symm j.succ).val - 1, by
        have hpos : 0 < (ψ.symm j.succ).val := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
        have hlt := (ψ.symm j.succ).isLt; omega⟩
    left_inv := fun j => by
      dsimp only
      have hne : ψ j.succ ≠ 0 := fun h =>
        Fin.succ_ne_zero j (ψ.injective (h.trans hψ0.symm))
      have hpos : 0 < (ψ j.succ).val := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
      apply Fin.ext; dsimp only
      have heq : (⟨(ψ j.succ).val - 1, by omega⟩ : Fin n).succ = ψ j.succ :=
        Fin.ext (by dsimp only [Fin.val_succ]; omega)
      rw [heq, ψ.symm_apply_apply]; simp
    right_inv := fun j => by
      dsimp only
      have hne : ψ.symm j.succ ≠ 0 := fun h =>
        Fin.succ_ne_zero j (ψ.symm.injective (h.trans hψs0.symm))
      have hpos : 0 < (ψ.symm j.succ).val := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
      apply Fin.ext; dsimp only
      have heq : (⟨(ψ.symm j.succ).val - 1, by omega⟩ : Fin n).succ = ψ.symm j.succ :=
        Fin.ext (by dsimp only [Fin.val_succ]; omega)
      rw [heq, ψ.apply_symm_apply]; simp }

theorem extendPerm_facePerm {n : Nat} (π : Fin (n + 1) ≃ Fin (n + 1)) (i : Fin (n + 1)) :
    extendPerm (facePerm π i) = ((cycleZero i).trans π).trans (cycleZero (π i)).symm := by
  let ψ := ((cycleZero i).trans π).trans (cycleZero (π i)).symm
  have hψ0 : ψ 0 = 0 := by
    dsimp only [ψ, Equiv.trans_apply]
    rw [cycleZero_zero]; exact (cycleZero (π i)).symm_apply_eq.mpr (cycleZero_zero (π i)).symm
  apply Equiv.ext; intro x
  cases x using Fin.cases with
  | zero => exact hψ0.symm
  | succ j =>
    dsimp only [extendPerm, Equiv.coe_fn_mk, Fin.cases_succ, facePerm]
    have hne : ψ j.succ ≠ 0 := fun h =>
      Fin.succ_ne_zero j (ψ.injective (h.trans hψ0.symm))
    have hpos : 0 < (ψ j.succ).val := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
    apply Fin.ext; change ((ψ j.succ).val - 1) + 1 = (ψ j.succ).val; omega

theorem perm_faceMap {n : Nat} (π : Fin (n + 1) ≃ Fin (n + 1)) (i : Fin (n + 1)) (j : Fin n) :
    π (faceMap i j) = faceMap (π i) (facePerm π i j) := by
  have h := congrArg (fun e => cycleZero (π i) (e j.succ)) (extendPerm_facePerm π i)
  dsimp only [extendPerm, Equiv.coe_fn_mk, Fin.cases_succ, Equiv.trans_apply] at h
  rw [Equiv.apply_symm_apply, cycleZero_succ, cycleZero_succ] at h
  exact h.symm

theorem permSignK_facePerm (k : FieldStruct) {n : Nat} (π : Fin (n + 1) ≃ Fin (n + 1))
    (i : Fin (n + 1)) :
    k.mul (signK k i.val) (permSignK k (facePerm π i)) =
      k.mul (signK k (π i).val) (permSignK k π) := by
  have h := congrArg (permSignK k) (extendPerm_facePerm π i)
  rw [permSignK_extendPerm, permSignK_trans, permSignK_trans, permSignK_symm,
    permSignK_cycleZero, permSignK_cycleZero] at h
  rw [h, ← k.mul_assoc, ← k.mul_assoc, signK_mul_self, k.one_mul, k.mul_comm]

theorem finSum_equiv {k : FieldStruct} (V : KVec k) {n : Nat} (e : Fin n ≃ Fin n)
    (f : Fin n → V.Carrier) :
    finSum V (fun i => f (e i)) = finSum V f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change V.add (f (e 0)) (finSum V (fun i : Fin n => f (e i.succ))) = finSum V f
    have hrest : finSum V (fun i : Fin n => f (e i.succ)) =
        finSum V (fun i : Fin n => f (faceMap (e 0) (facePerm e 0 i))) := by
      apply finSum_congr; intro i
      rw [← faceMap_zero i, perm_faceMap]
    rw [hrest, ih (facePerm e 0) (fun j => f (faceMap (e 0) j)), ← finSum_remove V (e 0) f]

def permSplitEquiv (n : Nat) :
    Fin (n + 1) × (Fin n ≃ Fin n) ≃ (Fin (n + 1) ≃ Fin (n + 1)) where
  toFun p := (extendPerm p.2).trans (cycleZero p.1)
  invFun π := (π 0, facePerm π 0)
  left_inv p := by
    rcases p with ⟨j, τ⟩
    have h0 : ((extendPerm τ).trans (cycleZero j)) 0 = j := by
      dsimp only [Equiv.trans_apply, extendPerm, Equiv.coe_fn_mk, Fin.cases_zero]
      exact cycleZero_zero j
    apply Prod.ext
    · exact h0
    · have h1 := extendPerm_facePerm ((extendPerm τ).trans (cycleZero j)) 0
      rw [h0] at h1
      have hcz : cycleZero (0 : Fin (n + 1)) = Equiv.refl _ := rfl
      rw [hcz, Equiv.refl_trans, Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl] at h1
      apply Equiv.ext; intro x
      have h2 := congrArg (fun e => e x.succ) h1
      dsimp only [extendPerm, Equiv.coe_fn_mk, Fin.cases_succ] at h2
      exact Fin.ext (Nat.succ.inj (congrArg Fin.val h2))
  right_inv π := by
    dsimp only
    have h1 := extendPerm_facePerm π 0
    have hcz : cycleZero (0 : Fin (n + 1)) = Equiv.refl _ := rfl
    rw [hcz, Equiv.refl_trans] at h1
    rw [h1, Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.trans_refl]

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => by decide
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

def permEquiv : (n : Nat) → Fin (fact n) ≃ (Fin n ≃ Fin n)
  | 0 =>
    { toFun := fun _ => Equiv.refl (Fin 0)
      invFun := fun _ => ⟨0, by decide⟩
      left_inv := fun i => Fin.ext (by rcases i with ⟨_ | k, hk⟩; rfl; exact absurd hk (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.zero_le k))))
      right_inv := fun π => by apply Equiv.ext; intro i; exact i.elim0 }
  | n + 1 =>
    (prodEquiv (n + 1) (fact n)).symm.trans
      (({ toFun := fun p => (p.1, permEquiv n p.2)
          invFun := fun q => (q.1, (permEquiv n).symm q.2)
          left_inv := fun p => by simp
          right_inv := fun q => by simp } : Fin (n + 1) × Fin (fact n) ≃ Fin (n + 1) × (Fin n ≃ Fin n)).trans (permSplitEquiv n))

def permSum {k : FieldStruct} (V : KVec k) {n : Nat} (f : (Fin n ≃ Fin n) → V.Carrier) : V.Carrier :=
  finSum V (fun i : Fin (fact n) => f (permEquiv n i))

theorem permSum_congr {k : FieldStruct} (V : KVec k) {n : Nat}
    {f g : (Fin n ≃ Fin n) → V.Carrier} (h : ∀ π, f π = g π) :
    permSum V f = permSum V g :=
  finSum_congr V (fun i => h (permEquiv n i))

theorem permSum_equiv {k : FieldStruct} (V : KVec k) {n : Nat}
    (e : (Fin n ≃ Fin n) ≃ (Fin n ≃ Fin n)) (f : (Fin n ≃ Fin n) → V.Carrier) :
    permSum V (fun π => f (e π)) = permSum V f := by
  unfold permSum
  let e' : Fin (fact n) ≃ Fin (fact n) :=
    ((permEquiv n).trans e).trans (permEquiv n).symm
  have h : ∀ i, f (e (permEquiv n i)) = f (permEquiv n (e' i)) := by
    intro i; dsimp only [e', Equiv.trans_apply]; rw [Equiv.apply_symm_apply]
  rw [finSum_congr V h]; exact finSum_equiv V e' (fun i => f (permEquiv n i))

theorem permSum_const {k : FieldStruct} (V : KVec k) (n : Nat) (x : V.Carrier) :
    permSum V (fun _ : Fin n ≃ Fin n => x) = V.smul (fieldOfNat k (fact n)) x :=
  finSum_const V (fact n) x

theorem permSum_smul {k : FieldStruct} (V : KVec k) {n : Nat} (c : k.Carrier)
    (f : (Fin n ≃ Fin n) → V.Carrier) :
    permSum V (fun π => V.smul c (f π)) = V.smul c (permSum V f) :=
  finSum_smul V c _

theorem map_permSum {k : FieldStruct} {V W : KVec k} (L : LinMap V W) {n : Nat}
    (f : (Fin n ≃ Fin n) → V.Carrier) :
    L.toFun (permSum V f) = permSum W (fun π => L.toFun (f π)) :=
  map_finSum V L _

theorem permSum_succ {k : FieldStruct} (V : KVec k) {n : Nat}
    (f : (Fin (n + 1) ≃ Fin (n + 1)) → V.Carrier) :
    permSum V f =
      finSum V (fun j : Fin (n + 1) =>
        permSum V (fun τ : Fin n ≃ Fin n => f ((extendPerm τ).trans (cycleZero j)))) := by
  unfold permSum
  dsimp only [permEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, permSplitEquiv]
  exact finSum_prodEquiv V (n + 1) (fact n)
    (fun j t => f ((extendPerm (permEquiv n t)).trans (cycleZero j)))


/-! ## Section 3: Free vector spaces, singular chains, and alternating quotient -/

theorem linMap_ext {k : FieldStruct} {V W : KVec k} {L₁ L₂ : LinMap V W}
    (h : ∀ x, L₁.toFun x = L₂.toFun x) : L₁ = L₂ := by
  cases L₁; cases L₂
  congr
  funext x
  exact h x

def zeroLinMap {k : FieldStruct} (V W : KVec k) : LinMap V W where
  toFun _ := W.zero
  map_zero := rfl
  map_add _ _ := (W.zero_add W.zero).symm
  map_neg _ := (v_neg_zero W).symm
  map_smul c _ := (v_smul_zero W c).symm

def compLinMap {k : FieldStruct} {U V W : KVec k} (g : LinMap V W) (f : LinMap U V) : LinMap U W where
  toFun x := g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add x y := by rw [f.map_add, g.map_add]
  map_neg x := by rw [f.map_neg, g.map_neg]
  map_smul c x := by rw [f.map_smul, g.map_smul]

theorem finSum_permSum {k : FieldStruct} (V : KVec k) {m n : Nat}
    (f : Fin m → (Fin n ≃ Fin n) → V.Carrier) :
    finSum V (fun i => permSum V (fun π => f i π)) =
      permSum V (fun π => finSum V (fun i => f i π)) :=
  finSum_comm V (fun i t => f i (permEquiv n t))

theorem eq_zero_of_eq_neg {k : FieldStruct} (hk : IsCharZero k) (V : KVec k)
    (x : V.Carrier) (h : x = V.neg x) : x = V.zero := by
  have h2 : V.smul (fieldOfNat k 2) x = V.zero := by
    change V.smul (k.add (k.add k.zero k.one) k.one) x = V.zero
    rw [k.zero_add, V.add_smul, V.one_smul]
    calc V.add x x = V.add (V.neg x) x := by rw [← h]
      _ = V.zero := V.add_left_neg x
  have hne : fieldOfNat k 2 ≠ k.zero := hk 2 (by decide)
  calc x = V.smul k.one x := (V.one_smul x).symm
    _ = V.smul (k.mul (k.inv (fieldOfNat k 2)) (fieldOfNat k 2)) x := by
      rw [f_inv_mul_cancel k hne]
    _ = V.smul (k.inv (fieldOfNat k 2)) (V.smul (fieldOfNat k 2) x) := V.smul_smul _ _ _
    _ = V.smul (k.inv (fieldOfNat k 2)) V.zero := by rw [h2]
    _ = V.zero := v_smul_zero V _

inductive LinExpr (k : FieldStruct) (α : Type 0) : Type 0 where
  | zero : LinExpr k α
  | single : α → LinExpr k α
  | add : LinExpr k α → LinExpr k α → LinExpr k α
  | neg : LinExpr k α → LinExpr k α
  | smul : k.Carrier → LinExpr k α → LinExpr k α

def evalExpr {k : FieldStruct} {α : Type 0} (V : KVec k) (φ : α → V.Carrier) :
    LinExpr k α → V.Carrier
  | .zero => V.zero
  | .single a => φ a
  | .add x y => V.add (evalExpr V φ x) (evalExpr V φ y)
  | .neg x => V.neg (evalExpr V φ x)
  | .smul c x => V.smul c (evalExpr V φ x)

def FreeRel (k : FieldStruct) (α : Type 0) (x y : LinExpr k α) : Prop :=
  ∀ (V : KVec k) (φ : α → V.Carrier), evalExpr V φ x = evalExpr V φ y

def FreeVec (k : FieldStruct) (α : Type 0) : KVec k where
  Carrier := Quot (FreeRel k α)
  zero := Quot.mk _ .zero
  add := Quot.lift₂ (fun x y => Quot.mk _ (.add x y))
    (fun x y₁ y₂ h => Quot.sound (fun V φ => by simp only [evalExpr, h V φ]))
    (fun x₁ x₂ y h => Quot.sound (fun V φ => by simp only [evalExpr, h V φ]))
  neg := Quot.lift (fun x => Quot.mk _ (.neg x))
    (fun x₁ x₂ h => Quot.sound (fun V φ => by simp only [evalExpr, h V φ]))
  smul c := Quot.lift (fun x => Quot.mk _ (.smul c x))
    (fun x₁ x₂ h => Quot.sound (fun V φ => by simp only [evalExpr, h V φ]))
  add_assoc x y z := by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact Quot.sound (fun V φ => V.add_assoc _ _ _)
  add_comm x y := by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact Quot.sound (fun V φ => V.add_comm _ _)
  zero_add x := by
    induction x using Quot.ind with | _ a =>
    exact Quot.sound (fun V φ => V.zero_add _)
  add_left_neg x := by
    induction x using Quot.ind with | _ a =>
    exact Quot.sound (fun V φ => V.add_left_neg _)
  smul_add c x y := by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact Quot.sound (fun V φ => V.smul_add c _ _)
  add_smul c d x := by
    induction x using Quot.ind with | _ a =>
    exact Quot.sound (fun V φ => V.add_smul c d _)
  smul_smul c d x := by
    induction x using Quot.ind with | _ a =>
    exact Quot.sound (fun V φ => V.smul_smul c d _)
  one_smul x := by
    induction x using Quot.ind with | _ a =>
    exact Quot.sound (fun V φ => V.one_smul _)

def freeSingle (k : FieldStruct) {α : Type 0} (a : α) : (FreeVec k α).Carrier :=
  Quot.mk _ (.single a)

def freeLift {k : FieldStruct} {α : Type 0} (V : KVec k) (φ : α → V.Carrier) :
    LinMap (FreeVec k α) V where
  toFun := Quot.lift (evalExpr V φ) (fun _ _ h => h V φ)
  map_zero := rfl
  map_add x y := by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b => rfl
  map_neg x := by
    induction x using Quot.ind with | _ a => rfl
  map_smul c x := by
    induction x using Quot.ind with | _ a => rfl

theorem freeLift_single {k : FieldStruct} {α : Type 0} (V : KVec k) (φ : α → V.Carrier) (a : α) :
    (freeLift V φ).toFun (freeSingle k a) = φ a := rfl

theorem freeLift_unique {k : FieldStruct} {α : Type 0} (V : KVec k) (φ : α → V.Carrier)
    (L : LinMap (FreeVec k α) V) (hL : ∀ a, L.toFun (freeSingle k a) = φ a) :
    L = freeLift V φ := by
  apply linMap_ext
  intro x
  induction x using Quot.ind with | _ e =>
  induction e with
  | zero => exact L.map_zero
  | single a => exact hL a
  | add e₁ e₂ ih₁ ih₂ =>
    exact (L.map_add (Quot.mk _ e₁) (Quot.mk _ e₂)).trans (by rw [ih₁, ih₂]; rfl)
  | neg e ih =>
    exact (L.map_neg (Quot.mk _ e)).trans (by rw [ih]; rfl)
  | smul c e ih =>
    exact (L.map_smul c (Quot.mk _ e)).trans (by rw [ih]; rfl)

theorem freeLinMap_eq_of_single {k : FieldStruct} {α : Type 0} {V : KVec k}
    (L₁ L₂ : LinMap (FreeVec k α) V)
    (h : ∀ a, L₁.toFun (freeSingle k a) = L₂.toFun (freeSingle k a)) : L₁ = L₂ := by
  have h1 := freeLift_unique V (fun a => L₂.toFun (freeSingle k a)) L₁ h
  have h2 := freeLift_unique V (fun a => L₂.toFun (freeSingle k a)) L₂ (fun _ => rfl)
  exact h1.trans h2.symm

def freeMap {k : FieldStruct} {α β : Type 0} (f : α → β) :
    LinMap (FreeVec k α) (FreeVec k β) :=
  freeLift (FreeVec k β) (fun a => freeSingle k (f a))

theorem freeMap_single {k : FieldStruct} {α β : Type 0} (f : α → β) (a : α) :
    (freeMap (k := k) f).toFun (freeSingle k a) = freeSingle k (f a) := rfl

theorem freeMap_comp {k : FieldStruct} {α β γ : Type 0} (g : β → γ) (f : α → β)
    (x : (FreeVec k α).Carrier) :
    (freeMap (k := k) (g ∘ f)).toFun x = (freeMap (k := k) g).toFun ((freeMap (k := k) f).toFun x) := by
  have h := freeLinMap_eq_of_single (freeMap (k := k) (g ∘ f))
    (compLinMap (freeMap (k := k) g) (freeMap (k := k) f)) (fun _ => rfl)
  exact congrArg (fun L => L.toFun x) h

theorem freeMap_id {k : FieldStruct} {α : Type 0} (x : (FreeVec k α).Carrier) :
    (freeMap (k := k) (id : α → α)).toFun x = x := by
  have h := freeLinMap_eq_of_single (freeMap (k := k) (id : α → α))
    { toFun := id, map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl,
      map_smul := fun _ _ => rfl } (fun _ => rfl)
  exact congrArg (fun L => L.toFun x) h

def singD (k : FieldStruct) (X : SymSimplicialSet) (n : Nat) :
    LinMap (FreeVec k (X.obj (n + 1))) (FreeVec k (X.obj n)) :=
  freeLift (FreeVec k (X.obj n)) (fun σ =>
    finSum (FreeVec k (X.obj n)) (fun i : Fin (n + 2) =>
      (FreeVec k (X.obj n)).smul (signK k i.val) (freeSingle k (X.map (faceMap i) σ))))

theorem singD_single (k : FieldStruct) (X : SymSimplicialSet) (n : Nat) (σ : X.obj (n + 1)) :
    (singD k X n).toFun (freeSingle k σ) =
      finSum (FreeVec k (X.obj n)) (fun i : Fin (n + 2) =>
        (FreeVec k (X.obj n)).smul (signK k i.val) (freeSingle k (X.map (faceMap i) σ))) := rfl

theorem singD_natural (k : FieldStruct) {X Y : SymSimplicialSet}
    (F : ∀ {m : Nat}, X.obj m → Y.obj m)
    (hF : ∀ {m n : Nat} (f : Fin (m + 1) → Fin (n + 1)) (x : X.obj n),
      F (X.map f x) = Y.map f (F x))
    (n : Nat) (x : (FreeVec k (X.obj (n + 1))).Carrier) :
    (singD k Y n).toFun ((freeMap (k := k) (F (m := n + 1))).toFun x) =
      (freeMap (k := k) (F (m := n))).toFun ((singD k X n).toFun x) := by
  have h := freeLinMap_eq_of_single
    (compLinMap (singD k Y n) (freeMap (k := k) (F (m := n + 1))))
    (compLinMap (freeMap (k := k) (F (m := n))) (singD k X n))
    (fun σ => by
      dsimp only [compLinMap]
      rw [freeMap_single, singD_single, singD_single, map_finSum]
      apply finSum_congr; intro i
      rw [(freeMap (k := k) (F (m := n))).map_smul, freeMap_single, hF])
  exact congrArg (fun L => L.toFun x) h

theorem singD_comp_singD (k : FieldStruct) (hk : IsCharZero k) (X : SymSimplicialSet)
    (n : Nat) (x : (FreeVec k (X.obj (n + 2))).Carrier) :
    (singD k X n).toFun ((singD k X (n + 1)).toFun x) = (FreeVec k (X.obj n)).zero := by
  have h := freeLinMap_eq_of_single
    (compLinMap (singD k X n) (singD k X (n + 1)))
    (zeroLinMap (FreeVec k (X.obj (n + 2))) (FreeVec k (X.obj n)))
    (fun σ => by
      dsimp only [compLinMap, zeroLinMap]
      let V := FreeVec k (X.obj n)
      let g : Fin (n + 3) → Fin (n + 2) → V.Carrier := fun i j =>
        V.smul (signK k (i.val + j.val))
          (freeSingle k (X.map (faceMap i ∘ faceMap j) σ))
      have hval : (singD k X n).toFun ((singD k X (n + 1)).toFun (freeSingle k σ)) =
          finSum V (fun i : Fin (n + 3) => finSum V (fun j : Fin (n + 2) => g i j)) := by
        rw [singD_single, map_finSum]
        apply finSum_congr; intro i
        rw [(singD k X n).map_smul, singD_single, ← finSum_smul]
        apply finSum_congr; intro j
        rw [← V.smul_smul, ← signK_add, ← X.map_comp]
      rw [hval]
      apply eq_zero_of_eq_neg hk V
      let e : Fin ((n + 3) * (n + 2)) ≃ Fin ((n + 3) * (n + 2)) :=
        ((prodEquiv (n + 3) (n + 2)).symm.trans (pairSwap (n + 1))).trans (prodEquiv (n + 3) (n + 2))
      rw [← finSum_prodEquiv V (n + 3) (n + 2) g]
      calc finSum V (fun p => g ((prodEquiv (n + 3) (n + 2)).symm p).1 ((prodEquiv (n + 3) (n + 2)).symm p).2)
          = finSum V (fun p => g ((prodEquiv (n + 3) (n + 2)).symm (e p)).1 ((prodEquiv (n + 3) (n + 2)).symm (e p)).2) :=
            (finSum_equiv V e (fun p => g ((prodEquiv (n + 3) (n + 2)).symm p).1 ((prodEquiv (n + 3) (n + 2)).symm p).2)).symm
        _ = V.neg (finSum V (fun p => g ((prodEquiv (n + 3) (n + 2)).symm p).1 ((prodEquiv (n + 3) (n + 2)).symm p).2)) := by
            rw [← finSum_neg]
            apply finSum_congr; intro p
            have he : (prodEquiv (n + 3) (n + 2)).symm (e p) =
                pairSwap (n + 1) ((prodEquiv (n + 3) (n + 2)).symm p) := by
              dsimp only [e, Equiv.trans_apply]; rw [Equiv.symm_apply_apply]
            rw [he]
            let q := (prodEquiv (n + 3) (n + 2)).symm p
            dsimp only [g]
            have hface : (faceMap (pairSwap (n + 1) q).1 ∘ faceMap (pairSwap (n + 1) q).2) =
                (faceMap q.1 ∘ faceMap q.2) := by
              funext m; exact faceMap_pairSwap (n + 1) q m
            rw [hface, signK_mod_eq k (parity_pairSwap (n + 1) q), signK_succ, v_neg_smul])
  exact congrArg (fun L => L.toFun x) h

def singChainComplex (k : FieldStruct) (hk : IsCharZero k) (X : SymSimplicialSet) :
    ChainComplex k where
  obj n := FreeVec k (X.obj n)
  d := singD k X
  d_comp_d := singD_comp_singD k hk X

theorem singChainComplex_spec (k : FieldStruct) (hk : IsCharZero k) (X : SymSimplicialSet) :
    IsSingChainComplex X (singChainComplex k hk X) (fun _ => freeSingle k) := by
  refine ⟨?_, ?_⟩
  · intro n V φ
    exact ⟨freeLift V φ, freeLift_single V φ, fun L hL => freeLift_unique V φ L hL⟩
  · intro n σ; rfl

def IsAltMap {k : FieldStruct} {X : SymSimplicialSet} {n : Nat} {V : KVec k}
    (φ : X.obj n → V.Carrier) : Prop :=
  ∀ (σ : X.obj n) (π : Fin (n + 1) ≃ Fin (n + 1)),
    φ (X.map π σ) = V.smul (permSignK k π) (φ σ)

def AltRel (k : FieldStruct) (X : SymSimplicialSet) (n : Nat)
    (x y : LinExpr k (X.obj n)) : Prop :=
  ∀ (V : KVec k) (φ : X.obj n → V.Carrier), IsAltMap φ → evalExpr V φ x = evalExpr V φ y

def AltVec (k : FieldStruct) (X : SymSimplicialSet) (n : Nat) : KVec k where
  Carrier := Quot (AltRel k X n)
  zero := Quot.mk _ .zero
  add := Quot.lift₂ (fun x y => Quot.mk _ (.add x y))
    (fun x y₁ y₂ h => Quot.sound (fun V φ hφ => by simp only [evalExpr, h V φ hφ]))
    (fun x₁ x₂ y h => Quot.sound (fun V φ hφ => by simp only [evalExpr, h V φ hφ]))
  neg := Quot.lift (fun x => Quot.mk _ (.neg x))
    (fun x₁ x₂ h => Quot.sound (fun V φ hφ => by simp only [evalExpr, h V φ hφ]))
  smul c := Quot.lift (fun x => Quot.mk _ (.smul c x))
    (fun x₁ x₂ h => Quot.sound (fun V φ hφ => by simp only [evalExpr, h V φ hφ]))
  add_assoc x y z := by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact Quot.sound (fun V φ _ => V.add_assoc _ _ _)
  add_comm x y := by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact Quot.sound (fun V φ _ => V.add_comm _ _)
  zero_add x := by
    induction x using Quot.ind with | _ a =>
    exact Quot.sound (fun V φ _ => V.zero_add _)
  add_left_neg x := by
    induction x using Quot.ind with | _ a =>
    exact Quot.sound (fun V φ _ => V.add_left_neg _)
  smul_add c x y := by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact Quot.sound (fun V φ _ => V.smul_add c _ _)
  add_smul c d x := by
    induction x using Quot.ind with | _ a =>
    exact Quot.sound (fun V φ _ => V.add_smul c d _)
  smul_smul c d x := by
    induction x using Quot.ind with | _ a =>
    exact Quot.sound (fun V φ _ => V.smul_smul c d _)
  one_smul x := by
    induction x using Quot.ind with | _ a =>
    exact Quot.sound (fun V φ _ => V.one_smul _)

def altSingle (k : FieldStruct) (X : SymSimplicialSet) (n : Nat) (σ : X.obj n) :
    (AltVec k X n).Carrier :=
  Quot.mk _ (.single σ)

theorem altSingle_perm (k : FieldStruct) (X : SymSimplicialSet) (n : Nat)
    (σ : X.obj n) (π : Fin (n + 1) ≃ Fin (n + 1)) :
    altSingle k X n (X.map π σ) = (AltVec k X n).smul (permSignK k π) (altSingle k X n σ) :=
  Quot.sound (fun _ _ hφ => hφ σ π)

def altLift {k : FieldStruct} {X : SymSimplicialSet} {n : Nat}
    (V : KVec k) (φ : X.obj n → V.Carrier) (hφ : IsAltMap φ) :
    LinMap (AltVec k X n) V where
  toFun := Quot.lift (evalExpr V φ) (fun _ _ h => h V φ hφ)
  map_zero := rfl
  map_add x y := by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b => rfl
  map_neg x := by
    induction x using Quot.ind with | _ a => rfl
  map_smul c x := by
    induction x using Quot.ind with | _ a => rfl

theorem altLift_single {k : FieldStruct} {X : SymSimplicialSet} {n : Nat}
    (V : KVec k) (φ : X.obj n → V.Carrier) (hφ : IsAltMap φ) (σ : X.obj n) :
    (altLift V φ hφ).toFun (altSingle k X n σ) = φ σ := rfl

theorem altLift_unique {k : FieldStruct} {X : SymSimplicialSet} {n : Nat}
    (V : KVec k) (φ : X.obj n → V.Carrier) (hφ : IsAltMap φ)
    (M : LinMap (AltVec k X n) V) (hM : ∀ σ, M.toFun (altSingle k X n σ) = φ σ) :
    M = altLift V φ hφ := by
  apply linMap_ext
  intro x
  induction x using Quot.ind with | _ e =>
  induction e with
  | zero => exact M.map_zero
  | single σ => exact hM σ
  | add e₁ e₂ ih₁ ih₂ =>
    exact (M.map_add (Quot.mk _ e₁) (Quot.mk _ e₂)).trans (by rw [ih₁, ih₂]; rfl)
  | neg e ih =>
    exact (M.map_neg (Quot.mk _ e)).trans (by rw [ih]; rfl)
  | smul c e ih =>
    exact (M.map_smul c (Quot.mk _ e)).trans (by rw [ih]; rfl)

theorem altLinMap_eq_of_single {k : FieldStruct} {X : SymSimplicialSet} {n : Nat} {V : KVec k}
    (M₁ M₂ : LinMap (AltVec k X n) V)
    (h : ∀ σ, M₁.toFun (altSingle k X n σ) = M₂.toFun (altSingle k X n σ)) : M₁ = M₂ := by
  have hφ : IsAltMap (fun σ => M₂.toFun (altSingle k X n σ)) := fun σ π => by
    dsimp only; rw [altSingle_perm, M₂.map_smul]
  have h1 := altLift_unique V _ hφ M₁ h
  have h2 := altLift_unique V _ hφ M₂ (fun _ => rfl)
  exact h1.trans h2.symm

def altQuot (k : FieldStruct) (X : SymSimplicialSet) (n : Nat) :
    LinMap (FreeVec k (X.obj n)) (AltVec k X n) :=
  freeLift (AltVec k X n) (altSingle k X n)

theorem altQuot_single (k : FieldStruct) (X : SymSimplicialSet) (n : Nat) (σ : X.obj n) :
    (altQuot k X n).toFun (freeSingle k σ) = altSingle k X n σ := rfl

theorem altD_isAlt (k : FieldStruct) (X : SymSimplicialSet) (n : Nat) :
    IsAltMap (X := X) (n := n + 1) (V := AltVec k X n)
      (fun σ => (altQuot k X n).toFun ((singD k X n).toFun (freeSingle k σ))) := by
  intro σ π; dsimp only
  let W := AltVec k X n
  have hL : ∀ τ : X.obj (n + 1),
      (altQuot k X n).toFun ((singD k X n).toFun (freeSingle k τ)) =
        finSum W (fun i : Fin (n + 2) =>
          W.smul (signK k i.val) (altSingle k X n (X.map (faceMap i) τ))) := by
    intro τ
    rw [singD_single, map_finSum]
    apply finSum_congr; intro i
    rw [(altQuot k X n).map_smul, altQuot_single]
  rw [hL (X.map π σ), hL σ, ← finSum_smul]
  have hstep : finSum W (fun i : Fin (n + 2) =>
        W.smul (signK k i.val) (altSingle k X n (X.map (faceMap i) (X.map π σ)))) =
      finSum W (fun i : Fin (n + 2) =>
        W.smul (permSignK k π)
          (W.smul (signK k (π i).val) (altSingle k X n (X.map (faceMap (π i)) σ)))) := by
    apply finSum_congr; intro i
    rw [← X.map_comp]
    have hcomp : (π ∘ faceMap i) = (faceMap (π i) ∘ facePerm π i) := by
      funext j; exact perm_faceMap π i j
    rw [hcomp, X.map_comp, altSingle_perm, ← W.smul_smul, permSignK_facePerm,
      k.mul_comm, W.smul_smul]
  rw [hstep]
  exact finSum_equiv W π (fun j : Fin (n + 2) =>
    W.smul (permSignK k π) (W.smul (signK k j.val) (altSingle k X n (X.map (faceMap j) σ))))

def altD (k : FieldStruct) (X : SymSimplicialSet) (n : Nat) :
    LinMap (AltVec k X (n + 1)) (AltVec k X n) :=
  altLift (AltVec k X n)
    (fun σ => (altQuot k X n).toFun ((singD k X n).toFun (freeSingle k σ)))
    (altD_isAlt k X n)

theorem altD_comp_altQuot (k : FieldStruct) (X : SymSimplicialSet) (n : Nat)
    (x : (FreeVec k (X.obj (n + 1))).Carrier) :
    (altD k X n).toFun ((altQuot k X (n + 1)).toFun x) =
      (altQuot k X n).toFun ((singD k X n).toFun x) := by
  have h := freeLinMap_eq_of_single
    (compLinMap (altD k X n) (altQuot k X (n + 1)))
    (compLinMap (altQuot k X n) (singD k X n))
    (fun _ => rfl)
  exact congrArg (fun L => L.toFun x) h

theorem altD_comp_altD (k : FieldStruct) (hk : IsCharZero k) (X : SymSimplicialSet)
    (n : Nat) (x : (AltVec k X (n + 2)).Carrier) :
    (altD k X n).toFun ((altD k X (n + 1)).toFun x) = (AltVec k X n).zero := by
  have h := altLinMap_eq_of_single
    (compLinMap (altD k X n) (altD k X (n + 1)))
    (zeroLinMap (AltVec k X (n + 2)) (AltVec k X n))
    (fun σ => by
      change (altD k X n).toFun ((altQuot k X (n + 1)).toFun ((singD k X (n + 1)).toFun (freeSingle k σ))) = _
      rw [altD_comp_altQuot, singD_comp_singD k hk X n, (altQuot k X n).map_zero]; rfl)
  exact congrArg (fun L => L.toFun x) h

def altChainComplex (k : FieldStruct) (hk : IsCharZero k) (X : SymSimplicialSet) :
    ChainComplex k where
  obj n := AltVec k X n
  d := altD k X
  d_comp_d := altD_comp_altD k hk X

def altQuotMap (k : FieldStruct) (hk : IsCharZero k) (X : SymSimplicialSet) :
    ChainMap (singChainComplex k hk X) (altChainComplex k hk X) where
  f := altQuot k X
  comm := altD_comp_altQuot k X

theorem altQuotMap_spec (k : FieldStruct) (hk : IsCharZero k) (X : SymSimplicialSet) :
    IsOrientedUnparamQuot X (singChainComplex k hk X) (altChainComplex k hk X)
      (altQuotMap k hk X) (fun _ => freeSingle k) := by
  refine ⟨?_, ?_⟩
  · intro n σ π
    exact altSingle_perm k X n σ π
  · intro n V L hL
    have hφ : IsAltMap (X := X) (n := n) (V := V) (fun σ => L.toFun (freeSingle k σ)) := hL
    refine ⟨altLift V _ hφ, ?_, ?_⟩
    · intro x
      have h := freeLinMap_eq_of_single
        (compLinMap (altLift V _ hφ) (altQuot k X n)) L (fun _ => rfl)
      exact congrArg (fun M => M.toFun x) h
    · intro M hM
      apply altLift_unique
      intro σ
      exact hM (freeSingle k σ)

/-! ## Section 4: Section `g`, Acyclic Models Homotopy `H`, and Chain Homotopy Equivalence -/

def altProj (k : FieldStruct) (X : SymSimplicialSet) (n : Nat) :
    LinMap (FreeVec k (X.obj n)) (FreeVec k (X.obj n)) :=
  freeLift (FreeVec k (X.obj n)) (fun σ =>
    (FreeVec k (X.obj n)).smul (k.inv (fieldOfNat k (fact (n + 1))))
      (permSum (FreeVec k (X.obj n)) (fun π : Fin (n + 1) ≃ Fin (n + 1) =>
        (FreeVec k (X.obj n)).smul (permSignK k π) (freeSingle k (X.map π σ)))))

theorem altProj_single (k : FieldStruct) (X : SymSimplicialSet) (n : Nat) (σ : X.obj n) :
    (altProj k X n).toFun (freeSingle k σ) =
      (FreeVec k (X.obj n)).smul (k.inv (fieldOfNat k (fact (n + 1))))
        (permSum (FreeVec k (X.obj n)) (fun π : Fin (n + 1) ≃ Fin (n + 1) =>
          (FreeVec k (X.obj n)).smul (permSignK k π) (freeSingle k (X.map π σ)))) := rfl

theorem altProj_zero (k : FieldStruct) (X : SymSimplicialSet)
    (x : (FreeVec k (X.obj 0)).Carrier) :
    (altProj k X 0).toFun x = x := by
  have h := freeLinMap_eq_of_single (altProj k X 0)
    { toFun := id, map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl,
      map_smul := fun _ _ => rfl }
    (fun σ => by
      let V := FreeVec k (X.obj 0)
      rw [altProj_single]
      have hsum : permSum V (fun π : Fin 1 ≃ Fin 1 => V.smul (permSignK k π) (freeSingle k (X.map π σ))) =
          freeSingle k σ := by
        have hall : ∀ π : Fin 1 ≃ Fin 1, π = Equiv.refl (Fin 1) := by
          intro π; apply Equiv.ext; intro i
          exact Fin.ext (by have h1 := (π i).isLt; have h2 := i.isLt; omega)
        have hcongr : permSum V (fun π : Fin 1 ≃ Fin 1 =>
              V.smul (permSignK k π) (freeSingle k (X.map π σ))) =
            permSum V (fun _ : Fin 1 ≃ Fin 1 => freeSingle k σ) := by
          apply permSum_congr; intro π
          rw [hall π, permSignK_refl, V.one_smul]
          change freeSingle k (X.map id σ) = freeSingle k σ
          rw [X.map_id]
        rw [hcongr, permSum_const]
        change V.smul (k.add k.zero k.one) (freeSingle k σ) = freeSingle k σ
        rw [k.zero_add, V.one_smul]
      rw [hsum]
      have h1 : fieldOfNat k (fact 1) = k.one := by
        change k.add k.zero k.one = k.one; exact k.zero_add k.one
      have hinv1 : k.inv k.one = k.one := by
        have hmul := k.mul_inv_cancel k.one k.zero_ne_one.symm
        rw [k.one_mul] at hmul; exact hmul
      rw [h1, hinv1, V.one_smul]; rfl)
  exact congrArg (fun L => L.toFun x) h

theorem altProj_natural (k : FieldStruct) {X Y : SymSimplicialSet}
    (F : ∀ {m : Nat}, X.obj m → Y.obj m)
    (hF : ∀ {m n : Nat} (f : Fin (m + 1) → Fin (n + 1)) (x : X.obj n),
      F (X.map f x) = Y.map f (F x))
    (n : Nat) (x : (FreeVec k (X.obj n)).Carrier) :
    (altProj k Y n).toFun ((freeMap (k := k) (F (m := n))).toFun x) =
      (freeMap (k := k) (F (m := n))).toFun ((altProj k X n).toFun x) := by
  have h := freeLinMap_eq_of_single
    (compLinMap (altProj k Y n) (freeMap (k := k) (F (m := n))))
    (compLinMap (freeMap (k := k) (F (m := n))) (altProj k X n))
    (fun σ => by
      dsimp only [compLinMap]
      rw [freeMap_single, altProj_single, altProj_single,
        (freeMap (k := k) (F (m := n))).map_smul, map_permSum]
      congr 1
      apply permSum_congr; intro π
      rw [(freeMap (k := k) (F (m := n))).map_smul, freeMap_single, hF])
  exact congrArg (fun L => L.toFun x) h

theorem altProj_isAlt (k : FieldStruct) (X : SymSimplicialSet) (n : Nat) :
    IsAltMap (X := X) (n := n) (V := FreeVec k (X.obj n))
      (fun σ => (altProj k X n).toFun (freeSingle k σ)) := by
  intro σ τ; dsimp only
  let V := FreeVec k (X.obj n)
  rw [altProj_single, altProj_single, ← V.smul_smul, k.mul_comm, V.smul_smul]
  congr 1
  let e : (Fin (n + 1) ≃ Fin (n + 1)) ≃ (Fin (n + 1) ≃ Fin (n + 1)) :=
    { toFun := fun π => π.trans τ.symm
      invFun := fun π => π.trans τ
      left_inv := fun π => by dsimp only; rw [Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.trans_refl]
      right_inv := fun π => by dsimp only; rw [Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl] }
  rw [← permSum_smul, ← permSum_equiv V e]
  apply permSum_congr; intro π
  dsimp only [e, Equiv.coe_fn_mk]
  have hcomp : X.map (π.trans τ.symm) (X.map τ σ) = X.map π σ := by
    rw [← X.map_comp]
    have hfun : (τ ∘ (π.trans τ.symm)) = (π : Fin (n + 1) → Fin (n + 1)) := by
      funext x; exact τ.apply_symm_apply (π x)
    rw [hfun]
  rw [hcomp, permSignK_trans, permSignK_symm, k.mul_comm, V.smul_smul]

theorem altProj_comm (k : FieldStruct) (hk : IsCharZero k) (X : SymSimplicialSet)
    (n : Nat) (x : (FreeVec k (X.obj (n + 1))).Carrier) :
    (singD k X n).toFun ((altProj k X (n + 1)).toFun x) =
      (altProj k X n).toFun ((singD k X n).toFun x) := by
  have h := freeLinMap_eq_of_single
    (compLinMap (singD k X n) (altProj k X (n + 1)))
    (compLinMap (altProj k X n) (singD k X n))
    (fun σ => by
      dsimp only [compLinMap]
      let V := FreeVec k (X.obj n)
      -- Expand LHS
      rw [altProj_single, (singD k X n).map_smul, map_permSum]
      have hlhs1 : permSum V (fun π : Fin (n + 2) ≃ Fin (n + 2) =>
            (singD k X n).toFun ((FreeVec k (X.obj (n + 1))).smul (permSignK k π)
              (freeSingle k (X.map π σ)))) =
          finSum V (fun i : Fin (n + 2) =>
            permSum V (fun π : Fin (n + 2) ≃ Fin (n + 2) =>
              V.smul (k.mul (signK k (π i).val) (permSignK k (facePerm π i)))
                (freeSingle k (X.map (faceMap (π i) ∘ facePerm π i) σ)))) := by
        rw [finSum_permSum]
        apply permSum_congr; intro π
        rw [(singD k X n).map_smul, singD_single, ← finSum_smul]
        apply finSum_congr; intro i
        rw [← V.smul_smul, ← X.map_comp]
        have hcomp : (π ∘ faceMap i) = (faceMap (π i) ∘ facePerm π i) := by
          funext j; exact perm_faceMap π i j
        rw [hcomp]
        have hsign : k.mul (permSignK k π) (signK k i.val) =
            k.mul (signK k (π i).val) (permSignK k (facePerm π i)) := by
          have hs := permSignK_facePerm k π i
          calc k.mul (permSignK k π) (signK k i.val)
              = k.mul (k.mul (signK k (π i).val) (signK k (π i).val))
                  (k.mul (permSignK k π) (signK k i.val)) := by
                rw [signK_mul_self, k.one_mul]
            _ = k.mul (signK k (π i).val)
                  (k.mul (k.mul (signK k (π i).val) (permSignK k π)) (signK k i.val)) := by
                rw [k.mul_assoc, k.mul_assoc]
            _ = k.mul (signK k (π i).val)
                  (k.mul (k.mul (signK k i.val) (permSignK k (facePerm π i))) (signK k i.val)) := by
                rw [← hs]
            _ = k.mul (signK k (π i).val)
                  (k.mul (k.mul (signK k i.val) (signK k i.val)) (permSignK k (facePerm π i))) := by
                congr 1
                rw [k.mul_assoc, k.mul_comm (permSignK k (facePerm π i)), ← k.mul_assoc]
            _ = k.mul (signK k (π i).val) (permSignK k (facePerm π i)) := by
                rw [signK_mul_self, k.one_mul]
        rw [hsign]
      rw [hlhs1]
      -- Each inner permSum is independent of i via π ↦ (cycleZero i).symm.trans π
      have hindep : ∀ i : Fin (n + 2),
          permSum V (fun π : Fin (n + 2) ≃ Fin (n + 2) =>
            V.smul (k.mul (signK k (π i).val) (permSignK k (facePerm π i)))
              (freeSingle k (X.map (faceMap (π i) ∘ facePerm π i) σ))) =
          permSum V (fun π : Fin (n + 2) ≃ Fin (n + 2) =>
            V.smul (k.mul (signK k (π 0).val) (permSignK k (facePerm π 0)))
              (freeSingle k (X.map (faceMap (π 0) ∘ facePerm π 0) σ))) := by
        intro i
        let ei : (Fin (n + 2) ≃ Fin (n + 2)) ≃ (Fin (n + 2) ≃ Fin (n + 2)) :=
          { toFun := fun π => (cycleZero i).symm.trans π
            invFun := fun π => (cycleZero i).trans π
            left_inv := fun π => by dsimp only; rw [← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans]
            right_inv := fun π => by dsimp only; rw [← Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.refl_trans] }
        rw [← permSum_equiv V ei]
        apply permSum_congr; intro π
        dsimp only [ei, Equiv.coe_fn_mk]
        have hpi : ((cycleZero i).symm.trans π) i = π 0 := by
          dsimp only [Equiv.trans_apply]
          have h0 : (cycleZero i).symm i = 0 :=
            (cycleZero i).symm_apply_eq.mpr (cycleZero_zero i).symm
          rw [h0]
        have hfp : facePerm ((cycleZero i).symm.trans π) i = facePerm π 0 := by
          have h1 := extendPerm_facePerm ((cycleZero i).symm.trans π) i
          have h2 := extendPerm_facePerm π 0
          have hcz : cycleZero (0 : Fin (n + 2)) = Equiv.refl _ := rfl
          rw [hpi, ← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans] at h1
          rw [hcz, Equiv.refl_trans] at h2
          have h3 : extendPerm (facePerm ((cycleZero i).symm.trans π) i) = extendPerm (facePerm π 0) :=
            h1.trans h2.symm
          apply Equiv.ext; intro j
          have h4 := congrArg (fun e => e j.succ) h3
          dsimp only [extendPerm, Equiv.coe_fn_mk, Fin.cases_succ] at h4
          exact Fin.ext (Nat.succ.inj (congrArg Fin.val h4))
        rw [hpi, hfp]
      rw [finSum_congr V hindep, finSum_const]
      -- Split permSum at i = 0 using permSum_succ
      rw [permSum_succ]
      have hsplit : finSum V (fun j : Fin (n + 2) =>
            permSum V (fun τ : Fin (n + 1) ≃ Fin (n + 1) =>
              V.smul (k.mul (signK k (((extendPerm τ).trans (cycleZero j)) 0).val)
                  (permSignK k (facePerm ((extendPerm τ).trans (cycleZero j)) 0)))
                (freeSingle k (X.map (faceMap (((extendPerm τ).trans (cycleZero j)) 0) ∘
                  facePerm ((extendPerm τ).trans (cycleZero j)) 0) σ)))) =
          finSum V (fun j : Fin (n + 2) =>
            V.smul (signK k j.val)
              (permSum V (fun τ : Fin (n + 1) ≃ Fin (n + 1) =>
                V.smul (permSignK k τ) (freeSingle k (X.map τ (X.map (faceMap j) σ)))))) := by
        apply finSum_congr; intro j
        rw [← permSum_smul]
        apply permSum_congr; intro τ
        have hpair := (permSplitEquiv (n + 1)).left_inv (j, τ)
        have h0 : ((extendPerm τ).trans (cycleZero j)) 0 = j := congrArg Prod.fst hpair
        have hfp : facePerm ((extendPerm τ).trans (cycleZero j)) 0 = τ := congrArg Prod.snd hpair
        rw [h0, hfp, X.map_comp, V.smul_smul]
      rw [hsplit]
      -- Simplify scalar factor (fact (n+2))⁻¹ * (n + 2) = (fact (n+1))⁻¹
      rw [← V.smul_smul]
      have hscalar : k.mul (k.inv (fieldOfNat k (fact (n + 2)))) (fieldOfNat k (n + 2)) =
          k.inv (fieldOfNat k (fact (n + 1))) := by
        have hfact : fieldOfNat k (fact (n + 2)) =
            k.mul (fieldOfNat k (n + 2)) (fieldOfNat k (fact (n + 1))) :=
          fieldOfNat_mul k (n + 2) (fact (n + 1))
        have hne1 : fieldOfNat k (fact (n + 1)) ≠ k.zero := hk _ (fact_pos (n + 1))
        have hne2 : fieldOfNat k (fact (n + 2)) ≠ k.zero := hk _ (fact_pos (n + 2))
        calc k.mul (k.inv (fieldOfNat k (fact (n + 2)))) (fieldOfNat k (n + 2))
            = k.mul (k.mul (k.inv (fieldOfNat k (fact (n + 2)))) (fieldOfNat k (n + 2)))
                (k.mul (fieldOfNat k (fact (n + 1))) (k.inv (fieldOfNat k (fact (n + 1))))) := by
              rw [k.mul_inv_cancel _ hne1, f_mul_one]
          _ = k.mul (k.mul (k.inv (fieldOfNat k (fact (n + 2))))
                (k.mul (fieldOfNat k (n + 2)) (fieldOfNat k (fact (n + 1)))))
                (k.inv (fieldOfNat k (fact (n + 1)))) := by
              rw [k.mul_assoc, k.mul_assoc, k.mul_assoc]
          _ = k.inv (fieldOfNat k (fact (n + 1))) := by
              rw [← hfact, f_inv_mul_cancel k hne2, k.one_mul]
      rw [hscalar]
      -- Expand RHS to match
      rw [singD_single, map_finSum, ← finSum_smul]
      apply finSum_congr; intro j
      rw [(altProj k X n).map_smul, altProj_single, ← V.smul_smul, ← V.smul_smul, k.mul_comm])
  exact congrArg (fun L => L.toFun x) h

def altSectionLin (k : FieldStruct) (X : SymSimplicialSet) (n : Nat) :
    LinMap (AltVec k X n) (FreeVec k (X.obj n)) :=
  altLift (FreeVec k (X.obj n))
    (fun σ => (altProj k X n).toFun (freeSingle k σ))
    (altProj_isAlt k X n)

theorem altSectionLin_comp_altQuot (k : FieldStruct) (X : SymSimplicialSet) (n : Nat)
    (x : (FreeVec k (X.obj n)).Carrier) :
    (altSectionLin k X n).toFun ((altQuot k X n).toFun x) = (altProj k X n).toFun x := by
  have h := freeLinMap_eq_of_single
    (compLinMap (altSectionLin k X n) (altQuot k X n))
    (altProj k X n) (fun _ => rfl)
  exact congrArg (fun L => L.toFun x) h

theorem altQuot_comp_altSectionLin (k : FieldStruct) (hk : IsCharZero k)
    (X : SymSimplicialSet) (n : Nat) (y : (AltVec k X n).Carrier) :
    (altQuot k X n).toFun ((altSectionLin k X n).toFun y) = y := by
  have h := altLinMap_eq_of_single
    (compLinMap (altQuot k X n) (altSectionLin k X n))
    { toFun := id, map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl,
      map_smul := fun _ _ => rfl }
    (fun σ => by
      dsimp only [compLinMap]
      change (altQuot k X n).toFun ((altProj k X n).toFun (freeSingle k σ)) = altSingle k X n σ
      let W := AltVec k X n
      rw [altProj_single, (altQuot k X n).map_smul, map_permSum]
      have hcongr : permSum W (fun π : Fin (n + 1) ≃ Fin (n + 1) =>
            (altQuot k X n).toFun ((FreeVec k (X.obj n)).smul (permSignK k π)
              (freeSingle k (X.map π σ)))) =
          permSum W (fun _ : Fin (n + 1) ≃ Fin (n + 1) => altSingle k X n σ) := by
        apply permSum_congr; intro π
        rw [(altQuot k X n).map_smul, altQuot_single, altSingle_perm, ← W.smul_smul,
          permSignK, signK_mul_self, W.one_smul]
      rw [hcongr, permSum_const, ← W.smul_smul,
        f_inv_mul_cancel k (hk _ (fact_pos (n + 1))), W.one_smul])
  exact congrArg (fun M => M.toFun y) h

def altSection (k : FieldStruct) (hk : IsCharZero k) (X : SymSimplicialSet) :
    ChainMap (altChainComplex k hk X) (singChainComplex k hk X) where
  f := altSectionLin k X
  comm n y := by
    have h := altLinMap_eq_of_single
      (compLinMap (singD k X n) (altSectionLin k X (n + 1)))
      (compLinMap (altSectionLin k X n) (altD k X n))
      (fun σ => by
        dsimp only [compLinMap]
        change (singD k X n).toFun ((altProj k X (n + 1)).toFun (freeSingle k σ)) =
          (altSectionLin k X n).toFun ((altQuot k X n).toFun ((singD k X n).toFun (freeSingle k σ)))
        rw [altSectionLin_comp_altQuot, altProj_comm k hk X n])
    exact congrArg (fun M => M.toFun y) h

def homotopyQG (k : FieldStruct) (hk : IsCharZero k) (X : SymSimplicialSet) :
    ChainHomotopy (compChainMap (altQuotMap k hk X) (altSection k hk X))
      (idChainMap (altChainComplex k hk X)) where
  h n := zeroLinMap (AltVec k X n) (AltVec k X (n + 1))
  homotopy_zero x := by
    dsimp only [zeroLinMap, compChainMap, idChainMap, altChainComplex, altQuotMap, altSection, id] at x ⊢
    rw [(altD k X 0).map_zero, altQuot_comp_altSectionLin k hk X 0 x, v_add_right_neg]
  homotopy_succ n x := by
    dsimp only [zeroLinMap, compChainMap, idChainMap, altChainComplex, altQuotMap, altSection, id] at x ⊢
    rw [(altD k X (n + 1)).map_zero, (AltVec k X (n + 1)).zero_add,
      altQuot_comp_altSectionLin k hk X (n + 1) x, v_add_right_neg]

/-! ### Acyclic Models Construction for `H : g ∘ q ≃ id` -/

def stdSimplex (p : Nat) : SymSimplicialSet where
  obj m := Fin (m + 1) → Fin (p + 1)
  map f u := u ∘ f
  map_id _ := rfl
  map_comp _ _ _ := rfl

def univSimplex (p : Nat) : (stdSimplex p).obj p := id

def yonedaMap {X : SymSimplicialSet} {p : Nat} (σ : X.obj p) {m : Nat}
    (u : (stdSimplex p).obj m) : X.obj m :=
  X.map u σ

theorem yonedaMap_nat {X : SymSimplicialSet} {p : Nat} (σ : X.obj p)
    {m n : Nat} (f : Fin (m + 1) → Fin (n + 1)) (u : (stdSimplex p).obj n) :
    yonedaMap σ ((stdSimplex p).map f u) = X.map f (yonedaMap σ u) :=
  X.map_comp u f σ

def coneSimplex {p m : Nat} (u : (stdSimplex p).obj m) : (stdSimplex p).obj (m + 1) :=
  Fin.cases 0 u

theorem coneSimplex_face_zero {p m : Nat} (u : (stdSimplex p).obj m) :
    (stdSimplex p).map (faceMap (0 : Fin (m + 2))) (coneSimplex u) = u := by
  funext j
  dsimp only [stdSimplex, Function.comp, coneSimplex] at u ⊢
  rw [faceMap_zero, Fin.cases_succ]

theorem coneSimplex_face_succ {p m : Nat} (u : (stdSimplex p).obj (m + 1)) (i : Fin (m + 2)) :
    (stdSimplex p).map (faceMap i.succ) (coneSimplex u) =
      coneSimplex ((stdSimplex p).map (faceMap i) u) := by
  funext j
  dsimp only [stdSimplex, Function.comp, coneSimplex] at u ⊢
  cases j using Fin.cases with
  | zero => rw [faceMap_succ_zero, Fin.cases_zero, Fin.cases_zero]
  | succ j' => rw [faceMap_succ_succ, Fin.cases_succ, Fin.cases_succ]; rfl

theorem v_add_add_add_comm {k : FieldStruct} (V : KVec k) (a b c d : V.Carrier) :
    V.add (V.add a b) (V.add c d) = V.add (V.add a c) (V.add b d) := by
  rw [V.add_assoc, ← V.add_assoc b c d, V.add_comm b c, V.add_assoc c b d, ← V.add_assoc]

def coneOp (k : FieldStruct) (p m : Nat) :
    LinMap (FreeVec k ((stdSimplex p).obj m)) (FreeVec k ((stdSimplex p).obj (m + 1))) :=
  freeMap coneSimplex

theorem singD_coneOp_succ (k : FieldStruct) (p m : Nat)
    (x : (FreeVec k ((stdSimplex p).obj (m + 1))).Carrier) :
    (FreeVec k ((stdSimplex p).obj (m + 1))).add
      ((singD k (stdSimplex p) (m + 1)).toFun ((coneOp k p (m + 1)).toFun x))
      ((coneOp k p m).toFun ((singD k (stdSimplex p) m).toFun x)) = x := by
  let V := FreeVec k ((stdSimplex p).obj (m + 1))
  let L : LinMap V V :=
    { toFun := fun y =>
        V.add ((singD k (stdSimplex p) (m + 1)).toFun ((coneOp k p (m + 1)).toFun y))
          ((coneOp k p m).toFun ((singD k (stdSimplex p) m).toFun y))
      map_zero := by
        rw [(coneOp k p (m + 1)).map_zero, (singD k (stdSimplex p) (m + 1)).map_zero,
          (singD k (stdSimplex p) m).map_zero, (coneOp k p m).map_zero, V.zero_add]
      map_add := fun y z => by
        rw [(coneOp k p (m + 1)).map_add, (singD k (stdSimplex p) (m + 1)).map_add,
          (singD k (stdSimplex p) m).map_add, (coneOp k p m).map_add]
        exact v_add_add_add_comm V _ _ _ _
      map_neg := fun y => by
        rw [(coneOp k p (m + 1)).map_neg, (singD k (stdSimplex p) (m + 1)).map_neg,
          (singD k (stdSimplex p) m).map_neg, (coneOp k p m).map_neg, v_neg_add]
      map_smul := fun c y => by
        rw [(coneOp k p (m + 1)).map_smul, (singD k (stdSimplex p) (m + 1)).map_smul,
          (singD k (stdSimplex p) m).map_smul, (coneOp k p m).map_smul, V.smul_add] }
  have h := freeLinMap_eq_of_single L
    { toFun := id, map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl,
      map_smul := fun _ _ => rfl }
    (fun u => by
      dsimp only [L]
      rw [coneOp, freeMap_single, singD_single]
      change V.add
          (V.add (V.smul (signK k 0) (freeSingle k ((stdSimplex p).map (faceMap 0) (coneSimplex u))))
            (finSum V (fun i : Fin (m + 2) =>
              V.smul (signK k i.succ.val)
                (freeSingle k ((stdSimplex p).map (faceMap i.succ) (coneSimplex u))))))
          ((coneOp k p m).toFun ((singD k (stdSimplex p) m).toFun (freeSingle k u))) =
        freeSingle k u
      rw [coneSimplex_face_zero]
      have hs0 : V.smul (signK k 0) (freeSingle k u) = freeSingle k u := V.one_smul _
      rw [hs0]
      have htail : finSum V (fun i : Fin (m + 2) =>
            V.smul (signK k i.succ.val)
              (freeSingle k ((stdSimplex p).map (faceMap i.succ) (coneSimplex u)))) =
          V.neg ((coneOp k p m).toFun ((singD k (stdSimplex p) m).toFun (freeSingle k u))) := by
        rw [singD_single, map_finSum, ← finSum_neg]
        apply finSum_congr; intro i
        rw [coneSimplex_face_succ, (coneOp k p m).map_smul, coneOp, freeMap_single,
          Fin.val_succ, signK_succ, v_neg_smul]
      rw [htail, V.add_assoc, V.add_left_neg, v_add_zero])
  exact congrArg (fun M => M.toFun x) h

def hUniv (k : FieldStruct) : (n : Nat) → (FreeVec k ((stdSimplex n).obj (n + 1))).Carrier
  | 0 => (FreeVec k ((stdSimplex 0).obj 1)).zero
  | n + 1 =>
    let V := FreeVec k ((stdSimplex (n + 1)).obj (n + 1))
    let u := freeSingle k (univSimplex (n + 1))
    let prevH := freeLift V
      (fun σ : (stdSimplex (n + 1)).obj n =>
        (freeMap (k := k) (yonedaMap (X := stdSimplex (n + 1)) σ (m := n + 1))).toFun (hUniv k n))
    let rhs := V.add ((altProj k (stdSimplex (n + 1)) (n + 1)).toFun u)
      (V.add (V.neg u) (V.neg (prevH.toFun ((singD k (stdSimplex (n + 1)) n).toFun u))))
    (coneOp k (n + 1) (n + 1)).toFun rhs

def natH (k : FieldStruct) (X : SymSimplicialSet) (n : Nat) :
    LinMap (FreeVec k (X.obj n)) (FreeVec k (X.obj (n + 1))) :=
  freeLift (FreeVec k (X.obj (n + 1)))
    (fun σ : X.obj n => (freeMap (k := k) (yonedaMap (X := X) σ (m := n + 1))).toFun (hUniv k n))

theorem natH_single (k : FieldStruct) (X : SymSimplicialSet) (n : Nat) (σ : X.obj n) :
    (natH k X n).toFun (freeSingle k σ) =
      (freeMap (k := k) (yonedaMap (X := X) σ (m := n + 1))).toFun (hUniv k n) := rfl

theorem natH_natural (k : FieldStruct) {X Y : SymSimplicialSet}
    (F : ∀ {m : Nat}, X.obj m → Y.obj m)
    (hF : ∀ {m n : Nat} (f : Fin (m + 1) → Fin (n + 1)) (x : X.obj n),
      F (X.map f x) = Y.map f (F x))
    (n : Nat) (x : (FreeVec k (X.obj n)).Carrier) :
    (natH k Y n).toFun ((freeMap (k := k) (F (m := n))).toFun x) =
      (freeMap (k := k) (F (m := n + 1))).toFun ((natH k X n).toFun x) := by
  have h := freeLinMap_eq_of_single
    (compLinMap (natH k Y n) (freeMap (k := k) (F (m := n))))
    (compLinMap (freeMap (k := k) (F (m := n + 1))) (natH k X n))
    (fun σ => by
      dsimp only [compLinMap]
      rw [freeMap_single, natH_single, natH_single, ← freeMap_comp]
      have hfun : (yonedaMap (X := Y) (F σ) (m := n + 1)) =
          (F (m := n + 1) ∘ yonedaMap (X := X) σ (m := n + 1)) := by
        funext u; exact (hF u σ).symm
      rw [hfun])
  exact congrArg (fun L => L.toFun x) h

theorem natH_zero (k : FieldStruct) (X : SymSimplicialSet) (x : (FreeVec k (X.obj 0)).Carrier) :
    (natH k X 0).toFun x = (FreeVec k (X.obj 1)).zero := by
  have h := freeLinMap_eq_of_single (natH k X 0)
    (zeroLinMap (FreeVec k (X.obj 0)) (FreeVec k (X.obj 1)))
    (fun σ => by
      rw [natH_single]; exact (freeMap (k := k) (yonedaMap (X := X) σ (m := 1))).map_zero)
  exact congrArg (fun L => L.toFun x) h

theorem natH_homotopy (k : FieldStruct) (hk : IsCharZero k) :
    ∀ (n : Nat) (X : SymSimplicialSet) (x : (FreeVec k (X.obj (n + 1))).Carrier),
      (FreeVec k (X.obj (n + 1))).add
        ((singD k X (n + 1)).toFun ((natH k X (n + 1)).toFun x))
        ((natH k X n).toFun ((singD k X n).toFun x)) =
      (FreeVec k (X.obj (n + 1))).add
        ((altProj k X (n + 1)).toFun x) ((FreeVec k (X.obj (n + 1))).neg x) := by
  intro n
  induction n with
  | zero =>
    -- Prove for universal 1-simplex first, then transfer by Yoneda
    have huniv :
        (FreeVec k ((stdSimplex 1).obj 1)).add
          ((singD k (stdSimplex 1) 1).toFun (hUniv k 1))
          ((natH k (stdSimplex 1) 0).toFun
            ((singD k (stdSimplex 1) 0).toFun (freeSingle k (univSimplex 1)))) =
        (FreeVec k ((stdSimplex 1).obj 1)).add
          ((altProj k (stdSimplex 1) 1).toFun (freeSingle k (univSimplex 1)))
          ((FreeVec k ((stdSimplex 1).obj 1)).neg (freeSingle k (univSimplex 1))) := by
      let V := FreeVec k ((stdSimplex 1).obj 1)
      let u := freeSingle k (univSimplex 1)
      let rhs := V.add ((altProj k (stdSimplex 1) 1).toFun u)
        (V.add (V.neg u) (V.neg ((natH k (stdSimplex 1) 0).toFun ((singD k (stdSimplex 1) 0).toFun u))))
      have hcone := singD_coneOp_succ k 1 0 rhs
      have hdrhs : (singD k (stdSimplex 1) 0).toFun rhs = (FreeVec k ((stdSimplex 1).obj 0)).zero := by
        dsimp only [rhs]
        rw [(singD k (stdSimplex 1) 0).map_add, (singD k (stdSimplex 1) 0).map_add,
          (singD k (stdSimplex 1) 0).map_neg, (singD k (stdSimplex 1) 0).map_neg,
          altProj_comm k hk (stdSimplex 1) 0, altProj_zero, natH_zero,
          (singD k (stdSimplex 1) 0).map_zero, v_neg_zero, v_add_zero, v_add_right_neg]
      rw [hdrhs, (coneOp k 1 0).map_zero, v_add_zero] at hcone
      have hhu : (singD k (stdSimplex 1) 1).toFun (hUniv k 1) = rhs := hcone
      rw [hhu]
      dsimp only [rhs]
      rw [natH_zero, v_neg_zero, v_add_zero, v_add_zero]
    intro X x
    let V := FreeVec k (X.obj 1)
    let LHS : LinMap V V :=
      { toFun := fun y =>
          V.add ((singD k X 1).toFun ((natH k X 1).toFun y))
            ((natH k X 0).toFun ((singD k X 0).toFun y))
        map_zero := by
          rw [(natH k X 1).map_zero, (singD k X 1).map_zero,
            (singD k X 0).map_zero, (natH k X 0).map_zero, V.zero_add]
        map_add := fun y z => by
          rw [(natH k X 1).map_add, (singD k X 1).map_add,
            (singD k X 0).map_add, (natH k X 0).map_add]
          exact v_add_add_add_comm V _ _ _ _
        map_neg := fun y => by
          rw [(natH k X 1).map_neg, (singD k X 1).map_neg,
            (singD k X 0).map_neg, (natH k X 0).map_neg, v_neg_add]
        map_smul := fun c y => by
          rw [(natH k X 1).map_smul, (singD k X 1).map_smul,
            (singD k X 0).map_smul, (natH k X 0).map_smul, V.smul_add] }
    let RHS : LinMap V V :=
      { toFun := fun y => V.add ((altProj k X 1).toFun y) (V.neg y)
        map_zero := by rw [(altProj k X 1).map_zero, v_neg_zero, V.zero_add]
        map_add := fun y z => by
          rw [(altProj k X 1).map_add, v_neg_add,
            V.add_assoc, ← V.add_assoc ((altProj k X 1).toFun z),
            V.add_comm ((altProj k X 1).toFun z), V.add_assoc, ← V.add_assoc]
        map_neg := fun y => by rw [(altProj k X 1).map_neg, v_neg_add]
        map_smul := fun c y => by rw [(altProj k X 1).map_smul, V.smul_add, v_smul_neg] }
    have h := freeLinMap_eq_of_single LHS RHS (fun σ => by
      dsimp only [LHS, RHS]
      have hmap := congrArg (freeMap (k := k) (yonedaMap (X := X) σ (m := 1))).toFun huniv
      rw [(freeMap (k := k) (yonedaMap (X := X) σ (m := 1))).map_add,
        (freeMap (k := k) (yonedaMap (X := X) σ (m := 1))).map_add,
        (freeMap (k := k) (yonedaMap (X := X) σ (m := 1))).map_neg,
        ← singD_natural k (fun u => yonedaMap σ u) (yonedaMap_nat σ) 1,
        ← natH_natural k (fun u => yonedaMap σ u) (yonedaMap_nat σ) 0,
        ← singD_natural k (fun u => yonedaMap σ u) (yonedaMap_nat σ) 0,
        ← altProj_natural k (fun u => yonedaMap σ u) (yonedaMap_nat σ) 1,
        freeMap_single] at hmap
      have hy : yonedaMap σ (univSimplex 1) = σ := X.map_id σ
      rw [hy] at hmap
      rw [natH_single]
      exact hmap)
    exact congrArg (fun M => M.toFun x) h
  | succ n ih =>
    have huniv :
        (FreeVec k ((stdSimplex (n + 2)).obj (n + 2))).add
          ((singD k (stdSimplex (n + 2)) (n + 2)).toFun (hUniv k (n + 2)))
          ((natH k (stdSimplex (n + 2)) (n + 1)).toFun
            ((singD k (stdSimplex (n + 2)) (n + 1)).toFun (freeSingle k (univSimplex (n + 2))))) =
        (FreeVec k ((stdSimplex (n + 2)).obj (n + 2))).add
          ((altProj k (stdSimplex (n + 2)) (n + 2)).toFun (freeSingle k (univSimplex (n + 2))))
          ((FreeVec k ((stdSimplex (n + 2)).obj (n + 2))).neg (freeSingle k (univSimplex (n + 2)))) := by
      let V := FreeVec k ((stdSimplex (n + 2)).obj (n + 2))
      let V' := FreeVec k ((stdSimplex (n + 2)).obj (n + 1))
      let u := freeSingle k (univSimplex (n + 2))
      let rhs := V.add ((altProj k (stdSimplex (n + 2)) (n + 2)).toFun u)
        (V.add (V.neg u)
          (V.neg ((natH k (stdSimplex (n + 2)) (n + 1)).toFun
            ((singD k (stdSimplex (n + 2)) (n + 1)).toFun u))))
      have hcone := singD_coneOp_succ k (n + 2) (n + 1) rhs
      have hdrhs : (singD k (stdSimplex (n + 2)) (n + 1)).toFun rhs = V'.zero := by
        dsimp only [rhs]
        rw [(singD k (stdSimplex (n + 2)) (n + 1)).map_add,
          (singD k (stdSimplex (n + 2)) (n + 1)).map_add,
          (singD k (stdSimplex (n + 2)) (n + 1)).map_neg,
          (singD k (stdSimplex (n + 2)) (n + 1)).map_neg,
          altProj_comm k hk (stdSimplex (n + 2)) (n + 1)]
        let du := (singD k (stdSimplex (n + 2)) (n + 1)).toFun u
        have hih := ih (stdSimplex (n + 2)) du
        rw [singD_comp_singD k hk (stdSimplex (n + 2)) n u,
          (natH k (stdSimplex (n + 2)) n).map_zero, v_add_zero] at hih
        rw [hih, ← V'.add_assoc, v_add_right_neg]
      rw [hdrhs, (coneOp k (n + 2) (n + 1)).map_zero, v_add_zero] at hcone
      have hhu : (singD k (stdSimplex (n + 2)) (n + 2)).toFun (hUniv k (n + 2)) = rhs := hcone
      rw [hhu]
      dsimp only [rhs]
      rw [V.add_assoc, V.add_assoc, V.add_left_neg, v_add_zero]
    intro X x
    let V := FreeVec k (X.obj (n + 2))
    let LHS : LinMap V V :=
      { toFun := fun y =>
          V.add ((singD k X (n + 2)).toFun ((natH k X (n + 2)).toFun y))
            ((natH k X (n + 1)).toFun ((singD k X (n + 1)).toFun y))
        map_zero := by
          rw [(natH k X (n + 2)).map_zero, (singD k X (n + 2)).map_zero,
            (singD k X (n + 1)).map_zero, (natH k X (n + 1)).map_zero, V.zero_add]
        map_add := fun y z => by
          rw [(natH k X (n + 2)).map_add, (singD k X (n + 2)).map_add,
            (singD k X (n + 1)).map_add, (natH k X (n + 1)).map_add]
          exact v_add_add_add_comm V _ _ _ _
        map_neg := fun y => by
          rw [(natH k X (n + 2)).map_neg, (singD k X (n + 2)).map_neg,
            (singD k X (n + 1)).map_neg, (natH k X (n + 1)).map_neg, v_neg_add]
        map_smul := fun c y => by
          rw [(natH k X (n + 2)).map_smul, (singD k X (n + 2)).map_smul,
            (singD k X (n + 1)).map_smul, (natH k X (n + 1)).map_smul, V.smul_add] }
    let RHS : LinMap V V :=
      { toFun := fun y => V.add ((altProj k X (n + 2)).toFun y) (V.neg y)
        map_zero := by rw [(altProj k X (n + 2)).map_zero, v_neg_zero, V.zero_add]
        map_add := fun y z => by
          rw [(altProj k X (n + 2)).map_add, v_neg_add,
            V.add_assoc, ← V.add_assoc ((altProj k X (n + 2)).toFun z),
            V.add_comm ((altProj k X (n + 2)).toFun z), V.add_assoc, ← V.add_assoc]
        map_neg := fun y => by rw [(altProj k X (n + 2)).map_neg, v_neg_add]
        map_smul := fun c y => by rw [(altProj k X (n + 2)).map_smul, V.smul_add, v_smul_neg] }
    have h := freeLinMap_eq_of_single LHS RHS (fun σ => by
      dsimp only [LHS, RHS]
      have hmap := congrArg (freeMap (k := k) (yonedaMap (X := X) σ (m := n + 2))).toFun huniv
      rw [(freeMap (k := k) (yonedaMap (X := X) σ (m := n + 2))).map_add,
        (freeMap (k := k) (yonedaMap (X := X) σ (m := n + 2))).map_add,
        (freeMap (k := k) (yonedaMap (X := X) σ (m := n + 2))).map_neg,
        ← singD_natural k (fun u => yonedaMap σ u) (yonedaMap_nat σ) (n + 2),
        ← natH_natural k (fun u => yonedaMap σ u) (yonedaMap_nat σ) (n + 1),
        ← singD_natural k (fun u => yonedaMap σ u) (yonedaMap_nat σ) (n + 1),
        ← altProj_natural k (fun u => yonedaMap σ u) (yonedaMap_nat σ) (n + 2),
        freeMap_single] at hmap
      have hy : yonedaMap σ (univSimplex (n + 2)) = σ := X.map_id σ
      rw [hy] at hmap
      rw [natH_single]
      exact hmap)
    exact congrArg (fun M => M.toFun x) h

def homotopyGQ (k : FieldStruct) (hk : IsCharZero k) (X : SymSimplicialSet) :
    ChainHomotopy (compChainMap (altSection k hk X) (altQuotMap k hk X))
      (idChainMap (singChainComplex k hk X)) where
  h := natH k X
  homotopy_zero x := by
    dsimp only [compChainMap, idChainMap, singChainComplex, altSection, altQuotMap, id] at x ⊢
    rw [natH_zero, (singD k X 0).map_zero, altSectionLin_comp_altQuot, altProj_zero, v_add_right_neg]
  homotopy_succ n x := by
    dsimp only [compChainMap, idChainMap, singChainComplex, altSection, altQuotMap, id] at x ⊢
    rw [altSectionLin_comp_altQuot]
    exact natH_homotopy k hk n X x

/-! ## Section 5: Homology Bijection, Unoriented Obstruction, and Main Solution -/

theorem inducedHomologyMap_id {k : FieldStruct} (C : ChainComplex k) (n : Nat)
    (x : Homology C n) : inducedHomologyMap (idChainMap C) n x = x := by
  induction x using Quot.ind with | _ c =>
  cases n with
  | zero => rfl
  | succ n => rfl

theorem inducedHomologyMap_comp {k : FieldStruct} {C D E : ChainComplex k}
    (g : ChainMap D E) (f : ChainMap C D) (n : Nat) (x : Homology C n) :
    inducedHomologyMap (compChainMap g f) n x =
      inducedHomologyMap g n (inducedHomologyMap f n x) := by
  induction x using Quot.ind with | _ c =>
  cases n with
  | zero => rfl
  | succ n => rfl

theorem inducedHomologyMap_eq_of_homotopy {k : FieldStruct} {C D : ChainComplex k}
    {f g : ChainMap C D} (H : ChainHomotopy f g) (n : Nat) (x : Homology C n) :
    inducedHomologyMap f n x = inducedHomologyMap g n x := by
  induction x using Quot.ind with | _ c =>
  apply Quot.sound
  cases n with
  | zero =>
    exact ⟨(H.h 0).toFun c, H.homotopy_zero c⟩
  | succ n =>
    rcases c with ⟨c, hc⟩
    refine ⟨(H.h (n + 1)).toFun c, ?_⟩
    have hh := H.homotopy_succ n c
    rw [hc, (H.h n).map_zero, v_add_zero] at hh
    exact hh

theorem bijective_of_chainHomotopyEquiv {k : FieldStruct} {C D : ChainComplex k}
    {f : ChainMap C D} {g : ChainMap D C} (heq : IsChainHomotopyEquiv f g) (n : Nat) :
    Function.Bijective (inducedHomologyMap f n) := by
  rcases heq with ⟨⟨H1⟩, ⟨H2⟩⟩
  have hgf : ∀ x, inducedHomologyMap g n (inducedHomologyMap f n x) = x := fun x => by
    rw [← inducedHomologyMap_comp, inducedHomologyMap_eq_of_homotopy H1 n x,
      inducedHomologyMap_id]
  have hfg : ∀ y, inducedHomologyMap f n (inducedHomologyMap g n y) = y := fun y => by
    rw [← inducedHomologyMap_comp, inducedHomologyMap_eq_of_homotopy H2 n y,
      inducedHomologyMap_id]
  exact ⟨fun x₁ x₂ h => by rw [← hgf x₁, ← hgf x₂, h],
         fun y => ⟨inducedHomologyMap g n y, hfg y⟩⟩

def kAsVec (k : FieldStruct) : KVec k where
  Carrier := k.Carrier
  zero := k.zero
  add := k.add
  neg := k.neg
  smul := k.mul
  add_assoc := k.add_assoc
  add_comm := k.add_comm
  zero_add := k.zero_add
  add_left_neg := k.add_left_neg
  smul_add := k.left_distrib
  add_smul := f_right_distrib k
  smul_smul := k.mul_assoc
  one_smul := k.one_mul

theorem unoriented_obstruction (k : FieldStruct) (hk : IsCharZero k)
    (X : SymSimplicialSet) (σ : X.obj 1)
    (hneq : X.map (faceMap (0 : Fin 2)) σ ≠ X.map (faceMap (1 : Fin 2)) σ)
    (C : ChainComplex k) (single : ∀ n : Nat, X.obj n → (C.obj n).Carrier)
    (hC : IsSingChainComplex X C single) :
    (C.d 0).toFun ((C.obj 1).add (single 1 σ)
      ((C.obj 1).neg (single 1 (X.map swapTwo σ)))) ≠ (C.obj 0).zero := by
  intro hzero
  let d₀ := X.map (faceMap (0 : Fin 2)) σ
  let d₁ := X.map (faceMap (1 : Fin 2)) σ
  let φ : X.obj 0 → k.Carrier := fun x =>
    @ite k.Carrier (x = d₀) (Classical.propDecidable _) k.one k.zero
  rcases hC.1 0 (kAsVec k) φ with ⟨L, hL, _⟩
  have hL0 : L.toFun (single 0 d₀) = k.one := by
    rw [hL d₀]; dsimp only [φ]; exact if_pos rfl
  have hL1 : L.toFun (single 0 d₁) = k.zero := by
    rw [hL d₁]; dsimp only [φ]; exact if_neg hneq.symm
  have hsw0 : (swapTwo ∘ faceMap (0 : Fin 2)) = faceMap (1 : Fin 2) := by
    funext j
    rcases j with ⟨_ | m, hm⟩
    · rfl
    · omega
  have hsw1 : (swapTwo ∘ faceMap (1 : Fin 2)) = faceMap (0 : Fin 2) := by
    funext j
    rcases j with ⟨_ | m, hm⟩
    · rfl
    · omega
  have hd_σ : L.toFun ((C.d 0).toFun (single 1 σ)) = k.one := by
    rw [hC.2 0 σ]
    change L.toFun ((C.obj 0).add ((C.obj 0).smul (signK k 0) (single 0 d₀))
      ((C.obj 0).add ((C.obj 0).smul (signK k 1) (single 0 d₁)) (C.obj 0).zero)) = k.one
    rw [L.map_add, L.map_add, L.map_smul, L.map_smul, L.map_zero, hL0, hL1]
    change k.add (k.mul k.one k.one) (k.add (k.mul (k.neg k.one) k.zero) k.zero) = k.one
    rw [k.one_mul, f_mul_zero, k.zero_add, f_add_zero]
  have hd_sw : L.toFun ((C.d 0).toFun (single 1 (X.map swapTwo σ))) = k.neg k.one := by
    rw [hC.2 0 (X.map swapTwo σ)]
    change L.toFun ((C.obj 0).add
        ((C.obj 0).smul (signK k 0) (single 0 (X.map (faceMap (0 : Fin 2)) (X.map swapTwo σ))))
        ((C.obj 0).add
          ((C.obj 0).smul (signK k 1) (single 0 (X.map (faceMap (1 : Fin 2)) (X.map swapTwo σ))))
          (C.obj 0).zero)) = k.neg k.one
    rw [← X.map_comp, ← X.map_comp, hsw0, hsw1]
    rw [L.map_add, L.map_add, L.map_smul, L.map_smul, L.map_zero, hL1, hL0]
    change k.add (k.mul k.one k.zero) (k.add (k.mul (k.neg k.one) k.one) k.zero) = k.neg k.one
    rw [f_mul_zero, k.zero_add, f_mul_one, f_add_zero]
  have hval := congrArg L.toFun hzero
  rw [(C.d 0).map_add, (C.d 0).map_neg, L.map_add, L.map_neg, L.map_zero, hd_σ, hd_sw] at hval
  change k.add k.one (k.neg (k.neg k.one)) = k.zero at hval
  rw [f_neg_neg] at hval
  have h2 : fieldOfNat k 2 = k.zero := by
    change k.add (k.add k.zero k.one) k.one = k.zero
    rw [k.zero_add]; exact hval
  exact hk 2 (by decide) h2

end OMA.P_mo_158205

theorem OMA.solution : type_of% @OMA.S_mo_158205.main := by
  intro k hk
  refine ⟨?_, ?_⟩
  · intro X
    refine ⟨OMA.P_mo_158205.singChainComplex k hk X,
      OMA.P_mo_158205.altChainComplex k hk X,
      fun _ => OMA.P_mo_158205.freeSingle k,
      OMA.P_mo_158205.altQuotMap k hk X,
      OMA.P_mo_158205.altSection k hk X,
      OMA.P_mo_158205.singChainComplex_spec k hk X,
      OMA.P_mo_158205.altQuotMap_spec k hk X,
      ⟨⟨OMA.P_mo_158205.homotopyGQ k hk X⟩, ⟨OMA.P_mo_158205.homotopyQG k hk X⟩⟩,
      fun n => OMA.P_mo_158205.bijective_of_chainHomotopyEquiv
        ⟨⟨OMA.P_mo_158205.homotopyGQ k hk X⟩, ⟨OMA.P_mo_158205.homotopyQG k hk X⟩⟩ n⟩
  · exact OMA.P_mo_158205.unoriented_obstruction k hk
