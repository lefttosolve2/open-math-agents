import OMAStatements.S_mo_486855

open OMA.S_mo_486855

local instance : DecidableEq intRing.Carrier := inferInstanceAs (DecidableEq Int)

/-! ### Basic Ring & Finite Sum Helpers -/

private theorem ring_mul_zero (R : CommRingData) (a : R.Carrier) :
    R.mul a R.zero = R.zero := by
  have h1 : R.add (R.mul a R.zero) (R.mul a R.zero) = R.mul a R.zero := by
    rw [← R.left_distrib, R.add_zero]
  have h2 : R.add (R.neg (R.mul a R.zero)) (R.add (R.mul a R.zero) (R.mul a R.zero)) =
      R.add (R.neg (R.mul a R.zero)) (R.mul a R.zero) := congrArg (R.add (R.neg (R.mul a R.zero))) h1
  rw [← R.add_assoc, R.add_left_neg, R.zero_add] at h2
  exact h2

private theorem ring_zero_mul (R : CommRingData) (a : R.Carrier) :
    R.mul R.zero a = R.zero := by
  rw [R.mul_comm, ring_mul_zero]

private theorem sumFin_congr {R : CommRingData} {n : Nat} {f g : Fin n → R.Carrier}
    (h : ∀ i, f i = g i) : sumFin f = sumFin g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i => h i.castSucc), h (Fin.last m)]

private theorem sumFin_zero (R : CommRingData) (n : Nat) :
    sumFin (R := R) (fun _ : Fin n => R.zero) = R.zero := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin]
    rw [ih, R.add_zero]

private theorem sumFin_add {R : CommRingData} {n : Nat} (f g : Fin n → R.Carrier) :
    sumFin (fun i => R.add (f i) (g i)) = R.add (sumFin f) (sumFin g) := by
  induction n with
  | zero =>
    simp only [sumFin]
    rw [R.add_zero]
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [R.add_assoc, R.add_assoc]
    congr 1
    rw [← R.add_assoc, R.add_comm (sumFin (fun i => g i.castSucc)) (f (Fin.last m)), R.add_assoc]

private theorem sumFin_mul_left {R : CommRingData} {n : Nat} (c : R.Carrier)
    (f : Fin n → R.Carrier) :
    R.mul c (sumFin f) = sumFin (fun i => R.mul c (f i)) := by
  induction n with
  | zero =>
    simp only [sumFin]
    exact ring_mul_zero R c
  | succ m ih =>
    simp only [sumFin]
    rw [R.left_distrib, ih (fun i => f i.castSucc)]

private theorem sumFin_mul_right {R : CommRingData} {n : Nat} (f : Fin n → R.Carrier)
    (c : R.Carrier) :
    R.mul (sumFin f) c = sumFin (fun i => R.mul (f i) c) := by
  rw [R.mul_comm, sumFin_mul_left]
  exact sumFin_congr (fun i => R.mul_comm c (f i))

private theorem sumFin_swap {R : CommRingData} {m n : Nat} (f : Fin m → Fin n → R.Carrier) :
    sumFin (fun i => sumFin (fun j => f i j)) = sumFin (fun j => sumFin (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    exact (sumFin_zero R n).symm
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i j => f i.castSucc j), ← sumFin_add]

private theorem sumFin_delta_left {R : CommRingData} {n : Nat} (a : Fin n)
    (f : Fin n → R.Carrier) :
    sumFin (fun i => R.mul (kronDelta R a i) (f i)) = f a := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ m ih =>
    refine Fin.lastCases ?_ ?_ a
    · simp only [sumFin, kronDelta]
      have hzero : sumFin (R := R)
          (fun i : Fin m => R.mul (if Fin.last m = i.castSucc then R.one else R.zero)
            (f i.castSucc)) = R.zero := by
        rw [sumFin_congr (fun i => by
          have hne : Fin.last m ≠ i.castSucc := by
            intro h
            have hv := congrArg Fin.val h
            exact Nat.ne_of_gt i.isLt hv
          rw [if_neg hne, ring_zero_mul])]
        exact sumFin_zero R m
      rw [hzero, R.zero_add, if_pos trivial, R.one_mul]
    · intro j
      simp only [sumFin, kronDelta]
      have hlast : j.castSucc ≠ Fin.last m := by
        intro h
        have hv := congrArg Fin.val h
        exact Nat.ne_of_lt j.isLt hv
      rw [if_neg hlast, ring_zero_mul, R.add_zero]
      have hcongr :
          sumFin (R := R)
            (fun i : Fin m => R.mul (if j.castSucc = i.castSucc then R.one else R.zero)
              (f i.castSucc)) =
          sumFin (R := R) (fun i : Fin m => R.mul (kronDelta R j i) (f i.castSucc)) := by
        refine sumFin_congr (fun i => ?_)
        unfold kronDelta
        by_cases hji : j = i
        · subst hji; rw [if_pos rfl, if_pos rfl]
        · have hne : j.castSucc ≠ i.castSucc := fun hc => hji (Fin.ext (congrArg (fun x : Fin (m + 1) => x.val) hc))
          rw [if_neg hne, if_neg hji]
      rw [hcongr]
      exact ih j (fun i => f i.castSucc)

private theorem sumFin_delta_symm {R : CommRingData} {n : Nat} (a : Fin n)
    (f : Fin n → R.Carrier) :
    sumFin (fun i => R.mul (kronDelta R i a) (f i)) = f a := by
  have hc : sumFin (fun i => R.mul (kronDelta R i a) (f i)) =
      sumFin (fun i => R.mul (kronDelta R a i) (f i)) := by
    refine sumFin_congr (fun i => ?_)
    unfold kronDelta
    by_cases h : i = a
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]
  rw [hc]
  exact sumFin_delta_left a f

/-! ### Part 1: Dual Convolution Algebra Laws -/

private theorem conv_assoc {R : CommRingData} {n : Nat} (C : FinCoalgebra R n)
    (α β γ : Fin n → R.Carrier) :
    C.conv (C.conv α β) γ = C.conv α (C.conv β γ) := by
  funext k
  unfold FinCoalgebra.conv
  have hL :
      sumFin (fun i => sumFin (fun c =>
        R.mul (C.comul k i c)
          (R.mul (sumFin (fun a => sumFin (fun b => R.mul (C.comul i a b) (R.mul (α a) (β b)))))
            (γ c)))) =
      sumFin (fun a => sumFin (fun b => sumFin (fun c =>
        R.mul (sumFin (fun i => R.mul (C.comul k i c) (C.comul i a b)))
          (R.mul (α a) (R.mul (β b) (γ c)))))) := by
    calc
      sumFin (fun i => sumFin (fun c =>
          R.mul (C.comul k i c)
            (R.mul (sumFin (fun a => sumFin (fun b => R.mul (C.comul i a b) (R.mul (α a) (β b)))))
              (γ c))))
          = sumFin (fun i => sumFin (fun c => sumFin (fun a => sumFin (fun b =>
              R.mul (R.mul (C.comul k i c) (C.comul i a b))
                (R.mul (α a) (R.mul (β b) (γ c))))))) := by
            refine sumFin_congr (fun i => sumFin_congr (fun c => ?_))
            rw [sumFin_mul_right, sumFin_mul_left]
            refine sumFin_congr (fun a => ?_)
            rw [sumFin_mul_right, sumFin_mul_left]
            refine sumFin_congr (fun b => ?_)
            rw [R.mul_assoc, R.mul_assoc, R.mul_assoc]
      _ = sumFin (fun c => sumFin (fun a => sumFin (fun b => sumFin (fun i =>
              R.mul (R.mul (C.comul k i c) (C.comul i a b))
                (R.mul (α a) (R.mul (β b) (γ c))))))) := by
            rw [sumFin_swap]
            refine sumFin_congr (fun c => ?_)
            rw [sumFin_swap]
            refine sumFin_congr (fun a => ?_)
            rw [sumFin_swap]
      _ = sumFin (fun a => sumFin (fun b => sumFin (fun c => sumFin (fun i =>
              R.mul (R.mul (C.comul k i c) (C.comul i a b))
                (R.mul (α a) (R.mul (β b) (γ c))))))) := by
            rw [sumFin_swap]
            refine sumFin_congr (fun a => ?_)
            rw [sumFin_swap]
      _ = sumFin (fun a => sumFin (fun b => sumFin (fun c =>
              R.mul (sumFin (fun i => R.mul (C.comul k i c) (C.comul i a b)))
                (R.mul (α a) (R.mul (β b) (γ c)))))) := by
            refine sumFin_congr (fun a => sumFin_congr (fun b => sumFin_congr (fun c => ?_)))
            rw [← sumFin_mul_right]
  have hR :
      sumFin (fun a => sumFin (fun j =>
        R.mul (C.comul k a j)
          (R.mul (α a)
            (sumFin (fun b => sumFin (fun c => R.mul (C.comul j b c) (R.mul (β b) (γ c)))))))) =
      sumFin (fun a => sumFin (fun b => sumFin (fun c =>
        R.mul (sumFin (fun j => R.mul (C.comul k a j) (C.comul j b c)))
          (R.mul (α a) (R.mul (β b) (γ c)))))) := by
    calc
      sumFin (fun a => sumFin (fun j =>
          R.mul (C.comul k a j)
            (R.mul (α a)
              (sumFin (fun b => sumFin (fun c => R.mul (C.comul j b c) (R.mul (β b) (γ c))))))))
          = sumFin (fun a => sumFin (fun j => sumFin (fun b => sumFin (fun c =>
              R.mul (R.mul (C.comul k a j) (C.comul j b c))
                (R.mul (α a) (R.mul (β b) (γ c))))))) := by
            refine sumFin_congr (fun a => sumFin_congr (fun j => ?_))
            rw [sumFin_mul_left, sumFin_mul_left]
            refine sumFin_congr (fun b => ?_)
            rw [sumFin_mul_left, sumFin_mul_left]
            refine sumFin_congr (fun c => ?_)
            rw [R.mul_assoc (C.comul k a j), ← R.mul_assoc (α a) (C.comul j b c),
              R.mul_comm (α a) (C.comul j b c), R.mul_assoc (C.comul j b c),
              ← R.mul_assoc (C.comul k a j)]
      _ = sumFin (fun a => sumFin (fun b => sumFin (fun c => sumFin (fun j =>
              R.mul (R.mul (C.comul k a j) (C.comul j b c))
                (R.mul (α a) (R.mul (β b) (γ c))))))) := by
            refine sumFin_congr (fun a => ?_)
            rw [sumFin_swap]
            refine sumFin_congr (fun b => ?_)
            rw [sumFin_swap]
      _ = sumFin (fun a => sumFin (fun b => sumFin (fun c =>
              R.mul (sumFin (fun j => R.mul (C.comul k a j) (C.comul j b c)))
                (R.mul (α a) (R.mul (β b) (γ c)))))) := by
            refine sumFin_congr (fun a => sumFin_congr (fun b => sumFin_congr (fun c => ?_)))
            rw [← sumFin_mul_right]
  rw [hL, hR]
  exact sumFin_congr (fun a => sumFin_congr (fun b => sumFin_congr (fun c => by
    rw [C.coassoc k a b c])))

private theorem conv_one_mul {R : CommRingData} {n : Nat} (C : FinCoalgebra R n)
    (α : Fin n → R.Carrier) :
    C.conv C.convUnit α = α := by
  funext k
  unfold FinCoalgebra.conv FinCoalgebra.convUnit
  rw [sumFin_swap]
  have h1 :
      sumFin (fun j => sumFin (fun i => R.mul (C.comul k i j) (R.mul (C.counit i) (α j)))) =
      sumFin (fun j => R.mul (sumFin (fun i => R.mul (C.counit i) (C.comul k i j))) (α j)) := by
    refine sumFin_congr (fun j => ?_)
    rw [sumFin_mul_right]
    refine sumFin_congr (fun i => ?_)
    rw [← R.mul_assoc, R.mul_comm (C.comul k i j) (C.counit i)]
  rw [h1]
  rw [sumFin_congr (fun j => by rw [C.counit_left k j])]
  exact sumFin_delta_left k α

private theorem conv_mul_one {R : CommRingData} {n : Nat} (C : FinCoalgebra R n)
    (α : Fin n → R.Carrier) :
    C.conv α C.convUnit = α := by
  funext k
  unfold FinCoalgebra.conv FinCoalgebra.convUnit
  have h1 :
      sumFin (fun i => sumFin (fun j => R.mul (C.comul k i j) (R.mul (α i) (C.counit j)))) =
      sumFin (fun i => R.mul (sumFin (fun j => R.mul (C.comul k i j) (C.counit j))) (α i)) := by
    refine sumFin_congr (fun i => ?_)
    rw [sumFin_mul_right]
    refine sumFin_congr (fun j => ?_)
    rw [R.mul_comm (α i) (C.counit j), ← R.mul_assoc]
  rw [h1]
  rw [sumFin_congr (fun i => by rw [C.counit_right k i])]
  exact sumFin_delta_left k α

/-! ### Part 2: Canonical Commuting Left & Right Actions of C^* on C -/

private theorem leftAct_assoc {R : CommRingData} {n : Nat} (C : FinCoalgebra R n)
    (α β x : Fin n → R.Carrier) :
    C.leftAct (C.conv α β) x = C.leftAct α (C.leftAct β x) := by
  funext a
  unfold FinCoalgebra.leftAct FinCoalgebra.conv
  have hL :
      sumFin (fun k => R.mul (x k) (sumFin (fun j => R.mul (C.comul k a j)
        (sumFin (fun b => sumFin (fun c => R.mul (C.comul j b c) (R.mul (α b) (β c)))))))) =
      sumFin (fun k => sumFin (fun b => sumFin (fun c =>
        R.mul (x k) (R.mul (sumFin (fun j => R.mul (C.comul k a j) (C.comul j b c)))
          (R.mul (α b) (β c)))))) := by
    refine sumFin_congr (fun k => ?_)
    rw [sumFin_mul_left]
    have hinner :
        sumFin (fun j => R.mul (x k) (R.mul (C.comul k a j)
          (sumFin (fun b => sumFin (fun c => R.mul (C.comul j b c) (R.mul (α b) (β c))))))) =
        sumFin (fun j => sumFin (fun b => sumFin (fun c =>
          R.mul (x k) (R.mul (R.mul (C.comul k a j) (C.comul j b c)) (R.mul (α b) (β c)))))) := by
      refine sumFin_congr (fun j => ?_)
      rw [sumFin_mul_left, sumFin_mul_left]
      refine sumFin_congr (fun b => ?_)
      rw [sumFin_mul_left, sumFin_mul_left]
      refine sumFin_congr (fun c => ?_)
      rw [← R.mul_assoc (C.comul k a j)]
    rw [hinner, sumFin_swap]
    refine sumFin_congr (fun b => ?_)
    rw [sumFin_swap]
    refine sumFin_congr (fun c => ?_)
    rw [← sumFin_mul_left, ← sumFin_mul_right]
  have hR :
      sumFin (fun i => R.mul (sumFin (fun k => R.mul (x k) (sumFin (fun c => R.mul (C.comul k i c) (β c)))))
        (sumFin (fun b => R.mul (C.comul i a b) (α b)))) =
      sumFin (fun k => sumFin (fun b => sumFin (fun c =>
        R.mul (x k) (R.mul (sumFin (fun i => R.mul (C.comul k i c) (C.comul i a b)))
          (R.mul (α b) (β c)))))) := by
    have h1 :
        sumFin (fun i => R.mul (sumFin (fun k => R.mul (x k) (sumFin (fun c => R.mul (C.comul k i c) (β c)))))
          (sumFin (fun b => R.mul (C.comul i a b) (α b)))) =
        sumFin (fun i => sumFin (fun k => sumFin (fun c => sumFin (fun b =>
          R.mul (x k) (R.mul (R.mul (C.comul k i c) (C.comul i a b)) (R.mul (α b) (β c))))))) := by
      refine sumFin_congr (fun i => ?_)
      rw [sumFin_mul_right]
      refine sumFin_congr (fun k => ?_)
      rw [R.mul_assoc, sumFin_mul_right, sumFin_mul_left]
      refine sumFin_congr (fun c => ?_)
      rw [sumFin_mul_left, sumFin_mul_left]
      refine sumFin_congr (fun b => ?_)
      congr 1
      rw [R.mul_assoc (C.comul k i c), ← R.mul_assoc (β c) (C.comul i a b),
        R.mul_comm (β c) (C.comul i a b), R.mul_assoc (C.comul i a b),
        R.mul_comm (β c) (α b), ← R.mul_assoc (C.comul k i c)]
    rw [h1, sumFin_swap]
    refine sumFin_congr (fun k => ?_)
    rw [sumFin_swap]
    have h2 :
        sumFin (fun c => sumFin (fun i => sumFin (fun b =>
          R.mul (x k) (R.mul (R.mul (C.comul k i c) (C.comul i a b)) (R.mul (α b) (β c)))))) =
        sumFin (fun b => sumFin (fun c => sumFin (fun i =>
          R.mul (x k) (R.mul (R.mul (C.comul k i c) (C.comul i a b)) (R.mul (α b) (β c)))))) := by
      have hswap1 :
          sumFin (fun c => sumFin (fun i => sumFin (fun b =>
            R.mul (x k) (R.mul (R.mul (C.comul k i c) (C.comul i a b)) (R.mul (α b) (β c)))))) =
          sumFin (fun c => sumFin (fun b => sumFin (fun i =>
            R.mul (x k) (R.mul (R.mul (C.comul k i c) (C.comul i a b)) (R.mul (α b) (β c)))))) :=
        sumFin_congr (fun c => sumFin_swap _)
      rw [hswap1, sumFin_swap]
    rw [h2]
    refine sumFin_congr (fun b => sumFin_congr (fun c => ?_))
    rw [← sumFin_mul_left, ← sumFin_mul_right]
  rw [hL, hR]
  exact sumFin_congr (fun k => sumFin_congr (fun b => sumFin_congr (fun c => by
    rw [C.coassoc k a b c])))

private theorem leftAct_one {R : CommRingData} {n : Nat} (C : FinCoalgebra R n)
    (x : Fin n → R.Carrier) :
    C.leftAct C.convUnit x = x := by
  funext a
  unfold FinCoalgebra.leftAct FinCoalgebra.convUnit
  have h1 :
      sumFin (fun k => R.mul (x k) (sumFin (fun j => R.mul (C.comul k a j) (C.counit j)))) =
      sumFin (fun k => R.mul (kronDelta R k a) (x k)) := by
    refine sumFin_congr (fun k => ?_)
    rw [C.counit_right k a, R.mul_comm]
  rw [h1]
  exact sumFin_delta_symm a x

private theorem rightAct_assoc {R : CommRingData} {n : Nat} (C : FinCoalgebra R n)
    (x α β : Fin n → R.Carrier) :
    C.rightAct x (C.conv α β) = C.rightAct (C.rightAct x α) β := by
  funext c
  unfold FinCoalgebra.rightAct FinCoalgebra.conv
  have hL :
      sumFin (fun k => R.mul (x k) (sumFin (fun i => R.mul (C.comul k i c)
        (sumFin (fun a => sumFin (fun b => R.mul (C.comul i a b) (R.mul (α a) (β b)))))))) =
      sumFin (fun k => sumFin (fun a => sumFin (fun b =>
        R.mul (x k) (R.mul (sumFin (fun i => R.mul (C.comul k i c) (C.comul i a b)))
          (R.mul (α a) (β b)))))) := by
    refine sumFin_congr (fun k => ?_)
    rw [sumFin_mul_left]
    have hinner :
        sumFin (fun i => R.mul (x k) (R.mul (C.comul k i c)
          (sumFin (fun a => sumFin (fun b => R.mul (C.comul i a b) (R.mul (α a) (β b))))))) =
        sumFin (fun i => sumFin (fun a => sumFin (fun b =>
          R.mul (x k) (R.mul (R.mul (C.comul k i c) (C.comul i a b)) (R.mul (α a) (β b)))))) := by
      refine sumFin_congr (fun i => ?_)
      rw [sumFin_mul_left, sumFin_mul_left]
      refine sumFin_congr (fun a => ?_)
      rw [sumFin_mul_left, sumFin_mul_left]
      refine sumFin_congr (fun b => ?_)
      rw [← R.mul_assoc (C.comul k i c)]
    rw [hinner, sumFin_swap]
    refine sumFin_congr (fun a => ?_)
    rw [sumFin_swap]
    refine sumFin_congr (fun b => ?_)
    rw [← sumFin_mul_left, ← sumFin_mul_right]
  have hR :
      sumFin (fun j => R.mul (sumFin (fun k => R.mul (x k) (sumFin (fun a => R.mul (C.comul k a j) (α a)))))
        (sumFin (fun b => R.mul (C.comul j b c) (β b)))) =
      sumFin (fun k => sumFin (fun a => sumFin (fun b =>
        R.mul (x k) (R.mul (sumFin (fun j => R.mul (C.comul k a j) (C.comul j b c)))
          (R.mul (α a) (β b)))))) := by
    have h1 :
        sumFin (fun j => R.mul (sumFin (fun k => R.mul (x k) (sumFin (fun a => R.mul (C.comul k a j) (α a)))))
          (sumFin (fun b => R.mul (C.comul j b c) (β b)))) =
        sumFin (fun j => sumFin (fun k => sumFin (fun a => sumFin (fun b =>
          R.mul (x k) (R.mul (R.mul (C.comul k a j) (C.comul j b c)) (R.mul (α a) (β b))))))) := by
      refine sumFin_congr (fun j => ?_)
      rw [sumFin_mul_right]
      refine sumFin_congr (fun k => ?_)
      rw [R.mul_assoc, sumFin_mul_right, sumFin_mul_left]
      refine sumFin_congr (fun a => ?_)
      rw [sumFin_mul_left, sumFin_mul_left]
      refine sumFin_congr (fun b => ?_)
      congr 1
      rw [R.mul_assoc (C.comul k a j), ← R.mul_assoc (α a) (C.comul j b c),
        R.mul_comm (α a) (C.comul j b c), R.mul_assoc (C.comul j b c),
        ← R.mul_assoc (C.comul k a j)]
    rw [h1, sumFin_swap]
    refine sumFin_congr (fun k => ?_)
    rw [sumFin_swap]
    refine sumFin_congr (fun a => ?_)
    rw [sumFin_swap]
    refine sumFin_congr (fun b => ?_)
    rw [← sumFin_mul_left, ← sumFin_mul_right]
  rw [hL, hR]
  exact sumFin_congr (fun k => sumFin_congr (fun a => sumFin_congr (fun b => by
    rw [C.coassoc k a b c])))

private theorem rightAct_one {R : CommRingData} {n : Nat} (C : FinCoalgebra R n)
    (x : Fin n → R.Carrier) :
    C.rightAct x C.convUnit = x := by
  funext b
  unfold FinCoalgebra.rightAct FinCoalgebra.convUnit
  have h1 :
      sumFin (fun k => R.mul (x k) (sumFin (fun i => R.mul (C.comul k i b) (C.counit i)))) =
      sumFin (fun k => R.mul (kronDelta R k b) (x k)) := by
    refine sumFin_congr (fun k => ?_)
    have hcomm :
        sumFin (fun i => R.mul (C.comul k i b) (C.counit i)) =
        sumFin (fun i => R.mul (C.counit i) (C.comul k i b)) :=
      sumFin_congr (fun i => R.mul_comm _ _)
    rw [hcomm, C.counit_left k b, R.mul_comm]
  rw [h1]
  exact sumFin_delta_symm b x

private theorem leftAct_rightAct_comm {R : CommRingData} {n : Nat} (C : FinCoalgebra R n)
    (α β x : Fin n → R.Carrier) :
    C.rightAct (C.leftAct α x) β = C.leftAct α (C.rightAct x β) := by
  funext b
  unfold FinCoalgebra.rightAct FinCoalgebra.leftAct
  have hL :
      sumFin (fun i => R.mul (sumFin (fun k => R.mul (x k) (sumFin (fun c => R.mul (C.comul k i c) (α c)))))
        (sumFin (fun a => R.mul (C.comul i a b) (β a)))) =
      sumFin (fun k => sumFin (fun a => sumFin (fun c =>
        R.mul (x k) (R.mul (sumFin (fun i => R.mul (C.comul k i c) (C.comul i a b)))
          (R.mul (β a) (α c)))))) := by
    have h1 :
        sumFin (fun i => R.mul (sumFin (fun k => R.mul (x k) (sumFin (fun c => R.mul (C.comul k i c) (α c)))))
          (sumFin (fun a => R.mul (C.comul i a b) (β a)))) =
        sumFin (fun i => sumFin (fun k => sumFin (fun c => sumFin (fun a =>
          R.mul (x k) (R.mul (R.mul (C.comul k i c) (C.comul i a b)) (R.mul (β a) (α c))))))) := by
      refine sumFin_congr (fun i => ?_)
      rw [sumFin_mul_right]
      refine sumFin_congr (fun k => ?_)
      rw [R.mul_assoc, sumFin_mul_right, sumFin_mul_left]
      refine sumFin_congr (fun c => ?_)
      rw [sumFin_mul_left, sumFin_mul_left]
      refine sumFin_congr (fun a => ?_)
      congr 1
      rw [R.mul_assoc (C.comul k i c), ← R.mul_assoc (α c) (C.comul i a b),
        R.mul_comm (α c) (C.comul i a b), R.mul_assoc (C.comul i a b),
        R.mul_comm (α c) (β a), ← R.mul_assoc (C.comul k i c)]
    rw [h1, sumFin_swap]
    refine sumFin_congr (fun k => ?_)
    rw [sumFin_swap]
    have h2 :
        sumFin (fun c => sumFin (fun i => sumFin (fun a =>
          R.mul (x k) (R.mul (R.mul (C.comul k i c) (C.comul i a b)) (R.mul (β a) (α c)))))) =
        sumFin (fun a => sumFin (fun c => sumFin (fun i =>
          R.mul (x k) (R.mul (R.mul (C.comul k i c) (C.comul i a b)) (R.mul (β a) (α c)))))) := by
      have hswap1 :
          sumFin (fun c => sumFin (fun i => sumFin (fun a =>
            R.mul (x k) (R.mul (R.mul (C.comul k i c) (C.comul i a b)) (R.mul (β a) (α c)))))) =
          sumFin (fun c => sumFin (fun a => sumFin (fun i =>
            R.mul (x k) (R.mul (R.mul (C.comul k i c) (C.comul i a b)) (R.mul (β a) (α c)))))) :=
        sumFin_congr (fun c => sumFin_swap _)
      rw [hswap1, sumFin_swap]
    rw [h2]
    refine sumFin_congr (fun a => sumFin_congr (fun c => ?_))
    rw [← sumFin_mul_left, ← sumFin_mul_right]
  have hR :
      sumFin (fun j => R.mul (sumFin (fun k => R.mul (x k) (sumFin (fun a => R.mul (C.comul k a j) (β a)))))
        (sumFin (fun c => R.mul (C.comul j b c) (α c)))) =
      sumFin (fun k => sumFin (fun a => sumFin (fun c =>
        R.mul (x k) (R.mul (sumFin (fun j => R.mul (C.comul k a j) (C.comul j b c)))
          (R.mul (β a) (α c)))))) := by
    have h1 :
        sumFin (fun j => R.mul (sumFin (fun k => R.mul (x k) (sumFin (fun a => R.mul (C.comul k a j) (β a)))))
          (sumFin (fun c => R.mul (C.comul j b c) (α c)))) =
        sumFin (fun j => sumFin (fun k => sumFin (fun a => sumFin (fun c =>
          R.mul (x k) (R.mul (R.mul (C.comul k a j) (C.comul j b c)) (R.mul (β a) (α c))))))) := by
      refine sumFin_congr (fun j => ?_)
      rw [sumFin_mul_right]
      refine sumFin_congr (fun k => ?_)
      rw [R.mul_assoc, sumFin_mul_right, sumFin_mul_left]
      refine sumFin_congr (fun a => ?_)
      rw [sumFin_mul_left, sumFin_mul_left]
      refine sumFin_congr (fun c => ?_)
      congr 1
      rw [R.mul_assoc (C.comul k a j), ← R.mul_assoc (β a) (C.comul j b c),
        R.mul_comm (β a) (C.comul j b c), R.mul_assoc (C.comul j b c),
        ← R.mul_assoc (C.comul k a j)]
    rw [h1, sumFin_swap]
    refine sumFin_congr (fun k => ?_)
    rw [sumFin_swap]
    refine sumFin_congr (fun a => ?_)
    rw [sumFin_swap]
    refine sumFin_congr (fun c => ?_)
    rw [← sumFin_mul_left, ← sumFin_mul_right]
  rw [hL, hR]
  exact sumFin_congr (fun k => sumFin_congr (fun a => sumFin_congr (fun c => by
    rw [C.coassoc k a b c])))

private theorem evalCounit_leftAct {R : CommRingData} {n : Nat} (C : FinCoalgebra R n)
    (α x : Fin n → R.Carrier) :
    C.evalCounit (C.leftAct α x) = pairing R α x := by
  unfold FinCoalgebra.evalCounit FinCoalgebra.leftAct pairing
  have h1 :
      sumFin (fun i => R.mul (C.counit i)
        (sumFin (fun k => R.mul (x k) (sumFin (fun j => R.mul (C.comul k i j) (α j)))))) =
      sumFin (fun k => R.mul (x k) (sumFin (fun j =>
        R.mul (sumFin (fun i => R.mul (C.counit i) (C.comul k i j))) (α j)))) := by
    have h2 :
        sumFin (fun i => R.mul (C.counit i)
          (sumFin (fun k => R.mul (x k) (sumFin (fun j => R.mul (C.comul k i j) (α j)))))) =
        sumFin (fun i => sumFin (fun k => sumFin (fun j =>
          R.mul (x k) (R.mul (R.mul (C.counit i) (C.comul k i j)) (α j))))) := by
      refine sumFin_congr (fun i => ?_)
      rw [sumFin_mul_left]
      refine sumFin_congr (fun k => ?_)
      rw [← R.mul_assoc, R.mul_comm (C.counit i) (x k), R.mul_assoc, sumFin_mul_left, sumFin_mul_left]
      refine sumFin_congr (fun j => ?_)
      rw [← R.mul_assoc (C.counit i)]
    rw [h2, sumFin_swap]
    refine sumFin_congr (fun k => ?_)
    rw [sumFin_swap, sumFin_mul_left]
    refine sumFin_congr (fun j => ?_)
    rw [← sumFin_mul_left, ← sumFin_mul_right]
  rw [h1]
  refine sumFin_congr (fun k => ?_)
  rw [sumFin_congr (fun j => by rw [C.counit_left k j]), sumFin_delta_left k α, R.mul_comm]

private theorem evalCounit_rightAct {R : CommRingData} {n : Nat} (C : FinCoalgebra R n)
    (x α : Fin n → R.Carrier) :
    C.evalCounit (C.rightAct x α) = pairing R α x := by
  unfold FinCoalgebra.evalCounit FinCoalgebra.rightAct pairing
  have h1 :
      sumFin (fun j => R.mul (C.counit j)
        (sumFin (fun k => R.mul (x k) (sumFin (fun i => R.mul (C.comul k i j) (α i)))))) =
      sumFin (fun k => R.mul (x k) (sumFin (fun i =>
        R.mul (sumFin (fun j => R.mul (C.comul k i j) (C.counit j))) (α i)))) := by
    have h2 :
        sumFin (fun j => R.mul (C.counit j)
          (sumFin (fun k => R.mul (x k) (sumFin (fun i => R.mul (C.comul k i j) (α i)))))) =
        sumFin (fun j => sumFin (fun k => sumFin (fun i =>
          R.mul (x k) (R.mul (R.mul (C.comul k i j) (C.counit j)) (α i))))) := by
      refine sumFin_congr (fun j => ?_)
      rw [sumFin_mul_left]
      refine sumFin_congr (fun k => ?_)
      rw [← R.mul_assoc, R.mul_comm (C.counit j) (x k), R.mul_assoc, sumFin_mul_left, sumFin_mul_left]
      refine sumFin_congr (fun i => ?_)
      rw [← R.mul_assoc (C.counit j), R.mul_comm (C.counit j) (C.comul k i j)]
    rw [h2, sumFin_swap]
    refine sumFin_congr (fun k => ?_)
    rw [sumFin_swap, sumFin_mul_left]
    refine sumFin_congr (fun i => ?_)
    rw [← sumFin_mul_left, ← sumFin_mul_right]
  rw [h1]
  refine sumFin_congr (fun k => ?_)
  rw [sumFin_congr (fun i => by rw [C.counit_right k i]), sumFin_delta_left k α, R.mul_comm]

/-! ### Part 4: Exact Criterion for Convolution = Basis-Pointwise Multiplication -/

private theorem conv_eq_pwMul_iff {R : CommRingData} {n : Nat} (C : FinCoalgebra R n) :
    ((∀ α β, C.conv α β = pwMul R α β) ∧ C.convUnit = pwOne R n) ↔
    ((∀ k i j, C.comul k i j = if i = k ∧ j = k then R.one else R.zero) ∧
      (∀ k, C.counit k = R.one)) := by
  constructor
  · rintro ⟨hconv, hunit⟩
    refine ⟨fun k a b => ?_, fun k => congrFun hunit k⟩
    have heq := congrFun (hconv (kronDelta R a) (kronDelta R b)) k
    unfold FinCoalgebra.conv pwMul at heq
    have hL :
        sumFin (fun i => sumFin (fun j =>
          R.mul (C.comul k i j) (R.mul (kronDelta R a i) (kronDelta R b j)))) =
        C.comul k a b := by
      have hstep1 :
          sumFin (fun i => sumFin (fun j =>
            R.mul (C.comul k i j) (R.mul (kronDelta R a i) (kronDelta R b j)))) =
          sumFin (fun i => R.mul (kronDelta R a i)
            (sumFin (fun j => R.mul (kronDelta R b j) (C.comul k i j)))) := by
        refine sumFin_congr (fun i => ?_)
        rw [sumFin_mul_left]
        refine sumFin_congr (fun j => ?_)
        rw [← R.mul_assoc, R.mul_comm (C.comul k i j) (kronDelta R a i), R.mul_assoc,
          R.mul_comm (C.comul k i j) (kronDelta R b j)]
      rw [hstep1, sumFin_delta_left a, sumFin_delta_left b]
    rw [hL] at heq
    rw [heq]
    unfold kronDelta
    by_cases ha : a = k
    · subst ha
      by_cases hb : b = a
      · subst hb
        rw [if_pos rfl, if_pos ⟨rfl, rfl⟩, R.one_mul]
      · rw [if_pos rfl, if_neg hb, if_neg (fun h => hb h.2), ring_mul_zero]
    · rw [if_neg ha, ring_zero_mul, if_neg (fun h => ha h.1)]
  · rintro ⟨hcomul, hcounit⟩
    refine ⟨fun α β => ?_, funext hcounit⟩
    funext k
    unfold FinCoalgebra.conv pwMul
    have h1 :
        sumFin (fun i => sumFin (fun j => R.mul (C.comul k i j) (R.mul (α i) (β j)))) =
        sumFin (fun i => R.mul (kronDelta R k i)
          (sumFin (fun j => R.mul (kronDelta R k j) (R.mul (α i) (β j))))) := by
      refine sumFin_congr (fun i => ?_)
      rw [sumFin_mul_left]
      refine sumFin_congr (fun j => ?_)
      rw [hcomul k i j]
      unfold kronDelta
      by_cases hi : i = k
      · subst hi
        by_cases hj : j = i
        · subst hj
          rw [if_pos ⟨rfl, rfl⟩, if_pos rfl, R.one_mul, R.one_mul]
        · rw [if_neg (fun h => hj h.2), if_pos rfl, if_neg (Ne.symm hj),
            R.one_mul, ring_zero_mul]
      · rw [if_neg (fun h => hi h.1), if_neg (Ne.symm hi),
          ring_zero_mul, ring_zero_mul]
    rw [h1, sumFin_delta_left k, sumFin_delta_left k]

/-! ### Part 6–8: Concrete Witnesses -/

/-- Componentwise product algebra on `Int × Int`. -/
private def prodIntAlg : AssocUnitalAlg where
  Carrier := Int × Int
  mul := fun a b => (a.1 * b.1, a.2 * b.2)
  one := (1, 1)
  mul_assoc := fun a b c => Prod.ext (Int.mul_assoc a.1 b.1 c.1) (Int.mul_assoc a.2 b.2 c.2)
  one_mul := fun a => Prod.ext (Int.one_mul a.1) (Int.one_mul a.2)
  mul_one := fun a => Prod.ext (Int.mul_one a.1) (Int.mul_one a.2)

/-- Dual-numbers algebra `Int[ε]/(ε²)` on `Int × Int`. -/
private def dualIntAlg : AssocUnitalAlg where
  Carrier := Int × Int
  mul := fun a b => (a.1 * b.1, a.1 * b.2 + a.2 * b.1)
  one := (1, 0)
  mul_assoc := fun a b c => by
    refine Prod.ext (Int.mul_assoc a.1 b.1 c.1) ?_
    dsimp only
    rw [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.add_assoc]
  one_mul := fun a => by
    refine Prod.ext (Int.one_mul a.1) ?_
    dsimp only
    rw [Int.one_mul, Int.zero_mul, Int.add_zero]
  mul_one := fun a => by
    refine Prod.ext (Int.mul_one a.1) ?_
    dsimp only
    rw [Int.mul_zero, Int.zero_add, Int.mul_one]

private def prodIntDuality : KroneckerDuality prodIntAlg trivialRank1Coalg where
  κ := fun a _ => a.1
  mul_dual := fun a b _ => by
    change a.1 * b.1 = 0 + (0 + 1 * (a.1 * b.1))
    rw [Int.zero_add, Int.zero_add, Int.one_mul]
  one_dual := fun _ => rfl

private def dualIntDuality : KroneckerDuality dualIntAlg trivialRank1Coalg where
  κ := fun a _ => a.1
  mul_dual := fun a b _ => by
    change a.1 * b.1 = 0 + (0 + 1 * (a.1 * b.1))
    rw [Int.zero_add, Int.zero_add, Int.one_mul]
  one_dual := fun _ => rfl

/-! ### Main Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_486855.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R n C α β γ
    exact ⟨conv_assoc C α β γ, conv_one_mul C α, conv_mul_one C α⟩
  · intro R n C α β x
    exact ⟨leftAct_assoc C α β x, leftAct_one C x,
      rightAct_assoc C x α β, rightAct_one C x,
      leftAct_rightAct_comm C α β x,
      evalCounit_leftAct C α x, evalCounit_rightAct C x α⟩
  · intro R n C A D hinj mul' hmul' a b
    apply hinj
    funext k
    rw [hmul' a b k, D.mul_dual a b k]
  · intro R n C A e hmul hone α β
    refine ⟨?_, ?_⟩
    · apply e.injective
      rw [e.apply_symm_apply]
      funext k
      rw [hmul (e.symm α) (e.symm β) k, e.apply_symm_apply, e.apply_symm_apply]
    · apply e.injective
      rw [e.apply_symm_apply]
      funext k
      exact (hone k).symm
  · intro R n C
    exact conv_eq_pwMul_iff C
  · exact (conv_eq_pwMul_iff groupLikeCoalg).2 ⟨fun _ _ _ => rfl, fun _ => rfl⟩
  · refine ⟨prodIntAlg, dualIntAlg, rfl, prodIntDuality, dualIntDuality, fun _ => rfl, ?_⟩
    refine ⟨(0, 1), (0, 1), ?_⟩
    intro h
    have h2 := congrArg Prod.snd h
    exact absurd h2 (by decide)
  · refine ⟨fun i => if i.val = 1 then (1 : Int) else (0 : Int), ?_⟩
    intro h
    have h1 := congrFun h ⟨1, by decide⟩
    exact absurd h1 (by decide)
  · refine ⟨fun i => if i.val = 1 then (1 : Int) else (0 : Int),
      fun i => if i.val = 2 then (1 : Int) else (0 : Int), ?_, ?_⟩
    · intro h
      have h0 := congrFun h ⟨0, by decide⟩
      exact absurd h0 (by decide)
    · funext k
      unfold pwMul
      exact intRing.mul_comm _ _
