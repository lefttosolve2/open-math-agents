import OMAStatements.S_mo_455918

namespace OMA.P_mo_455918

open OMA.S_mo_455918

/-! ### Section 1: Basic ring, field & `sumFin` algebra -/

private instance commRing_add_assoc {R : Type} [CommRing R] : Std.Associative (α := R) (· + ·) :=
  ⟨add_assoc⟩

private instance commRing_add_comm {R : Type} [CommRing R] : Std.Commutative (α := R) (· + ·) :=
  ⟨add_comm⟩

private instance commRing_mul_assoc {R : Type} [CommRing R] : Std.Associative (α := R) (· * ·) :=
  ⟨mul_assoc⟩

private instance commRing_mul_comm {R : Type} [CommRing R] : Std.Commutative (α := R) (· * ·) :=
  ⟨mul_comm⟩

private theorem eq_neg_of_add_eq_zero_r {R : Type} [CommRing R] {a b : R} (h : a + b = 0) :
    b = -a := by
  have h1 : -a + (a + b) = -a + 0 := congrArg (-a + ·) h
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h1
  exact h1

private theorem neg_add_eq {R : Type} [CommRing R] (a b : R) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    calc (a + b) + (-a + -b) = (a + -a) + (b + -b) := by ac_rfl
      _ = 0 + 0 := by rw [add_neg_cancel, add_neg_cancel]
      _ = 0 := add_zero 0
  exact (eq_neg_of_add_eq_zero_r h).symm

private theorem sub_eq_zero_mp {R : Type} [CommRing R] {a b : R} (h : a - b = 0) : a = b := by
  have h1 : a - b + b = 0 + b := congrArg (· + b) h
  rw [sub_add_cancel, zero_add] at h1
  exact h1

private theorem sub_eq_zero_mpr {R : Type} [CommRing R] {a b : R} (h : a = b) : a - b = 0 := by
  rw [h, sub_self]

private theorem sub_zero_eq {R : Type} [CommRing R] (a : R) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

private theorem sub_neg_eq {R : Type} [CommRing R] (a b : R) : a - -b = a + b := by
  rw [sub_eq_add_neg, neg_neg]

private theorem neg_one_mul_eq {R : Type} [CommRing R] (a : R) : (-1 : R) * a = -a := by
  rw [neg_mul, one_mul]

private theorem two_eq_one_add_one {R : Type} [CommRing R] : (2 : R) = 1 + 1 := by
  rw [← Nat.cast_ofNat (n := 2), Nat.cast_succ, Nat.cast_one]

private theorem three_eq_two_add_one {R : Type} [CommRing R] : (3 : R) = 2 + 1 := by
  rw [← Nat.cast_ofNat (n := 3), Nat.cast_succ, Nat.cast_ofNat]

private theorem one_ne_zero_k {k : Type} [Field k] : (1 : k) ≠ 0 := by
  intro h10
  rcases exists_pair_ne k with ⟨x, y, hxy⟩
  have hx : x = 0 := by rw [← one_mul x, h10, zero_mul]
  have hy : y = 0 := by rw [← one_mul y, h10, zero_mul]
  exact hxy (hx.trans hy.symm)

private theorem inv_mul_cancel_k {k : Type} [Field k] {a : k} (ha : a ≠ 0) : a⁻¹ * a = 1 := by
  rw [mul_comm]
  exact GroupWithZero.mul_inv_cancel a ha

private theorem mul_eq_zero_k {k : Type} [Field k] {a b : k} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  rcases Classical.em (a = 0) with ha | ha
  · exact Or.inl ha
  · right
    have h1 : a⁻¹ * (a * b) = a⁻¹ * 0 := congrArg (a⁻¹ * ·) h
    rw [← mul_assoc, inv_mul_cancel_k ha, one_mul, mul_zero] at h1
    exact h1

private theorem sumFin_congr {R : Type} [AddCommMonoid R] {m : Nat} {f g : Fin m → R}
    (h : ∀ j, f j = g j) : sumFin f = sumFin g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin]
    rw [h ⟨0, Nat.zero_lt_succ m⟩, ih (fun j => h j.succ)]

private theorem sumFin_zero {R : Type} [AddCommMonoid R] {m : Nat} :
    sumFin (fun _ : Fin m => (0 : R)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin, zero_add]
    exact ih

private theorem sumFin_add {R : Type} [AddCommMonoid R] {m : Nat} (f g : Fin m → R) :
    sumFin (fun j => f j + g j) = sumFin f + sumFin g := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun j => f j.succ) (fun j => g j.succ)]
    rw [add_assoc, add_assoc]
    congr 1
    rw [← add_assoc, add_comm (g ⟨0, Nat.zero_lt_succ m⟩), add_assoc]

private theorem sumFin_neg {R : Type} [CommRing R] {m : Nat} (f : Fin m → R) :
    sumFin (fun j => -f j) = -sumFin f := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun j => f j.succ), ← neg_add_eq]

private theorem sumFin_sub {R : Type} [CommRing R] {m : Nat} (f g : Fin m → R) :
    sumFin (fun j => f j - g j) = sumFin f - sumFin g := by
  have h1 : sumFin (fun j => f j - g j) = sumFin (fun j => f j + -g j) :=
    sumFin_congr (fun j => sub_eq_add_neg (f j) (g j))
  rw [h1, sumFin_add, sumFin_neg, ← sub_eq_add_neg]

private theorem sumFin_mul_left {R : Type} [CommRing R] {m : Nat} (c : R) (f : Fin m → R) :
    sumFin (fun j => c * f j) = c * sumFin f := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun j => f j.succ), mul_add]

private theorem sumFin_mul_right {R : Type} [CommRing R] {m : Nat} (f : Fin m → R) (c : R) :
    sumFin (fun j => f j * c) = sumFin f * c := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun j => f j.succ), add_mul]

private theorem sumFin_single_val {R : Type} [AddCommMonoid R] {m : Nat}
    (k : Fin m) (c : R) :
    sumFin (fun j : Fin m => if j = k then c else 0) = c := by
  induction m with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [sumFin]
    cases k using Fin.cases with
    | zero =>
      have h0 : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = 0 := rfl
      simp only [h0, ↓reduceIte]
      have hrest : sumFin (fun j : Fin m => if j.succ = 0 then c else 0) = 0 := by
        rw [sumFin_congr (g := fun _ => 0) (fun j => by simp [Fin.succ_ne_zero])]
        exact sumFin_zero
      rw [hrest, add_zero]
    | succ k' =>
      have hne : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ k'.succ := by
        intro h
        exact absurd (congrArg Fin.val h) (Nat.succ_ne_zero k'.val).symm
      simp only [hne, ↓reduceIte, zero_add]
      have hrest : sumFin (fun j : Fin m => if j.succ = k'.succ then c else 0) =
          sumFin (fun j : Fin m => if j = k' then c else 0) :=
        sumFin_congr (fun j => by
          by_cases hj : j = k'
          · subst hj; simp
          · have hjs : j.succ ≠ k'.succ := fun h => hj (Fin.succ_inj.mp h)
            simp [hj, hjs])
      rw [hrest]
      exact ih k'

private theorem sumFin_single_nat {R : Type} [AddCommMonoid R] {m : Nat}
    (k : Fin m) (c : R) :
    sumFin (fun j : Fin m => if j.val = k.val then c else 0) = c := by
  have h : (fun j : Fin m => if j.val = k.val then c else 0) =
      (fun j : Fin m => if j = k then c else 0) := by
    funext j
    by_cases hj : j = k
    · subst hj; simp
    · have hval : j.val ≠ k.val := fun hv => hj (Fin.ext hv)
      simp [hj, hval]
  rw [h]
  exact sumFin_single_val k c

private theorem sumFin_comm {R : Type} [AddCommMonoid R] {m n : Nat}
    (f : Fin m → Fin n → R) :
    sumFin (fun i => sumFin (fun j => f i j)) = sumFin (fun j => sumFin (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    exact sumFin_zero.symm
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i j => f i.succ j), ← sumFin_add]

private theorem sumFin_update {R : Type} [AddCommMonoid R] {m : Nat}
    (k : Fin m) (c : R) (f : Fin m → R) :
    f k + sumFin (fun j => if j = k then c else f j) = c + sumFin f := by
  induction m with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    cases k using Fin.cases with
    | zero =>
      simp only [sumFin]
      have h0 : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = 0 := rfl
      simp only [h0, ↓reduceIte]
      have hrest : sumFin (fun j : Fin m => if j.succ = 0 then c else f j.succ) =
          sumFin (fun j : Fin m => f j.succ) :=
        sumFin_congr (fun j => by simp [Fin.succ_ne_zero])
      rw [hrest, ← add_assoc, add_comm (f 0) c, add_assoc]
    | succ k' =>
      simp only [sumFin]
      have hne : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ k'.succ := by
        intro h
        exact absurd (congrArg Fin.val h) (Nat.succ_ne_zero k'.val).symm
      simp only [hne, ↓reduceIte]
      have hrest : sumFin (fun j : Fin m => if j.succ = k'.succ then c else f j.succ) =
          sumFin (fun j : Fin m => if j = k' then c else f j.succ) :=
        sumFin_congr (fun j => by
          by_cases hj : j = k'
          · subst hj; simp
          · have hjs : j.succ ≠ k'.succ := fun h => hj (Fin.succ_inj.mp h)
            simp [hj, hjs])
      rw [hrest]
      have hih := ih k' (fun j => f j.succ)
      rw [← add_assoc, add_comm (f k'.succ) (f ⟨0, Nat.zero_lt_succ m⟩), add_assoc, hih]
      rw [← add_assoc, add_comm (f ⟨0, Nat.zero_lt_succ m⟩) c, add_assoc]

private theorem sumFin_cast {R : Type} [AddCommMonoid R] {m n : Nat} (h : m = n) (f : Fin m → R) :
    sumFin f = sumFin (fun j : Fin n => f ⟨j.val, h ▸ j.isLt⟩) := by
  subst h
  rfl

/-! ### Section 2: Unified affine `(n - 2)`-plane builder for `3 ≤ n` -/

private def line3Point {R : Type} [CommRing R] (n : Nat) (a b c : R) : Fin n → R :=
  fun i => if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else 0

private def line3Mat {R : Type} [CommRing R] (n : Nat) (d0 d1 d2 : R) :
    Fin n → Fin (n - 2) → R :=
  fun i j =>
    if i.val = 0 then (if j.val = 0 then d0 else 0)
    else if i.val = 1 then (if j.val = 0 then d1 else 0)
    else if i.val = 2 then (if j.val = 0 then d2 else 0)
    else if j.val = i.val - 2 then 1 else 0

private def line3Plane {R : Type} [CommRing R] (n : Nat) (a b c d0 d1 d2 : R) :
    (Fin n → R) → Prop :=
  fun x => ∃ u : Fin (n - 2) → R, affineEval (line3Point n a b c) (line3Mat n d0 d1 d2) u = x

private theorem line3_eval_0 {R : Type} [CommRing R] {n : Nat} (hn : 3 ≤ n)
    (a b c d0 d1 d2 : R) (u : Fin (n - 2) → R) :
    affineEval (line3Point n a b c) (line3Mat n d0 d1 d2) u
      ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩ =
    a + d0 * u ⟨0, by omega⟩ := by
  have hpos : 0 < n - 2 := by omega
  simp only [affineEval, line3Point, line3Mat, ↓reduceIte]
  congr 1
  have h : (fun j : Fin (n - 2) => (if j.val = 0 then d0 else 0) * u j) =
      (fun j : Fin (n - 2) => if j.val = (⟨0, hpos⟩ : Fin (n - 2)).val then d0 * u ⟨0, hpos⟩ else 0) := by
    funext j
    by_cases hj : j.val = 0
    · have hjeq : j = ⟨0, hpos⟩ := Fin.ext hj
      rw [hjeq]; simp
    · simp [hj]
  rw [h]
  exact sumFin_single_nat ⟨0, hpos⟩ (d0 * u ⟨0, hpos⟩)

private theorem line3_eval_1 {R : Type} [CommRing R] {n : Nat} (hn : 3 ≤ n)
    (a b c d0 d1 d2 : R) (u : Fin (n - 2) → R) :
    affineEval (line3Point n a b c) (line3Mat n d0 d1 d2) u
      ⟨1, Nat.lt_of_lt_of_le (by decide) hn⟩ =
    b + d1 * u ⟨0, by omega⟩ := by
  have hpos : 0 < n - 2 := by omega
  simp only [affineEval, line3Point, line3Mat]
  change b + sumFin (fun j : Fin (n - 2) => (if j.val = 0 then d1 else 0) * u j) =
    b + d1 * u ⟨0, hpos⟩
  congr 1
  have h : (fun j : Fin (n - 2) => (if j.val = 0 then d1 else 0) * u j) =
      (fun j : Fin (n - 2) => if j.val = (⟨0, hpos⟩ : Fin (n - 2)).val then d1 * u ⟨0, hpos⟩ else 0) := by
    funext j
    by_cases hj : j.val = 0
    · have hjeq : j = ⟨0, hpos⟩ := Fin.ext hj
      rw [hjeq]; simp
    · simp [hj]
  rw [h]
  exact sumFin_single_nat ⟨0, hpos⟩ (d1 * u ⟨0, hpos⟩)

private theorem line3_eval_2 {R : Type} [CommRing R] {n : Nat} (hn : 3 ≤ n)
    (a b c d0 d1 d2 : R) (u : Fin (n - 2) → R) :
    affineEval (line3Point n a b c) (line3Mat n d0 d1 d2) u
      ⟨2, Nat.lt_of_lt_of_le (by decide) hn⟩ =
    c + d2 * u ⟨0, by omega⟩ := by
  have hpos : 0 < n - 2 := by omega
  simp only [affineEval, line3Point, line3Mat]
  change c + sumFin (fun j : Fin (n - 2) => (if j.val = 0 then d2 else 0) * u j) =
    c + d2 * u ⟨0, hpos⟩
  congr 1
  have h : (fun j : Fin (n - 2) => (if j.val = 0 then d2 else 0) * u j) =
      (fun j : Fin (n - 2) => if j.val = (⟨0, hpos⟩ : Fin (n - 2)).val then d2 * u ⟨0, hpos⟩ else 0) := by
    funext j
    by_cases hj : j.val = 0
    · have hjeq : j = ⟨0, hpos⟩ := Fin.ext hj
      rw [hjeq]; simp
    · simp [hj]
  rw [h]
  exact sumFin_single_nat ⟨0, hpos⟩ (d2 * u ⟨0, hpos⟩)

private theorem line3_lin_0 {R : Type} [CommRing R] {n : Nat} (hn : 3 ≤ n)
    (d0 d1 d2 : R) (u : Fin (n - 2) → R) :
    sumFin (fun j => line3Mat n d0 d1 d2 ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩ j * u j) =
    d0 * u ⟨0, by omega⟩ := by
  have h := line3_eval_0 hn 0 0 0 d0 d1 d2 u
  simp only [affineEval, line3Point, ↓reduceIte, zero_add] at h
  exact h

private theorem line3_lin_1 {R : Type} [CommRing R] {n : Nat} (hn : 3 ≤ n)
    (d0 d1 d2 : R) (u : Fin (n - 2) → R) :
    sumFin (fun j => line3Mat n d0 d1 d2 ⟨1, Nat.lt_of_lt_of_le (by decide) hn⟩ j * u j) =
    d1 * u ⟨0, by omega⟩ := by
  have h := line3_eval_1 hn 0 0 0 d0 d1 d2 u
  have hp : line3Point n (0 : R) 0 0 ⟨1, Nat.lt_of_lt_of_le (by decide) hn⟩ = 0 := by
    simp [line3Point]
  simp only [affineEval, hp, zero_add] at h
  exact h

private theorem line3_lin_2 {R : Type} [CommRing R] {n : Nat} (hn : 3 ≤ n)
    (d0 d1 d2 : R) (u : Fin (n - 2) → R) :
    sumFin (fun j => line3Mat n d0 d1 d2 ⟨2, Nat.lt_of_lt_of_le (by decide) hn⟩ j * u j) =
    d2 * u ⟨0, by omega⟩ := by
  have h := line3_eval_2 hn 0 0 0 d0 d1 d2 u
  have hp : line3Point n (0 : R) 0 0 ⟨2, Nat.lt_of_lt_of_le (by decide) hn⟩ = 0 := by
    simp [line3Point]
  simp only [affineEval, hp, zero_add] at h
  exact h

private theorem line3_lin_ge3 {R : Type} [CommRing R] {n : Nat}
    (d0 d1 d2 : R) (u : Fin (n - 2) → R) (j0 : Fin (n - 2)) (hj0 : 1 ≤ j0.val) :
    sumFin (fun j => line3Mat n d0 d1 d2 ⟨j0.val + 2, by omega⟩ j * u j) = u j0 := by
  have h0 : j0.val + 2 ≠ 0 := by omega
  have h1 : j0.val + 2 ≠ 1 := by omega
  have h2 : j0.val + 2 ≠ 2 := by omega
  have hsub : j0.val + 2 - 2 = j0.val := by omega
  have hf : (fun j : Fin (n - 2) => line3Mat n d0 d1 d2 ⟨j0.val + 2, by omega⟩ j * u j) =
      (fun j : Fin (n - 2) => if j.val = j0.val then u j0 else 0) := by
    funext j
    simp only [line3Mat, h0, h1, h2, hsub, ↓reduceIte]
    by_cases hj : j.val = j0.val
    · have hjeq : j = j0 := Fin.ext hj
      rw [hjeq]; simp
    · simp [hj]
  rw [hf]
  exact sumFin_single_nat j0 (u j0)

private theorem isAffineCodim2Plane_line3 {R : Type} [CommRing R] {n : Nat} (hn : 3 ≤ n)
    (a b c d0 d1 d2 : R)
    (hdir : ∀ t : R, t * d0 = 0 → t * d1 = 0 → t * d2 = 0 → t = 0) :
    IsAffineCodim2Plane R n (line3Plane n a b c d0 d1 d2) := by
  have hpos : 0 < n - 2 := by omega
  refine ⟨line3Point n a b c, line3Mat n d0 d1 d2, ?_, fun _ => Iff.rfl⟩
  intro u v huv
  funext j
  by_cases hj : j.val = 0
  · have hjeq : j = ⟨0, hpos⟩ := Fin.ext hj
    rw [hjeq]
    have h0 := huv ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩
    have h1 := huv ⟨1, Nat.lt_of_lt_of_le (by decide) hn⟩
    have h2 := huv ⟨2, Nat.lt_of_lt_of_le (by decide) hn⟩
    rw [line3_lin_0 hn, line3_lin_0 hn] at h0
    rw [line3_lin_1 hn, line3_lin_1 hn] at h1
    rw [line3_lin_2 hn, line3_lin_2 hn] at h2
    have hdiff : u ⟨0, hpos⟩ - v ⟨0, hpos⟩ = 0 := by
      apply hdir
      · rw [sub_mul, mul_comm (u _), mul_comm (v _), h0, sub_self]
      · rw [sub_mul, mul_comm (u _), mul_comm (v _), h1, sub_self]
      · rw [sub_mul, mul_comm (u _), mul_comm (v _), h2, sub_self]
    exact sub_eq_zero_mp hdiff
  · have hj1 : 1 ≤ j.val := by omega
    have h := huv ⟨j.val + 2, by omega⟩
    rw [line3_lin_ge3 d0 d1 d2 u j hj1, line3_lin_ge3 d0 d1 d2 v j hj1] at h
    exact h

private theorem line3_coord_eq {R : Type} [CommRing R] {n : Nat} (hn : 3 ≤ n)
    {a b c d0 d1 d2 a' b' c' d0' d1' d2' : R}
    (heq : line3Plane n a b c d0 d1 d2 = line3Plane n a' b' c' d0' d1' d2')
    (t : R) :
    ∃ t' : R,
      a + d0 * t = a' + d0' * t' ∧
      b + d1 * t = b' + d1' * t' ∧
      c + d2 * t = c' + d2' * t' := by
  have hmem : line3Plane n a' b' c' d0' d1' d2'
      (affineEval (line3Point n a b c) (line3Mat n d0 d1 d2) (fun _ => t)) := by
    rw [← heq]
    exact ⟨fun _ => t, rfl⟩
  rcases hmem with ⟨u', hu'⟩
  refine ⟨u' ⟨0, by omega⟩, ?_, ?_, ?_⟩
  · have h0 := congrFun hu' ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩
    rw [line3_eval_0 hn, line3_eval_0 hn] at h0
    exact h0.symm
  · have h1 := congrFun hu' ⟨1, Nat.lt_of_lt_of_le (by decide) hn⟩
    rw [line3_eval_1 hn, line3_eval_1 hn] at h1
    exact h1.symm
  · have h2 := congrFun hu' ⟨2, Nat.lt_of_lt_of_le (by decide) hn⟩
    rw [line3_eval_2 hn, line3_eval_2 hn] at h2
    exact h2.symm

/-! ### Section 3: Part 1 — Linear-factor obstruction -/

private theorem part1_linear_factor :
    ∀ (R : Type) [CommRing R] (n : Nat) (hn : 3 ≤ n) (c0 : R)
      (f g : (Fin n → R) → R),
      (∀ x, f x = (x ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩ - c0) * g x) →
      ∃ P : R → (Fin n → R) → Prop,
        (∀ t, IsAffineCodim2Plane R n (P t)) ∧
        (∀ t, LiesOnHypersurface f (P t)) ∧
        (∀ t1 t2, P t1 = P t2 → t1 = t2) := by
  intro R _ n hn c0 f g hfg
  refine ⟨fun t => line3Plane n c0 t 0 0 0 1, ?_, ?_, ?_⟩
  · intro t
    exact isAffineCodim2Plane_line3 hn c0 t 0 0 0 1 (fun s _ _ h2 => by simpa using h2)
  · intro t x hx
    rcases hx with ⟨u, rfl⟩
    rw [hfg, line3_eval_0 hn]
    simp
  · intro t1 t2 heq
    rcases line3_coord_eq hn heq 0 with ⟨_, _, h1, _⟩
    simpa using h1

/-! ### Section 4: Part 2 — Fermat hypersurface `3 * d^2` planes -/

private theorem pow_mul_comm {R : Type} [CommRing R] (x y : R) (k : Nat) :
    (x * y) ^ k = x ^ k * y ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, pow_succ, ih]
    ac_rfl

private def fermatPlane {R : Type} [CommRing R] (n d : Nat)
    (α β : Fin d → R) (idx : Fin 3 × Fin d × Fin d) : (Fin n → R) → Prop :=
  match idx.1.val with
  | 0 => line3Plane n (α idx.2.1) 0 0 0 1 (β idx.2.2)
  | 1 => line3Plane n 0 (α idx.2.1) 0 1 0 (β idx.2.2)
  | _ => line3Plane n 0 0 (α idx.2.1) 1 (β idx.2.2) 0

private theorem fermatPlane_isPlane {R : Type} [CommRing R] {n d : Nat} (hn : 3 ≤ n)
    (α β : Fin d → R) (idx : Fin 3 × Fin d × Fin d) :
    IsAffineCodim2Plane R n (fermatPlane n d α β idx) := by
  rcases idx with ⟨⟨f, hf⟩, i, j⟩
  match f, hf with
  | 0, _ => exact isAffineCodim2Plane_line3 hn (α i) 0 0 0 1 (β j) (fun t _ h1 _ => by simpa using h1)
  | 1, _ => exact isAffineCodim2Plane_line3 hn 0 (α i) 0 1 0 (β j) (fun t h0 _ _ => by simpa using h0)
  | 2, _ => exact isAffineCodim2Plane_line3 hn 0 0 (α i) 1 (β j) 0 (fun t h0 _ _ => by simpa using h0)

private theorem fermatPlane_liesOn {R : Type} [CommRing R] {n d : Nat} (hn : 3 ≤ n)
    (α β : Fin d → R) (hαd : ∀ i, (α i) ^ d = 1) (hβd : ∀ j, (β j) ^ d = -1)
    (idx : Fin 3 × Fin d × Fin d) :
    LiesOnHypersurface (fermatPoly n d hn) (fermatPlane n d α β idx) := by
  rcases idx with ⟨⟨f, hf⟩, i, j⟩
  intro x hx
  match f, hf with
  | 0, _ =>
    rcases hx with ⟨u, rfl⟩
    simp only [fermatPoly, line3_eval_0 hn, line3_eval_1 hn, line3_eval_2 hn,
      zero_mul, add_zero, zero_add, one_mul]
    rw [hαd i, pow_mul_comm, hβd j, neg_one_mul_eq]
    rw [add_assoc, add_neg_cancel, add_zero, sub_self]
  | 1, _ =>
    rcases hx with ⟨u, rfl⟩
    simp only [fermatPoly, line3_eval_0 hn, line3_eval_1 hn, line3_eval_2 hn,
      zero_mul, add_zero, zero_add, one_mul]
    rw [hαd i, pow_mul_comm, hβd j, neg_one_mul_eq]
    rw [add_assoc, add_comm (1 : R), ← add_assoc, add_neg_cancel, zero_add, sub_self]
  | 2, _ =>
    rcases hx with ⟨u, rfl⟩
    simp only [fermatPoly, line3_eval_0 hn, line3_eval_1 hn, line3_eval_2 hn,
      zero_mul, add_zero, zero_add, one_mul]
    rw [hαd i, pow_mul_comm, hβd j, neg_one_mul_eq]
    rw [add_neg_cancel, zero_add, sub_self]

private theorem fermatPlane_inj {R : Type} [CommRing R] (h01 : (1 : R) ≠ 0)
    {n d : Nat} (hn : 3 ≤ n) (hd : 2 ≤ d)
    (α β : Fin d → R)
    (hαinj : ∀ i j, α i = α j → i = j)
    (hβinj : ∀ i j, β i = β j → i = j)
    (hβd : ∀ j, (β j) ^ d = -1) :
    ∀ idx1 idx2 : Fin 3 × Fin d × Fin d,
      fermatPlane n d α β idx1 = fermatPlane n d α β idx2 → idx1 = idx2 := by
  have hβne0 : ∀ j, β j ≠ 0 := by
    intro j h0
    have hpow : (β j) ^ d = 0 := by
      rw [h0]
      cases d with
      | zero => omega
      | succ d' => simp [pow_succ]
    rw [hβd j] at hpow
    exact h01 (by simpa using congrArg Neg.neg hpow)
  intro ⟨⟨f1, hf1⟩, i1, j1⟩ ⟨⟨f2, hf2⟩, i2, j2⟩ heq
  match f1, hf1, f2, hf2 with
  | 0, _, 0, _ =>
    rcases line3_coord_eq hn heq 0 with ⟨_, h0, _, _⟩
    rcases line3_coord_eq hn heq 1 with ⟨t1, _, h1, h2⟩
    simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one] at h0 h1 h2
    have hi : i1 = i2 := hαinj i1 i2 h0
    have ht1 : t1 = 1 := h1.symm
    subst ht1
    have hj : j1 = j2 := hβinj j1 j2 (by simpa using h2)
    subst hi; subst hj; rfl
  | 0, _, 1, _ =>
    rcases line3_coord_eq hn heq.symm 0 with ⟨_, h0a, _, _⟩
    rcases line3_coord_eq hn heq.symm 1 with ⟨_, h0b, _, _⟩
    simp only [zero_mul, mul_zero, add_zero, zero_add, mul_one] at h0a h0b
    exact absurd (h0b.trans h0a.symm) h01
  | 0, _, 2, _ =>
    rcases line3_coord_eq hn heq.symm 0 with ⟨_, h0a, _, _⟩
    rcases line3_coord_eq hn heq.symm 1 with ⟨_, h0b, _, _⟩
    simp only [zero_mul, mul_zero, add_zero, zero_add, mul_one] at h0a h0b
    exact absurd (h0b.trans h0a.symm) h01
  | 1, _, 0, _ =>
    rcases line3_coord_eq hn heq 0 with ⟨_, h0a, _, _⟩
    rcases line3_coord_eq hn heq 1 with ⟨_, h0b, _, _⟩
    simp only [zero_mul, mul_zero, add_zero, zero_add, mul_one] at h0a h0b
    exact absurd (h0b.trans h0a.symm) h01
  | 1, _, 1, _ =>
    rcases line3_coord_eq hn heq 0 with ⟨_, _, h1, _⟩
    rcases line3_coord_eq hn heq 1 with ⟨t1, h0, _, h2⟩
    simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one] at h0 h1 h2
    have hi : i1 = i2 := hαinj i1 i2 h1
    have ht1 : t1 = 1 := h0.symm
    subst ht1
    have hj : j1 = j2 := hβinj j1 j2 (by simpa using h2)
    subst hi; subst hj; rfl
  | 1, _, 2, _ =>
    rcases line3_coord_eq hn heq.symm 0 with ⟨_, _, h1a, _⟩
    rcases line3_coord_eq hn heq.symm 1 with ⟨_, _, h1b, _⟩
    simp only [zero_mul, mul_zero, add_zero, zero_add, mul_one] at h1a h1b
    exact absurd (h1b.trans h1a.symm) (hβne0 j2)
  | 2, _, 0, _ =>
    rcases line3_coord_eq hn heq 0 with ⟨_, h0a, _, _⟩
    rcases line3_coord_eq hn heq 1 with ⟨_, h0b, _, _⟩
    simp only [zero_mul, mul_zero, add_zero, zero_add, mul_one] at h0a h0b
    exact absurd (h0b.trans h0a.symm) h01
  | 2, _, 1, _ =>
    rcases line3_coord_eq hn heq 0 with ⟨_, _, h1a, _⟩
    rcases line3_coord_eq hn heq 1 with ⟨_, _, h1b, _⟩
    simp only [zero_mul, mul_zero, add_zero, zero_add, mul_one] at h1a h1b
    exact absurd (h1b.trans h1a.symm) (hβne0 j1)
  | 2, _, 2, _ =>
    rcases line3_coord_eq hn heq 0 with ⟨_, _, _, h2⟩
    rcases line3_coord_eq hn heq 1 with ⟨t1, h0, h1, _⟩
    simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one] at h0 h1 h2
    have hi : i1 = i2 := hαinj i1 i2 h2
    have ht1 : t1 = 1 := h0.symm
    subst ht1
    have hj : j1 = j2 := hβinj j1 j2 (by simpa using h1)
    subst hi; subst hj; rfl

private theorem part2_fermat_3d2 :
    ∀ (R : Type) [CommRing R] (_h01 : (1 : R) ≠ 0) (n d : Nat) (hn : 3 ≤ n) (_hd : 2 ≤ d)
      (α β : Fin d → R),
      (∀ i j, α i = α j → i = j) →
      (∀ i j, β i = β j → i = j) →
      (∀ i, (α i) ^ d = 1) →
      (∀ j, (β j) ^ d = -1) →
      ∃ P : Fin 3 × Fin d × Fin d → (Fin n → R) → Prop,
        (∀ idx, IsAffineCodim2Plane R n (P idx)) ∧
        (∀ idx, LiesOnHypersurface (fermatPoly n d hn) (P idx)) ∧
        (∀ idx1 idx2, P idx1 = P idx2 → idx1 = idx2) := by
  intro R _ h01 n d hn hd α β hαinj hβinj hαd hβd
  exact ⟨fermatPlane n d α β, fermatPlane_isPlane hn α β,
    fermatPlane_liesOn hn α β hαd hβd, fermatPlane_inj h01 hn hd α β hαinj hβinj hβd⟩

/-! ### Section 5: Part 3a — General positive-characteristic Frobenius isotropy -/

private theorem frob_expand_succ {R : Type} [CommRing R] (q : Nat)
    (hfrob : ∀ u v : R, (u + v) ^ q = u ^ q + v ^ q) (a u t : R) :
    (a + u * t) ^ (q + 1) =
    a ^ (q + 1) + t * (a ^ q * u) + t ^ q * (a * u ^ q) + t ^ (q + 1) * u ^ (q + 1) := by
  rw [pow_succ, hfrob, pow_mul_comm]
  rw [mul_add, add_mul, add_mul]
  have h1 : a ^ q * a = a ^ (q + 1) := (pow_succ a q).symm
  have h2 : a ^ q * (u * t) = t * (a ^ q * u) := by ac_rfl
  have h3 : u ^ q * t ^ q * a = t ^ q * (a * u ^ q) := by ac_rfl
  have h4 : u ^ q * t ^ q * (u * t) = t ^ (q + 1) * u ^ (q + 1) := by
    rw [pow_succ t q, pow_succ u q]
    ac_rfl
  rw [h1, h2, h3, h4]
  ac_rfl

private theorem part3a_hermitian_isotropy :
    ∀ (R : Type) [CommRing R] (n q : Nat) (hn : 3 ≤ n)
      (_hfrob : ∀ u v : R, (u + v) ^ q = u ^ q + v ^ q)
      (a b c u v w : R),
      a ^ (q + 1) + b ^ (q + 1) + c ^ (q + 1) = 1 →
      u ^ (q + 1) + v ^ (q + 1) + w ^ (q + 1) = 0 →
      a ^ q * u + b ^ q * v + c ^ q * w = 0 →
      a * u ^ q + b * v ^ q + c * w ^ q = 0 →
      (∀ t : R, t * u = 0 → t * v = 0 → t * w = 0 → t = 0) →
      ∃ P : (Fin n → R) → Prop,
        IsAffineCodim2Plane R n P ∧
        LiesOnHypersurface (fermatPoly n (q + 1) hn) P ∧
        P (fun i => if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else 0) := by
  intro R _ n q hn hfrob a b c u v w hbase hdir0 hcross1 hcross2 hnondeg
  refine ⟨line3Plane n a b c u v w, isAffineCodim2Plane_line3 hn a b c u v w hnondeg, ?_, ?_⟩
  · intro x hx
    rcases hx with ⟨z, rfl⟩
    simp only [fermatPoly, line3_eval_0 hn, line3_eval_1 hn, line3_eval_2 hn]
    let t := z ⟨0, by omega⟩
    rw [frob_expand_succ q hfrob a u t, frob_expand_succ q hfrob b v t, frob_expand_succ q hfrob c w t]
    have hsum :
        (a ^ (q + 1) + t * (a ^ q * u) + t ^ q * (a * u ^ q) + t ^ (q + 1) * u ^ (q + 1)) +
        (b ^ (q + 1) + t * (b ^ q * v) + t ^ q * (b * v ^ q) + t ^ (q + 1) * v ^ (q + 1)) +
        (c ^ (q + 1) + t * (c ^ q * w) + t ^ q * (c * w ^ q) + t ^ (q + 1) * w ^ (q + 1)) =
        (a ^ (q + 1) + b ^ (q + 1) + c ^ (q + 1)) +
        t * (a ^ q * u + b ^ q * v + c ^ q * w) +
        t ^ q * (a * u ^ q + b * v ^ q + c * w ^ q) +
        t ^ (q + 1) * (u ^ (q + 1) + v ^ (q + 1) + w ^ (q + 1)) := by
      simp only [mul_add]
      ac_rfl
    rw [hsum, hbase, hcross1, hcross2, hdir0]
    simp
  · refine ⟨fun _ => 0, ?_⟩
    funext i
    simp only [affineEval, line3Point]
    have hz : sumFin (fun j : Fin (n - 2) => line3Mat n u v w i j * 0) = 0 := by
      rw [sumFin_congr (g := fun _ => 0) (fun j => mul_zero _)]
      exact sumFin_zero
    rw [hz, add_zero]

/-! ### Section 6: Part 3b — Characteristic-3 quartic `112` distinct `(n - 2)`-planes -/

private def root1 {R : Type} [CommRing R] (i : R) : Fin 4 → R
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => -1
  | ⟨2, _⟩ => i
  | ⟨3, _⟩ => -i

private def rootNeg1 {R : Type} [CommRing R] (i : R) : Fin 4 → R
  | ⟨0, _⟩ => 1 + i
  | ⟨1, _⟩ => 1 - i
  | ⟨2, _⟩ => -1 + i
  | ⟨3, _⟩ => -1 - i

private theorem char3_two_eq_neg_one {R : Type} [CommRing R] (h3 : (3 : R) = 0) :
    (2 : R) = -1 := by
  have h : (2 : R) + 1 = 0 := by
    rw [← three_eq_two_add_one, h3]
  exact eq_neg_of_add_eq_zero_left h

private theorem char3_one_add_one_add_one {R : Type} [CommRing R] (h3 : (3 : R) = 0) :
    (1 : R) + 1 + 1 = 0 := by
  rw [← two_eq_one_add_one, ← three_eq_two_add_one, h3]

private theorem char3_frob3 {R : Type} [CommRing R] (h3 : (3 : R) = 0) (x y : R) :
    (x + y) ^ 3 = x ^ 3 + y ^ 3 := by
  have h3x : ∀ z : R, z + z + z = 0 := by
    intro z
    have h1 : z + z + z = ((1 : R) + 1 + 1) * z := by
      rw [add_mul, add_mul, one_mul]
    rw [h1, char3_one_add_one_add_one h3, zero_mul]
  have hexp : (x + y) ^ 3 = x ^ 3 + (x ^ 2 * y + x ^ 2 * y + x ^ 2 * y) +
      (x * y ^ 2 + x * y ^ 2 + x * y ^ 2) + y ^ 3 := by
    have hsq : (x + y) ^ 2 = x ^ 2 + (x * y + x * y) + y ^ 2 := by
      simp only [pow_succ, pow_zero, one_mul, mul_add, add_mul]
      rw [mul_comm y x, add_assoc (x * x), ← add_assoc (x * y), ← add_assoc (x * x)]
    rw [pow_succ, hsq, mul_add, add_mul, add_mul, add_mul, add_mul, add_mul, add_mul]
    have hx3 : x ^ 2 * x = x ^ 3 := (pow_succ x 2).symm
    have hy3 : y ^ 2 * y = y ^ 3 := (pow_succ y 2).symm
    have hx2y : x * y * x = x ^ 2 * y := by
      rw [pow_succ, pow_succ, pow_zero, one_mul]; ac_rfl
    have hxy2 : x * y * y = x * y ^ 2 := by
      rw [pow_succ, pow_succ, pow_zero, one_mul]; ac_rfl
    have hy2x : y ^ 2 * x = x * y ^ 2 := mul_comm (y ^ 2) x
    rw [hx3, hy3, hx2y, hxy2, hy2x]
    ac_rfl
  rw [hexp, h3x (x ^ 2 * y), h3x (x * y ^ 2), add_zero, add_zero]

private theorem char3_neg_one_ne_one {R : Type} [CommRing R] (h3 : (3 : R) = 0)
    (h01 : (1 : R) ≠ 0) : (-1 : R) ≠ 1 := by
  intro h
  have h20 : (2 : R) = 0 := by
    have h1 : (1 : R) + 1 = 1 + -1 := congrArg (1 + ·) h.symm
    rw [add_neg_cancel] at h1
    rw [two_eq_one_add_one, h1]
  rw [char3_two_eq_neg_one h3] at h20
  exact h01 (by simpa using congrArg Neg.neg h20)

private theorem char3_i_ne_one {R : Type} [CommRing R] (h3 : (3 : R) = 0)
    (h01 : (1 : R) ≠ 0) (i : R) (hi : i ^ 2 = -1) : i ≠ 1 := by
  intro h
  have hsq : i ^ 2 = 1 := by rw [h]; simp
  rw [hi] at hsq
  exact char3_neg_one_ne_one h3 h01 hsq

private theorem char3_i_ne_neg_one {R : Type} [CommRing R] (h3 : (3 : R) = 0)
    (h01 : (1 : R) ≠ 0) (i : R) (hi : i ^ 2 = -1) : i ≠ -1 := by
  intro h
  have hsq : i ^ 2 = 1 := by rw [h]; simp [pow_succ]
  rw [hi] at hsq
  exact char3_neg_one_ne_one h3 h01 hsq

private theorem char3_i_ne_neg_i {R : Type} [CommRing R] (h3 : (3 : R) = 0)
    (h01 : (1 : R) ≠ 0) (i : R) (hi : i ^ 2 = -1) : i ≠ -i := by
  intro h
  have h2i : (2 : R) * i = 0 := by
    have h1 : i + i = i + -i := congrArg (i + ·) h
    rw [add_neg_cancel] at h1
    rw [two_eq_one_add_one, add_mul, one_mul, h1]
  rw [char3_two_eq_neg_one h3, neg_one_mul_eq] at h2i
  have hi0 : i = 0 := by simpa using congrArg Neg.neg h2i
  rw [hi0] at hi
  simp only [pow_succ, pow_zero, mul_zero] at hi
  exact h01 (by simpa using congrArg Neg.neg hi.symm)

private theorem root1_inj {R : Type} [CommRing R] (h3 : (3 : R) = 0)
    (h01 : (1 : R) ≠ 0) (i : R) (hi : i ^ 2 = -1) :
    ∀ a b : Fin 4, root1 i a = root1 i b → a = b := by
  have h1n1 := char3_neg_one_ne_one h3 h01
  have hi1 := char3_i_ne_one h3 h01 i hi
  have hin1 := char3_i_ne_neg_one h3 h01 i hi
  have hini := char3_i_ne_neg_i h3 h01 i hi
  intro ⟨a, ha⟩ ⟨b, hb⟩ hab
  match a, ha, b, hb with
  | 0, _, 0, _ => rfl
  | 0, _, 1, _ => exact absurd hab.symm h1n1
  | 0, _, 2, _ => exact absurd hab.symm hi1
  | 0, _, 3, _ => exact absurd (by simpa [root1] using congrArg Neg.neg hab.symm) hin1
  | 1, _, 0, _ => exact absurd hab h1n1
  | 1, _, 1, _ => rfl
  | 1, _, 2, _ => exact absurd hab.symm hin1
  | 1, _, 3, _ => exact absurd (by simpa [root1] using congrArg Neg.neg hab.symm) hi1
  | 2, _, 0, _ => exact absurd hab hi1
  | 2, _, 1, _ => exact absurd hab hin1
  | 2, _, 2, _ => rfl
  | 2, _, 3, _ => exact absurd hab hini
  | 3, _, 0, _ => exact absurd (by simpa [root1] using congrArg Neg.neg hab) hin1
  | 3, _, 1, _ => exact absurd (by simpa [root1] using congrArg Neg.neg hab) hi1
  | 3, _, 2, _ => exact absurd hab.symm hini
  | 3, _, 3, _ => rfl

private theorem rootNeg1_inj {R : Type} [CommRing R] (h3 : (3 : R) = 0)
    (h01 : (1 : R) ≠ 0) (i : R) (hi : i ^ 2 = -1) :
    ∀ a b : Fin 4, rootNeg1 i a = rootNeg1 i b → a = b := by
  have h1n1 := char3_neg_one_ne_one h3 h01
  have hi1 := char3_i_ne_one h3 h01 i hi
  have hin1 := char3_i_ne_neg_one h3 h01 i hi
  have hini := char3_i_ne_neg_i h3 h01 i hi
  have h2cancel : ∀ x y : R, x + x = y + y → x = y := by
    intro x y h
    have hmul : (2 : R) * x = (2 : R) * y := by
      rw [two_eq_one_add_one, add_mul, one_mul, add_mul, one_mul]
      exact h
    rw [char3_two_eq_neg_one h3, neg_one_mul_eq, neg_one_mul_eq] at hmul
    simpa using congrArg Neg.neg hmul
  have h1i_ne_neg : (1 : R) + i ≠ -1 - i := by
    intro hab
    have hsum : (1 + i) + (1 + i) = 0 + 0 := by
      rw [add_zero]
      have hsub : (1 + i) - (-1 - i) = 0 := sub_eq_zero_mpr hab
      have heq : (1 + i) - (-1 - i) = (1 + i) + (1 + i) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, neg_add_eq, neg_neg, neg_neg]
      rw [← heq, hsub]
    have h1i : 1 + i = 0 := h2cancel (1 + i) 0 hsum
    exact hin1 (eq_neg_of_add_eq_zero_r h1i)
  have h1mi_ne_n1pi : (1 : R) - i ≠ -1 + i := by
    intro hab
    have hsum : (1 : R) + 1 = i + i := by
      have h1 : (1 - i) + (1 + i) = (-1 + i) + (1 + i) := congrArg (· + (1 + i)) hab
      have hl : (1 - i) + (1 + i) = (1 : R) + 1 := by
        calc (1 - i) + (1 + i) = (1 + -i) + (1 + i) := by rw [sub_eq_add_neg]
          _ = (1 + 1) + (-i + i) := by ac_rfl
          _ = 1 + 1 := by rw [neg_add_cancel, add_zero]
      have hr : (-1 + i) + (1 + i) = i + i := by
        calc (-1 + i) + (1 + i) = (-1 + 1) + (i + i) := by ac_rfl
          _ = i + i := by rw [neg_add_cancel, zero_add]
      rw [hl, hr] at h1
      exact h1
    exact hi1 (h2cancel 1 i hsum).symm
  intro ⟨a, ha⟩ ⟨b, hb⟩ hab
  match a, ha, b, hb with
  | 0, _, 0, _ => rfl
  | 0, _, 1, _ => exact absurd (add_left_cancel (by rw [← sub_eq_add_neg]; exact hab)) hini
  | 0, _, 2, _ => exact absurd (add_right_cancel hab).symm h1n1
  | 0, _, 3, _ => exact absurd hab h1i_ne_neg
  | 1, _, 0, _ => exact absurd (add_left_cancel (by rw [← sub_eq_add_neg]; exact hab.symm)) hini
  | 1, _, 1, _ => rfl
  | 1, _, 2, _ => exact absurd hab h1mi_ne_n1pi
  | 1, _, 3, _ => exact absurd (add_right_cancel (by simp only [rootNeg1, sub_eq_add_neg] at hab; exact hab)).symm h1n1
  | 2, _, 0, _ => exact absurd (add_right_cancel hab) h1n1
  | 2, _, 1, _ => exact absurd hab.symm h1mi_ne_n1pi
  | 2, _, 2, _ => rfl
  | 2, _, 3, _ => exact absurd (add_left_cancel (by simp only [rootNeg1, sub_eq_add_neg] at hab; exact hab)) hini
  | 3, _, 0, _ => exact absurd hab.symm h1i_ne_neg
  | 3, _, 1, _ => exact absurd (add_right_cancel (by simp only [rootNeg1, sub_eq_add_neg] at hab; exact hab)) h1n1
  | 3, _, 2, _ => exact absurd (add_left_cancel (by simp only [rootNeg1, sub_eq_add_neg] at hab; exact hab.symm)) hini
  | 3, _, 3, _ => rfl

private theorem root1_pow4 {R : Type} [CommRing R] (i : R) (hi : i ^ 2 = -1) :
    ∀ a : Fin 4, (root1 i a) ^ 4 = 1 := by
  have hi4 : i ^ 4 = 1 := by
    have h4 : i ^ 4 = i ^ 2 * i ^ 2 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    rw [h4, hi, neg_one_mul_eq, neg_neg]
  intro ⟨a, ha⟩
  match a, ha with
  | 0, _ => simp [root1]
  | 1, _ => simp [root1, pow_succ]
  | 2, _ => exact hi4
  | 3, _ =>
    have h : (-i) ^ 4 = i ^ 4 := by
      simp only [pow_succ, pow_zero, one_mul, neg_mul, mul_neg, neg_neg]
    exact h.trans hi4

private theorem rootNeg1_pow4 {R : Type} [CommRing R] (h3 : (3 : R) = 0)
    (i : R) (hi : i ^ 2 = -1) :
    ∀ a : Fin 4, (rootNeg1 i a) ^ 4 = -1 := by
  have h2 : (2 : R) = -1 := char3_two_eq_neg_one h3
  have hsq_pos : (1 + i) ^ 2 = -i := by
    have h1 : (1 + i) ^ 2 = 1 + (2 : R) * i + i ^ 2 := by
      rw [two_eq_one_add_one, add_mul, one_mul]
      simp only [pow_succ, pow_zero, one_mul, mul_one, mul_add, add_mul]
      ac_rfl
    rw [h1, h2, neg_one_mul_eq, hi, add_comm (1 : R) (-i), add_assoc, add_neg_cancel, add_zero]
  have hsq_neg : (1 - i) ^ 2 = i := by
    have h1 : (1 - i) ^ 2 = 1 - (2 : R) * i + i ^ 2 := by
      rw [two_eq_one_add_one, add_mul, one_mul, sub_eq_add_neg, sub_eq_add_neg]
      simp only [pow_succ, pow_zero, one_mul, mul_one, mul_add, add_mul, neg_add_eq, neg_mul, mul_neg, neg_neg]
      ac_rfl
    rw [h1, h2, neg_one_mul_eq, sub_neg_eq, hi, add_comm (1 : R) i, add_assoc, add_neg_cancel, add_zero]
  have hpow4_of_sq : ∀ x : R, x ^ 4 = (x ^ 2) ^ 2 := by
    intro x; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  intro ⟨a, ha⟩
  match a, ha with
  | 0, _ =>
    simp only [rootNeg1]
    rw [hpow4_of_sq, hsq_pos]
    have h : (-i) ^ 2 = i ^ 2 := by simp [pow_succ]
    rw [h, hi]
  | 1, _ =>
    simp only [rootNeg1]
    rw [hpow4_of_sq, hsq_neg, hi]
  | 2, _ =>
    simp only [rootNeg1]
    have heq : -1 + i = -(1 - i) := by rw [sub_eq_add_neg, neg_add_eq, neg_neg]
    rw [heq, hpow4_of_sq]
    have h : (-(1 - i)) ^ 2 = (1 - i) ^ 2 := by simp [pow_succ]
    rw [h, hsq_neg, hi]
  | 3, _ =>
    simp only [rootNeg1]
    have heq : -1 - i = -(1 + i) := by rw [sub_eq_add_neg, neg_add_eq]
    rw [heq, hpow4_of_sq]
    have h : (-(1 + i)) ^ 2 = (1 + i) ^ 2 := by
      simp only [pow_succ, pow_zero, one_mul, neg_mul, mul_neg, neg_neg]
    rw [h, hsq_pos]
    have h' : (-i) ^ 2 = i ^ 2 := by simp [pow_succ]
    rw [h', hi]

private def hermitianNonFermatPlane {R : Type} [CommRing R] (n : Nat) (i : R)
    (u1 u2 b : Fin 4) : (Fin n → R) → Prop :=
  let r1 := root1 i u1
  let r2 := root1 i u2
  let bv := rootNeg1 i b
  let cv := -(bv * r1 ^ 3 * r2)
  line3Plane n 0 bv cv 1 r1 r2

private theorem hermitianNonFermat_liesOn {R : Type} [CommRing R]
    (h3 : (3 : R) = 0) (i : R) (hi : i ^ 2 = -1) (n : Nat) (hn : 3 ≤ n)
    (u1 u2 b : Fin 4) :
    LiesOnHypersurface (fermatPoly n 4 hn) (hermitianNonFermatPlane n i u1 u2 b) := by
  let r1 := root1 i u1
  let r2 := root1 i u2
  let bv := rootNeg1 i b
  let cv := -(bv * r1 ^ 3 * r2)
  have hr1 : r1 ^ 4 = 1 := root1_pow4 i hi u1
  have hr2 : r2 ^ 4 = 1 := root1_pow4 i hi u2
  have hb4 : bv ^ 4 = -1 := rootNeg1_pow4 h3 i hi b
  have hfrob := char3_frob3 h3
  have hc4 : cv ^ 4 = -1 := by
    have hneg : cv ^ 4 = (bv * r1 ^ 3 * r2) ^ 4 := by
      simp only [cv, pow_succ, pow_zero, one_mul, neg_mul, mul_neg, neg_neg]
    rw [hneg, pow_mul_comm, pow_mul_comm, hb4, hr2, mul_one]
    have hr12 : (r1 ^ 3) ^ 4 = (r1 ^ 4) ^ 3 := by
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    rw [hr12, hr1]
    simp
  have hbase : (0 : R) ^ 4 + bv ^ 4 + cv ^ 4 = 1 := by
    have h04 : (0 : R) ^ 4 = 0 := by simp [pow_succ]
    rw [h04, zero_add, hb4, hc4]
    have h2 : (-1 : R) + (-1) = -(2 : R) := by
      rw [two_eq_one_add_one, neg_add_eq]
    rw [h2, char3_two_eq_neg_one h3, neg_neg]
  have hdir : (1 : R) ^ 4 + r1 ^ 4 + r2 ^ 4 = 0 := by
    simp only [one_pow, hr1, hr2]
    exact char3_one_add_one_add_one h3
  have hcross1 : (0 : R) ^ 3 * 1 + bv ^ 3 * r1 + cv ^ 3 * r2 = 0 := by
    have h03 : (0 : R) ^ 3 * 1 = 0 := by simp [pow_succ]
    rw [h03, zero_add]
    have hc3 : cv ^ 3 = -(bv ^ 3 * (r1 ^ 3) ^ 3 * r2 ^ 3) := by
      have h1 : cv ^ 3 = -((bv * r1 ^ 3 * r2) ^ 3) := by
        simp only [cv, pow_succ, pow_zero, one_mul, neg_mul, mul_neg, neg_neg]
      rw [h1, pow_mul_comm, pow_mul_comm]
    rw [hc3, neg_mul, mul_assoc (bv ^ 3 * (r1 ^ 3) ^ 3), ← pow_succ r2 3, hr2, mul_one]
    have hr19 : (r1 ^ 3) ^ 3 = r1 := by
      have h9 : (r1 ^ 3) ^ 3 = r1 ^ 4 * r1 ^ 4 * r1 := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      rw [h9, hr1, one_mul, one_mul]
    rw [hr19, add_neg_cancel]
  have hcross2 : (0 : R) * 1 ^ 3 + bv * r1 ^ 3 + cv * r2 ^ 3 = 0 := by
    rw [zero_mul, zero_add]
    simp only [cv, neg_mul]
    rw [mul_assoc (bv * r1 ^ 3) r2 (r2 ^ 3)]
    have hr24 : r2 * r2 ^ 3 = r2 ^ 4 := by
      rw [mul_comm, ← pow_succ]
    rw [hr24, hr2, mul_one, add_neg_cancel]
  intro x hx
  rcases hx with ⟨z, rfl⟩
  simp only [fermatPoly, line3_eval_0 hn, line3_eval_1 hn, line3_eval_2 hn]
  let t := z ⟨0, by omega⟩
  rw [frob_expand_succ 3 hfrob 0 1 t, frob_expand_succ 3 hfrob bv r1 t, frob_expand_succ 3 hfrob cv r2 t]
  have hsum :
      ((0 : R) ^ 4 + t * (0 ^ 3 * 1) + t ^ 3 * (0 * 1 ^ 3) + t ^ 4 * 1 ^ 4) +
      (bv ^ 4 + t * (bv ^ 3 * r1) + t ^ 3 * (bv * r1 ^ 3) + t ^ 4 * r1 ^ 4) +
      (cv ^ 4 + t * (cv ^ 3 * r2) + t ^ 3 * (cv * r2 ^ 3) + t ^ 4 * r2 ^ 4) =
      ((0 : R) ^ 4 + bv ^ 4 + cv ^ 4) +
      t * ((0 : R) ^ 3 * 1 + bv ^ 3 * r1 + cv ^ 3 * r2) +
      t ^ 3 * ((0 : R) * 1 ^ 3 + bv * r1 ^ 3 + cv * r2 ^ 3) +
      t ^ 4 * ((1 : R) ^ 4 + r1 ^ 4 + r2 ^ 4) := by
    simp only [mul_add]
    ac_rfl
  rw [hsum, hbase, hcross1, hcross2, hdir]
  simp

private def plane112 {R : Type} [CommRing R] (n : Nat) (i : R) (k : Fin 112) :
    (Fin n → R) → Prop :=
  if h : k.val < 48 then
    fermatPlane n 4 (root1 i) (rootNeg1 i)
      (⟨k.val / 16, by omega⟩, ⟨(k.val % 16) / 4, by omega⟩, ⟨k.val % 4, by omega⟩)
  else
    let m := k.val - 48
    hermitianNonFermatPlane n i
      ⟨m / 16, by omega⟩ ⟨(m % 16) / 4, by omega⟩ ⟨m % 4, by omega⟩

private theorem part3b_char3_112_and_ineq :
    ((∀ (R : Type) [CommRing R] (_h3 : (3 : R) = 0) (_h01 : (1 : R) ≠ 0) (i : R) (_hi : i ^ 2 = -1)
      (n : Nat) (hn : 3 ≤ n),
      ∃ P : Fin 112 → (Fin n → R) → Prop,
        (∀ k, IsAffineCodim2Plane R n (P k)) ∧
        (∀ k, LiesOnHypersurface (fermatPoly n 4 hn) (P k)) ∧
        (∀ k1 k2, P k1 = P k2 → k1 = k2)) ∧
      (∀ q : Nat, 3 ≤ q → 3 * (q + 1) ^ 2 < (q ^ 3 + 1) * (q + 1))) := by
  constructor
  · intro R _ h3 h01 i hi n hn
    have hαinj := root1_inj h3 h01 i hi
    have hβinj := rootNeg1_inj h3 h01 i hi
    have hα4 := root1_pow4 i hi
    have hβ4 := rootNeg1_pow4 h3 i hi
    have hr1ne0 : ∀ u : Fin 4, root1 i u ≠ 0 := by
      intro u h0
      have hp := hα4 u
      rw [h0] at hp
      simp only [pow_succ, pow_zero, mul_zero] at hp
      exact h01 hp.symm
    have hferm_disj : ∀ (idx : Fin 3 × Fin 4 × Fin 4) (u1 u2 b : Fin 4),
        fermatPlane n 4 (root1 i) (rootNeg1 i) idx ≠ hermitianNonFermatPlane n i u1 u2 b := by
      intro ⟨⟨f, hf⟩, a, b0⟩ u1 u2 b heq
      match f, hf with
      | 0, _ =>
        rcases line3_coord_eq hn heq.symm 0 with ⟨_, h0a, _, _⟩
        rcases line3_coord_eq hn heq.symm 1 with ⟨_, h0b, _, _⟩
        simp only [zero_mul, mul_zero, add_zero, zero_add, mul_one] at h0a h0b
        exact h01 (h0b.trans h0a.symm)
      | 1, _ =>
        rcases line3_coord_eq hn heq.symm 0 with ⟨_, _, h1a, _⟩
        rcases line3_coord_eq hn heq.symm 1 with ⟨_, _, h1b, _⟩
        simp only [zero_mul, mul_zero, add_zero, mul_one] at h1a h1b
        have hdiff : root1 i u1 = 0 := by
          have := h1b.trans h1a.symm
          exact add_left_cancel (by rw [add_zero]; exact this)
        exact hr1ne0 u1 hdiff
      | 2, _ =>
        rcases line3_coord_eq hn heq.symm 0 with ⟨_, _, _, h2a⟩
        rcases line3_coord_eq hn heq.symm 1 with ⟨_, _, _, h2b⟩
        simp only [zero_mul, mul_zero, add_zero, mul_one] at h2a h2b
        have hdiff : root1 i u2 = 0 := by
          have := h2b.trans h2a.symm
          exact add_left_cancel (by rw [add_zero]; exact this)
        exact hr1ne0 u2 hdiff
    have hnf_inj : ∀ u1 u2 b u1' u2' b' : Fin 4,
        hermitianNonFermatPlane n i u1 u2 b = hermitianNonFermatPlane n i u1' u2' b' →
        u1 = u1' ∧ u2 = u2' ∧ b = b' := by
      intro u1 u2 b u1' u2' b' heq
      rcases line3_coord_eq hn heq 0 with ⟨t0, h0a, h1a, h2a⟩
      rcases line3_coord_eq hn heq 1 with ⟨t1, h0b, h1b, h2b⟩
      simp only [mul_zero, add_zero, zero_add, one_mul, mul_one] at h0a h0b
      have ht0 : t0 = 0 := h0a.symm
      have ht1 : t1 = 1 := h0b.symm
      subst ht0; subst ht1
      simp only [mul_zero, add_zero, mul_one] at h1a h1b h2a h2b
      have hb : b = b' := hβinj b b' h1a
      have hu1 : u1 = u1' := hαinj u1 u1' (by
        rw [h1a] at h1b
        exact add_left_cancel h1b)
      have hu2 : u2 = u2' := hαinj u2 u2' (by
        rw [h2a] at h2b
        exact add_left_cancel h2b)
      exact ⟨hu1, hu2, hb⟩
    refine ⟨plane112 n i, ?_, ?_, ?_⟩
    · intro k
      simp only [plane112]
      split
      · exact fermatPlane_isPlane hn (root1 i) (rootNeg1 i) _
      · exact isAffineCodim2Plane_line3 hn _ _ _ _ _ _ (fun t h0 _ _ => by simpa using h0)
    · intro k
      simp only [plane112]
      split
      · exact fermatPlane_liesOn hn (root1 i) (rootNeg1 i) hα4 hβ4 _
      · exact hermitianNonFermat_liesOn h3 i hi n hn _ _ _
    · intro k1 k2 heq
      simp only [plane112] at heq
      split at heq <;> split at heq
      · have hidx := fermatPlane_inj h01 hn (by decide) (root1 i) (rootNeg1 i) hαinj hβinj hβ4 _ _ heq
        have hq : k1.val / 16 = k2.val / 16 := congrArg (fun p => p.1.val) hidx
        have hr1 : (k1.val % 16) / 4 = (k2.val % 16) / 4 := congrArg (fun p => p.2.1.val) hidx
        have hr2 : k1.val % 4 = k2.val % 4 := congrArg (fun p => p.2.2.val) hidx
        exact Fin.ext (by omega)
      · exact absurd heq (hferm_disj _ _ _ _)
      · exact absurd heq.symm (hferm_disj _ _ _ _)
      · rcases hnf_inj _ _ _ _ _ _ heq with ⟨hu1, hu2, hb⟩
        have hq : (k1.val - 48) / 16 = (k2.val - 48) / 16 := congrArg Fin.val hu1
        have hr1 : ((k1.val - 48) % 16) / 4 = ((k2.val - 48) % 16) / 4 := congrArg Fin.val hu2
        have hr2 : (k1.val - 48) % 4 = (k2.val - 48) % 4 := congrArg Fin.val hb
        exact Fin.ext (by omega)
  · intro q hq
    have h1 : 3 * (q + 1) < q ^ 3 + 1 := by
      have hq2 : 9 ≤ q * q := Nat.mul_le_mul hq hq
      have h6 : 6 * q ≤ q * q * q := by
        have : 6 ≤ q * q := by omega
        exact Nat.mul_le_mul_right q this
      have hpow : q ^ 3 = q * q * q := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      rw [hpow]
      omega
    have hpos : 0 < q + 1 := by omega
    have hmul := Nat.mul_lt_mul_of_pos_right h1 hpos
    have hsq : 3 * (q + 1) ^ 2 = 3 * (q + 1) * (q + 1) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
    rw [hsq]
    exact hmul

/-! ### Section 7: Part 4 — Quadric transition (`A^3` ruling vs. `n ≥ 5` isotropic obstruction) -/

private def swapFin {m : Nat} (j0 : Fin (m + 1)) (j : Fin (m + 1)) : Fin (m + 1) :=
  if j = 0 then j0 else if j = j0 then 0 else j

private theorem swapFin_invol {m : Nat} (j0 j : Fin (m + 1)) :
    swapFin j0 (swapFin j0 j) = j := by
  simp only [swapFin]
  by_cases hj : j = 0
  · subst hj
    by_cases hj0 : j0 = 0
    · subst hj0; simp
    · simp [hj0]
  · by_cases hjj0 : j = j0
    · subst hjj0; simp [hj]
    · simp [hj, hjj0]

private theorem sumFin_swapFin {R : Type} [AddCommMonoid R] {m : Nat}
    (j0 : Fin (m + 1)) (f : Fin (m + 1) → R) :
    sumFin (fun j => f (swapFin j0 j)) = sumFin f := by
  cases j0 using Fin.cases with
  | zero =>
    apply sumFin_congr
    intro j
    simp only [swapFin]
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hj]
  | succ k =>
    simp only [sumFin]
    have h0 : swapFin k.succ ⟨0, Nat.zero_lt_succ m⟩ = k.succ := by
      simp [swapFin]
    rw [h0]
    have hrest : sumFin (fun j : Fin m => f (swapFin k.succ j.succ)) =
        sumFin (fun j : Fin m => if j = k then f ⟨0, Nat.zero_lt_succ m⟩ else f j.succ) := by
      apply sumFin_congr
      intro j
      simp only [swapFin, Fin.succ_ne_zero, ↓reduceIte]
      by_cases hj : j = k
      · subst hj; simp
      · have hjs : j.succ ≠ k.succ := fun h => hj (Fin.succ_inj.mp h)
        simp [hj, hjs]
    rw [hrest]
    exact sumFin_update k (f ⟨0, Nat.zero_lt_succ m⟩) (fun j => f j.succ)

private theorem exists_nonzero_kernel {k : Type} [Field k] :
    ∀ {r s : Nat}, r < s → ∀ (N : Fin r → Fin s → k),
      ∃ x : Fin s → k, (∃ j, x j ≠ 0) ∧ ∀ i, sumFin (fun j => N i j * x j) = 0 := by
  intro r
  induction r with
  | zero =>
    intro s hs N
    refine ⟨fun j => if j.val = 0 then 1 else 0, ⟨⟨0, hs⟩, ?_⟩, fun i => Fin.elim0 i⟩
    simp only [↓reduceIte]
    exact one_ne_zero_k
  | succ r' ih =>
    intro s hs N
    have hdec := Classical.em (∃ j0 : Fin s, N ⟨0, Nat.zero_lt_succ r'⟩ j0 ≠ 0)
    rcases hdec with ⟨j0, hj0⟩ | hall0
    · cases s with
      | zero => omega
      | succ s' =>
        let N1 : Fin (r' + 1) → Fin (s' + 1) → k := fun i j => N i (swapFin j0 j)
        have hpiv : N1 0 0 ≠ 0 := by
          simp only [N1, swapFin, ↓reduceIte]
          exact hj0
        let N' : Fin r' → Fin s' → k := fun i' j' =>
          N1 i'.succ j'.succ - (N1 i'.succ 0 * (N1 0 0)⁻¹) * N1 0 j'.succ
        have hrs' : r' < s' := by omega
        rcases ih hrs' N' with ⟨y, ⟨jstar, hjstar⟩, hy⟩
        let y0 : k := -((N1 0 0)⁻¹ * sumFin (fun j' => N1 0 j'.succ * y j'))
        let x1 : Fin (s' + 1) → k := fun j => Fin.cases y0 y j
        let x : Fin (s' + 1) → k := fun j => x1 (swapFin j0 j)
        refine ⟨x, ?_, ?_⟩
        · refine ⟨swapFin j0 jstar.succ, ?_⟩
          simp only [x, swapFin_invol, x1, Fin.cases_succ]
          exact hjstar
        · intro i
          have hswap : sumFin (fun j => N i j * x j) = sumFin (fun j => N1 i j * x1 j) := by
            rw [← sumFin_swapFin j0 (fun j => N i j * x j)]
            apply sumFin_congr
            intro j
            simp only [N1, x, swapFin_invol]
          rw [hswap]
          simp only [sumFin]
          have h0eq : (⟨0, Nat.zero_lt_succ s'⟩ : Fin (s' + 1)) = 0 := rfl
          have hx0 : x1 ⟨0, Nat.zero_lt_succ s'⟩ = y0 := rfl
          have hxs : ∀ j' : Fin s', x1 j'.succ = y j' := fun _ => rfl
          rw [hx0, h0eq]
          rw [sumFin_congr (fun j' => by rw [hxs j'])]
          cases i using Fin.cases with
          | zero =>
            simp only [y0, mul_neg]
            rw [← mul_assoc (N1 0 0) (N1 0 0)⁻¹, GroupWithZero.mul_inv_cancel _ hpiv, one_mul,
              neg_add_cancel]
          | succ i' =>
            have hyi := hy i'
            have hexp : sumFin (fun j' => N' i' j' * y j') =
                sumFin (fun j' => N1 i'.succ j'.succ * y j') -
                (N1 i'.succ 0 * (N1 0 0)⁻¹) * sumFin (fun j' => N1 0 j'.succ * y j') := by
              have h1 : (fun j' => N' i' j' * y j') =
                  (fun j' => N1 i'.succ j'.succ * y j' -
                    (N1 i'.succ 0 * (N1 0 0)⁻¹) * (N1 0 j'.succ * y j')) := by
                funext j'
                simp only [N', sub_mul, mul_assoc]
              rw [h1, sumFin_sub, sumFin_mul_left]
            rw [hexp] at hyi
            simp only [y0, mul_neg, ← mul_assoc]
            rw [add_comm, ← sub_eq_add_neg]
            exact hyi
    · have hrs' : r' < s := by omega
      rcases ih hrs' (fun i' j => N i'.succ j) with ⟨x, hne, hx⟩
      refine ⟨x, hne, ?_⟩
      intro i
      cases i using Fin.cases with
      | zero =>
        have hrow : ∀ j, N 0 j = 0 := fun j =>
          Classical.byContradiction (fun h => hall0 ⟨j, h⟩)
        rw [sumFin_congr (g := fun _ => 0) (fun j => by rw [hrow j, zero_mul])]
        exact sumFin_zero
      | succ i' => exact hx i'

private theorem exists_right_inv {k : Type} [Field k] :
    ∀ {m n : Nat} (M : Fin m → Fin n → k),
      (∀ v : Fin m → k, (∀ r, sumFin (fun i => v i * M i r) = 0) → ∀ i, v i = 0) →
      ∃ W : Fin m → Fin n → k,
        ∀ i j, sumFin (fun r => M i r * W j r) = if i = j then 1 else 0 := by
  intro m
  induction m with
  | zero =>
    intro n _ _
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m' ih =>
    intro n M hM
    have hrow0 : ∃ r0 : Fin n, M 0 r0 ≠ 0 := by
      apply Classical.byContradiction
      intro hall
      have h0 : ∀ r, M 0 r = 0 := fun r =>
        Classical.byContradiction (fun h => hall ⟨r, h⟩)
      let e0 : Fin (m' + 1) → k := fun i => if i = 0 then 1 else 0
      have he0 : e0 0 = 0 := by
        apply hM e0
        intro r
        have hsum : sumFin (fun i => e0 i * M i r) = M 0 r := by
          have hf : (fun i : Fin (m' + 1) => e0 i * M i r) =
              (fun i : Fin (m' + 1) => if i = 0 then M 0 r else 0) := by
            funext i
            by_cases hi : i = 0
            · subst hi; simp [e0]
            · simp [e0, hi]
          rw [hf]
          exact sumFin_single_val 0 (M 0 r)
        rw [hsum, h0 r]
      simp only [e0, ↓reduceIte] at he0
      exact one_ne_zero_k he0
    rcases hrow0 with ⟨r0, hr0⟩
    let c : Fin m' → k := fun i' => M i'.succ r0 * (M 0 r0)⁻¹
    let M' : Fin m' → Fin n → k := fun i' r => M i'.succ r - c i' * M 0 r
    have hM' : ∀ v' : Fin m' → k, (∀ r, sumFin (fun i' => v' i' * M' i' r) = 0) → ∀ i', v' i' = 0 := by
      intro v' hv'
      let v0 : k := -sumFin (fun i' => v' i' * c i')
      let v : Fin (m' + 1) → k := Fin.cases v0 v'
      have hv : ∀ i, v i = 0 := by
        apply hM v
        intro r
        simp only [sumFin]
        have hv0 : v ⟨0, Nat.zero_lt_succ m'⟩ = v0 := rfl
        have hvs : ∀ i' : Fin m', v i'.succ = v' i' := fun _ => rfl
        rw [hv0, sumFin_congr (fun i' => by rw [hvs i'])]
        have hsub := hv' r
        have hexp : sumFin (fun i' => v' i' * M' i' r) =
            sumFin (fun i' => v' i' * M i'.succ r) -
            sumFin (fun i' => v' i' * c i') * M 0 r := by
          have h1 : (fun i' => v' i' * M' i' r) =
              (fun i' => v' i' * M i'.succ r - (v' i' * c i') * M 0 r) := by
            funext i'
            simp only [M', mul_sub, mul_assoc]
          rw [h1, sumFin_sub, sumFin_mul_right]
        rw [hexp] at hsub
        simp only [v0, neg_mul]
        rw [add_comm, ← sub_eq_add_neg]
        exact hsub
      intro i'
      exact hv i'.succ
    rcases ih M' hM' with ⟨W', hW'⟩
    let d : Fin m' → k := fun j' => sumFin (fun r => M 0 r * W' j' r) * (M 0 r0)⁻¹
    let Wtail : Fin m' → Fin n → k := fun j' r =>
      W' j' r - (if r = r0 then d j' else 0)
    have hWtail_0 : ∀ j', sumFin (fun r => M 0 r * Wtail j' r) = 0 := by
      intro j'
      have h1 : (fun r => M 0 r * Wtail j' r) =
          (fun r => M 0 r * W' j' r - (if r = r0 then M 0 r0 * d j' else 0)) := by
        funext r
        simp only [Wtail, mul_sub]
        by_cases hr : r = r0
        · subst hr; simp
        · simp [hr]
      rw [h1, sumFin_sub, sumFin_single_val r0 (M 0 r0 * d j')]
      simp only [d]
      rw [mul_comm (M 0 r0), mul_assoc, inv_mul_cancel_k hr0, mul_one, sub_self]
    have hWtail_succ : ∀ i' j', sumFin (fun r => M i'.succ r * Wtail j' r) =
        if i' = j' then 1 else 0 := by
      intro i' j'
      have hMr0 : M' i' r0 = 0 := by
        simp only [M', c]
        rw [mul_assoc, inv_mul_cancel_k hr0, mul_one, sub_self]
      have hM'tail : sumFin (fun r => M' i' r * Wtail j' r) =
          sumFin (fun r => M' i' r * W' j' r) := by
        apply sumFin_congr
        intro r
        simp only [Wtail]
        by_cases hr : r = r0
        · subst hr; simp [hMr0]
        · simp [hr, sub_zero_eq]
      have hsplit : sumFin (fun r => M i'.succ r * Wtail j' r) =
          sumFin (fun r => M' i' r * Wtail j' r) + c i' * sumFin (fun r => M 0 r * Wtail j' r) := by
        rw [← sumFin_mul_left, ← sumFin_add]
        apply sumFin_congr
        intro r
        simp only [M', sub_mul, mul_assoc, sub_add_cancel]
      rw [hsplit, hWtail_0 j', mul_zero, add_zero, hM'tail, hW' i' j']
    let w0 : Fin n → k := fun r =>
      (if r = r0 then (M 0 r0)⁻¹ else 0) - sumFin (fun l => c l * Wtail l r)
    let W : Fin (m' + 1) → Fin n → k := Fin.cases w0 Wtail
    refine ⟨W, ?_⟩
    intro i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero =>
        simp only [W, Fin.cases_zero, ↓reduceIte]
        have h1 : (fun r => M 0 r * w0 r) =
            (fun r => (if r = r0 then M 0 r0 * (M 0 r0)⁻¹ else 0) -
              sumFin (fun l => c l * (M 0 r * Wtail l r))) := by
          funext r
          simp only [w0, mul_sub]
          congr 1
          · by_cases hr : r = r0
            · subst hr; simp
            · simp [hr]
          · rw [← sumFin_mul_left]
            apply sumFin_congr
            intro l
            ac_rfl
        rw [h1, sumFin_sub, sumFin_single_val r0, GroupWithZero.mul_inv_cancel _ hr0]
        rw [sumFin_comm]
        have hz : sumFin (fun l => sumFin (fun r => c l * (M 0 r * Wtail l r))) = 0 := by
          rw [sumFin_congr (g := fun _ => 0) (fun l => by rw [sumFin_mul_left, hWtail_0 l, mul_zero])]
          exact sumFin_zero
        rw [hz, sub_zero_eq]
      | succ j' =>
        simp only [W, Fin.cases_succ, (Fin.succ_ne_zero j').symm, ↓reduceIte]
        exact hWtail_0 j'
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        simp only [W, Fin.cases_zero, Fin.succ_ne_zero, ↓reduceIte]
        have h1 : (fun r => M i'.succ r * w0 r) =
            (fun r => (if r = r0 then M i'.succ r0 * (M 0 r0)⁻¹ else 0) -
              sumFin (fun l => c l * (M i'.succ r * Wtail l r))) := by
          funext r
          simp only [w0, mul_sub]
          congr 1
          · by_cases hr : r = r0
            · subst hr; simp
            · simp [hr]
          · rw [← sumFin_mul_left]
            apply sumFin_congr
            intro l
            ac_rfl
        rw [h1, sumFin_sub, sumFin_single_val r0, sumFin_comm]
        have hsum : sumFin (fun l => sumFin (fun r => c l * (M i'.succ r * Wtail l r))) = c i' := by
          have hf : (fun l => sumFin (fun r => c l * (M i'.succ r * Wtail l r))) =
              (fun l => if l = i' then c i' else 0) := by
            funext l
            rw [sumFin_mul_left, hWtail_succ i' l]
            by_cases hl : l = i'
            · subst hl; simp
            · have hli : i' ≠ l := fun h => hl h.symm
              simp [hl, hli]
          rw [hf]
          exact sumFin_single_val i' (c i')
        rw [hsum]
        simp [c]
      | succ j' =>
        simp only [W, Fin.cases_succ]
        rw [hWtail_succ i' j']
        by_cases hij : i' = j'
        · subst hij; simp
        · have hs : i'.succ ≠ j'.succ := fun h => hij (Fin.succ_inj.mp h)
          simp [hij, hs]

private theorem sumFin_split {R : Type} [AddCommMonoid R] :
    ∀ (p q : Nat) (f : Fin (p + q) → R),
      sumFin f = sumFin (fun j : Fin p => f ⟨j.val, by omega⟩) +
                 sumFin (fun j : Fin q => f ⟨j.val + p, by omega⟩) := by
  intro p
  induction p with
  | zero =>
    intro q f
    simp only [sumFin, zero_add]
    rw [sumFin_cast (Nat.zero_add q) f]
    apply sumFin_congr
    intro j
    congr 1
  | succ p' ih =>
    intro q f
    have hcast : p' + 1 + q = (p' + q) + 1 := by omega
    rw [sumFin_cast hcast f]
    simp only [sumFin]
    have hrest : sumFin (fun j : Fin (p' + q) => f ⟨j.succ.val, by omega⟩) =
        sumFin (fun j : Fin (p' + q) => f ⟨j.val + 1, by omega⟩) :=
      sumFin_congr (fun _ => rfl)
    rw [hrest, ih q (fun j => f ⟨j.val + 1, by omega⟩), add_assoc]
    rfl

private theorem isotropic_dim_bound {k : Type} [Field k] {m n : Nat}
    (a : Fin n → k) (ha : ∀ i, a i ≠ 0)
    (A : Fin n → Fin m → k)
    (hAinj : ∀ u v : Fin m → k,
      (∀ i, sumFin (fun j => A i j * u j) = sumFin (fun j => A i j * v j)) → u = v)
    (hiso : ∀ u v : Fin m → k,
      sumFin (fun i => a i * sumFin (fun j => A i j * u j) * sumFin (fun j => A i j * v j)) = 0) :
    2 * m ≤ n := by
  apply Classical.byContradiction
  intro hlt
  have hnm : n < m + m := by omega
  let M : Fin m → Fin n → k := fun j i => a i * A i j
  have hM : ∀ v : Fin m → k, (∀ i, sumFin (fun j => v j * M j i) = 0) → ∀ j, v j = 0 := by
    intro v hv
    have hveq : v = fun _ => 0 := by
      apply hAinj v (fun _ => 0)
      intro i
      have hvi := hv i
      have h1 : sumFin (fun j => v j * M j i) = a i * sumFin (fun j => A i j * v j) := by
        rw [← sumFin_mul_left]
        apply sumFin_congr
        intro j
        simp only [M]
        ac_rfl
      rw [h1] at hvi
      have hzero : sumFin (fun j => A i j * (0 : k)) = 0 := by
        rw [sumFin_congr (g := fun _ => 0) (fun j => mul_zero _)]
        exact sumFin_zero
      rw [hzero]
      rcases mul_eq_zero_k hvi with hai | hsum
      · exact absurd hai (ha i)
      · exact hsum
    intro j
    exact congrFun hveq j
  rcases exists_right_inv M hM with ⟨W, hW⟩
  let N : Fin n → Fin (m + m) → k := fun i s =>
    if h : s.val < m then A i ⟨s.val, h⟩ else W ⟨s.val - m, by omega⟩ i
  rcases exists_nonzero_kernel hnm N with ⟨x, ⟨sstar, hsstar⟩, hx⟩
  let u : Fin m → k := fun j => x ⟨j.val, by omega⟩
  let v : Fin m → k := fun j => x ⟨j.val + m, by omega⟩
  have hsplit : ∀ i : Fin n,
      sumFin (fun s : Fin (m + m) => N i s * x s) =
      sumFin (fun j : Fin m => A i j * u j) + sumFin (fun j : Fin m => W j i * v j) := by
    intro i
    rw [sumFin_split m m (fun s => N i s * x s)]
    congr 1
    · apply sumFin_congr
      intro j
      simp only [N, j.isLt, ↓reduceDIte, u]
    · apply sumFin_congr
      intro j
      have hnot : ¬ j.val + m < m := by omega
      have hsub : j.val + m - m = j.val := by omega
      simp only [N, hnot, ↓reduceDIte, hsub, v]
  have hMu : ∀ l : Fin m, sumFin (fun i => M l i * sumFin (fun j => A i j * u j)) = 0 := by
    intro l
    let el : Fin m → k := fun j => if j = l then 1 else 0
    have hel : ∀ i, sumFin (fun j => A i j * el j) = A i l := by
      intro i
      have hf : (fun j : Fin m => A i j * el j) = (fun j : Fin m => if j = l then A i l else 0) := by
        funext j
        by_cases hj : j = l
        · subst hj; simp [el]
        · simp [el, hj]
      rw [hf]
      exact sumFin_single_val l (A i l)
    have hisol := hiso el u
    rw [sumFin_congr (fun i => by rw [hel i])] at hisol
    exact hisol
  have hv0 : ∀ l : Fin m, v l = 0 := by
    intro l
    have hsum : sumFin (fun i => M l i * (sumFin (fun j => A i j * u j) + sumFin (fun j => W j i * v j))) = 0 := by
      rw [sumFin_congr (g := fun _ => 0) (fun i => by rw [← hsplit i, hx i, mul_zero])]
      exact sumFin_zero
    have hexp : sumFin (fun i => M l i * (sumFin (fun j => A i j * u j) + sumFin (fun j => W j i * v j))) =
        sumFin (fun i => M l i * sumFin (fun j => A i j * u j)) +
        sumFin (fun j => v j * sumFin (fun i => M l i * W j i)) := by
      rw [sumFin_congr (fun i => mul_add _ _ _), sumFin_add]
      congr 1
      rw [sumFin_congr (fun i => (sumFin_mul_left (M l i) _).symm), sumFin_comm]
      apply sumFin_congr
      intro j
      rw [← sumFin_mul_left]
      apply sumFin_congr
      intro i
      ac_rfl
    rw [hexp, hMu l, zero_add] at hsum
    have hvl : sumFin (fun j => v j * sumFin (fun i => M l i * W j i)) = v l := by
      have hf : (fun j => v j * sumFin (fun i => M l i * W j i)) =
          (fun j => if j = l then v l else 0) := by
        funext j
        rw [hW l j]
        by_cases hj : j = l
        · subst hj; simp
        · have hlj : l ≠ j := fun h => hj h.symm
          simp [hj, hlj]
      rw [hf]
      exact sumFin_single_val l (v l)
    rw [hvl] at hsum
    exact hsum
  have hu0 : u = fun _ => 0 := by
    apply hAinj u (fun _ => 0)
    intro i
    have hxi := hx i
    rw [hsplit i] at hxi
    have hzv : sumFin (fun j => W j i * v j) = 0 := by
      rw [sumFin_congr (g := fun _ => 0) (fun j => by rw [hv0 j, mul_zero])]
      exact sumFin_zero
    have hzu : sumFin (fun j => A i j * (0 : k)) = 0 := by
      rw [sumFin_congr (g := fun _ => 0) (fun j => mul_zero _)]
      exact sumFin_zero
    rw [hzv, add_zero] at hxi
    rw [hxi, hzu]
  by_cases hs : sstar.val < m
  · have h0 := congrFun hu0 ⟨sstar.val, hs⟩
    exact hsstar h0
  · have h0 := hv0 ⟨sstar.val - m, by omega⟩
    have hidx : (⟨sstar.val - m + m, by omega⟩ : Fin (m + m)) = sstar :=
      Fin.ext (by simp; omega)
    rw [show v ⟨sstar.val - m, by omega⟩ = x sstar by simp [v, hidx]] at h0
    exact hsstar h0

private theorem part4_quadrics :
    ((∀ (R : Type) [CommRing R],
      ∃ P : R → (Fin 3 → R) → Prop,
        (∀ t, IsAffineCodim2Plane R 3 (P t)) ∧
        (∀ t, LiesOnHypersurface (fun x => x ⟨0, by decide⟩ * x ⟨1, by decide⟩ - x ⟨2, by decide⟩) (P t)) ∧
        (∀ t1 t2, P t1 = P t2 → t1 = t2)) ∧
      (∀ (k : Type) [Field k] (_h2 : (2 : k) ≠ 0) (n : Nat) (_hn : 5 ≤ n)
        (a : Fin n → k) (_ha : ∀ i, a i ≠ 0) (c : k) (P : (Fin n → k) → Prop),
        IsAffineCodim2Plane k n P → ¬ LiesOnHypersurface (diagQuadric a c) P)) := by
  constructor
  · intro R _
    refine ⟨fun t => line3Plane 3 t 0 0 0 1 t, ?_, ?_, ?_⟩
    · intro t
      exact isAffineCodim2Plane_line3 (by decide) t 0 0 0 1 t (fun s _ h1 _ => by simpa using h1)
    · intro t x hx
      rcases hx with ⟨u, rfl⟩
      dsimp only
      rw [line3_eval_0 (n := 3) (by decide), line3_eval_1 (n := 3) (by decide),
        line3_eval_2 (n := 3) (by decide)]
      simp
    · intro t1 t2 heq
      rcases line3_coord_eq (n := 3) (by decide) heq 0 with ⟨_, h0, _, _⟩
      simpa using h0
  · intro k _ h2 n hn a ha c P hP hLies
    rcases hP with ⟨p, A, hAinj, hPiff⟩
    let L : (Fin (n - 2) → k) → (Fin n → k) := fun u i => sumFin (fun j => A i j * u j)
    let Q : (Fin n → k) → k := fun x => sumFin (fun i => a i * (x i) ^ 2)
    let B : (Fin n → k) → (Fin n → k) → k := fun x y => sumFin (fun i => a i * x i * y i)
    have hL0 : ∀ i, L (fun _ => 0) i = 0 := by
      intro i
      simp only [L]
      rw [sumFin_congr (g := fun _ => 0) (fun j => mul_zero _)]
      exact sumFin_zero
    have hLneg : ∀ u i, L (fun j => -u j) i = -L u i := by
      intro u i
      simp only [L, mul_neg]
      exact sumFin_neg _
    have hLadd : ∀ u v i, L (fun j => u j + v j) i = L u i + L v i := by
      intro u v i
      simp only [L, mul_add]
      exact sumFin_add _ _
    have hQadd : ∀ x y : Fin n → k, Q (fun i => x i + y i) = Q x + (2 : k) * B x y + Q y := by
      intro x y
      simp only [Q, B]
      rw [← sumFin_mul_left, ← sumFin_add, ← sumFin_add]
      apply sumFin_congr
      intro i
      simp only [pow_succ, pow_zero, one_mul, two_eq_one_add_one, add_mul, mul_add]
      ac_rfl
    have hQneg : ∀ x : Fin n → k, Q (fun i => -x i) = Q x := by
      intro x; simp only [Q]
      apply sumFin_congr; intro i
      simp [pow_succ]
    have hBneg : ∀ x y : Fin n → k, B x (fun i => -y i) = -B x y := by
      intro x y; simp only [B, mul_neg]
      exact sumFin_neg _
    have hQeval : ∀ u : Fin (n - 2) → k, Q (fun i => p i + L u i) = c := by
      intro u
      have hmem : P (affineEval p A u) := (hPiff _).mpr ⟨u, rfl⟩
      have hv := hLies _ hmem
      exact sub_eq_zero_mp hv
    have hQp : Q p = c := by
      have h := hQeval (fun _ => 0)
      have heq : (fun i => p i + L (fun _ => 0) i) = p := by
        funext i; rw [hL0 i, add_zero]
      rw [heq] at h
      exact h
    have hQL : ∀ u : Fin (n - 2) → k, Q (L u) = 0 := by
      intro u
      have hp1 := hQeval u
      have hp2 := hQeval (fun j => -u j)
      have heq2 : (fun i => p i + L (fun j => -u j) i) = (fun i => p i + -L u i) := by
        funext i; rw [hLneg u i]
      rw [heq2] at hp2
      rw [hQadd, hQp] at hp1
      rw [hQadd p (fun i => -L u i), hBneg, hQneg, hQp] at hp2
      have hadd : (c + (2 : k) * B p (L u) + Q (L u)) + (c + (2 : k) * -B p (L u) + Q (L u)) = c + c := by
        rw [hp1, hp2]
      have hsimpl : (c + (2 : k) * B p (L u) + Q (L u)) + (c + (2 : k) * -B p (L u) + Q (L u)) =
          (c + c) + (2 : k) * Q (L u) := by
        rw [mul_neg]
        have hcancel : (2 : k) * B p (L u) + -((2 : k) * B p (L u)) = 0 := add_neg_cancel _
        calc
          (c + (2 : k) * B p (L u) + Q (L u)) + (c + -((2 : k) * B p (L u)) + Q (L u))
              = (c + c) + ((2 : k) * B p (L u) + -((2 : k) * B p (L u))) + (Q (L u) + Q (L u)) := by ac_rfl
          _ = (c + c) + (Q (L u) + Q (L u)) := by rw [hcancel, add_zero]
          _ = (c + c) + (2 : k) * Q (L u) := by rw [two_eq_one_add_one, add_mul, one_mul]
      rw [hsimpl] at hadd
      have h2Q : (2 : k) * Q (L u) = 0 := add_left_cancel (by rw [add_zero]; exact hadd)
      rcases mul_eq_zero_k h2Q with h20 | hQ0
      · exact absurd h20 h2
      · exact hQ0
    have hiso : ∀ u v : Fin (n - 2) → k, B (L u) (L v) = 0 := by
      intro u v
      have h := hQL (fun j => u j + v j)
      have heq : L (fun j => u j + v j) = fun i => L u i + L v i := funext (hLadd u v)
      rw [heq, hQadd, hQL u, hQL v, zero_add, add_zero] at h
      rcases mul_eq_zero_k h with h20 | hB0
      · exact absurd h20 h2
      · exact hB0
    have hbound := isotropic_dim_bound a ha A hAinj hiso
    omega

/-! ### Main Theorem -/

private theorem main_proof : type_of% @OMA.S_mo_455918.main :=
  ⟨part1_linear_factor, part2_fermat_3d2, part3a_hermitian_isotropy,
    part3b_char3_112_and_ineq, part4_quadrics⟩

end OMA.P_mo_455918

theorem OMA.solution : type_of% @OMA.S_mo_455918.main :=
  OMA.P_mo_455918.main_proof
