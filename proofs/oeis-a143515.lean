import OMAStatements.S_oeis_a143515

/-!
Arrange the upper Fibonacci vectors into adjacent unimodular sectors. Each
positive lattice point of error less than one belongs to one integer layer.
The greedy row rules enumerate that layer by increasing denominator. On a
layer, consecutive points differ by a principal convergent and have the
prescribed determinant.
-/

namespace OMA.A143515

/-- The upper Fibonacci convergents, in (denominator, numerator) coordinates. -/
def U (j : ℕ) : ℤ × ℤ :=
  ((Nat.fib (2*j+2) : ℤ), (Nat.fib (2*j+3) : ℤ))

noncomputable def err (x : ℤ × ℤ) : ℝ :=
  (x.2 : ℝ) - (x.1 : ℝ) * Real.goldenRatio

def det (x y : ℤ × ℤ) : ℤ :=
  x.2 * y.1 - x.1 * y.2

def blend (j : ℕ) (u v : ℤ) : ℤ × ℤ :=
  (u * (U j).1 + v * (U (j+1)).1, u * (U j).2 + v * (U (j+1)).2)

/-- The points with coefficient sum n in the sector from U j to U (j+1). -/
def point (n j a : ℕ) : ℤ × ℤ :=
  blend j ((n : ℤ) - a) a

def rowPoint (n k : ℕ) : ℤ × ℤ :=
  point n (k/n) (k%n)

private lemma fib_step (m : ℕ) :
    (Nat.fib (m+2) : ℤ) = (Nat.fib m : ℤ) + Nat.fib (m+1) := by
  simp only [Nat.fib_add_two, Int.natCast_add]

lemma U_succ (j : ℕ) :
    U (j+1) = ((U j).1 + (U j).2, (U j).1 + 2*(U j).2) := by
  have h₁ := fib_step (2*j+2)
  have h₂ := fib_step (2*j+3)
  rw [show 2*j+2+1 = 2*j+3 by omega,
    show 2*j+2+2 = 2*(j+1)+2 by omega] at h₁
  rw [show 2*j+3+1 = 2*(j+1)+2 by omega,
    show 2*j+3+2 = 2*(j+1)+3 by omega] at h₂
  exact Prod.ext h₁ (by simp only [U]; omega)

lemma U_diff (j : ℕ) :
    U (j+1) - U j = ((Nat.fib (2*j+3) : ℤ), (Nat.fib (2*j+4) : ℤ)) := by
  have h := fib_step (2*j+2)
  rw [show 2*j+2+1 = 2*j+3 by omega, show 2*j+2+2 = 2*j+4 by omega] at h
  rw [U_succ]
  apply Prod.ext
  · change (U j).1 + (U j).2 - (U j).1 = _
    simp [U]
  · change (U j).1 + 2 * (U j).2 - (U j).2 = _
    simp only [U]
    omega

lemma U_den_pos (j : ℕ) : 0 < (U j).1 := by
  change 0 < (Nat.fib (2*j+2) : ℤ)
  exact_mod_cast (Nat.fib_pos.mpr (by omega : 0 < 2*j+2))

lemma det_U (j : ℕ) : det (U j) (U (j+1)) = 1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [U_succ (j+1), U_succ j]
    rw [U_succ j] at ih
    simp only [det] at ih ⊢
    linear_combination ih

lemma err_U (j : ℕ) : err (U j) = (Real.goldenConj ^ 2) ^ (j+1) := by
  have h := Real.fib_succ_sub_goldenRatio_mul_fib (2*j+2)
  rw [show 2*j+2+1 = 2*j+3 by omega] at h
  rw [← pow_mul, show 2 * (j+1) = 2*j+2 by omega]
  simpa only [err, U, Int.cast_natCast, mul_comm] using h

private lemma conj_sq_pos : 0 < Real.goldenConj ^ 2 :=
  sq_pos_of_ne_zero Real.goldenConj_ne_zero

private lemma conj_sq_lt_one : Real.goldenConj ^ 2 < 1 := by
  nlinarith [mul_pos (show 0 < 1 + Real.goldenConj by
    linarith [Real.neg_one_lt_goldenConj])
    (show 0 < 1 - Real.goldenConj by linarith [Real.goldenConj_neg])]

lemma err_U_pos (j : ℕ) : 0 < err (U j) := by
  rw [err_U]
  exact pow_pos conj_sq_pos _

lemma err_U_succ_lt (j : ℕ) : err (U (j+1)) < err (U j) := by
  rw [err_U, err_U, pow_succ]
  exact mul_lt_of_lt_one_right (pow_pos conj_sq_pos _) conj_sq_lt_one

lemma exists_err_U_lt {ε : ℝ} (h : 0 < ε) : ∃ j, err (U j) < ε := by
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one h conj_sq_lt_one
  refine ⟨j, lt_of_le_of_lt ?_ hj⟩
  rw [err_U, pow_succ]
  exact mul_le_of_le_one_right (pow_nonneg conj_sq_pos.le _) conj_sq_lt_one.le

lemma err_blend (j : ℕ) (u v : ℤ) :
    err (blend j u v) = (u : ℝ) * err (U j) + (v : ℝ) * err (U (j+1)) := by
  simp only [blend, err, Int.cast_add, Int.cast_mul]
  ring

lemma rowPoint_at {n a : ℕ} (ha : a < n) (j : ℕ) :
    rowPoint n (n*j+a) = point n j a := by
  simp [rowPoint, Nat.mul_add_div (by omega : 0 < n), Nat.div_eq_of_lt ha,
    Nat.mod_eq_of_lt ha]

lemma point_den_pos {n j a : ℕ} (ha : a < n) : 0 < (point n j a).1 := by
  change 0 < ((n : ℤ) - a) * (U j).1 + (a : ℤ) * (U (j+1)).1
  exact add_pos_of_pos_of_nonneg (mul_pos (by omega) (U_den_pos _))
    (mul_nonneg (by positivity) (U_den_pos _).le)

lemma point_err_pos {n j a : ℕ} (ha : a < n) : 0 < err (point n j a) := by
  rw [point, err_blend]
  have h : (0 : ℝ) < (((n : ℤ) - (a : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast (show (0 : ℤ) < (n : ℤ) - a by omega)
  exact add_pos_of_pos_of_nonneg (mul_pos h (err_U_pos _))
    (mul_nonneg (by positivity) (err_U_pos _).le)

lemma rowPoint_den_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < (rowPoint n k).1 :=
  point_den_pos (Nat.mod_lt _ hn)

lemma rowPoint_err_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < err (rowPoint n k) :=
  point_err_pos (Nat.mod_lt _ hn)

lemma rowPoint_small_err {n : ℕ} (hn : 0 < n) {ε : ℝ} (he : 0 < ε) :
    ∃ k, err (rowPoint n k) < ε := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨j, hj⟩ := exists_err_U_lt (div_pos he hn')
  refine ⟨n*j, ?_⟩
  have h := rowPoint_at (n := n) (a := 0) hn j
  rw [Nat.add_zero] at h
  rw [h, point, err_blend]
  simp only [Nat.cast_zero, sub_zero, Int.cast_natCast, Int.cast_zero, zero_mul, add_zero]
  rw [mul_comm]
  exact (lt_div_iff₀ hn').mp hj

private lemma point_step (n j a : ℕ) :
    point n j (a+1) - point n j a = U (j+1) - U j := by
  apply Prod.ext <;> simp [point, blend] <;> ring

private lemma point_boundary (n j : ℕ) :
    point n j n = point n (j+1) 0 := by
  apply Prod.ext <;> simp [point, blend]

private lemma rowPoint_step {n : ℕ} (hn : 0 < n) (k : ℕ) :
    rowPoint n (k+1) - rowPoint n k = U (k/n+1) - U (k/n) := by
  let j := k/n
  let a := k%n
  have ha : a < n := Nat.mod_lt _ hn
  have hk : n*j+a = k := by exact Nat.div_add_mod k n
  have h0 : rowPoint n k = point n j a := rfl
  change rowPoint n (k+1) - rowPoint n k = U (j+1) - U j
  have h1 : rowPoint n (k+1) = point n j (a+1) := by
    by_cases hlt : a+1 < n
    · have hs : n*j+(a+1) = k+1 := by omega
      rw [← hs, rowPoint_at hlt]
    · have heq : a+1 = n := by omega
      rw [heq, point_boundary]
      have hs : n*(j+1)+0 = k+1 := by
        rw [Nat.add_zero, Nat.mul_succ]
        omega
      rw [← hs, rowPoint_at hn]
  rw [h0, h1, point_step]

lemma rowPoint_diff {n : ℕ} (hn : 0 < n) (k : ℕ) :
    rowPoint n (k+1) - rowPoint n k =
      ((Nat.fib (2*(k/n)+3) : ℤ), (Nat.fib (2*(k/n)+4) : ℤ)) := by
  rw [rowPoint_step hn, U_diff]

lemma rowPoint_den_strictMono {n : ℕ} (hn : 0 < n) :
    StrictMono (fun k => (rowPoint n k).1) := by
  apply strictMono_nat_of_lt_succ
  intro k
  have h := congrArg Prod.fst (rowPoint_diff hn k)
  change (rowPoint n (k+1)).1 - (rowPoint n k).1 = _ at h
  have hp : (0 : ℤ) < (Nat.fib (2*(k/n)+3) : ℤ) := by
    exact_mod_cast (Nat.fib_pos.mpr (by omega : 0 < 2*(k/n)+3))
  omega

lemma rowPoint_index_lt_den {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (k : ℤ) < (rowPoint n k).1 := by
  induction k with
  | zero => simpa using rowPoint_den_pos hn 0
  | succ k ih =>
    have h : (rowPoint n k).1 < (rowPoint n (k+1)).1 :=
      rowPoint_den_strictMono hn (Nat.lt_succ_self k)
    omega

private lemma err_sub (x y : ℤ × ℤ) : err (x-y) = err x - err y := by
  simp [err]
  ring

lemma rowPoint_err_strictAnti {n : ℕ} (hn : 0 < n) :
    StrictAnti (fun k => err (rowPoint n k)) := by
  apply strictAnti_nat_of_succ_lt
  intro k
  have h := congrArg err (rowPoint_step hn k)
  rw [err_sub, err_sub] at h
  linarith [err_U_succ_lt (k/n)]

private lemma det_U_blend_left (j : ℕ) (u v : ℤ) :
    det (U j) (blend j u v) = v := by
  have h := det_U j
  simp only [det, blend] at h ⊢
  linear_combination v * h

private lemma det_U_blend_right (j : ℕ) (u v : ℤ) :
    det (blend j u v) (U (j+1)) = u := by
  have h := det_U j
  simp only [det, blend] at h ⊢
  linear_combination u * h

private lemma blend_det (j : ℕ) (x : ℤ × ℤ) :
    blend j (det x (U (j+1))) (det (U j) x) = x := by
  have h := det_U j
  apply Prod.ext
  · simp only [blend, det] at h ⊢
    linear_combination x.1 * h
  · simp only [blend, det] at h ⊢
    linear_combination x.2 * h

private lemma det_add_sub (x y z : ℤ × ℤ) : det x (y-z) = det x y - det x z := by
  simp [det]
  ring

lemma rowPoint_det {n : ℕ} (hn : 0 < n) (k : ℕ) :
    det (rowPoint n k) (rowPoint n (k+1)) = n := by
  have h := congrArg (det (rowPoint n k)) (rowPoint_step hn k)
  rw [det_add_sub, det_add_sub] at h
  have hz : det (rowPoint n k) (rowPoint n k) = 0 := by simp [det, mul_comm]
  rw [hz, sub_zero] at h
  rw [h]
  unfold rowPoint point
  rw [det_U_blend_right]
  have hb := det_U_blend_left (k/n) ((n : ℤ) - (k%n : ℕ)) (k%n : ℕ)
  have hswap : det (blend (k/n) ((n : ℤ) - (k%n : ℕ)) (k%n : ℕ)) (U (k/n)) =
      -det (U (k/n)) (blend (k/n) ((n : ℤ) - (k%n : ℕ)) (k%n : ℕ)) := by
    unfold det
    ring
  rw [hswap, hb]
  ring

private noncomputable def slope (x : ℤ × ℤ) : ℝ :=
  err x / (x.1 : ℝ)

private lemma cast_det (x y : ℤ × ℤ) :
    (det x y : ℝ) = err x * (y.1 : ℝ) - (x.1 : ℝ) * err y := by
  simp only [det, err, Int.cast_sub, Int.cast_mul]
  ring

private lemma det_nonneg_iff {x y : ℤ × ℤ} (hx : 0 < x.1) (hy : 0 < y.1) :
    0 ≤ det x y ↔ slope y ≤ slope x := by
  have hx' : (0 : ℝ) < x.1 := by exact_mod_cast hx
  have hy' : (0 : ℝ) < y.1 := by exact_mod_cast hy
  rw [slope, slope, div_le_div_iff₀ hy' hx']
  constructor
  · intro h
    have h' : (0 : ℝ) ≤ det x y := by exact_mod_cast h
    rw [cast_det] at h'
    linarith
  · intro h
    have h' : (0 : ℝ) ≤ det x y := by
      rw [cast_det]
      linarith
    exact_mod_cast h'

private lemma det_pos_iff {x y : ℤ × ℤ} (hx : 0 < x.1) (hy : 0 < y.1) :
    0 < det x y ↔ slope y < slope x := by
  rw [← not_le, ← not_le, ← det_nonneg_iff hy hx]
  have h : det y x = -det x y := by unfold det; ring
  rw [h]
  omega

private lemma slope_U_strictAnti : StrictAnti (fun j => slope (U j)) := by
  apply strictAnti_nat_of_succ_lt
  intro j
  apply (det_pos_iff (U_den_pos _) (U_den_pos _)).mp
  rw [det_U]
  decide

private lemma point_slope_bounds {n j a : ℕ} (ha : a < n) :
    slope (U (j+1)) < slope (point n j a) ∧
      slope (point n j a) ≤ slope (U j) := by
  constructor
  · apply (det_pos_iff (point_den_pos ha) (U_den_pos _)).mp
    rw [point, det_U_blend_right]
    omega
  · apply (det_nonneg_iff (U_den_pos _) (point_den_pos ha)).mp
    rw [point, det_U_blend_left]
    positivity

/-- A strip point has a representation on a positive layer of the sail. -/
lemma rowPoint_cover (x : ℤ × ℤ) (hx : 0 < x.1) (he : 0 < err x)
    (he' : err x < 1) : ∃ n, 0 < n ∧ ∃ k, rowPoint n k = x := by
  have hx' : (0 : ℝ) < x.1 := by exact_mod_cast hx
  have hx0 : slope x ≤ slope (U 0) := by
    apply (det_nonneg_iff (U_den_pos _) hx).mp
    have hp : (x.2 : ℝ) < 2*(x.1 : ℝ)+1 := by
      have hφ := mul_lt_mul_of_pos_left Real.goldenRatio_lt_two hx'
      unfold err at he'
      linarith
    have hp' : x.2 < 2*x.1+1 := by exact_mod_cast hp
    have hU : U 0 = (1,2) := by decide
    rw [hU]
    change 0 ≤ 2*x.1 - 1*x.2
    omega
  have hsl : 0 < slope x := div_pos he hx'
  have hex : ∃ j, slope (U (j+1)) < slope x := by
    obtain ⟨j, hj⟩ := exists_err_U_lt hsl
    have hj' : (1 : ℝ) ≤ (U j).1 := by
      exact_mod_cast (show (1 : ℤ) ≤ (U j).1 by have := U_den_pos j; omega)
    have hle : slope (U j) ≤ err (U j) := div_le_self (err_U_pos _).le hj'
    exact ⟨j, (slope_U_strictAnti (by omega : j < j+1)).trans_le hle |>.trans hj⟩
  classical
  let j := Nat.find hex
  have hr : slope (U (j+1)) < slope x := Nat.find_spec hex
  have hl : slope x ≤ slope (U j) := by
    by_cases h0 : j = 0
    · rwa [h0]
    obtain ⟨i, hi⟩ : ∃ i, j = i+1 := ⟨j-1, by omega⟩
    apply le_of_not_gt
    intro h
    have hf : Nat.find hex ≤ i := Nat.find_min' hex (by simpa only [← hi] using h)
    change j ≤ i at hf
    omega
  let u := det x (U (j+1))
  let v := det (U j) x
  have hu : 0 < u := (det_pos_iff hx (U_den_pos _)).mpr hr
  have hv : 0 ≤ v := (det_nonneg_iff (U_den_pos _) hx).mpr hl
  have hu' : (u.toNat : ℤ) = u := Int.toNat_of_nonneg hu.le
  have hv' : (v.toNat : ℤ) = v := Int.toNat_of_nonneg hv
  let n := u.toNat + v.toNat
  have ha : v.toNat < n := by dsimp [n]; omega
  refine ⟨n, by omega, n*j+v.toNat, ?_⟩
  rw [rowPoint_at ha, point]
  have hcoef : (n : ℤ) - (v.toNat : ℤ) = u := by dsimp [n]; omega
  rw [hcoef, hv']
  exact blend_det _ _

/-- Distinct positive layers have disjoint point sets. -/
lemma rowPoint_layer_unique {n r k l : ℕ} (hn : 0 < n) (hr : 0 < r)
    (heq : rowPoint n k = rowPoint r l) : n = r := by
  let j := k/n
  let j' := l/r
  let a := k%n
  let a' := l%r
  have ha : a < n := Nat.mod_lt _ hn
  have ha' : a' < r := Nat.mod_lt _ hr
  change point n j a = point r j' a' at heq
  have hs : j = j' := by
    have h₁ := point_slope_bounds (j := j) ha
    have h₂ := point_slope_bounds (j := j') ha'
    rw [← heq] at h₂
    by_contra h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have hle := slope_U_strictAnti.antitone (show j+1 ≤ j' by omega)
      exact (not_lt_of_ge (h₂.2.trans hle)) h₁.1
    · have hle := slope_U_strictAnti.antitone (show j'+1 ≤ j by omega)
      exact (not_lt_of_ge (h₁.2.trans hle)) h₂.1
  rw [← hs] at heq
  have hv := congrArg (det (U j)) heq
  have hu := congrArg (fun x => det x (U (j+1))) heq
  simp only [point, det_U_blend_left] at hv
  simp only [point, det_U_blend_right] at hu
  omega

/-- Removing upper-convergent summands reduces both denominator and error. -/
lemma rowPoint_truncate {n r : ℕ} (hn : 0 < n) (hnr : n < r) (l : ℕ) :
    ∃ k, (rowPoint n k).1 < (rowPoint r l).1 ∧
      err (rowPoint n k) < err (rowPoint r l) := by
  let j := l/r
  let a := l%r
  let b := n-(r-a)
  have ha : a < r := Nat.mod_lt _ (by omega)
  have hb : b < n := by dsimp [b]; omega
  have hba : b ≤ a := by dsimp [b]; omega
  have hnb : (n : ℤ) - b ≤ (r : ℤ) - a := by dsimp [b]; omega
  have hstrict : b < a ∨ (n : ℤ)-b < (r : ℤ)-a := by omega
  refine ⟨n*j+b, ?_⟩
  rw [rowPoint_at hb]
  change (point n j b).1 < (point r j a).1 ∧ err (point n j b) < err (point r j a)
  have hbaZ : (b : ℤ) ≤ (a : ℤ) := by omega
  have hbaR : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hba
  have hnbR : (((n : ℤ) - b : ℤ) : ℝ) ≤ (((r : ℤ) - a : ℤ) : ℝ) := by
    exact_mod_cast hnb
  rcases hstrict with hlt | hlt
  · have hltZ : (b : ℤ) < (a : ℤ) := by omega
    have hltR : (b : ℝ) < (a : ℝ) := by exact_mod_cast hlt
    constructor
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right hnb (U_den_pos _).le)
        (mul_lt_mul_of_pos_right hltZ (U_den_pos _))
    · simp only [point, err_blend, Int.cast_natCast]
      exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right hnbR (err_U_pos _).le)
        (mul_lt_mul_of_pos_right hltR (err_U_pos _))
  · have hltR : (((n : ℤ) - b : ℤ) : ℝ) < (((r : ℤ) - a : ℤ) : ℝ) := by
      exact_mod_cast hlt
    constructor
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right hlt (U_den_pos _))
        (mul_le_mul_of_nonneg_right hbaZ (U_den_pos _).le)
    · simp only [point, err_blend, Int.cast_natCast]
      exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right hltR (err_U_pos _))
        (mul_le_mul_of_nonneg_right hbaR (err_U_pos _).le)

end OMA.A143515




namespace OMA.A143515

noncomputable abbrev frac (q : ℕ) := Int.fract ((q : ℝ) * Real.goldenRatio)

noncomputable abbrev numerator (q : ℕ) : ℕ := ⌊(q : ℝ) * Real.goldenRatio⌋₊ + 1

def SuccessorIdentity (n q r : ℕ) : Prop :=
  (∃ m, 1 ≤ m ∧
    (((numerator r : ℤ) - (numerator q : ℤ) : ℤ) : ℚ) /
      (((r : ℤ) - (q : ℤ) : ℤ) : ℚ) = (Nat.fib (m + 1) : ℚ) / (Nat.fib m : ℚ)) ∧
  (numerator q : ℤ) * (r : ℤ) - (q : ℤ) * (numerator r : ℤ) = n

structure SailGeometry where
  layer : ℕ → ℕ → Prop
  positive : ∀ {n q}, layer n q → 0 < n ∧ 0 < q
  classify : ∀ {q}, 0 < q → ∃ n, layer n q
  unique : ∀ {n m q}, layer n q → layer m q → n = m
  unbounded : ∀ {n}, 0 < n → ∀ b, ∃ q, layer n q ∧ b < q
  order : ∀ {n q r}, layer n q → layer n r → (q < r ↔ frac q < frac r)
  truncate : ∀ {n m q}, 0 < n → n < m → layer m q →
    ∃ r, layer n r ∧ r < q ∧ frac q < frac r
  adjacent : ∀ {n q r}, layer n q → layer n r → q < r →
    (∀ s, layer n s → q < s → s < r → False) → SuccessorIdentity n q r

private def available (D : ℕ → ℕ → ℕ) (n q : ℕ) : Prop :=
  0 < q ∧ ∀ m, 1 ≤ m → m < n → ∀ j, 1 ≤ j → D m j ≠ q

private def exactRow (g : SailGeometry) (D : ℕ → ℕ → ℕ) (n : ℕ) : Prop :=
  (∀ k, 1 ≤ k → g.layer n (D n k)) ∧
  (∀ q, g.layer n q → ∃ k, 1 ≤ k ∧ D n k = q)

private theorem available_iff (g : SailGeometry) {D : ℕ → ℕ → ℕ} {n q : ℕ}
    (previous : ∀ m, m < n → 1 ≤ m → exactRow g D m) :
    available D n q ↔ ∃ m, n ≤ m ∧ g.layer m q := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := g.classify h.1
    refine ⟨m, ?_, hm⟩
    by_contra! hmn
    obtain ⟨k, hk, hEq⟩ := (previous m hmn (g.positive hm).1).2 q hm
    exact h.2 m (g.positive hm).1 hmn k hk hEq
  · rintro ⟨m, hnm, hm⟩
    refine ⟨(g.positive hm).2, fun i hi hin k hk he => ?_⟩
    have hqi := (previous i hin hi).1 k hk
    rw [he] at hqi
    have := g.unique hqi hm
    omega

private theorem inf_on_layer (g : SailGeometry) {D : ℕ → ℕ → ℕ} {n : ℕ}
    (hn : 0 < n) (previous : ∀ m, m < n → 1 ≤ m → exactRow g D m)
    (p : ℕ → Prop) (mono : ∀ {q r}, frac q < frac r → p q → p r)
    (existsLayer : ∃ q, g.layer n q ∧ p q) :
    g.layer n (sInf {q : ℕ | available D n q ∧ p q}) := by
  let s : Set ℕ := {q | available D n q ∧ p q}
  obtain ⟨w, hw, hw'⟩ := existsLayer
  have hns : s.Nonempty := ⟨w, (available_iff g previous).2 ⟨n, le_rfl, hw⟩, hw'⟩
  have ht : sInf s ∈ s := Nat.sInf_mem hns
  obtain ⟨m, hnm, hm⟩ := (available_iff g previous).1 ht.1
  by_cases h : m = n
  · simpa [h, s] using hm
  · obtain ⟨r, hr, hrt, hfrac⟩ := g.truncate hn (by omega : n < m) hm
    have hrmem : r ∈ s := ⟨(available_iff g previous).2 ⟨n, le_rfl, hr⟩, mono hfrac ht.2⟩
    have := Nat.sInf_le hrmem
    omega

private def FirstRule (D : ℕ → ℕ → ℕ) : Prop :=
  ∀ n, 1 ≤ n → D n 1 = sInf {q : ℕ | available D n q}

private def NextRule (D : ℕ → ℕ → ℕ) : Prop :=
  ∀ n k, 1 ≤ n → 1 ≤ k →
    D n (k + 1) = sInf {q : ℕ | available D n q ∧ frac (D n k) < frac q}

private theorem next_properties (g : SailGeometry) {D : ℕ → ℕ → ℕ} (next : NextRule D)
    {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hcur : g.layer n (D n k))
    (previous : ∀ m, m < n → 1 ≤ m → exactRow g D m) :
    g.layer n (D n (k + 1)) ∧ D n k < D n (k + 1) ∧
      ∀ s, g.layer n s → D n k < s → s < D n (k + 1) → False := by
  let choices : Set ℕ := {q | available D n q ∧ frac (D n k) < frac q}
  have heq : D n (k + 1) = sInf choices := next n k hn hk
  have hchoice (q) (h : g.layer n q) (hlt : D n k < q) : q ∈ choices :=
    ⟨(available_iff g previous).2 ⟨n, le_rfl, h⟩, (g.order hcur h).1 hlt⟩
  obtain ⟨q, hq, hbound⟩ := g.unbounded hn (D n k)
  have hm : sInf choices ∈ choices := Nat.sInf_mem ⟨q, hchoice q hq hbound⟩
  have hsuccess : g.layer n (D n (k + 1)) := by
    rw [heq]
    exact inf_on_layer g hn previous (fun r => frac (D n k) < frac r)
      (fun h₁ h₂ => h₂.trans h₁) ⟨q, hq, (g.order hcur hq).1 hbound⟩
  have hfrac : frac (D n k) < frac (D n (k + 1)) := heq.symm ▸ hm.2
  refine ⟨hsuccess, (g.order hcur hsuccess).2 hfrac, fun s hs hBefore hAfter => ?_⟩
  have hmin : sInf choices ≤ s := Nat.sInf_le (hchoice s hs hBefore)
  omega

private theorem rows (g : SailGeometry) {D : ℕ → ℕ → ℕ}
    (first : FirstRule D) (next : NextRule D) : ∀ n, 1 ≤ n → exactRow g D n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n previous =>
    intro hn
    have hav (q) (hq : g.layer n q) : available D n q :=
      (available_iff g previous).2 ⟨n, le_rfl, hq⟩
    have hfirst : g.layer n (D n 1) := by
      rw [first n hn]
      have h := inf_on_layer g hn previous (fun _ => True)
        (fun _ _ => trivial) (by
          obtain ⟨q, hq, _⟩ := g.unbounded hn 0
          exact ⟨q, hq, trivial⟩)
      simpa only [and_true] using h
    have hrow : ∀ k, 1 ≤ k → g.layer n (D n k) ∧ k ≤ D n k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact ⟨hfirst, (g.positive hfirst).2⟩
      | succ k hk ih =>
        obtain ⟨hl, hlt, _⟩ := next_properties g next hn hk ih.1 previous
        exact ⟨hl, by omega⟩
    refine ⟨fun k hk => (hrow k hk).1, ?_⟩
    intro q hq
    by_contra! missing
    have hstays : ∀ k, 1 ≤ k → D n k < q := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        have hmin : sInf {q | available D n q} ≤ q := Nat.sInf_le (hav q hq)
        have hne := missing 1 le_rfl
        rw [first n hn] at hne ⊢
        omega
      | succ k hk ih =>
        have hfrac := (g.order (hrow k hk).1 hq).1 ih
        have hmin : sInf {q : ℕ | available D n q ∧ frac (D n k) < frac q} ≤ q :=
          Nat.sInf_le ⟨hav q hq, hfrac⟩
        have hne := missing (k + 1) (by omega : 1 ≤ k + 1)
        rw [next n k hn hk] at hne ⊢
        omega
    have hsize := (hrow (q + 1) (by omega)).2
    have := hstays (q + 1) (by omega)
    omega

theorem solve_with_sail (g : SailGeometry) : type_of% @OMA.S_oeis_a143515.main := by
  intro D first next n k hn hk
  change FirstRule D at first
  have next' : NextRule D := by
    intro i j hi hj
    rw [next i j hi hj]
    congr 1
    ext q
    simp only [Set.mem_ofPred_eq, available, frac, and_assoc]
  have hcur := (rows g first next' n hn).1 k hk
  have previous (m : ℕ) (_ : m < n) (hm : 1 ≤ m) := rows g first next' m hm
  obtain ⟨hl, hlt, adjacent⟩ := next_properties g next' hn hk hcur previous
  exact g.adjacent hcur hl hlt adjacent

end OMA.A143515


namespace OMA.A143515

noncomputable def pointOf (q : ℕ) : ℤ × ℤ := (q, numerator q)

private theorem numerator_cast (q : ℕ) :
    (numerator q : ℤ) = ⌊(q : ℝ) * Real.goldenRatio⌋ + 1 := by
  rw [numerator, Nat.cast_add, Nat.cast_one,
    Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg _) Real.goldenRatio_pos.le)]

private theorem error_of_point (q : ℕ) : err (pointOf q) = 1 - frac q := by
  change ((numerator q : ℤ) : ℝ) - ((q : ℤ) : ℝ) * Real.goldenRatio = _
  rw [numerator_cast, Int.cast_add, Int.cast_one, Int.cast_natCast]
  unfold frac Int.fract
  ring

private theorem error_of_point_bounds {q : ℕ} (hq : 0 < q) :
    0 < err (pointOf q) ∧ err (pointOf q) < 1 := by
  rw [error_of_point]
  have h := Real.goldenRatio_irrational.natCast_mul hq.ne'
  have hf : 0 < frac q := by
    apply Int.fract_pos.mpr
    intro heq
    exact h ⟨((⌊(q : ℝ) * Real.goldenRatio⌋ : ℤ) : ℚ),
      by simpa only [Rat.cast_intCast] using heq.symm⟩
  exact ⟨sub_pos.mpr (Int.fract_lt_one _), sub_lt_self _ hf⟩

private theorem strip_point_eq (x : ℤ × ℤ) (hx : 0 < x.1) (he : 0 < err x)
    (he' : err x < 1) : pointOf x.1.toNat = x := by
  have hq : (x.1.toNat : ℤ) = x.1 := Int.toNat_of_nonneg hx.le
  have hr : (x.1.toNat : ℝ) = (x.1 : ℝ) := by exact_mod_cast hq
  have hf : ⌊(x.1.toNat : ℝ) * Real.goldenRatio⌋ = x.2 - 1 := by
    rw [Int.floor_eq_iff, hr, Int.cast_sub, Int.cast_one]
    unfold err at he he'
    constructor <;> linarith
  apply Prod.ext
  · exact hq
  · change (numerator x.1.toNat : ℤ) = x.2
    rw [numerator_cast, hf, sub_add_cancel]

private def OnLayer (n q : ℕ) : Prop :=
  0 < n ∧ 0 < q ∧ ∃ k, rowPoint n k = pointOf q

private theorem layer_of_index {n : ℕ} (hn : 0 < n) (k : ℕ)
    (hsmall : err (rowPoint n k) < 1) : OnLayer n (rowPoint n k).1.toNat := by
  have hd := rowPoint_den_pos hn k
  have hid := strip_point_eq (rowPoint n k) hd (rowPoint_err_pos hn k) hsmall
  exact ⟨hn, by omega, k, hid.symm⟩

private theorem layer_available {n : ℕ} (hn : 0 < n) (b : ℕ) :
    ∃ q, OnLayer n q ∧ b < q := by
  obtain ⟨k, hk⟩ := rowPoint_small_err hn (by norm_num : (0 : ℝ) < 1)
  let j := max k b
  have hj : err (rowPoint n j) < 1 :=
    lt_of_le_of_lt ((rowPoint_err_strictAnti hn).antitone (le_max_left k b)) hk
  have hb : (b : ℤ) < (rowPoint n j).1 :=
    lt_of_le_of_lt (by exact_mod_cast le_max_right k b) (rowPoint_index_lt_den hn j)
  exact ⟨_, layer_of_index hn j hj, by omega⟩

private theorem layer_order {n q r : ℕ} (hq : OnLayer n q) (hr : OnLayer n r) :
    q < r ↔ frac q < frac r := by
  obtain ⟨hn, _, k, hk⟩ := hq
  obtain ⟨_, _, l, hl⟩ := hr
  have hd : ((q : ℤ) < (r : ℤ)) ↔ k < l := by
    simpa only [hk, hl, pointOf] using
      (rowPoint_den_strictMono hn).lt_iff_lt (a := k) (b := l)
  have he : frac q < frac r ↔ k < l := by
    constructor
    · intro hf
      by_contra! h
      have ho := (rowPoint_err_strictAnti hn).antitone h
      change err (rowPoint n k) ≤ err (rowPoint n l) at ho
      rw [hk, hl, error_of_point, error_of_point] at ho
      linarith
    · intro h
      have ho := rowPoint_err_strictAnti hn h
      change err (rowPoint n l) < err (rowPoint n k) at ho
      rw [hk, hl, error_of_point, error_of_point] at ho
      linarith
  exact (Int.ofNat_lt).symm.trans (hd.trans he.symm)

private theorem layer_truncate {n m q : ℕ} (hn : 0 < n) (hnm : n < m) (hq : OnLayer m q) :
    ∃ r, OnLayer n r ∧ r < q ∧ frac q < frac r := by
  obtain ⟨_, hq, l, hl⟩ := hq
  obtain ⟨k, hd, he⟩ := rowPoint_truncate hn hnm l
  rw [hl] at hd he
  have hs : err (rowPoint n k) < 1 := he.trans (error_of_point_bounds hq).2
  obtain ⟨_, hpos, _, _⟩ := layer_of_index hn k hs
  let r := (rowPoint n k).1.toNat
  have hr := strip_point_eq (rowPoint n k) (rowPoint_den_pos hn k)
    (rowPoint_err_pos hn k) hs
  change pointOf r = rowPoint n k at hr
  refine ⟨r, layer_of_index hn k hs, ?_, ?_⟩
  · rw [← hr] at hd
    simpa [pointOf] using hd
  · rw [← hr, error_of_point, error_of_point] at he
    linarith

private theorem layer_adjacent {n q r : ℕ} (hq : OnLayer n q) (hr : OnLayer n r)
    (hqr : q < r) (hgap : ∀ s, OnLayer n s → q < s → s < r → False) :
    SuccessorIdentity n q r := by
  obtain ⟨hn, hqpos, k, hk⟩ := hq
  obtain ⟨_, _, l, hl⟩ := hr
  have hkl : k < l := (rowPoint_den_strictMono hn).lt_iff_lt.mp (by
    rw [hk, hl]
    change (q : ℤ) < (r : ℤ)
    exact_mod_cast hqr)
  have hs : l = k + 1 := by
    by_contra! h
    have hbetween : k + 1 < l := by omega
    have hm : err (rowPoint n (k + 1)) < 1 := by
      have he := rowPoint_err_strictAnti hn (Nat.lt_succ_self k)
      change err (rowPoint n (k + 1)) < err (rowPoint n k) at he
      rw [hk] at he
      exact he.trans (error_of_point_bounds hqpos).2
    let s := (rowPoint n (k+1)).1.toNat
    have hlower := rowPoint_den_strictMono hn (Nat.lt_succ_self k)
    have hupper := rowPoint_den_strictMono hn hbetween
    change (rowPoint n k).1 < (rowPoint n (k+1)).1 at hlower
    change (rowPoint n (k+1)).1 < (rowPoint n l).1 at hupper
    rw [hk] at hlower
    rw [hl] at hupper
    change (q : ℤ) < _ at hlower
    change _ < (r : ℤ) at hupper
    exact hgap s (layer_of_index hn (k+1) hm) (by dsimp [s]; omega) (by dsimp [s]; omega)
  subst l
  have hd := rowPoint_diff hn k
  rw [hk, hl] at hd
  have hd₁ := congrArg Prod.fst hd
  have hd₂ := congrArg Prod.snd hd
  change (r : ℤ) - (q : ℤ) = (Nat.fib (2*(k/n)+3) : ℤ) at hd₁
  change (numerator r : ℤ) - (numerator q : ℤ) =
    (Nat.fib (2*(k/n)+4) : ℤ) at hd₂
  refine ⟨⟨2*(k/n)+3, by omega, ?_⟩, ?_⟩
  · rw [hd₁, hd₂, Int.cast_natCast, Int.cast_natCast]
  · have h := rowPoint_det hn k
    rw [hk, hl] at h
    exact h

private def fibonacciSail : SailGeometry where
  layer := OnLayer
  positive h := ⟨h.1, h.2.1⟩
  classify := by
    intro q hq
    have h := error_of_point_bounds hq
    obtain ⟨n, hn, k, hk⟩ :=
      rowPoint_cover (pointOf q) (by
        change (0 : ℤ) < (q : ℤ)
        exact_mod_cast hq) h.1 h.2
    exact ⟨n, hn, hq, k, hk⟩
  unique := by
    rintro n m q ⟨hn, _, k, hk⟩ ⟨hm, _, l, hl⟩
    exact rowPoint_layer_unique hn hm (hk.trans hl.symm)
  unbounded := layer_available
  order := layer_order
  truncate := layer_truncate
  adjacent := layer_adjacent

theorem solution : type_of% @OMA.S_oeis_a143515.main :=
  solve_with_sail fibonacciSail

end OMA.A143515

theorem OMA.solution : type_of% @OMA.S_oeis_a143515.main :=
  OMA.A143515.solution
