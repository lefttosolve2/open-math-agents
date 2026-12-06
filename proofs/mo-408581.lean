import OMAStatements.S_mo_408581

private def fastChoose (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => (fastChoose n k * (n - k)) / (k + 1)

private lemma fastChoose_eq (n k : ℕ) : fastChoose n k = Nat.choose n k := by
  induction k with
  | zero => simp [fastChoose]
  | succ k ih =>
    simp only [fastChoose, ih]
    rw [← Nat.choose_succ_right_eq n k, Nat.mul_div_left _ (Nat.succ_pos k)]

private def numR (k x : ℕ) : ℕ :=
  (List.range k).foldl (fun acc j =>
    let j1 := j + 1
    acc * (x + j1) ^ (min j1 (k - j1))) 1

private def denR (k : ℕ) : ℕ :=
  (List.range k).foldl (fun acc j =>
    let j1 := j + 1
    acc * j1 ^ (min j1 (k - j1))) 1

private lemma foldl_mul_eq_prod_rat (k : ℕ) (g : ℕ → ℚ) :
    (List.range k).foldl (fun acc j => acc * g (j + 1)) 1 = ∏ j ∈ Finset.Icc 1 k, g j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), mul_comm]

private lemma foldl_mul_eq_prod_nat (k : ℕ) (g : ℕ → ℕ) :
    (List.range k).foldl (fun acc j => acc * g (j + 1)) 1 = ∏ j ∈ Finset.Icc 1 k, g j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), mul_comm]

private lemma denR_pos (k : ℕ) : 0 < denR k := by
  unfold denR
  rw [foldl_mul_eq_prod_nat k (fun j => j ^ (min j (k - j)))]
  refine Finset.prod_pos fun j hj => ?_
  simp only [Finset.mem_Icc] at hj
  exact pow_pos hj.1 _

private lemma r_mul_denR (k x : ℕ) :
    OMA.S_mo_408581.r k x * (denR k : ℚ) = (numR k x : ℚ) := by
  unfold OMA.S_mo_408581.r denR numR
  rw [foldl_mul_eq_prod_nat k (fun j => j ^ (min j (k - j))),
    foldl_mul_eq_prod_nat k (fun j => (x + j) ^ (min j (k - j)))]
  push_cast
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj => ?_
  simp only [Finset.mem_Icc] at hj
  have hj0 : (j : ℚ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
  rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hj0)]

private def det1 (f : ℕ → ℕ → ℤ) : ℤ := f 0 0

private def det2 (f : ℕ → ℕ → ℤ) : ℤ :=
  f 0 0 * f 1 1 - f 0 1 * f 1 0

private def det3 (f : ℕ → ℕ → ℤ) : ℤ :=
  f 0 0 * (f 1 1 * f 2 2 - f 1 2 * f 2 1) -
  f 0 1 * (f 1 0 * f 2 2 - f 1 2 * f 2 0) +
  f 0 2 * (f 1 0 * f 2 1 - f 1 1 * f 2 0)

private def det4 (f : ℕ → ℕ → ℤ) : ℤ :=
  f 0 0 * det3 (fun i j => f (i + 1) (j + 1)) -
  f 0 1 * det3 (fun i j => f (i + 1) (if j == 0 then 0 else j + 1)) +
  f 0 2 * det3 (fun i j => f (i + 1) (if j < 2 then j else j + 1)) -
  f 0 3 * det3 (fun i j => f (i + 1) j)

private def entryZ (k x i j : ℕ) : ℤ :=
  (fastChoose (x + k / 2 + i + j) (k / 2 + j) : ℤ)

private def fastDZ (k x : ℕ) : ℤ :=
  let m := (k - 1) / 2 + 1
  if m == 1 then det1 (entryZ k x)
  else if m == 2 then det2 (entryZ k x)
  else if m == 3 then det3 (entryZ k x)
  else det4 (entryZ k x)

private lemma fastDZ_eq (k x : ℕ) (hk1 : 1 ≤ k) (hk7 : k ≤ 7) :
    (fastDZ k x : ℚ) = OMA.S_mo_408581.D k x := by
  unfold OMA.S_mo_408581.D fastDZ entryZ
  have hentry : ∀ i j : ℕ,
      ((fastChoose (x + k / 2 + i + j) (k / 2 + j) : ℤ) : ℚ) =
        ((Nat.choose (x + k / 2 + i + j) (k / 2 + j) : ℕ) : ℚ) := by
    intro i j; rw [fastChoose_eq]; norm_cast
  have hm : (k - 1) / 2 + 1 = 1 ∨ (k - 1) / 2 + 1 = 2 ∨
      (k - 1) / 2 + 1 = 3 ∨ (k - 1) / 2 + 1 = 4 := by omega
  rcases hm with h1 | h2 | h3 | h4
  · rw [h1]
    simp only [BEq.rfl, ↓reduceIte, det1, hentry]
    rw [Matrix.det_fin_one]
    rfl
  · rw [h2]
    simp only [show (2 == 1) = false by rfl, Bool.false_eq_true, ↓reduceIte, BEq.rfl, det2,
      Int.cast_sub, Int.cast_mul, hentry]
    rw [Matrix.det_fin_two]
    rfl
  · rw [h3]
    simp only [show (3 == 1) = false by rfl, show (3 == 2) = false by rfl, Bool.false_eq_true,
      ↓reduceIte, BEq.rfl, det3, Int.cast_add, Int.cast_sub, Int.cast_mul, hentry]
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
    ring
  · rw [h4]
    simp only [show (4 == 1) = false by rfl, show (4 == 2) = false by rfl,
      show (4 == 3) = false by rfl, Bool.false_eq_true, ↓reduceIte, det4, det3,
      Int.cast_add, Int.cast_sub, Int.cast_mul, hentry]
    rw [Matrix.det_succ_row_zero (n := 3), Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 4) : ℕ) = 3 by rfl, pow_zero, pow_one, one_mul, neg_mul,
      Matrix.submatrix_apply, Matrix.of_apply, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Matrix.det_fin_three,
      Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
    norm_num
    ring

private def checkAll : Bool :=
  (List.range 7).all fun i =>
    let k := i + 1
    (List.range 9).all fun x => (numR k x : ℤ) == (denR k : ℤ) * fastDZ k x

private theorem chk_ok : checkAll = true := by decide

theorem OMA.solution : type_of% @OMA.S_mo_408581.main := by
  intro k x hk1 hk7 hx
  have hc := chk_ok
  unfold checkAll at hc
  rw [List.all_eq_true] at hc
  have h1 := hc (k - 1) (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h1
  have h2 := h1 x (List.mem_range.mpr (by omega))
  rw [show k - 1 + 1 = k by omega, beq_iff_eq] at h2
  have hq : (numR k x : ℚ) = (denR k : ℚ) * (fastDZ k x : ℚ) := by exact_mod_cast h2
  rw [← r_mul_denR k x, fastDZ_eq k x hk1 hk7] at hq
  have hden0 : (denR k : ℚ) ≠ 0 := by exact_mod_cast (denR_pos k).ne'
  exact mul_right_cancel₀ hden0 (by rw [hq, mul_comm])
