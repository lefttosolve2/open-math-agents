import OMAStatements.S_mo_345963

open Filter Function Matrix Module.End OMA.S_mo_345963
open scoped Topology

private theorem tower_lower (x : ℝ) (m : ℕ) : x ≤ (Real.exp^[m]) x := by
  induction m with
  | zero => exact le_rfl
  | succ m hm =>
    rw [iterate_succ_apply']
    linarith [Real.add_one_le_exp ((Real.exp^[m]) x)]

private theorem tower_gap (m : ℕ) : 2 * (Real.exp^[m]) 2 ≤ (Real.exp^[m]) 4 := by
  induction m with
  | zero => norm_num
  | succ m hm =>
    rw [iterate_succ_apply', iterate_succ_apply']
    have h := Real.exp_le_exp_of_le hm
    rw [two_mul, Real.exp_add] at h
    have hlarge : 2 ≤ Real.exp ((Real.exp^[m]) 2) := by
      linarith [tower_lower 2 m, Real.add_one_le_exp ((Real.exp^[m]) 2)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hlarge) (Real.exp_pos ((Real.exp^[m]) 2)).le]

private theorem eigenvalue_formula {m : ℕ} {v : ℝ}
    (hv : HasEigenvalue (coprimeMatrix 2 m (-2)).toLin' v) :
    v * (v - (Real.exp^[m]) 1) = (Real.exp^[m]) 1 * (Real.exp^[m]) 4 := by
  have h := (hasEigenvalue_iff_isRoot_charpoly _ _).mp hv
  rw [charpoly_toLin', Polynomial.IsRoot, eval_charpoly, Matrix.det_fin_two] at h
  have hp : (2 : ℂ) ^ (2 : ℂ) = (2 : ℂ) ^ (2 : ℕ) := by
    exact Complex.cpow_natCast 2 2
  have hfour : (1 / (2 : ℂ) ^ (-(2 : ℂ))).re = 4 := by
    rw [Complex.cpow_neg, hp, div_inv_eq_mul, one_mul]
    norm_num [pow_two, Complex.mul_re]
  have heval : ((2 : ℂ) ^ (-(2 : ℂ))).re / Complex.normSq ((2 : ℂ) ^ (-(2 : ℂ))) = 4 := by
    simpa only [Complex.div_re, Complex.one_re, Complex.one_im, one_mul, zero_mul, zero_div, add_zero]
      using hfour
  norm_num [coprimeMatrix, Matrix.scalar_apply, Matrix.diagonal_apply, heval] at h
  nlinarith

private theorem large_eigenvalue {m : ℕ} (hm : 0 < m) {v : ℝ}
    (hv : HasEigenvalue (coprimeMatrix 2 m (-2)).toLin' v) :
    (Real.exp^[m]) 2 ≤ |v| := by
  let a := (Real.exp^[m]) 1
  let b := (Real.exp^[m]) 4
  let c := (Real.exp^[m]) 2
  have ha : 2 < a := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    change 2 < (Real.exp^[k.succ]) 1
    rw [iterate_succ_apply']
    exact Real.exp_one_gt_two.trans_le
      (Real.exp_le_exp_of_le (tower_lower 1 k))
  have hac : a ≤ c := (Real.exp_monotone.iterate m) (by norm_num)
  have hcb : c ^ 2 ≤ b := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    change ((Real.exp^[k.succ]) 2) ^ 2 ≤ (Real.exp^[k.succ]) 4
    rw [iterate_succ_apply', iterate_succ_apply', pow_two, ← Real.exp_add, ← two_mul]
    exact Real.exp_le_exp_of_le (tower_gap k)
  have hcp : 0 < c := (by norm_num : (0 : ℝ) < 2).trans_le (tower_lower 2 m)
  have hab : 2 * c ^ 2 < a * b := by
    calc
      2 * c ^ 2 < a * c ^ 2 := by gcongr
      _ ≤ a * b := by gcongr
  have heq : v * (v - a) = a * b := eigenvalue_formula hv
  have habp : 0 ≤ a * b := (mul_nonneg (by norm_num) (sq_nonneg c)).trans hab.le
  have hprod : a * b ≤ |v| * (|v| + a) := by
    calc
      a * b = |v * (v - a)| := by rw [heq, abs_of_nonneg habp]
      _ = |v| * |v - a| := abs_mul _ _
      _ ≤ |v| * (|v| + a) := by
        gcongr
        exact (abs_sub _ _).trans_eq (by rw [abs_of_pos (by linarith : 0 < a)])
  by_contra! h
  have hle : |v| * (|v| + a) ≤ c * (c + c) := by gcongr
  linarith [show c * (c + c) = 2 * c ^ 2 by ring]

private theorem log_tower_lower (m : ℕ) {x y : ℝ} (h : (Real.exp^[m]) x ≤ y) :
    x ≤ (Real.log^[m]) y := by
  induction m generalizing y with
  | zero => exact h
  | succ m ih =>
    rw [iterate_succ_apply', ← Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le
      (by simpa only [iterate_succ_apply'] using h))] at h
    rw [iterate_succ_apply]
    exact ih h

theorem OMA.solution : type_of% @OMA.S_mo_345963.main := by
  rintro ⟨e, he, ht⟩
  have hpos := (tendsto_order.1 ht).1 0 (by norm_num)
  have hlt := (tendsto_order.1 ht).2 2 (by norm_num)
  obtain ⟨m, hm, h0, h2⟩ := (eventually_ge_atTop (1 : ℕ) |>.and (hpos.and hlt)).exists
  have hv := large_eigenvalue (by omega : 0 < m) (he m)
  have hlog := log_tower_lower m hv
  have hne : e m ≠ 0 := by
    intro h
    rw [h, abs_zero] at hv
    linarith [tower_lower 2 m]
  rcases Real.sign_apply_eq_of_ne_zero _ hne with hs | hs
  · rw [hs, neg_one_mul] at h0
    linarith
  · rw [hs, one_mul] at h2
    linarith
