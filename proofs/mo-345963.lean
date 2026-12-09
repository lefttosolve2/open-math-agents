import OMAStatements.S_mo_345963


namespace OMA.S_mo_345963
open Filter Matrix
open scoped Topology

set_option maxHeartbeats 60000 in
set_option maxRecDepth 192 in
private theorem tower_mono (m : ℕ) : Monotone (tower m) := by
  induction m with
  | zero => exact monotone_id
  | succ m ih => exact Real.exp_monotone.comp ih

set_option maxHeartbeats 60000 in
set_option maxRecDepth 192 in
private theorem tower_step (x : ℝ) (m : ℕ) : tower m x + 1 ≤ tower (m+1) x := by
  change tower m x + 1 ≤ Real.exp (tower m x)
  exact Real.add_one_le_exp _

set_option maxHeartbeats 60000 in
set_option maxRecDepth 192 in
private theorem tower_ge (x : ℝ) (m : ℕ) : x + m ≤ tower m x := by
  induction m with
  | zero => simp [tower]
  | succ m ih => push_cast; linarith only [ih, tower_step x m]

set_option maxHeartbeats 60000 in
set_option maxRecDepth 192 in
private theorem exp_diff {a b : ℝ} (hab : a ≤ b) :
    Real.exp a * (b-a) ≤ Real.exp b - Real.exp a := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b-a)) (Real.exp_nonneg a)
  rw [← Real.exp_add, show a+(b-a)=b by ring] at h
  linarith only [h]

set_option maxHeartbeats 60000 in
set_option maxRecDepth 192 in
private theorem gap (m : ℕ) : tower (m+1) (3/2) + 1 < tower (m+1) 2 := by
  induction m with
  | zero =>
    change Real.exp (3/2) + 1 < Real.exp 2
    linarith only [exp_diff (a := 3/2) (b := 2) (by norm_num), Real.add_one_le_exp (3/2)]
  | succ m ih =>
    change Real.exp (tower (m+1) (3/2)) + 1 < Real.exp (tower (m+1) 2)
    have h := exp_diff (a := tower (m+1) (3/2)) (b := tower (m+1) 2) (by linarith only [ih])
    have h₁ := Real.add_one_le_exp (tower (m+1) (3/2))
    have h₂ := tower_ge (3/2) (m+1)
    have h₃ := mul_lt_mul_of_pos_left (show 1 < tower (m+1) 2 - tower (m+1) (3/2) by linarith only [ih])
      (Real.exp_pos (tower (m+1) (3/2)))
    have h₄ : (0:ℝ) ≤ (m+1 : ℕ) := Nat.cast_nonneg _
    linarith only [h,h₁,h₂,h₃,h₄]

set_option maxHeartbeats 60000 in
set_option maxRecDepth 192 in
private theorem double_lt (m : ℕ) : 2*tower (m+2) (3/2) < tower (m+2) 2 := by
  change 2*Real.exp (tower (m+1) (3/2)) < Real.exp (tower (m+1) 2)
  have hh := Real.exp_lt_exp.mpr (gap m)
  rw [Real.exp_add] at hh
  have h := mul_le_mul_of_nonneg_left (show 2 ≤ Real.exp 1 by linarith only [Real.add_one_le_exp 1])
    (Real.exp_nonneg (tower (m+1) (3/2)))
  linarith only [hh,h]

set_option maxHeartbeats 60000 in
set_option maxRecDepth 192 in
private theorem square_lt (m : ℕ) : tower (m+3) (3/2)^2 < tower (m+3) 2 := by
  change Real.exp (tower (m+2) (3/2))^2 < Real.exp (tower (m+2) 2)
  rw [pow_two, ← Real.exp_add]
  apply Real.exp_lt_exp.mpr
  linarith only [double_lt m]

set_option maxHeartbeats 60000 in
set_option maxRecDepth 192 in
private theorem iter_lower (m : ℕ) (x : ℝ) (hx : tower m (3/2) < x) :
    (3/2 : ℝ) < iterLog m x := by
  induction m generalizing x with
  | zero => exact hx
  | succ m ih =>
    change (3/2 : ℝ) < iterLog m (Real.log x)
    apply ih
    change Real.exp (tower m (3/2)) < x at hx
    simpa only [Real.log_exp] using (Real.log_lt_log (Real.exp_pos _) hx)

set_option maxHeartbeats 60000 in
set_option maxRecDepth 192 in
private theorem root_abs (m : ℕ) (x : ℝ) (hx : Polynomial.IsRoot (A (m+3)).charpoly x) :
    tower (m+3) (3/2) < |x| := by
  have hA : 2 ≤ tower (m+3) 1 := by
    have h := tower_ge 1 (m+3)
    push_cast at h
    linarith only [h, Nat.cast_nonneg (α := ℝ) m]
  have hB : 0 ≤ tower (m+3) 2 := Real.exp_nonneg _
  have ht : tower (m+3) 1 ≤ tower (m+3) (3/2) := tower_mono _ (by norm_num)
  have hbound := square_lt m
  have he : x^2 - tower (m+3) 1*x - tower (m+3) 1 * tower (m+3) 2 = 0 := by
    simpa [Polynomial.IsRoot, Matrix.charpoly_fin_two, A, Matrix.trace, Matrix.det_fin_two,
      Fin.sum_univ_two, sub_eq_add_neg] using hx
  by_contra! hh
  have hA0 : 0 ≤ tower (m+3) 1 := le_trans (by norm_num) hA
  have ht0 : 0 ≤ tower (m+3) (3/2) := hA0.trans ht
  have hs : |x| * |x| ≤ tower (m+3) (3/2) * tower (m+3) (3/2) :=
    mul_le_mul hh hh (abs_nonneg _) ht0
  have hs' : x^2 = |x| * |x| := by rw [← pow_two, sq_abs]
  have hx' : -x ≤ tower (m+3) (3/2) := (neg_le_abs x).trans hh
  have hmul : tower (m+3) 1 * (-x) ≤ tower (m+3) (3/2) * tower (m+3) (3/2) := by
    refine le_trans (mul_le_mul_of_nonneg_left hx' hA0) ?_
    exact mul_le_mul_of_nonneg_right ht ht0
  have hmul' := mul_le_mul_of_nonneg_right hA hB
  rw [pow_two] at hbound
  linarith only [hs,hs',hmul,hmul',he,hbound]

end OMA.S_mo_345963

open OMA.S_mo_345963 Filter in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_mo_345963.main := by
  intro f hf hlim
  have hlow := hlim.eventually (Ioi_mem_nhds (show (1/2:ℝ) < 1 by norm_num))
  have hhigh := hlim.eventually (Iio_mem_nhds (show (1:ℝ) < 3/2 by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlow.and hhigh)
  have hgood := hN (N+3) (by omega)
  change (1/2:ℝ) < signedValue (N+3) (f (N+3)) ∧ signedValue (N+3) (f (N+3)) < 3/2 at hgood
  have hp := iter_lower _ _ (root_abs N (f (N+3)) (hf (N+3)))
  rcases lt_trichotomy (f (N+3)) 0 with hn | hz | hpos
  · simp [signedValue, sign_neg hn] at hgood
    linarith
  · norm_num [signedValue, hz] at hgood
  · simp [signedValue, sign_pos hpos] at hgood
    linarith
