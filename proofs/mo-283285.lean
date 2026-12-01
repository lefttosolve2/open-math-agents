import OMAStatements.S_mo_283285

open OMA.S_mo_283285

namespace BlockExample

/-- A symmetric two-by-two Toeplitz block with diagonal d and off-diagonal e. -/
private def T (d e : ℝ) : Square 2 := !![d, e; e, d]

private lemma toeplitz (d e : ℝ) : TridiagonalToeplitz (T d e) := by
  refine ⟨d, e, e, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma commute (d e f g : ℝ) : Commute (T d e) (T f g) := by
  change T d e * T f g = T f g * T d e
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma det_two (d e x : ℝ) : detAt (T d e) x = (x-d)^2 - e^2 := by
  simp [detAt, T, Matrix.det_fin_two]
  ring

/-- The symmetric and antisymmetric directions give the two quadratic factors. -/
private lemma det_four (c x : ℝ) :
    detAt (block (T 4 2) (T 2 2) (T 15 c)) x =
      ((x-6)*(x-15-c)+16)*((x-2)*(x-15+c)) := by
  let P : Square 4 := !![x-4, -2, -2, -2; -2, x-4, -2, -2;
                         2, 2, x-15, -c; 2, 2, -c, x-15]
  have h : x • (1 : Square 4) - block (T 4 2) (T 2 2) (T 15 c) = P := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, block, T, Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv,
        Matrix.fromBlocks, Matrix.one_apply, Fin.addCases] <;>
      first | rfl | exact neg_neg (2 : ℝ)
  change (x • (1 : Square 4) - block (T 4 2) (T 2 2) (T 15 c)).det = _
  rw [h, Matrix.det_succ_row_zero]
  simp [P, Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  ring

private lemma first (x : ℝ) : detAt (block (T 4 2) (T 2 2) (T 15 1)) x =
    (x-2)*(x-8)*(x-14)^2 := by rw [det_four]; ring

private lemma second (x : ℝ) : detAt (block (T 4 2) (T 2 2) (T 15 (-1))) x =
    (x-2)*(x-10)^2*(x-16) := by rw [det_four]; ring

end BlockExample

open BlockExample in
theorem OMA.solution : type_of% @OMA.S_mo_283285.main := by
  refine ⟨2, T 4 2, T 2 2, T 15 1, T 15 (-1), 14, 16, toeplitz .., toeplitz ..,
    toeplitz .., toeplitz .., ?_, commute .., commute .., commute .., commute ..,
    commute .., ?_, ?_, ?_, by norm_num⟩
  · norm_num [T, Matrix.det_fin_two]
  · intro x
    rw [det_two, det_two]
    ring
  · constructor
    · change detAt _ 14 = 0
      rw [first]; norm_num
    · intro x hx
      change detAt _ x = 0 at hx
      rw [first] at hx
      rcases mul_eq_zero.mp hx with ha | hb
      · rcases mul_eq_zero.mp ha with h | h <;> linarith
      · have := pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp hb
        linarith
  · constructor
    · change detAt _ 16 = 0
      rw [second]; norm_num
    · intro x hx
      change detAt _ x = 0 at hx
      rw [second] at hx
      rcases mul_eq_zero.mp hx with ha | hb
      · rcases mul_eq_zero.mp ha with h | h
        · linarith
        · have := pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp h
          linarith
      · linarith

