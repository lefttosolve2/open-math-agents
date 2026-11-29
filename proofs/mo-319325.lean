import OMAStatements.S_mo_319325
open OMA.S_mo_319325

/-!
Original counterexample by @Git-Tim1 (PR #10756), to the statement by
@con123-gif (PR #9686). The alternating triangular Lyapunov construction
is retained. Positive definiteness uses the finite dot-product criterion
and two explicit sum-of-squares lower bounds; subsequence uniqueness uses
Mathlib's filter APIs directly. The alternating scale tends to zero by
Tendsto.if', eliminating the auxiliary squeeze estimate.
-/

open Filter Topology
open scoped MatrixOrder


private def A : Matrix (Fin 2) (Fin 2) ℝ := !![(-1 : ℝ), 1; 0, -1]

private noncomputable def s (k : ℕ) : ℝ := (1 : ℝ) / ((k : ℝ) + 1)

private noncomputable def t (k : ℕ) : ℝ :=
  if Even k then s k else (3 / 2 : ℝ) * s k

private noncomputable def S (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![s k, t k]

private noncomputable def P (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![s k ^ 2, t k ^ 2]

private noncomputable def X (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2 * s k ^ 2, -(t k ^ 2); -(t k ^ 2), 2 * t k ^ 2]

private lemma p1 (k : ℕ) : 0 < s k := by
  unfold s
  positivity

private lemma p2 (k : ℕ) : 0 < t k := by
  unfold t
  split_ifs
  · exact p1 k
  · have hs := p1 k
    linarith

private lemma p3 : hurwitz A := by
  intro z hz
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hz
  have heq : z + 1 = 0 := sq_eq_zero_iff.mp (by
    convert hz using 1; simp [Matrix.det_fin_two, A, Algebra.algebraMap_eq_smul_one]; ring)
  simp [eq_neg_of_add_eq_zero_left heq]

private lemma p4 (k : ℕ) : (P k).PosDef := by
  rw [P, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i
  · exact pow_pos (p1 k) 2
  · exact pow_pos (p2 k) 2

private lemma p5 (k : ℕ) : (X k).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j; fin_cases i <;> fin_cases j <;> simp [X]
  · intro x hx
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! h
      exact hx (by ext i; fin_cases i <;> simp [h])
    have hsum : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      rcases hne with h | h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 0), sq_nonneg (x 1)]
    have hs : 0 < s k ^ 2 := sq_pos_of_pos (p1 k)
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial]
    change 0 < x 0 * (2 * s k ^ 2 * x 0 + -(t k ^ 2) * x 1) +
      x 1 * (-(t k ^ 2) * x 0 + 2 * t k ^ 2 * x 1)
    unfold t
    split_ifs
    · nlinarith [mul_pos hs hsum, mul_nonneg hs.le (sq_nonneg (x 0 - x 1))]
    · nlinarith [mul_pos hs hsum, mul_nonneg hs.le (sq_nonneg (2 * x 0 - 3 * x 1))]

private lemma p6 (k : ℕ) : A * P k + P k * A.transpose = -(X k) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply,
      Fin.sum_univ_two, A, P, X, Matrix.diagonal_apply] <;>
    simp <;> ring

private lemma p7 (k : ℕ) : 0 ≤ S k := by
  rw [Matrix.nonneg_iff_posSemidef, S, Matrix.posSemidef_diagonal_iff]
  intro i
  fin_cases i
  · exact (p1 k).le
  · exact (p2 k).le

private lemma p8 (k : ℕ) : S k * S k = P k := by
  rw [S, P, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  fin_cases i <;> simp [sq]

private lemma p9 (k : ℕ) : CFC.sqrt (P k) = S k :=
  CFC.sqrt_unique (p8 k) (p7 k)

private lemma p10 (k : ℕ) : (S k)⁻¹ = Matrix.diagonal ![(s k)⁻¹, (t k)⁻¹] := by
  apply Matrix.inv_eq_right_inv
  rw [S, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [(p1 k).ne', (p2 k).ne']

private lemma p11 (k : ℕ) :
    normalized (P k) (X k) 0 1 = -(t k / s k) := by
  rw [normalized, p9, p10]
  simp [X, Matrix.mul_apply, Fin.sum_univ_two]
  have ht : t k ≠ 0 := (p2 k).ne'
  have hs : s k ≠ 0 := (p1 k).ne'
  field_simp

private lemma p12 : Tendsto s atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma p13 : Tendsto (fun k => s k ^ 2) atTop (𝓝 0) := by
  simpa using p12.pow 2

private lemma p14 : Tendsto (fun k => t k ^ 2) atTop (𝓝 0) := by
  have ht : Tendsto t atTop (𝓝 0) :=
    p12.if' (by simpa using p12.const_mul (3 / 2 : ℝ))
  simpa using ht.pow 2

private lemma p15 : Tendsto P atTop (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  · simpa [P] using p13
  · simp [P]
  · simp [P]
  · simpa [P] using p14

private lemma p16 : Tendsto X atTop (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  · simpa [X] using p13.const_mul (2 : ℝ)
  · simpa [X] using p14.neg
  · simpa [X] using p14.neg
  · simpa [X] using p14.const_mul (2 : ℝ)


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319325.main) := by
  intro hmain
  obtain ⟨L, hL⟩ :=
    hmain 2 (by norm_num) A p3
      X P
      p5 p4 p6
      0 0 Matrix.PosSemidef.zero Matrix.PosSemidef.zero
      Matrix.det_zero
      p16 p15
  have h01 : Tendsto (fun k => normalized (P k) (X k) 0 1)
      atTop (𝓝 (L 0 1)) :=
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hL 0) 1)
  have heven_tendsto : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    Filter.tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m (by norm_num)) tendsto_id
  have hodd_tendsto : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop :=
    Filter.tendsto_atTop_mono (fun m => show m ≤ 2 * m + 1 by omega) tendsto_id
  have heven_val :
      (fun m : ℕ => normalized (P (2 * m)) (X (2 * m)) 0 1) =
        fun _ => (-1 : ℝ) := by
    funext m
    rw [p11]
    have hsm : s (2 * m) ≠ 0 := (p1 (2 * m)).ne'
    simp [t, hsm]
  have hodd_val :
      (fun m : ℕ => normalized (P (2 * m + 1)) (X (2 * m + 1)) 0 1) =
        fun _ => (-(3 / 2 : ℝ)) := by
    funext m
    rw [p11]
    have hsm : s (2 * m + 1) ≠ 0 := (p1 (2 * m + 1)).ne'
    have hnot : ¬ Even (2 * m + 1) := by
      rw [Nat.not_even_iff_odd]
      exact ⟨m, rfl⟩
    simp [t, hnot, hsm]
  have hL1 : L 0 1 = (-1 : ℝ) :=
    tendsto_nhds_unique (by simpa only [Function.comp_def, heven_val] using h01.comp heven_tendsto)
      tendsto_const_nhds
  have hL2 : L 0 1 = (-(3 / 2 : ℝ)) :=
    tendsto_nhds_unique (by simpa only [Function.comp_def, hodd_val] using h01.comp hodd_tendsto)
      tendsto_const_nhds
  linarith
