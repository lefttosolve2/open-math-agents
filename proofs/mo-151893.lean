import OMAStatements.S_mo_151893
import Mathlib
namespace OMA.P_mo_151893

open Matrix OMA.S_mo_151893
open scoped Matrix

private def q0 (a b : ℝ) : RealMatrix 4 :=
  !![a, -b, -b, -b;
     b, a, -b, b;
     b, b, a, -b;
     b, -b, b, a]

private theorem q1 (a b : ℝ) :
    q0 a b * (q0 a b)ᵀ =
      diagonal (fun _ : Fin 4 => a ^ 2 + 3 * b ^ 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [q0, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_four,
      Matrix.cons_val_two, Matrix.cons_val_three] <;> ring

private theorem q2 (a b : ℝ) :
    (∑ i, ∑ j, |q0 a b i j|) = 4 * (|a| + 3 * |b|) := by
  simp [q0, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three]
  ring

private noncomputable def q3 (t : ℝ) : ℝ := 1 / 2 - t

private noncomputable def q4 (t : ℝ) : ℝ :=
  Real.sqrt ((1 - q3 t ^ 2) / 3)

private noncomputable def curve (t : ℝ) : RealMatrix 4 :=
  q0 (q3 t) (q4 t)

private theorem q5 : Continuous curve := by
  have ha : Continuous q3 := by unfold q3; fun_prop
  have hb : Continuous q4 := by unfold q4; fun_prop
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    first | exact ha | exact hb | exact hb.neg

private theorem q6 {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |q3 t| ≤ 1 / 2 := by
  obtain ⟨h0, h1⟩ := ht
  unfold q3
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem q7 {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 : ℝ) / 4 ≤ (1 - q3 t ^ 2) / 3 := by
  have h := (sq_le_sq₀ (abs_nonneg (q3 t)) (by norm_num)).mpr (q6 ht)
  rw [sq_abs] at h
  linarith

private theorem q8 {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    q3 t ^ 2 + 3 * q4 t ^ 2 = 1 := by
  have h : 0 ≤ (1 - q3 t ^ 2) / 3 := le_trans (by norm_num) (q7 ht)
  unfold q4
  rw [Real.sq_sqrt h]
  ring

private theorem q9 {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    curve t * (curve t)ᵀ = 1 := by
  rw [curve, q1, q8 ht]
  exact Matrix.diagonal_one

private theorem qa : Real.sqrt (4 : ℝ) = 2 := by
  simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using
    Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)

private theorem qb {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (ha : |q3 t| = 1 / 2) (hb : q4 t = 1 / 2) :
    NormalizedHadamard (curve t) := by
  refine ⟨q9 ht, fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [curve, q0, Matrix.cons_val_two, Matrix.cons_val_three,
      ha, hb, qa]

private theorem qc : NormalizedHadamard (curve 0) := by
  apply qb (by norm_num)
  · norm_num [q3]
  · unfold q4
    rw [show (1 - q3 0 ^ 2) / 3 = ((1 : ℝ) / 2) ^ 2 by norm_num [q3]]
    exact Real.sqrt_sq (by norm_num)

private theorem qd : NormalizedHadamard (curve 1) := by
  apply qb (by norm_num)
  · norm_num [q3]
  · unfold q4
    rw [show (1 - q3 1 ^ 2) / 3 = ((1 : ℝ) / 2) ^ 2 by norm_num [q3]]
    exact Real.sqrt_sq (by norm_num)

private theorem qe : curve 0 ≠ curve 1 := by
  intro h
  have hc := congrArg (fun U : RealMatrix 4 => U 0 0) h
  change q3 0 = q3 1 at hc
  norm_num [q3] at hc

private theorem qf {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    energy (curve t) ≤ 16 - 8 * Real.sqrt 3 := by
  have hb : 0 ≤ q4 t := Real.sqrt_nonneg _
  have hbhalf : (1 : ℝ) / 2 ≤ q4 t := by
    apply (sq_le_sq₀ (by norm_num) hb).mp
    unfold q4
    rw [Real.sq_sqrt (le_trans (by norm_num) (q7 ht))]
    linarith [q7 ht]
  have hprod : 0 ≤ |q3 t| * (3 * q4 t - |q3 t|) :=
    mul_nonneg (abs_nonneg _) (by linarith [q6 ht])
  have hsq : 3 ≤ (|q3 t| + 3 * q4 t) ^ 2 := by
    nlinarith [q8 ht, sq_abs (q3 t), hprod]
  have hsum : Real.sqrt 3 ≤ |q3 t| + 3 * q4 t := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by norm_num)]
    exact hsq
  unfold energy curve
  rw [q2, abs_of_nonneg hb]
  norm_num [qa]
  linarith

private theorem qg : 16 - 8 * Real.sqrt 3 < (2 - Real.sqrt 2) * 4 := by
  have hthree : (12 : ℝ) / 7 < Real.sqrt 3 := by
    apply (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have htwo : Real.sqrt 2 < (10 : ℝ) / 7 := by
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  linarith

theorem lower_barrier :
    ∃ (n : ℕ) (U : ℝ → RealMatrix n) (b : ℝ),
      0 < n ∧ ContinuousOn U (Set.Icc 0 1) ∧
      NormalizedHadamard (U 0) ∧ NormalizedHadamard (U 1) ∧ U 0 ≠ U 1 ∧
      b < (2 - Real.sqrt 2) * (n : ℝ) ∧
      ∀ t ∈ Set.Icc 0 1, U t * (U t)ᵀ = 1 ∧ energy (U t) ≤ b := by
  refine ⟨4, curve, 16 - 8 * Real.sqrt 3, by norm_num, q5.continuousOn,
    qc, qd, qe, ?_, ?_⟩
  · simpa only [Nat.cast_ofNat] using qg
  · exact fun _ ht => ⟨q9 ht, qf ht⟩

end OMA.P_mo_151893

theorem OMA.solution : type_of% @OMA.S_mo_151893.main := by
  exact OMA.P_mo_151893.lower_barrier
