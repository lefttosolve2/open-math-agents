import OMAStatements.S_mo_476117
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Matrix
open scoped Matrix.Norms.L2Operator

namespace OMA.S_mo_476117

private lemma rot_unitary (c s : ℝ) (hc : c^2+s^2=1) :
    rotation c s * (rotation c s)ᴴ = 1 := by
  have hc' : (c : ℂ)^2 + (s : ℂ)^2 = 1 := by exact_mod_cast hc
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  all_goals ring_nf
  all_goals linear_combination hc'

private lemma proj_gap_entries (c s : ℝ) (hc : c^2+s^2=1) :
    projectionGap c s = !![(s : ℂ)^2, -(s : ℂ)*(c : ℂ);
      -(s : ℂ)*(c : ℂ), -(s : ℂ)^2] := by
  have hc' : (c : ℂ)^2 + (s : ℂ)^2 = 1 := by exact_mod_cast hc
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [projectionGap, rotation, projector, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, Matrix.conjTranspose_apply]
  all_goals ring_nf
  all_goals linear_combination hc'

private lemma proj_gap_norm (c s : ℝ) (hc : c^2+s^2=1) :
    ‖projectionGap c s‖ = |s| := by
  let D := projectionGap c s
  have hc' : (c : ℂ)^2 + (s : ℂ)^2 = 1 := by exact_mod_cast hc
  have hD : Dᴴ * D = ((s : ℂ)^2) • (1 : Block) := by
    dsimp only [D]
    rw [proj_gap_entries c s hc]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply]
    all_goals ring_nf
    all_goals linear_combination (s : ℂ)^2 * hc'
  have hnorm : ‖D‖ * ‖D‖ = |s| * |s| := by
    rw [← CStarRing.norm_star_mul_self]
    change ‖Dᴴ * D‖ = _
    rw [hD, norm_smul, norm_one, mul_one, norm_pow, Complex.norm_real, Real.norm_eq_abs, pow_two]
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp (by simpa only [pow_two] using hnorm)

private lemma phase_gap_formula (c s : ℝ) (z : ℂ) (hc : c^2+s^2=1) :
    phaseGap c s z = (z-1) • projectionGap c s := by
  simp only [phaseGap, phase, projectionGap, mul_add, add_mul, mul_one, mul_smul_comm,
    smul_mul_assoc, rot_unitary c s hc, smul_sub]
  abel

private lemma phase_gap_norm (c s : ℝ) (z : ℂ) (hc : c^2+s^2=1) :
    ‖phaseGap c s z‖ = |s| * ‖z-1‖ := by
  rw [phase_gap_formula c s z hc, norm_smul, proj_gap_norm c s hc, mul_comm]

private lemma sine_nonneg (n : ℕ) : 0 ≤ sine n := by unfold sine; positivity

private lemma trig_identity (n : ℕ) : (cosine n)^2 + (sine n)^2 = 1 := by
  have hle : sine n ≤ 1 := by
    unfold sine
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < n+1)).mpr
    simp
  have hp : 0 ≤ 1 - (sine n)^2 := by
    nlinarith [mul_nonneg (sine_nonneg n) (sub_nonneg.mpr hle)]
  rw [cosine, Real.sq_sqrt hp]
  ring

private lemma growing_gap (n : ℕ) : ‖generatorGap n‖ = (n+1 : ℝ) := by
  rw [generatorGap, norm_smul, proj_gap_norm _ _ (trig_identity n),
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (sine_nonneg n), sine]
  field_simp

private lemma small_time (n : ℕ) (t : ℝ) : ‖evolutionGap n t‖ ≤ Real.sqrt (2*|t|) := by
  let N := (n+1 : ℝ)
  let a : ℝ := N^2*t
  let z := Complex.exp (Complex.I*(a : ℂ))
  have hN : 0 < N := by dsimp only [N]; positivity
  have hbound₁ : ‖z-1‖ ≤ 2 := by
    have hz : ‖z‖ = 1 := Complex.norm_exp_I_mul_ofReal a
    have h := norm_sub_le z (1 : ℂ)
    rw [hz, norm_one] at h
    linarith
  have hbound₂ : ‖z-1‖ ≤ N^2*|t| := by
    simpa [z, a, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg N)] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x := a))
  have hd₁ : (1/N)*‖z-1‖ ≤ 2/N := by
    simpa [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_left hbound₁
      (show 0 ≤ 1/N from by positivity)
  have hd₂ : (1/N)*‖z-1‖ ≤ N*|t| := by
    calc
      _ ≤ (1/N)*(N^2*|t|) := mul_le_mul_of_nonneg_left hbound₂ (by positivity)
      _ = _ := by field_simp
  have hd0 : 0 ≤ (1/N)*‖z-1‖ := by positivity
  have hsq : ((1/N)*‖z-1‖)^2 ≤ 2*|t| := by
    calc
      _ ≤ (2/N)*(N*|t|) := by
        rw [pow_two]
        exact mul_le_mul hd₁ hd₂ hd0 (by positivity)
      _ = _ := by field_simp
  rw [evolutionGap, phase_gap_norm _ _ _ (trig_identity n),
    abs_of_nonneg (sine_nonneg n), sine]
  exact (Real.le_sqrt hd0 (by positivity)).mpr hsq

private lemma sharp_sample (n : ℕ) :
    ‖evolutionGap n (Real.pi / (n+1 : ℝ)^2)‖ = 2 / (n+1 : ℝ) := by
  let N := (n+1 : ℝ)
  have hN : 0 < N := by dsimp only [N]; positivity
  have hpi : N^2*(Real.pi/N^2)=Real.pi := by field_simp
  change ‖phaseGap (cosine n) (sine n) (Complex.exp (Complex.I * (↑(N^2*(Real.pi/N^2)) : ℂ)))‖ = _
  rw [phase_gap_norm _ _ _ (trig_identity n), hpi, mul_comm Complex.I, Complex.exp_pi_mul_I,
    abs_of_nonneg (sine_nonneg n), sine]
  rw [show (-1 : ℂ)-1 = -(2 : ℂ) by ring, norm_neg]
  norm_num
  ring

private lemma uniform_upper (t : ℝ) : uniformGap t ≤ Real.sqrt (2*|t|) :=
  ciSup_le (fun n => small_time n t)

private lemma block_le_uniform (n : ℕ) (t : ℝ) : ‖evolutionGap n t‖ ≤ uniformGap t := by
  have hBdd : BddAbove (Set.range fun j : ℕ => ‖evolutionGap j t‖) := by
    use Real.sqrt (2*|t|)
    rintro _ ⟨j, rfl⟩
    exact small_time j t
  exact le_ciSup hBdd n

private lemma no_linear_bound (C η : ℝ) (_hC : 0 ≤ C) (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ t < η ∧ C*t < uniformGap t := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (Real.pi/η) (C*Real.pi))
  let N := (n+1 : ℝ)
  have hnN : (n : ℝ) < N := by simp [N]
  have hN1 : 1 ≤ N := by
    have hn_nonneg : (0 : ℝ) ≤ n := by positivity
    dsimp only [N]
    linarith
  have hN : 0 < N := zero_lt_one.trans_le hN1
  have hN2 : 0 < N^2 := by positivity
  have hNle : N ≤ N^2 := by
    nlinarith [mul_nonneg hN.le (sub_nonneg.mpr hN1)]
  have hNη : Real.pi/η < N := (lt_of_le_of_lt (le_max_left _ _) hn).trans hnN
  have hNC : C*Real.pi < N := (lt_of_le_of_lt (le_max_right _ _) hn).trans hnN
  let t := Real.pi/N^2
  have htη : t < η := by
    apply (div_lt_iff₀ hN2).mpr
    have h := (div_lt_iff₀ hη).mp hNη
    rw [mul_comm η]
    exact h.trans_le (mul_le_mul_of_nonneg_right hNle hη.le)
  refine ⟨t, div_pos Real.pi_pos hN2, htη, ?_⟩
  have ht : C*t < 2/N := by
    calc
      _ = (C*Real.pi)/N^2 := by dsimp only [t]; ring
      _ < N/N^2 := (div_lt_div_iff_of_pos_right hN2).mpr hNC
      _ = 1/N := by field_simp
      _ < 2/N := (div_lt_div_iff_of_pos_right hN).mpr (by norm_num)
  have hblock := block_le_uniform n t
  change ‖evolutionGap n (Real.pi/(n+1 : ℝ)^2)‖ ≤ uniformGap t at hblock
  rw [sharp_sample] at hblock
  exact ht.trans_le hblock

end OMA.S_mo_476117

open OMA.S_mo_476117 in
theorem OMA.solution : type_of% @OMA.S_mo_476117.main :=
  ⟨phase_gap_norm, small_time, fun n => ⟨growing_gap n, sharp_sample n⟩,
    uniform_upper, no_linear_bound⟩
