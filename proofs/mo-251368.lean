import OMAStatements.S_mo_251368
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_251368.main := by
  intro z hz
  set a := Real.log z with ha
  have hrp : ∀ x : ℝ, z ^ x = Real.exp (a * x) := fun x => Real.rpow_def_of_pos hz x
  constructor
  · intro hS
    by_contra hlt
    push Not at hlt
    have ha1 : -1 ≤ a := by
      have := Real.log_le_log (Real.exp_pos _) hlt
      rwa [Real.log_exp] at this
    have hbound : ∀ n : ℕ, min 1 z / ((n:ℝ) + 1) ≤ z ^ (((harmonic (n + 1) : ℚ)) : ℝ) := by
      intro n
      have hn1 : (1:ℝ) ≤ (n:ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
      have hH1 := log_add_one_le_harmonic (n + 1)
      have hH2 := harmonic_le_one_add_log (n + 1)
      have hlog0 : 0 ≤ Real.log ((n:ℝ) + 1) := Real.log_nonneg hn1
      have hHnn : (0:ℝ) ≤ ((harmonic (n + 1) : ℚ) : ℝ) := by
        have : (0:ℝ) ≤ Real.log ((n + 1 + 1 : ℕ) : ℝ) := Real.log_nonneg (by norm_cast; omega)
        linarith
      rcases le_or_gt 0 a with ha0 | ha0
      · have hz1 : 1 ≤ z := by
          rw [ha] at ha0
          exact (Real.log_nonneg_iff hz).1 ha0
        have h1 : (1:ℝ) ≤ z ^ (((harmonic (n + 1) : ℚ)) : ℝ) := Real.one_le_rpow hz1 hHnn
        have h2 : min 1 z / ((n:ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by linarith)]
          exact (min_le_left _ _).trans hn1
        linarith
      · rw [hrp]
        push_cast at hH2
        have e1 : a * (1 + Real.log ((n:ℝ) + 1)) ≤ a * ((harmonic (n + 1) : ℚ) : ℝ) :=
          mul_le_mul_of_nonpos_left hH2 ha0.le
        have e2 : Real.exp (a * (1 + Real.log ((n:ℝ) + 1))) = z * ((n:ℝ) + 1) ^ a := by
          rw [mul_add, mul_one, Real.exp_add, ha, Real.exp_log hz,
            Real.rpow_def_of_pos (by linarith), mul_comm (Real.log ((n:ℝ) + 1))]
        have e3 : ((n:ℝ) + 1) ^ (-1 : ℝ) ≤ ((n:ℝ) + 1) ^ a :=
          Real.rpow_le_rpow_of_exponent_le hn1 ha1
        rw [Real.rpow_neg_one] at e3
        have e4 : min 1 z / ((n:ℝ) + 1) ≤ z * ((n:ℝ) + 1)⁻¹ := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        calc min 1 z / ((n:ℝ) + 1) ≤ z * ((n:ℝ) + 1)⁻¹ := e4
          _ ≤ z * ((n:ℝ) + 1) ^ a := mul_le_mul_of_nonneg_left e3 hz.le
          _ = Real.exp (a * (1 + Real.log ((n:ℝ) + 1))) := e2.symm
          _ ≤ Real.exp (a * ((harmonic (n + 1) : ℚ) : ℝ)) := Real.exp_le_exp.2 e1
    have hS2 : Summable (fun n : ℕ => min 1 z / ((n:ℝ) + 1)) :=
      Summable.of_nonneg_of_le (fun n => by positivity) hbound hS
    have hS3 : Summable (fun n : ℕ => 1 / ((n:ℝ) + 1)) := by
      have hm : 0 < min 1 z := lt_min one_pos hz
      have := hS2.mul_left (min 1 z)⁻¹
      refine this.congr fun n => ?_
      field_simp
    have := Real.not_summable_one_div_natCast
    apply this
    exact (summable_nat_add_iff 1).mp (by simpa using hS3)
  · intro hlt
    have ha1 : a < -1 := by
      have := Real.log_lt_log hz hlt
      rwa [Real.log_exp] at this
    have hsum : Summable (fun n : ℕ => ((n:ℝ) + 2) ^ a) := by
      have := (summable_nat_add_iff 2).mpr (Real.summable_nat_rpow.mpr ha1)
      simpa using this
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hsum
    have hH1 := log_add_one_le_harmonic (n + 1)
    push_cast at hH1
    have e : (n:ℝ) + 1 + 1 = (n:ℝ) + 2 := by ring
    rw [e] at hH1
    have hneg : a ≤ 0 := by linarith
    have h5 := mul_le_mul_of_nonpos_left hH1 hneg
    calc z ^ (((harmonic (n + 1) : ℚ)) : ℝ) = Real.exp (a * ((harmonic (n + 1) : ℚ) : ℝ)) := hrp _
      _ ≤ Real.exp (a * Real.log ((n:ℝ) + 2)) := Real.exp_le_exp.2 h5
      _ = ((n:ℝ) + 2) ^ a := by rw [Real.rpow_def_of_pos (by positivity), mul_comm]
