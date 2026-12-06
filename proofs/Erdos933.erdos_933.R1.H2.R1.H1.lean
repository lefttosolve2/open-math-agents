import OMAReductions.R_Erdos933_erdos_933_R1_H2_R1

/-!
# Discrete logarithms in the Erdős 933 amplification step

Bounds at bases three and two transfer cofinal inequalities between the
integer hypothesis and the assertion with the real logarithm.
-/

-- Credit: @deepqntm

namespace OMA.Erdos933Amplification

private theorem log_bounds {n : ℕ} (hn : 0 < n) :
    (Nat.log 3 n : ℝ) ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by
  have lower : (3 : ℝ) ^ Nat.log 3 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 3 hn.ne'
  have upper : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
    exact_mod_cast Nat.lt_pow_of_log_lt (b := 2) (by decide) (Nat.lt_succ_self (Nat.log 2 n))
  have hlo := Real.log_le_log (by positivity) lower
  have hhi := Real.log_lt_log (by exact_mod_cast hn) upper
  rw [Real.log_pow] at hlo hhi
  have hthree : 1 ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
  have htwo : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  push_cast at hhi
  constructor
  · calc
      (Nat.log 3 n : ℝ) = (Nat.log 3 n : ℝ) * 1 := (mul_one _).symm
      _ ≤ (Nat.log 3 n : ℝ) * Real.log 3 := mul_le_mul_of_nonneg_left hthree (by positivity)
      _ ≤ Real.log (n : ℝ) := hlo
  · exact hhi.le.trans (mul_le_of_le_one_right (by positivity) htwo)

end OMA.Erdos933Amplification

open OMA.Erdos933Amplification in
theorem OMA.solution : OMA.R_Erdos933_erdos_933_R1_H2_R1.H1 := by
  intro amplify C hC hlarge
  let M := ⌊C⌋₊
  have hM : (M : ℝ) ≤ C := Nat.floor_le hC.le
  have hM' : C < (M : ℝ) + 1 := Nat.lt_floor_add_one C
  have hinput (N : ℕ) : ∃ n : ℕ, N ≤ n ∧
      M * n * Nat.log 3 n < 2 ^ Erdos933.k n * 3 ^ Erdos933.l n := by
    obtain ⟨n, hn, hN⟩ := hlarge.exists_gt N
    have hnpos : 0 < n := by omega
    refine ⟨n, hN.le, ?_⟩
    have hcompare : (M : ℝ) * n * (Nat.log 3 n : ℝ) ≤ C * n * Real.log (n : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hM (by positivity)) (log_bounds hnpos).1
        (by positivity) (by positivity)
    have hnum : C * n * Real.log (n : ℝ) < ((2 ^ Erdos933.k n * 3 ^ Erdos933.l n : ℕ) : ℝ) := hn
    exact_mod_cast hcompare.trans_lt hnum
  refine Set.infinite_iff_exists_gt.mpr (fun N => ?_)
  obtain ⟨n, hn, hbound⟩ := amplify M hinput (N + 1)
  have hnpos : 0 < n := by omega
  have hcoef : C + 1 ≤ (M : ℝ) + 2 := by linarith
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hnpos)
  have hcompare : (C + 1) * n * Real.log (n : ℝ) ≤
      ((M : ℝ) + 2) * n * ((Nat.log 2 n : ℝ) + 1) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hcoef (by positivity)) (log_bounds hnpos).2
      hlog (by positivity)
  have hnum : ((M : ℝ) + 2) * n * ((Nat.log 2 n : ℝ) + 1) <
      ((2 ^ Erdos933.k n * 3 ^ Erdos933.l n : ℕ) : ℝ) := by exact_mod_cast hbound
  exact ⟨n, hcompare.trans_lt hnum, by omega⟩

