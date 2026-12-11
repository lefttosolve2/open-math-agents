import OMAStatements.S_mse_4906692

open OMA.S_mse_4906692
open Filter
open Real

theorem OMA.solution : type_of% @OMA.S_mse_4906692.main := by
  intro C s hC h
  have hterm_nonneg : ∀ n : ℕ, 0 ≤ term n := by
    intro n
    unfold term
    positivity
  have hbound (n : ℕ) (hn : 0 < n) :
      term n ≤ (C ^ 2)⁻¹ * (n : ℝ) ^ (-3 - 2 * s) := by
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have hA : 0 < C * (n : ℝ) ^ s :=
      mul_pos hC (Real.rpow_pos_of_pos hnR s)
    have hh := h n hn
    have hsq : (C * (n : ℝ) ^ s) ^ 2 ≤ (Real.sin (n : ℝ)) ^ 2 := by
      have hprod :
          0 ≤ (|Real.sin (n : ℝ)| - C * (n : ℝ) ^ s) *
            (|Real.sin (n : ℝ)| + C * (n : ℝ) ^ s) :=
        mul_nonneg (sub_nonneg.mpr hh) (add_nonneg (abs_nonneg _) hA.le)
      have hsqabs : (C * (n : ℝ) ^ s) ^ 2 ≤ |Real.sin (n : ℝ)| ^ 2 := by
        nlinarith [hprod]
      rw [sq_abs] at hsqabs
      exact hsqabs
    have hden0 : 0 < C ^ 2 * (n : ℝ) ^ (3 + 2 * s) :=
      mul_pos (pow_pos hC 2) (Real.rpow_pos_of_pos hnR _)
    have hrpow3 : (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ 3 := by
      exact Real.rpow_natCast (n : ℝ) 3
    have hrpow_sq : ((n : ℝ) ^ s) ^ 2 = (n : ℝ) ^ (2 * s) := by
      calc
        ((n : ℝ) ^ s) ^ 2 = ((n : ℝ) ^ s) ^ (2 : ℝ) := by
          exact (Real.rpow_natCast ((n : ℝ) ^ s) 2).symm
        _ = (n : ℝ) ^ (s * 2) := by
          rw [← Real.rpow_mul hnR.le]
        _ = (n : ℝ) ^ (2 * s) := by rw [mul_comm]
    have hid :
        C ^ 2 * (n : ℝ) ^ (3 + 2 * s) =
          (n : ℝ) ^ 3 * (C * (n : ℝ) ^ s) ^ 2 := by
      rw [Real.rpow_add hnR, hrpow3, ← hrpow_sq]
      ring
    have hden :
        C ^ 2 * (n : ℝ) ^ (3 + 2 * s) ≤
          (n : ℝ) ^ 3 * (Real.sin (n : ℝ)) ^ 2 := by
      rw [hid]
      exact mul_le_mul_of_nonneg_left hsq (pow_nonneg hnR.le 3)
    calc
      term n = 1 / ((n : ℝ) ^ 3 * (Real.sin (n : ℝ)) ^ 2) := rfl
      _ ≤ 1 / (C ^ 2 * (n : ℝ) ^ (3 + 2 * s)) :=
        one_div_le_one_div_of_le hden0 hden
      _ = (C ^ 2)⁻¹ * (n : ℝ) ^ (-3 - 2 * s) := by
        rw [show -3 - 2 * s = -(3 + 2 * s) by ring,
          Real.rpow_neg hnR.le]
        simp only [one_div, mul_inv_rev]
        ring
  have hbound_all (hp : -3 - 2 * s < 0) (n : ℕ) :
      term n ≤ (C ^ 2)⁻¹ * (n : ℝ) ^ (-3 - 2 * s) := by
    cases n with
    | zero =>
        have hpne : (-3 - 2 * s : ℝ) ≠ 0 := ne_of_lt hp
        simp [term, Real.zero_rpow, hpne]
    | succ n =>
        exact hbound (Nat.succ n) (Nat.succ_pos n)
  constructor
  · intro hs
    have hp : -3 - 2 * s < 0 := by linarith
    have h0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-3 - 2 * s)) atTop (nhds 0) := by
      have hr : 0 < 3 + 2 * s := by linarith
      have hreal : Tendsto (fun x : ℝ => x ^ (-(3 + 2 * s))) atTop (nhds 0) :=
        tendsto_rpow_neg_atTop hr
      have hcomp : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(3 + 2 * s))) atTop (nhds 0) :=
        hreal.comp tendsto_natCast_atTop_atTop
      simpa [show -3 - 2 * s = -(3 + 2 * s) by ring] using hcomp
    have hmaj :
        Tendsto (fun n : ℕ => (C ^ 2)⁻¹ * (n : ℝ) ^ (-3 - 2 * s))
          atTop (nhds 0) := by
      have htmp := h0.const_mul ((C ^ 2)⁻¹)
      rwa [mul_zero] at htmp
    exact squeeze_zero hterm_nonneg (hbound_all hp) hmaj
  · intro hs
    have hp : -3 - 2 * s < -1 := by linarith
    have hp0 : -3 - 2 * s < 0 := by linarith
    have hmaj :
        Summable (fun n : ℕ => (C ^ 2)⁻¹ * (n : ℝ) ^ (-3 - 2 * s)) := by
      exact (Real.summable_nat_rpow.mpr hp).mul_left ((C ^ 2)⁻¹)
    exact Summable.of_nonneg_of_le hterm_nonneg (hbound_all hp0) hmaj
