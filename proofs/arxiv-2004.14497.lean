import OMAStatements.S_arxiv_2004_14497
import Mathlib

open Filter MeasureTheory OMA.S_arxiv_2004_14497

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_14497.main := by
  intro Ω _ μ _ c w u v p q hpq hW ε hε
  obtain ⟨C, hC, hev⟩ := hW ε hε
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev] with n hn
  refine le_trans (measure_mono fun ω hω => ?_) hn
  have hp := hpq.pos
  have hq := hpq.symm.pos
  have step : ∀ w u v : Fin n → ℝ,
      C * |c n * weightedNorm w u p * weightedNorm w v q| < |∑ i, w i * (u i * v i)| →
      C * |c n| < |weightMass w| := by
    intro w u v h
    have hW : 0 ≤ weightMass w := Finset.sum_nonneg fun i _ => abs_nonneg _
    have hA : ∀ (u : Fin n → ℝ) (r : ℝ), 0 ≤ weightedNorm w u r := fun u r =>
      Real.rpow_nonneg (Finset.sum_nonneg fun i _ => by positivity) _
    have hS : |∑ i, w i * (u i * v i)| ≤
        weightMass w * weightedNorm w u p * weightedNorm w v q := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simp only [abs_mul]
      rcases hW.eq_or_lt with h0 | hpos
      · have : ∀ i, |w i| = 0 := fun i =>
          (Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg (w i)).1 h0.symm i
            (Finset.mem_univ i)
        simp [this, ← h0]
      · calc ∑ i, |w i| * (|u i| * |v i|)
            = weightMass w * ∑ i, |w i| / weightMass w * (|u i| * |v i|) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by field_simp
          _ ≤ _ := by
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ hW
            have key := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
              (f := fun i => (|w i| / weightMass w) ^ p⁻¹ * |u i|)
              (g := fun i => (|w i| / weightMass w) ^ q⁻¹ * |v i|) hpq
              (fun i _ => by positivity) (fun i _ => by positivity)
            have e1 : ∀ i, |w i| / weightMass w * (|u i| * |v i|) =
                ((|w i| / weightMass w) ^ p⁻¹ * |u i|) * ((|w i| / weightMass w) ^ q⁻¹ * |v i|) := by
              intro i
              rw [mul_mul_mul_comm, ← Real.rpow_add' (by positivity)
                (by rw [hpq.inv_add_inv_eq_one]; norm_num), hpq.inv_add_inv_eq_one, Real.rpow_one]
            have e2 : ∀ (r : ℝ), 0 < r → ∀ i, ∀ z : ℝ, 0 ≤ z →
                ((|w i| / weightMass w) ^ r⁻¹ * z) ^ r = |w i| / weightMass w * z ^ r := by
              intro r hr i z hz
              rw [Real.mul_rpow (by positivity) hz, ← Real.rpow_mul (by positivity),
                inv_mul_cancel₀ hr.ne', Real.rpow_one]
            simp only [e1, e2 p hp _ _ (abs_nonneg _), e2 q hq _ _ (abs_nonneg _)] at key ⊢
            simpa only [weightedNorm, one_div] using key
    rw [abs_of_nonneg hW]
    rw [abs_mul, abs_mul, abs_of_nonneg (hA u p), abs_of_nonneg (hA v q)] at h
    exact lt_of_mul_lt_mul_right (by linarith) (mul_nonneg (hA u p) (hA v q))
  exact step _ _ _ hω
