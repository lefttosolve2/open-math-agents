import OMAStatements.S_mo_369372
import Mathlib

open Set in
theorem mo369372_bound (T : ℝ) (hT : 0 < T) (f : ℝ → ℝ) (hf : Continuous f) (p : ℝ) (hp : 1 < p)
    (C : ℝ) (hC : ∀ x : ℝ, |x| ^ p * |f x| ≤ C) (R : ℝ) (hR : 0 ≤ R) :
    ∃ A : ℝ, ∀ n : ℤ, ∀ t ∈ Icc (-R) R, n ≠ 0 → |f (t - n * T)| ≤ A * |(n : ℝ)| ^ (-p) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -(3 * R)) (b := 3 * R)).exists_bound_of_continuousOn hf.continuousOn
  have hp0 : 0 < p := by linarith
  refine ⟨max (C / (T / 2) ^ p) (max M 0 * (2 * R / T) ^ p), ?_⟩
  intro n t ht hn
  have hnpos : 0 < |(n : ℝ)| := by simpa using hn
  have hnp : 0 < |(n : ℝ)| ^ p := Real.rpow_pos_of_pos hnpos p
  have key : |f (t - n * T)| * |(n : ℝ)| ^ p ≤ max (C / (T / 2) ^ p) (max M 0 * (2 * R / T) ^ p) := by
    by_cases hc : 2 * R ≤ |(n : ℝ)| * T
    · refine le_trans ?_ (le_max_left _ _)
      have h1 : |(n : ℝ)| * T / 2 ≤ |t - n * T| := by
        have : |(n : ℝ)| * T = |(n : ℝ) * T| := by rw [abs_mul, abs_of_pos hT]
        have h2 : |(n : ℝ) * T| - |t| ≤ |t - n * T| := by
          have := abs_sub_abs_le_abs_sub ((n : ℝ) * T) t
          rw [abs_sub_comm] at this
          exact this
        have h3 : |t| ≤ R := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
        linarith
      have h4 : (|(n : ℝ)| * T / 2) ^ p ≤ |t - n * T| ^ p :=
        Real.rpow_le_rpow (by positivity) h1 hp0.le
      have h5 : (|(n : ℝ)| * T / 2) ^ p = |(n : ℝ)| ^ p * (T / 2) ^ p := by
        rw [show |(n : ℝ)| * T / 2 = |(n : ℝ)| * (T / 2) by ring]
        exact Real.mul_rpow hnpos.le (by positivity)
      have hTp : 0 < (T / 2) ^ p := Real.rpow_pos_of_pos (by positivity) p
      rw [le_div_iff₀ hTp]
      have h6 := hC (t - n * T)
      have h7 : 0 ≤ |f (t - n * T)| := abs_nonneg _
      calc |f (t - n * T)| * |(n : ℝ)| ^ p * (T / 2) ^ p
          = |f (t - n * T)| * (|(n : ℝ)| ^ p * (T / 2) ^ p) := by ring
        _ ≤ |f (t - n * T)| * |t - n * T| ^ p := by
            apply mul_le_mul_of_nonneg_left _ h7; rw [← h5]; exact h4
        _ = |t - n * T| ^ p * |f (t - n * T)| := by ring
        _ ≤ C := h6
    · refine le_trans ?_ (le_max_right _ _)
      push_neg at hc
      have h1 : |t - n * T| ≤ 3 * R := by
        have h3 : |t| ≤ R := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
        have : |t - n * T| ≤ |t| + |(n : ℝ) * T| := abs_sub _ _
        rw [abs_mul, abs_of_pos hT] at this
        linarith
      have h2 : |f (t - n * T)| ≤ max M 0 := by
        have := hM (t - n * T) (by rw [mem_Icc]; constructor <;> linarith [abs_le.mp h1])
        rw [Real.norm_eq_abs] at this
        exact le_trans this (le_max_left _ _)
      have h3 : |(n : ℝ)| ≤ 2 * R / T := by rw [le_div_iff₀ hT]; linarith
      have h4 : |(n : ℝ)| ^ p ≤ (2 * R / T) ^ p := Real.rpow_le_rpow hnpos.le h3 hp0.le
      exact mul_le_mul h2 h4 hnp.le (le_max_right _ _)
  rw [Real.rpow_neg (abs_nonneg _), ← div_eq_mul_inv, le_div_iff₀ hnp]
  exact key

open Set in
theorem OMA.solution : type_of% @OMA.S_mo_369372.main := by
  intro T hT f hf p hp C hC
  rw [continuous_iff_continuousAt]
  intro t0
  have hC0 : 0 ≤ C := by
    have := hC 1
    simp at this
    linarith [abs_nonneg (f 1)]
  set R : ℝ := |t0| + 1 with hRdef
  have hR : 0 ≤ R := by positivity
  obtain ⟨A, hA⟩ := mo369372_bound T hT f hf p hp C hC R hR
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hf.continuousOn
  let u : ℤ → ℝ := fun n => A * |(n : ℝ)| ^ (-p) + (if n = 0 then max M 0 else 0)
  have hu : Summable u := by
    refine Summable.add ((Real.summable_abs_int_rpow hp).mul_left A) ?_
    exact summable_of_ne_finset_zero (s := {0}) (fun n hn => by simp at hn; simp [hn])
  have hcont : ContinuousOn (fun t : ℝ => ∑' n : ℤ, f (t - n * T)) (Icc (-R) R) := by
    apply continuousOn_tsum (u := u) (fun n => ?_) hu
    · intro n t ht
      by_cases hn : n = 0
      · subst hn
        have h1 := hM t ht
        rw [Real.norm_eq_abs] at h1
        have h2 : (0:ℝ) ≤ |(0:ℝ)| ^ (-p) := Real.rpow_nonneg (abs_nonneg _) _
        simp only [Int.cast_zero, zero_mul, sub_zero, Real.norm_eq_abs, u, if_true]
        have h3 : (0:ℝ) ≤ A * |(0:ℝ)| ^ (-p) := by
          simp [Real.zero_rpow (by linarith : -p ≠ 0)]
        linarith [le_max_left M 0]
      · rw [Real.norm_eq_abs]
        have := hA n t ht hn
        simp only [u, hn, if_false]
        linarith
    · exact (hf.comp (continuous_id.sub continuous_const)).continuousOn
  have hnhds : Icc (-R) R ∈ nhds t0 := by
    apply Icc_mem_nhds <;> [skip; skip] <;> linarith [neg_abs_le t0, le_abs_self t0]
  exact hcont.continuousAt hnhds
