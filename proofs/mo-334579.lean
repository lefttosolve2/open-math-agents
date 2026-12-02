import OMAStatements.S_mo_334579
import Mathlib

open OMA.S_mo_334579

theorem OMA.diff (a0 a1 b0 b1 c0 c1 : E) (t s u v : ℝ) :
    triangle a0 a1 b0 b1 c0 c1 t u v - triangle a0 a1 b0 b1 c0 c1 s u v
      = (t - s) • ((1-u-v)•(a1-a0) + u•(b1-b0) + v•(c1-c0)) := by
  simp only [triangle, move, smul_add, smul_sub, sub_smul, smul_smul]
  module

theorem OMA.bound (a0 a1 b0 b1 c0 c1 : E) (t s u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ 1) :
    ‖triangle a0 a1 b0 b1 c0 c1 t u v - triangle a0 a1 b0 b1 c0 c1 s u v‖
      ≤ |t - s| * budget a0 a1 b0 b1 c0 c1 := by
  rw [OMA.diff, norm_smul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  unfold budget
  have h1 := norm_add₃_le (a := (1-u-v)•(a1-a0)) (b := u•(b1-b0)) (c := v•(c1-c0))
  rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by linarith : (0:ℝ) ≤ 1-u-v), abs_of_nonneg hu, abs_of_nonneg hv] at h1
  have := norm_nonneg (a1-a0); have := norm_nonneg (b1-b0); have := norm_nonneg (c1-c0)
  nlinarith [mul_le_mul_of_nonneg_right (show 1-u-v ≤ 1 by linarith) (norm_nonneg (a1-a0)),
    mul_le_mul_of_nonneg_right (show u ≤ 1 by linarith) (norm_nonneg (b1-b0)),
    mul_le_mul_of_nonneg_right (show v ≤ 1 by linarith) (norm_nonneg (c1-c0))]

theorem OMA.solution : type_of% @OMA.S_mo_334579.main := by
  intro a0 a1 b0 b1 c0 c1 N hN
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hbud : 0 ≤ budget a0 a1 b0 b1 c0 c1 := by unfold budget; positivity
  have P1 : ∀ (t u v : ℝ), 0 ≤ t → t ≤ 1 → 0 ≤ u → 0 ≤ v → u+v ≤ 1 →
         ‖triangle a0 a1 b0 b1 c0 c1 t u v‖ = 1 →
         ∃ k : ℕ, k ≤ N ∧
           |(k:ℝ)/(N:ℝ)-t| ≤ 1/(N:ℝ) ∧
           residual a0 a1 b0 b1 c0 c1 ((k:ℝ)/(N:ℝ)) u v ≤
              budget a0 a1 b0 b1 c0 c1 /(N:ℝ) := by
    intro t u v ht0 ht1 hu hv huv hc
    have htN : 0 ≤ t * N := by positivity
    refine ⟨⌊t * N⌋₊, ?_, ?_⟩
    · have : (⌊t * N⌋₊ : ℝ) ≤ N := by
        calc (⌊t * N⌋₊ : ℝ) ≤ t * N := Nat.floor_le htN
          _ ≤ 1 * N := by gcongr
          _ = N := one_mul _
      exact_mod_cast this
    have hf1 := Nat.floor_le htN
    have hf2 := Nat.lt_floor_add_one (t * N)
    have habs : |(⌊t * N⌋₊ : ℝ)/(N:ℝ)-t| ≤ 1/(N:ℝ) := by
      rw [abs_le]; constructor
      · rw [neg_le, neg_sub, le_div_iff₀ hNr]
        have : (t - (⌊t * N⌋₊ : ℝ)/N)*N = t*N - ⌊t * N⌋₊ := by field_simp
        rw [this]; linarith
      · rw [sub_le_iff_le_add, div_le_iff₀ hNr]
        have : (1 / (N:ℝ) + t) * N = 1 + t * N := by field_simp
        rw [this]; linarith
    refine ⟨habs, ?_⟩
    unfold OMA.S_mo_334579.residual
    rw [← hc]
    calc |‖triangle a0 a1 b0 b1 c0 c1 (↑⌊t * ↑N⌋₊ / ↑N) u v‖ - ‖triangle a0 a1 b0 b1 c0 c1 t u v‖|
        ≤ ‖triangle a0 a1 b0 b1 c0 c1 (↑⌊t * ↑N⌋₊ / ↑N) u v - triangle a0 a1 b0 b1 c0 c1 t u v‖ :=
          abs_norm_sub_norm_le _ _
      _ ≤ |(⌊t * N⌋₊ : ℝ)/(N:ℝ)-t| * budget a0 a1 b0 b1 c0 c1 := OMA.bound _ _ _ _ _ _ _ _ _ _ hu hv huv
      _ ≤ 1/(N:ℝ) * budget a0 a1 b0 b1 c0 c1 := mul_le_mul_of_nonneg_right habs hbud
      _ = budget a0 a1 b0 b1 c0 c1 / N := by ring
  refine ⟨P1, ?_⟩
  rintro H ⟨t, u, v, ht0, ht1, hu, hv, huv, hc⟩
  obtain ⟨k, hk, -, hr⟩ := P1 t u v ht0 ht1 hu hv huv hc
  exact absurd hr (not_le.mpr (H k hk u v hu hv huv))
