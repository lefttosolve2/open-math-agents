import OMAStatements.S_mo_334579
import Mathlib

open OMA.S_mo_334579

/- Proof: the triangle point at times s and t differs by (s - t) times a fixed combination D of
the vertex displacements, and the norm of D is at most the budget since the barycentric weights
lie in [0, 1]. Rounding the contact time t down to the grid point k / N with k = floor (t N)
gives distance at most 1 / N in time, hence residual at most budget / N. The second part is the
contrapositive of the first. -/

lemma hv_diff (a0 a1 b0 b1 c0 c1 : E) (s t u v : ℝ) :
    triangle a0 a1 b0 b1 c0 c1 s u v - triangle a0 a1 b0 b1 c0 c1 t u v =
      (s - t) • ((1 - u - v) • (a1 - a0) + u • (b1 - b0) + v • (c1 - c0)) := by
  simp only [triangle, move]
  module

lemma hv_Dle (a0 a1 b0 b1 c0 c1 : E) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ 1) :
    ‖(1 - u - v) • (a1 - a0) + u • (b1 - b0) + v • (c1 - c0)‖ ≤ budget a0 a1 b0 b1 c0 c1 := by
  unfold budget
  have h1 : ‖(1 - u - v) • (a1 - a0)‖ ≤ ‖a1 - a0‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have h2 : ‖u • (b1 - b0)‖ ≤ ‖b1 - b0‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have h3 : ‖v • (c1 - c0)‖ ≤ ‖c1 - c0‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hv]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  calc _ ≤ ‖(1 - u - v) • (a1 - a0) + u • (b1 - b0)‖ + ‖v • (c1 - c0)‖ := norm_add_le _ _
    _ ≤ ‖(1 - u - v) • (a1 - a0)‖ + ‖u • (b1 - b0)‖ + ‖v • (c1 - c0)‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ _ := by linarith

lemma hv_first (a0 a1 b0 b1 c0 c1 : E) (N : ℕ) (hN : 0 < N) (t u v : ℝ) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ 1)
    (hc : ‖triangle a0 a1 b0 b1 c0 c1 t u v‖ = 1) :
    ∃ k : ℕ, k ≤ N ∧ |(k:ℝ)/(N:ℝ)-t| ≤ 1/(N:ℝ) ∧
      OMA.S_mo_334579.residual a0 a1 b0 b1 c0 c1 ((k:ℝ)/(N:ℝ)) u v ≤ budget a0 a1 b0 b1 c0 c1 /(N:ℝ) := by
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have htn : 0 ≤ t * N := mul_nonneg ht0 hNr.le
  refine ⟨⌊t * N⌋₊, ?_, ?_, ?_⟩
  · have : ⌊t * N⌋₊ ≤ ⌊(N:ℝ)⌋₊ := Nat.floor_le_floor (by nlinarith)
    simpa using this
  · have hl := Nat.floor_le htn
    have hr := Nat.lt_floor_add_one (t * N)
    have e1 : (⌊t * N⌋₊ : ℝ) / N ≤ t := by rw [div_le_iff₀ hNr]; linarith
    have e2 : t - 1 / N ≤ (⌊t * N⌋₊ : ℝ) / N := by
      rw [le_div_iff₀ hNr, sub_mul, one_div, inv_mul_cancel₀ hNr.ne']; linarith
    rw [abs_le]; constructor <;> linarith
  · have hl := Nat.floor_le htn
    have hr := Nat.lt_floor_add_one (t * N)
    have hst : |(⌊t * N⌋₊ : ℝ) / N - t| ≤ 1 / N := by
      have e1 : (⌊t * N⌋₊ : ℝ) / N ≤ t := by rw [div_le_iff₀ hNr]; linarith
      have e2 : t - 1 / N ≤ (⌊t * N⌋₊ : ℝ) / N := by
        rw [le_div_iff₀ hNr, sub_mul, one_div, inv_mul_cancel₀ hNr.ne']; linarith
      rw [abs_le]; constructor <;> linarith
    unfold OMA.S_mo_334579.residual
    rw [← hc]
    calc _ ≤ ‖triangle a0 a1 b0 b1 c0 c1 ((⌊t * N⌋₊ : ℝ) / N) u v -
          triangle a0 a1 b0 b1 c0 c1 t u v‖ := abs_norm_sub_norm_le _ _
      _ = |(⌊t * N⌋₊ : ℝ) / N - t| *
          ‖(1 - u - v) • (a1 - a0) + u • (b1 - b0) + v • (c1 - c0)‖ := by
          rw [hv_diff, norm_smul, Real.norm_eq_abs]
      _ ≤ (1 / N) * budget a0 a1 b0 b1 c0 c1 :=
          mul_le_mul hst (hv_Dle a0 a1 b0 b1 c0 c1 u v hu hv huv) (norm_nonneg _) (by positivity)
      _ = _ := by ring

theorem OMA.solution : type_of% @OMA.S_mo_334579.main := by
  intro a0 a1 b0 b1 c0 c1 N hN
  refine ⟨fun t u v ht0 ht1 hu hv huv hc =>
    hv_first a0 a1 b0 b1 c0 c1 N hN t u v ht0 ht1 hu hv huv hc, ?_⟩
  intro h ⟨t, u, v, ht0, ht1, hu, hv, huv, hc⟩
  obtain ⟨k, hk, -, hres⟩ := hv_first a0 a1 b0 b1 c0 c1 N hN t u v ht0 ht1 hu hv huv hc
  exact absurd hres (not_le.mpr (h k hk u v hu hv huv))
