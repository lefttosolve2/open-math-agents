import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H2_R1
import Mathlib

/-! Write the recurrence through the two roots of its characteristic polynomial. -/

theorem OMA.rootBound {K : Type*} [NormedField K] (α β : K) (y : ℕ → K)
    (h0 : y 0 = 1) (h1 : y 1 = α + β)
    (hr : ∀ k : ℕ, y (k + 2) = (α + β) * y (k + 1) - α * β * y k)
    (M : ℝ) (hα : ‖α‖ ≤ M) (hβ : ‖β‖ ≤ M) :
    ∀ k : ℕ, ‖y k‖ ≤ (k + 1) * M ^ k := by
  have hM : 0 ≤ M := (norm_nonneg α).trans hα
  have hy : ∀ k : ℕ, y (k + 1) = α ^ (k + 1) + β * y k := by
    intro k
    induction k with
    | zero =>
      show y 1 = α ^ 1 + β * y 0
      rw [h1, h0]; ring
    | succ n ih =>
      show y (n + 2) = α ^ (n + 2) + β * y (n + 1)
      rw [hr n, ih]
      ring
  intro k
  induction k with
  | zero => simp [h0]
  | succ n ih =>
    rw [hy n]
    have e1 : ‖α ^ (n + 1)‖ ≤ M ^ (n + 1) := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hα _
    have e2 : ‖β * y n‖ ≤ M * ((n + 1) * M ^ n) := by
      rw [norm_mul]
      exact mul_le_mul hβ ih (norm_nonneg _) hM
    calc ‖α ^ (n + 1) + β * y n‖ ≤ ‖α ^ (n + 1)‖ + ‖β * y n‖ := norm_add_le _ _
      _ ≤ M ^ (n + 1) + M * ((n + 1) * M ^ n) := add_le_add e1 e2
      _ = (((n + 1 : ℕ) : ℝ) + 1) * M ^ (n + 1) := by push_cast; ring

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H2_R1.H3 := by
  unfold OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H2_R1.H3
  intro a q x hq ha h0 h1 hr k
  have hq0 : (0 : ℝ) ≤ q := by linarith
  have hab := abs_le.mp ha
  rcases le_or_gt 0 (a ^ 2 - 4 * q) with hD | hD
  · obtain ⟨s, hs0, hss⟩ : ∃ s : ℝ, 0 ≤ s ∧ s * s = a ^ 2 - 4 * q :=
      ⟨_, Real.sqrt_nonneg _, Real.mul_self_sqrt hD⟩
    have hsa : s ≤ |a| := by nlinarith [abs_nonneg a, sq_abs a]
    have key := OMA.rootBound (K := ℝ) ((a + s) / 2) ((a - s) / 2) x h0
      (by rw [h1]; ring)
      (fun j => by linear_combination hr j - (x j / 4) * hss) q
      (by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith)
      (by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith) k
    rwa [Real.norm_eq_abs] at key
  · obtain ⟨t, ht0, htt⟩ : ∃ t : ℝ, 0 ≤ t ∧ t * t = 4 * q - a ^ 2 :=
      ⟨_, Real.sqrt_nonneg _, Real.mul_self_sqrt (by linarith)⟩
    have htt' : (t : ℂ) * (t : ℂ) = 4 * (q : ℂ) - (a : ℂ) ^ 2 := by exact_mod_cast htt
    have hn : ∀ v : ℝ, v * v = t * t / 4 →
        ‖((a / 2 : ℝ) : ℂ) + (v : ℂ) * Complex.I‖ ≤ q := by
      intro v hv
      rw [Complex.norm_add_mul_I, Real.sqrt_le_iff]
      refine ⟨hq0, ?_⟩
      nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hq)]
    have key := OMA.rootBound (K := ℂ) (((a / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I)
      (((a / 2 : ℝ) : ℂ) + ((-(t / 2) : ℝ) : ℂ) * Complex.I) (fun j => (x j : ℂ))
      (by simp [h0])
      (by show (x 1 : ℂ) = _; rw [h1]; push_cast; ring)
      (fun j => by
        have e : (x (j + 2) : ℂ) = (a : ℂ) * (x (j + 1) : ℂ) - (q : ℂ) * (x j : ℂ) := by
          exact_mod_cast hr j
        show (x (j + 2) : ℂ) = _ * (x (j + 1) : ℂ) - _ * (x j : ℂ)
        push_cast
        linear_combination e + ((x j : ℂ) / 4) * htt'
          - ((x j : ℂ) * (t : ℂ) ^ 2 / 4) * Complex.I_sq)
      q (hn _ (by ring)) (hn _ (by ring)) k
    simpa [Complex.norm_real] using key
