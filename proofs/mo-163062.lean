import OMAStatements.S_mo_163062
import Mathlib

/-!
For x = t • v with t ≥ 0, the expression a + ⟨b, x⟩ + Q x - |x| equals the quadratic
a - t * d + t ^ 2 * Q v in t, where d = |v| - ⟨b, v⟩. Nonnegativity of this quadratic on
[0, 1] is equivalent to a ≥ 0, its value at 1 being nonnegative, and, when its vertex
d / (2 Q v) lies in (0, 1), its discriminant condition d ^ 2 ≤ 4 Q v a.
-/

open OMA.S_mo_163062 in
theorem OMA.solution : type_of% @OMA.S_mo_163062.main := by
  intro ι _ _ p q a b q₁₁ q₁₂ q₂₂ Q hQ C
  have key : ∀ (v : ℝ × ℝ) (t : ℝ), 0 ≤ t →
      a + linearTerm b (t • v) + Q (t • v) - Real.sqrt (squaredLength (t • v)) =
        a - t * (Real.sqrt (squaredLength v) - linearTerm b v) + t ^ 2 * Q v := by
    intro v t ht
    have h1 : linearTerm b (t • v) = t * linearTerm b v := by
      simp only [linearTerm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    have h2 : Q (t • v) = t ^ 2 * Q v := by
      simp only [Q, quadraticTerm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    have h3 : squaredLength (t • v) = t ^ 2 * squaredLength v := by
      simp only [squaredLength, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [h1, h2, h3, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
    ring
  have fwd : ∀ (a d Qv : ℝ), (∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ a - t * d + t ^ 2 * Qv) →
      d ≤ a + Qv ∧ (0 < d → d < 2 * Qv → d ^ 2 ≤ 4 * Qv * a) := by
    intro a d Qv k
    refine ⟨by linarith [k 1 zero_le_one le_rfl], fun hd0 hd2 => ?_⟩
    have hQ0 : 0 < 2 * Qv := by linarith
    obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = d / (2 * Qv) := ⟨_, rfl⟩
    have ht : t * (2 * Qv) = d := by rw [ht_def]; exact div_mul_cancel₀ d hQ0.ne'
    have ht0 : 0 ≤ t := by rw [ht_def]; exact div_nonneg hd0.le hQ0.le
    have ht1 : t ≤ 1 := by rw [ht_def]; exact (div_le_one hQ0).mpr hd2.le
    have h := k t ht0 ht1
    have e : 4 * Qv * a - d ^ 2 = 4 * Qv * (a - t * d + t ^ 2 * Qv) := by
      rw [← ht]; ring
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * Qv) h, e]
  have fin : ∀ (a d Qv t : ℝ), 0 ≤ a → 0 ≤ Qv → 0 ≤ t → t ≤ 1 → d ≤ a + Qv →
      (0 < d → d < 2 * Qv → d ^ 2 ≤ 4 * Qv * a) → 0 ≤ a - t * d + t ^ 2 * Qv := by
    intro a d Qv t ha hQv ht0 ht1 h1 h2
    rcases le_or_gt d 0 with hd | hd
    · nlinarith [mul_nonneg ht0 (neg_nonneg.mpr hd), mul_nonneg (sq_nonneg t) hQv]
    rcases le_or_gt (2 * Qv) d with hd2 | hd2
    · have hm : Qv * t ≤ Qv := mul_le_of_le_one_right hQv ht1
      nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (by linarith : 0 ≤ d - Qv * (1 + t))]
    · have h := h2 hd hd2
      have hQpos : (0 : ℝ) < 4 * Qv := by linarith
      have : 0 ≤ 4 * Qv * (a - t * d + t ^ 2 * Qv) := by
        nlinarith [sq_nonneg (2 * Qv * t - d)]
      exact nonneg_of_mul_nonneg_right this hQpos
  constructor
  · intro H
    have K : ∀ i u, u ∈ Set.Icc (0 : ℝ) 1 → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        0 ≤ a - t * (Real.sqrt (squaredLength (edgePoint (p i) (q i) u)) -
          linearTerm b (edgePoint (p i) (q i) u)) + t ^ 2 * Q (edgePoint (p i) (q i) u) := by
      intro i u hu t ht0 ht1
      have hm : t • edgePoint (p i) (q i) u ∈ C := ⟨i, u, t, hu, ⟨ht0, ht1⟩, rfl⟩
      have h := H _ hm
      rwa [key _ t ht0] at h
    refine ⟨?_, fun i u hu => fwd _ _ _ (K i u hu)⟩
    have h0 := K (Classical.arbitrary ι) 0 ⟨le_rfl, zero_le_one⟩ 0 le_rfl zero_le_one
    linarith
  · rintro ⟨ha, hE⟩ x hx
    obtain ⟨i, u, t, hu, ⟨ht0, ht1⟩, rfl⟩ := hx
    rw [key _ t ht0]
    exact fin a _ _ t ha (hQ _) ht0 ht1 (hE i u hu).1 (hE i u hu).2
