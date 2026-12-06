import OMAStatements.S_mo_163062
import Mathlib

/-!
# Raywise Reduction for a Quadratic Minus Norm Inequality on a Polygon

For a polygon `C` represented as the union of segments from the origin to edges
`edgePoint (p i) (q i) u`, restricting `a + linearTerm b x + Q x - √(squaredLength x)`
to the ray `x = t • v` (`t ∈ [0, 1]`) gives the 1D quadratic `Q v * t^2 - d * t + a`
with `d = √(squaredLength v) - linearTerm b v`. Because `Q v ≥ 0`, nonnegativity on `[0, 1]`
reduces to `0 ≤ a` (at `t = 0`), `d ≤ a + Q v` (at `t = 1`), and `d^2 ≤ 4 * Q v * a` when
the vertex `d / (2 * Q v)` lies in `(0, 1)`.
-/

open OMA.S_mo_163062

private lemma eval_on_ray (a q₁₁ q₁₂ q₂₂ : ℝ) (b v : ℝ × ℝ) {t : ℝ} (ht : 0 ≤ t) :
    a + linearTerm b (t • v) + quadraticTerm q₁₁ q₁₂ q₂₂ (t • v) -
        Real.sqrt (squaredLength (t • v)) =
      quadraticTerm q₁₁ q₁₂ q₂₂ v * t ^ 2 -
        (Real.sqrt (squaredLength v) - linearTerm b v) * t + a := by
  have hlin : linearTerm b (t • v) = t * linearTerm b v := by
    simp [linearTerm, Prod.smul_def]
    ring
  have hquad : quadraticTerm q₁₁ q₁₂ q₂₂ (t • v) = t ^ 2 * quadraticTerm q₁₁ q₁₂ q₂₂ v := by
    simp [quadraticTerm, Prod.smul_def]
    ring
  have hsq : squaredLength (t • v) = t ^ 2 * squaredLength v := by
    simp [squaredLength, Prod.smul_def]
    ring
  have hsqrt : Real.sqrt (squaredLength (t • v)) = t * Real.sqrt (squaredLength v) := by
    rw [hsq, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
  rw [hlin, hquad, hsqrt]
  ring

/-- Nonnegativity of `a + b^T x + x^T Q x - ‖x‖` over a star-shaped polygon `C` from the
origin is equivalent to `0 ≤ a` together with the endpoint and vertex checks along every
boundary edge point `v = edgePoint (p i) (q i) u`. -/
theorem OMA.solution : type_of% @OMA.S_mo_163062.main := by
  intro ι _ _ p q a b q₁₁ q₁₂ q₂₂ Q hQ C
  constructor
  · intro hC
    refine ⟨?_, ?_⟩
    · let i₀ : ι := Classical.arbitrary ι
      have h0mem : ((0 : ℝ), (0 : ℝ)) ∈ C := by
        refine ⟨i₀, 0, 0, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, ?_⟩
        simp
      have h0 := hC ((0 : ℝ), (0 : ℝ)) h0mem
      have h0eval : a + linearTerm b (0, 0) + Q (0, 0) - Real.sqrt (squaredLength (0, 0)) = a := by
        simp [linearTerm, quadraticTerm, squaredLength, Q]
      linarith
    · intro i u hu
      dsimp only
      set v := edgePoint (p i) (q i) u
      set s := Real.sqrt (squaredLength v)
      set d := s - linearTerm b v
      have h1mem : (1 : ℝ) • v ∈ C := ⟨i, u, 1, hu, ⟨zero_le_one, le_rfl⟩, rfl⟩
      have h1 := hC ((1 : ℝ) • v) h1mem
      rw [eval_on_ray a q₁₁ q₁₂ q₂₂ b v zero_le_one] at h1
      refine ⟨by linarith, ?_⟩
      intro hd0 hd2
      have hQpos : 0 < Q v := by linarith
      set t : ℝ := d / (2 * Q v)
      have ht0 : 0 ≤ t := div_nonneg hd0.le (by positivity)
      have ht1 : t ≤ 1 := (div_le_one (by positivity)).2 hd2.le
      have htmem : t • v ∈ C := ⟨i, u, t, hu, ⟨ht0, ht1⟩, rfl⟩
      have ht := hC (t • v) htmem
      rw [eval_on_ray a q₁₁ q₁₂ q₂₂ b v ht0] at ht
      have hid : 4 * Q v * (Q v * t ^ 2 - d * t + a) = 4 * Q v * a - d ^ 2 := by
        dsimp [t]
        field_simp [hQpos.ne']
        ring
      have hnonneg : 0 ≤ 4 * Q v * (Q v * t ^ 2 - d * t + a) := by
        exact mul_nonneg (by positivity) ht
      linarith
  · rintro ⟨ha0, hcond⟩ x ⟨i, u, t, hu, ht, rfl⟩
    have hQv : 0 ≤ Q (edgePoint (p i) (q i) u) := hQ _
    have ⟨hd1, hd_mid⟩ := hcond i u hu
    rw [eval_on_ray a q₁₁ q₁₂ q₂₂ b (edgePoint (p i) (q i) u) ht.1]
    set v := edgePoint (p i) (q i) u
    set s := Real.sqrt (squaredLength v)
    set d := s - linearTerm b v
    by_cases hd_le : d ≤ 0
    · nlinarith [ht.1, sq_nonneg t]
    · have hd_pos : 0 < d := lt_of_not_ge hd_le
      by_cases hd_ge : 2 * Q v ≤ d
      · have hid : Q v * t ^ 2 - d * t + a =
            (a + Q v - d) + (1 - t) * (d - Q v * (1 + t)) := by ring
        have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
        have hrem : 0 ≤ d - Q v * (1 + t) := by nlinarith [ht.1, ht.2]
        have hprod : 0 ≤ (1 - t) * (d - Q v * (1 + t)) := mul_nonneg h1t hrem
        linarith
      · have hd_lt : d < 2 * Q v := lt_of_not_ge hd_ge
        have hd_sq : d ^ 2 ≤ 4 * Q v * a := hd_mid hd_pos hd_lt
        have hQpos : 0 < Q v := by linarith
        have hid : 4 * Q v * (Q v * t ^ 2 - d * t + a) =
            (2 * Q v * t - d) ^ 2 + (4 * Q v * a - d ^ 2) := by ring
        have hrhs : 0 ≤ (2 * Q v * t - d) ^ 2 + (4 * Q v * a - d ^ 2) := by
          nlinarith [sq_nonneg (2 * Q v * t - d)]
        have h4Q : 0 < 4 * Q v := by positivity
        nlinarith
