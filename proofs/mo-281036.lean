import OMAStatements.S_mo_281036
import Mathlib

/-!
Each term has norm (|k|/g(k)) exp(-σ|k|) ≤ |k| exp(-σ|k|) ≤ (2/σ) exp(-σ|k|/2), and since
|k| ≥ (|k₁|+|k₂|)/2 this is at most (2/σ) r^|k₁| r^|k₂| with r = exp(-σ/4) < 1, a summable
product of two geometric series over ℤ. Restrict to the subtype k ≠ 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_281036.main := by
  intro s hs
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.exp (-s.re / 4) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ Real.exp_pos _
  have hr1 : r < 1 := hr ▸ Real.exp_lt_one_iff.mpr (by linarith)
  have hgeo : Summable (fun n : ℤ => r ^ n.natAbs) := by
    apply Summable.of_nat_of_neg
    · simpa using summable_geometric_of_lt_one hr0.le hr1
    · simpa using summable_geometric_of_lt_one hr0.le hr1
  have hprod : Summable (fun k : ℤ × ℤ => 2 / s.re * (r ^ k.1.natAbs * r ^ k.2.natAbs)) :=
    (hgeo.mul_of_nonneg hgeo (fun _ => pow_nonneg hr0.le _)
      (fun _ => pow_nonneg hr0.le _)).mul_left _
  have hbound : ∀ k : ℤ × ℤ, ‖OMA.S_mo_281036.term s k‖ ≤
      2 / s.re * (r ^ k.1.natAbs * r ^ k.2.natAbs) := by
    intro k
    have hx0 : 0 ≤ OMA.S_mo_281036.absK k := Real.sqrt_nonneg _
    have hq0 : 0 ≤ OMA.S_mo_281036.absK k / (OMA.S_mo_281036.g k : ℝ) :=
      div_nonneg hx0 (Nat.cast_nonneg _)
    have hq : OMA.S_mo_281036.absK k / (OMA.S_mo_281036.g k : ℝ) ≤
        OMA.S_mo_281036.absK k := by
      rcases Nat.eq_zero_or_pos (OMA.S_mo_281036.g k) with h | h
      · rw [h, Nat.cast_zero, div_zero]
        exact hx0
      · exact div_le_self hx0 (Nat.one_le_cast.mpr h)
    have hnorm : ‖OMA.S_mo_281036.term s k‖ =
        OMA.S_mo_281036.absK k / (OMA.S_mo_281036.g k : ℝ) *
          Real.exp (-s.re * OMA.S_mo_281036.absK k) := by
      unfold OMA.S_mo_281036.term
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0, Complex.norm_exp,
        Complex.re_mul_ofReal, Complex.neg_re]
    have hA : ((k.1.natAbs : ℕ) : ℝ) = |(k.1 : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have hB : ((k.2.natAbs : ℕ) : ℝ) = |(k.2 : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have hlow : (|(k.1 : ℝ)| + |(k.2 : ℝ)|) / 2 ≤ OMA.S_mo_281036.absK k := by
      unfold OMA.S_mo_281036.absK
      rw [Real.le_sqrt (by positivity) (by positivity)]
      nlinarith [sq_abs (k.1 : ℝ), sq_abs (k.2 : ℝ), sq_nonneg (|(k.1 : ℝ)| - |(k.2 : ℝ)|)]
    rw [hnorm, hr, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, hA, hB]
    generalize OMA.S_mo_281036.absK k = x at hx0 hq0 hq hlow ⊢
    have he : s.re * x / 2 ≤ Real.exp (s.re * x / 2) := by
      linarith [Real.add_one_le_exp (s.re * x / 2)]
    have hsplit : Real.exp (-s.re * x / 2) =
        Real.exp (s.re * x / 2) * Real.exp (-s.re * x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h1 : x * Real.exp (-s.re * x) ≤ 2 / s.re * Real.exp (-s.re * x / 2) := by
      rw [hsplit, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      rw [div_mul_eq_mul_div, le_div_iff₀ hs]
      linarith
    calc x / (OMA.S_mo_281036.g k : ℝ) * Real.exp (-s.re * x)
        ≤ x * Real.exp (-s.re * x) := mul_le_mul_of_nonneg_right hq (Real.exp_pos _).le
      _ ≤ 2 / s.re * Real.exp (-s.re * x / 2) := h1
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.exp_le_exp.mpr
          nlinarith [mul_le_mul_of_nonneg_left hlow hs.le]
  exact (Summable.of_norm_bounded hprod hbound).comp_injective Subtype.val_injective
