import OMAStatements.S_arxiv_1907_11633

open OMA.S_arxiv_1907_11633
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_11633.main := by
  intro ε x hε hx
  congr 1
  set b : ℝ := |x| / ε
  have hb_pos : 0 < b := div_pos (abs_pos.2 hx) hε
  have hset : {y : ℝ | |x| > ε * y} ∩ Ioi (0 : ℝ) = Ioo (0 : ℝ) b := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Ioi, Set.mem_Ioo, gt_iff_lt, b]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, (lt_div_iff₀ hε).2 (by linarith)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by have := (lt_div_iff₀ hε).1 h2; linarith, h1⟩
  have hmeas : MeasurableSet {y : ℝ | |x| > ε * y} :=
    (isOpen_lt (continuous_const.mul continuous_id) continuous_const).measurableSet
  have hind : (∫ y in Ioi (0 : ℝ), ({y : ℝ | |x| > ε * y}).indicator
      (fun y => (1 / x) * (2 * y / (1 + y ^ 2) ^ 2)) y) =
      ∫ y in Ioo (0 : ℝ) b, (1 / x) * (2 * y / (1 + y ^ 2) ^ 2) := by
    rw [MeasureTheory.setIntegral_indicator hmeas, Set.inter_comm, hset]
  rw [hind, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hb_pos.le]
  have hderiv : ∀ y : ℝ,
      HasDerivAt (fun t : ℝ => (1 / x) * (-1 / (1 + t ^ 2)))
        ((1 / x) * (2 * y / (1 + y ^ 2) ^ 2)) y := by
    intro y
    have hden_ne : 1 + y ^ 2 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).const_add (1 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => (-1 : ℝ) / (1 + t ^ 2))
        (2 * y / (1 + y ^ 2) ^ 2) y :=
      ((hasDerivAt_const y (-1 : ℝ)).div h1 hden_ne).congr_deriv (by ring)
    exact h2.const_mul (1 / x)
  have hcont : Continuous (fun y : ℝ => (1 / x) * (2 * y / (1 + y ^ 2) ^ 2)) := by
    refine continuous_const.mul ((continuous_const.mul continuous_id).div ?_ fun y => by positivity)
    exact (continuous_const.add (continuous_id.pow 2)).pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hderiv y)
    (hcont.intervalIntegrable 0 b)]
  have hb2 : b ^ 2 = x ^ 2 / ε ^ 2 := by
    dsimp only [b]; rw [div_pow, sq_abs]
  have hden1 : 1 + b ^ 2 ≠ 0 := by positivity
  have hden2 : ε ^ 2 + x ^ 2 ≠ 0 := by positivity
  rw [hb2]
  field_simp [hx, hε.ne', hden2]
  ring
