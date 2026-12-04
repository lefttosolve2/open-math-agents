import OMAStatements.S_mo_338328

open Filter Real
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_338328.main := by
  classical
  let a : ℚ := 5 / 4
  let f : ℝ → ℝ := fun x => if Irrational x then 0 else 1
  have ha : a ≠ 0 := by norm_num [a]
  have irrational_fraction (b : ℚ) {x : ℝ} (hx : x ≠ 0)
      (hden : 1 + (b : ℝ) * x ≠ 0) :
      Irrational ((a : ℝ) * x / (1 + (b : ℝ) * x)) ↔ Irrational x := by
    have hmul : x * (x⁻¹ + (b : ℝ)) = 1 + (b : ℝ) * x := by
      rw [mul_add, mul_inv_cancel₀ hx, mul_comm x (b : ℝ)]
    have hinv : x⁻¹ + (b : ℝ) ≠ 0 := by
      intro h
      apply hden
      rw [← hmul, h, mul_zero]
    have hfraction : (a : ℝ) * x / (1 + (b : ℝ) * x) = (a : ℝ) / (x⁻¹ + (b : ℝ)) := by
      apply (div_eq_div_iff hden hinv).2
      rw [mul_assoc, hmul]
    rw [hfraction]
    simp [ha]
  refine ⟨(a : ℝ), f, f, ?_, ?_, ⟨fun _ _ => rfl, ?_⟩, ?_⟩
  · norm_num [a]
  · norm_num [a]
  · intro x hx
    have hx_pos : 0 < x := hx.1
    have hx_lt : x < 1 / 2 := hx.2
    have hscale : Irrational ((a : ℝ) * x) ↔ Irrational x := by simp [ha]
    have hminus : Irrational ((a : ℝ) * x / (1 - x)) ↔ Irrational x := by
      simpa only [Rat.cast_neg, Rat.cast_one, neg_mul, one_mul, sub_eq_add_neg] using
        irrational_fraction (-1) hx_pos.ne' (by push_cast; linarith)
    have hplus : Irrational ((a : ℝ) * x / (1 + x)) ↔ Irrational x := by
      simpa only [Rat.cast_one, one_mul] using
        irrational_fraction 1 hx_pos.ne' (by push_cast; linarith)
    simp only [f, hscale, hminus, hplus]
    ring
  · rintro ⟨L, hL⟩
    let seq (c : ℝ) (n : ℕ) : ℝ := c / ((n + 3 : ℕ) : ℝ)
    have hseq (c : ℝ) (hc : 0 < c) : Tendsto (seq c) atTop (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨
        (tendsto_const_div_atTop_nhds_zero_nat c).comp (tendsto_add_atTop_nat 3),
        Eventually.of_forall ?_⟩
      intro n
      exact div_pos hc (by positivity)
    have hirr (c : ℝ) (n : ℕ) : Irrational (seq c n) ↔ Irrational c :=
      irrational_div_natCast_iff.trans (and_iff_right (by omega))
    have hone : L = 1 := tendsto_nhds_unique
      ((hL.comp (hseq 1 zero_lt_one)).congr fun n => by
        change f (seq 1 n) = 1
        simp [f, hirr])
      tendsto_const_nhds
    have hzero : L = 0 := tendsto_nhds_unique
      ((hL.comp (hseq (√2) (by positivity))).congr fun n => by
        change f (seq (√2) n) = 0
        simp [f, hirr, irrational_sqrt_two])
      tendsto_const_nhds
    exact one_ne_zero (hone.symm.trans hzero)
