import OMAStatements.S_mo_287800

/-!
Disproof (the bound fails already for real `s = 2`). For `g = diag(t, 1/t)` (`t ≥ 1`) we have
`det g = 1`, so the claimed bound is `‖ζ₁(g, 2)‖ ≤ c`. All terms are positive reals
`(t v₀² + v₁²/t)^(-2)`, the series is summable (it is at most `t² ‖v‖^(-4)` and `‖v‖^(-4)` is
summable over `ℤ²`), and the term of `v = (0, 1)` alone equals `t²`. Hence
`‖ζ₁(g, 2)‖ ≥ t²/2`, which exceeds `c` for large `t`.
-/

open Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287800.main) := by
  intro h
  obtain ⟨c, α, hc⟩ := h 2 (by norm_num)
  set t : ℝ := max 1 (2 * |c| + 1) with htdef
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht0 : 0 < t := by linarith
  have htc : 2 * c < t ^ 2 := by
    have h1 : 2 * |c| + 1 ≤ t := le_max_right _ _
    nlinarith [le_abs_self c, abs_nonneg c]
  set g : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![t, 1 / t] with hg
  have hpd : g.PosDef := by
    rw [hg, posDef_diagonal_iff]
    intro i; fin_cases i <;> simp [ht0]
  have hdet : g.det = 1 := by
    rw [hg, det_diagonal, Fin.prod_univ_two]; simp; field_simp
  have hb := hc g hpd
  rw [hdet, Real.one_rpow, mul_one] at hb
  -- the quadratic form
  let Q : (Fin 2 → ℤ) → ℝ := fun v => t * (v 0 : ℝ) ^ 2 + 1 / t * (v 1 : ℝ) ^ 2
  have hQ : ∀ v : Fin 2 → ℤ,
      (∑ i : Fin 2, ∑ j : Fin 2, (v i : ℝ) * g i j * (v j : ℝ)) = Q v := by
    intro v
    simp only [hg, Fin.sum_univ_two, diagonal_apply]
    simp [Q]; ring
  let S := {v : Fin 2 → ℤ // Int.gcd (v 0) (v 1) = 1}
  let r : S → ℝ := fun v => (Q v.1) ^ (-2 : ℝ)
  have hQpos : ∀ v : S, (1 / t) * ‖v.1‖ ^ 2 ≤ Q v.1 ∧ 0 < ‖v.1‖ := by
    intro v
    have hv : v.1 ≠ 0 := by
      intro h0
      have := v.2
      rw [h0] at this
      simp at this
    refine ⟨?_, norm_pos_iff.2 hv⟩
    have hn : ‖v.1‖ ≤ Real.sqrt ((v.1 0 : ℝ) ^ 2 + (v.1 1 : ℝ) ^ 2) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 (fun i => ?_)
      rw [Int.norm_eq_abs]
      apply Real.le_sqrt_of_sq_le
      fin_cases i <;> simp [sq_abs] <;> nlinarith [sq_nonneg ((v.1 0 : ℝ)), sq_nonneg ((v.1 1 : ℝ))]
    have hn2 : ‖v.1‖ ^ 2 ≤ (v.1 0 : ℝ) ^ 2 + (v.1 1 : ℝ) ^ 2 := by
      calc ‖v.1‖ ^ 2 ≤ (Real.sqrt ((v.1 0 : ℝ) ^ 2 + (v.1 1 : ℝ) ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hn 2
        _ = _ := Real.sq_sqrt (by positivity)
    have h1t : 1 / t ≤ t := by rw [div_le_iff₀ ht0]; nlinarith
    show 1 / t * ‖v.1‖ ^ 2 ≤ t * (v.1 0 : ℝ) ^ 2 + 1 / t * (v.1 1 : ℝ) ^ 2
    have a1 := mul_le_mul_of_nonneg_left hn2 (le_of_lt (div_pos one_pos ht0))
    have a2 := mul_le_mul_of_nonneg_right h1t (sq_nonneg ((v.1 0 : ℝ)))
    nlinarith [a1, a2]
  have hsum : Summable r := by
    have hs := ((EisensteinSeries.summable_one_div_norm_rpow (k := 4) (by norm_num)).subtype
      (fun v : Fin 2 → ℤ => Int.gcd (v 0) (v 1) = 1)).mul_left (t ^ 2)
    refine hs.of_nonneg_of_le (fun v => Real.rpow_nonneg (by
      have := hQpos v; nlinarith [this.1, sq_nonneg ‖v.1‖, ht0.le, (div_pos one_pos ht0).le]) _) ?_
    intro v
    obtain ⟨h1, h2⟩ := hQpos v
    have hpos : 0 < 1 / t * ‖v.1‖ ^ 2 := by positivity
    calc r v = (Q v.1) ^ (-2 : ℝ) := rfl
      _ ≤ (1 / t * ‖v.1‖ ^ 2) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_nonpos hpos h1 (by norm_num)
      _ = t ^ 2 * ‖v.1‖ ^ (-4 : ℝ) := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
        rw [show (‖v.1‖ ^ 2) ^ (-2 : ℝ) = ‖v.1‖ ^ (-4 : ℝ) by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num]
        rw [one_div, Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le]
        norm_num
  have hz : OMA.S_mo_287800.zetaOne g 2 = ((1 / 2 * ∑' v, r v : ℝ) : ℂ) := by
    unfold OMA.S_mo_287800.zetaOne
    rw [Complex.ofReal_mul, Complex.ofReal_tsum]
    congr 1
    · push_cast; ring
    · refine tsum_congr (fun v => ?_)
      rw [hQ v.1]
      have hq : 0 ≤ Q v.1 := by
        have := hQpos v; nlinarith [this.1, sq_nonneg ‖v.1‖, (div_pos one_pos ht0).le]
      show _ = (((Q v.1) ^ (-2 : ℝ) : ℝ) : ℂ)
      rw [Complex.ofReal_cpow hq]
      norm_num
  let v0 : S := ⟨![0, 1], by simp⟩
  have hr0 : r v0 = t ^ 2 := by
    show (t * ((0 : ℤ) : ℝ) ^ 2 + 1 / t * ((1 : ℤ) : ℝ) ^ 2) ^ (-2 : ℝ) = t ^ 2
    rw [show t * ((0 : ℤ) : ℝ) ^ 2 + 1 / t * ((1 : ℤ) : ℝ) ^ 2 = t⁻¹ by simp]
    rw [Real.inv_rpow ht0.le, Real.rpow_neg ht0.le, inv_inv]
    norm_num
  have hle : r v0 ≤ ∑' v, r v :=
    hsum.le_tsum v0 (fun v _ => Real.rpow_nonneg (by
      have := hQpos v; nlinarith [this.1, sq_nonneg ‖v.1‖, (div_pos one_pos ht0).le]) _)
  rw [hz, Complex.norm_real, Real.norm_eq_abs] at hb
  have := le_abs_self (1 / 2 * ∑' v, r v)
  linarith
