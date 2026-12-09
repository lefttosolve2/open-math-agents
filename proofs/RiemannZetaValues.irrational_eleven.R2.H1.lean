import OMAReductions.R_RiemannZetaValues_irrational_eleven_R2

-- Proof of RiemannZetaValues.irrational_eleven.R2.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `RiemannZetaValues.irrational_eleven.R2.H1`

Proves `riemannZeta 11 = (∑' k, 1 / (k + 1)^11 : ℂ)`, strict enclosure `1 < ∑' k, 1 / (k + 1)^11 < 2`,
and the Apéry/Dirichlet linear-form irrationality criterion.
-/

namespace OMA.P_RiemannZetaValues_irrational_eleven_R2_H1

open Filter Topology

lemma hasSum_telescoping :
    HasSum (fun k : ℕ => (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) 1 := by
  have hterm : ∀ k : ℕ, (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) =
      (1 : ℝ) / ((k : ℝ) + 1) - (1 : ℝ) / ((k : ℝ) + 2) := by
    intro k
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp; ring
  simp_rw [hterm]
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hsum : ∀ N : ℕ, ∑ k ∈ Finset.range N, ((1 : ℝ) / ((k : ℝ) + 1) - (1 : ℝ) / ((k : ℝ) + 2)) =
        1 - (1 : ℝ) / ((N : ℝ) + 1) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    simp_rw [hsum]
    have hzero : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hzero
  · intro k; rw [← hterm k]; positivity

lemma summable_inv_pow (m : ℕ) (hm : 2 ≤ m) :
    Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ m) := by
  have h := (Real.summable_nat_pow_inv.mpr (by omega : 1 < m))
  have hshift := (summable_nat_add_iff 1).mpr h
  exact hshift.congr fun k => by push_cast; rw [one_div]

lemma real_zeta_eleven :
    riemannZeta 11 = ((∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 11 : ℝ) : ℂ) ∧
    1 < ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 11 ∧
    ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 11 < 2 := by
  have hsum11 := summable_inv_pow 11 (by omega)
  refine ⟨?_, ?_, ?_⟩
  · have hre : 1 < (11 : ℂ).re := by norm_num
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre, Complex.ofReal_tsum]
    congr 1; ext k
    push_cast
    rw [show (11 : ℂ) = ((11 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  · have hsum2 := hsum11.sum_le_tsum ({0, 1} : Finset ℕ) (fun k _ => by positivity)
    have hval : ∑ k ∈ ({0, 1} : Finset ℕ), (1 : ℝ) / ((k : ℝ) + 1) ^ 11 = 1 + 1 / (2 : ℝ) ^ 11 := by
      simp; norm_num
    linarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ 11 by positivity]
  · rw [hsum11.tsum_eq_zero_add]
    have h0 : (1 : ℝ) / (((0 : ℕ) : ℝ) + 1) ^ 11 = 1 := by simp
    rw [h0]
    have hshift_sum : Summable (fun k : ℕ => (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ 11) :=
      (summable_nat_add_iff 1).mpr hsum11
    have htel := hasSum_telescoping
    have hlt : ∑' k : ℕ, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ 11 <
        ∑' k : ℕ, (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
      refine Summable.tsum_lt_tsum (i := 0) ?_ ?_ hshift_sum htel.summable
      · intro k; push_cast
        have hbase : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hcomb : ((k : ℝ) + 1) * ((k : ℝ) + 2) ≤ ((k : ℝ) + 2) ^ 11 :=
          (by nlinarith : ((k : ℝ) + 1) * ((k : ℝ) + 2) ≤ ((k : ℝ) + 2) ^ 2).trans
            (pow_le_pow_right₀ hbase (by omega))
        rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
        exact one_div_le_one_div_of_le (by positivity) hcomb
      · norm_num
    rw [htel.tsum_eq] at hlt
    linarith

lemma apery_criterion (x : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (q : ℕ) (p : ℤ), 0 < q ∧ 0 < |(q : ℝ) * x - (p : ℝ)| ∧
      |(q : ℝ) * x - (p : ℝ)| < ε) :
    Irrational x := by
  intro ⟨r, hr⟩
  have hden_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.den_pos
  obtain ⟨q, p, _, hpos, hlt⟩ := h (1 / (r.den : ℝ)) (by positivity)
  rw [← hr, Rat.cast_def r] at hpos hlt
  have hdiff : (q : ℝ) * ((r.num : ℝ) / (r.den : ℝ)) - (p : ℝ) =
      (((q : ℤ) * r.num - p * (r.den : ℤ) : ℤ) : ℝ) / (r.den : ℝ) := by
    push_cast; field_simp
  rw [hdiff, abs_div, abs_of_pos hden_pos] at hpos hlt
  have hnum_ne : ((q : ℤ) * r.num - p * (r.den : ℤ)) ≠ 0 := by
    intro h0; rw [h0] at hpos; simp at hpos
  have hnum_ge1 : (1 : ℝ) ≤ |(((q : ℤ) * r.num - p * (r.den : ℤ) : ℤ) : ℝ)| := by
    have habs : (1 : ℤ) ≤ |(q : ℤ) * r.num - p * (r.den : ℤ)| := Int.one_le_abs hnum_ne
    exact_mod_cast habs
  have hge := div_le_div_of_nonneg_right hnum_ge1 (le_of_lt hden_pos)
  linarith

end OMA.P_RiemannZetaValues_irrational_eleven_R2_H1

theorem OMA.solution : OMA.R_RiemannZetaValues_irrational_eleven_R2.H1 := by
  obtain ⟨h1, h2, h3⟩ := OMA.P_RiemannZetaValues_irrational_eleven_R2_H1.real_zeta_eleven
  exact ⟨h1, h2, h3, OMA.P_RiemannZetaValues_irrational_eleven_R2_H1.apery_criterion⟩
