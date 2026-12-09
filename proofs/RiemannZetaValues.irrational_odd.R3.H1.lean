import OMAReductions.R_RiemannZetaValues_irrational_odd_R3

-- Proof of RiemannZetaValues.irrational_odd.R3.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `RiemannZetaValues.irrational_odd.R3.H1`

Proves:
1. Exact real-series representation `riemannZeta (2 * n + 1) = (∑' k, 1 / (k + 1)^(2 * n + 1) : ℂ)`
   for every `n ≥ 1`.
2. Strict non-integrality enclosure `1 < ∑' k, 1 / (k + 1)^(2 * n + 1) < 2` via comparison with the
   telescoping series `∑' k, (1 / (k + 1) - 1 / (k + 2)) = 1`.
3. Apéry/Dirichlet linear-form irrationality criterion: arbitrarily small nonzero `|q * x - p|`
   implies `Irrational x`.
-/

namespace OMA.P_RiemannZetaValues_irrational_odd_R3_H1

open Filter Topology

lemma hasSum_telescoping :
    HasSum (fun k : ℕ => (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) 1 := by
  have hterm : ∀ k : ℕ, (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) =
      (1 : ℝ) / ((k : ℝ) + 1) - (1 : ℝ) / ((k : ℝ) + 2) := by
    intro k
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
  simp_rw [hterm]
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hsum : ∀ N : ℕ, ∑ k ∈ Finset.range N, ((1 : ℝ) / ((k : ℝ) + 1) - (1 : ℝ) / ((k : ℝ) + 2)) =
        1 - (1 : ℝ) / ((N : ℝ) + 1) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
    simp_rw [hsum]
    have hzero : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hzero
  · intro k
    rw [← hterm k]
    positivity

lemma summable_inv_pow (m : ℕ) (hm : 2 ≤ m) :
    Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ m) := by
  have h := (Real.summable_nat_pow_inv.mpr (by omega : 1 < m))
  have hshift := (summable_nat_add_iff 1).mpr h
  exact hshift.congr fun k => by push_cast; rw [one_div]

lemma real_zeta_eq_and_bounds (m : ℕ) (hm : 2 ≤ m) :
    riemannZeta (m : ℂ) = ((∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ m : ℝ) : ℂ) ∧
    1 < ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ m ∧
    ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ m < 2 := by
  have hre : 1 < ((m : ℂ)).re := by
    simp only [Complex.natCast_re]
    exact_mod_cast (by omega : 1 < m)
  have hsum_m := summable_inv_pow m hm
  refine ⟨?_, ?_, ?_⟩
  · rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre, Complex.ofReal_tsum]
    congr 1
    ext k
    push_cast
    rw [Complex.cpow_natCast]
  · have hsum2 : (∑ k ∈ ({0, 1} : Finset ℕ), (1 : ℝ) / ((k : ℝ) + 1) ^ m) ≤
        ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ m :=
      hsum_m.sum_le_tsum {0, 1} (fun k _ => by positivity)
    have hval : ∑ k ∈ ({0, 1} : Finset ℕ), (1 : ℝ) / ((k : ℝ) + 1) ^ m = 1 + 1 / (2 : ℝ) ^ m := by
      simp
      norm_num
    have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ m := by positivity
    linarith
  · rw [hsum_m.tsum_eq_zero_add]
    have h0 : (1 : ℝ) / (((0 : ℕ) : ℝ) + 1) ^ m = 1 := by simp
    rw [h0]
    have hshift_sum : Summable (fun k : ℕ => (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ m) :=
      (summable_nat_add_iff 1).mpr hsum_m
    have htel := hasSum_telescoping
    have hlt : ∑' k : ℕ, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ m <
        ∑' k : ℕ, (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
      refine Summable.tsum_lt_tsum (i := 0) ?_ ?_ hshift_sum htel.summable
      · intro k
        push_cast
        have hbase : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hsq : ((k : ℝ) + 1) * ((k : ℝ) + 2) ≤ ((k : ℝ) + 2) ^ 2 := by nlinarith
        have hpow : ((k : ℝ) + 2) ^ 2 ≤ ((k : ℝ) + 2) ^ m := pow_le_pow_right₀ hbase hm
        have hmul_pos : 0 < ((k : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
        have hcomb : ((k : ℝ) + 1) * ((k : ℝ) + 2) ≤ ((k : ℝ) + 2) ^ m := hsq.trans hpow
        have hrew : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
        rw [hrew]
        exact one_div_le_one_div_of_le hmul_pos hcomb
      · push_cast
        have hpow2 : (2 : ℝ) < (2 : ℝ) ^ m := by
          have h1 : (2 : ℝ) < (2 : ℝ) ^ 2 := by norm_num
          exact lt_of_lt_of_le h1 (pow_le_pow_right₀ (by norm_num) hm)
        have hrew : (1 : ℝ) + 1 = 2 := by norm_num
        have hrew2 : ((0 : ℝ) + 1) * ((0 : ℝ) + 2) = 2 := by norm_num
        rw [hrew, hrew2]
        exact one_div_lt_one_div_of_lt (by norm_num) hpow2
    rw [htel.tsum_eq] at hlt
    linarith

lemma apery_criterion (x : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (q : ℕ) (p : ℤ), 0 < q ∧ 0 < |(q : ℝ) * x - (p : ℝ)| ∧
      |(q : ℝ) * x - (p : ℝ)| < ε) :
    Irrational x := by
  intro ⟨r, hr⟩
  have hden_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.den_pos
  obtain ⟨q, p, _, hpos, hlt⟩ := h (1 / (r.den : ℝ)) (by positivity)
  rw [← hr] at hpos hlt
  have hrat : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := Rat.cast_def r
  rw [hrat] at hpos hlt
  have hdiff : (q : ℝ) * ((r.num : ℝ) / (r.den : ℝ)) - (p : ℝ) =
      (((q : ℤ) * r.num - p * (r.den : ℤ) : ℤ) : ℝ) / (r.den : ℝ) := by
    push_cast
    field_simp
  rw [hdiff, abs_div, abs_of_pos hden_pos] at hpos hlt
  have hnum_ne : ((q : ℤ) * r.num - p * (r.den : ℤ)) ≠ 0 := by
    intro h0
    rw [h0] at hpos
    simp at hpos
  have hnum_ge1 : (1 : ℝ) ≤ |(((q : ℤ) * r.num - p * (r.den : ℤ) : ℤ) : ℝ)| := by
    have habs : (1 : ℤ) ≤ |(q : ℤ) * r.num - p * (r.den : ℤ)| :=
      Int.one_le_abs hnum_ne
    exact_mod_cast habs
  have hge : 1 / (r.den : ℝ) ≤ |(((q : ℤ) * r.num - p * (r.den : ℤ) : ℤ) : ℝ)| / (r.den : ℝ) :=
    div_le_div_of_nonneg_right hnum_ge1 (le_of_lt hden_pos)
  linarith

end OMA.P_RiemannZetaValues_irrational_odd_R3_H1

theorem OMA.solution : OMA.R_RiemannZetaValues_irrational_odd_R3.H1 := by
  refine ⟨fun n hn => ?_, OMA.P_RiemannZetaValues_irrational_odd_R3_H1.apery_criterion⟩
  have h := OMA.P_RiemannZetaValues_irrational_odd_R3_H1.real_zeta_eq_and_bounds (2 * n + 1) (by omega)
  simpa [Nat.cast_add, Nat.cast_mul] using h
