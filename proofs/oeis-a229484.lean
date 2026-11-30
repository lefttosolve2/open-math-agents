import OMAStatements.S_oeis_a229484

open Real Filter Topology Finset

namespace OEISA229484

/-! ### Module 1: Robbins' Two-Sided Stirling Bound -/

noncomputable def stirlingErr (n : ℕ) : ℝ :=
  Real.log (n.factorial : ℝ) - ((n : ℝ) + 1 / 2) * Real.log n + n - Real.log (2 * Real.pi) / 2

lemma stirlingErr_eq_log_stirlingSeq {n : ℕ} (hn : 1 ≤ n) :
    stirlingErr n = Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  rw [Stirling.log_stirlingSeq_formula, stirlingErr]
  rw [Real.log_mul (by norm_num) hn_pos.ne',
      Real.log_div hn_pos.ne' (Real.exp_pos 1).ne', Real.log_exp,
      Real.log_sqrt hpi.le, Real.log_mul (by norm_num) hpi.ne']
  ring

lemma log_stirlingSeq_sdiff_lower {k : ℕ} (hk : 1 ≤ k) :
    1 / (12 * (k : ℝ) + 1) - 1 / (12 * ((k + 1 : ℕ) : ℝ) + 1) ≤
      Real.log (Stirling.stirlingSeq k) - Real.log (Stirling.stirlingSeq (k + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hsum := Stirling.log_stirlingSeq_sdiff_hasSum m
  have h0 : (1 : ℝ) / (2 * ((0 + 1 : ℕ) : ℝ) + 1) *
      ((1 / (2 * ((m + 1 : ℕ) : ℝ) + 1)) ^ 2) ^ (0 + 1) ≤
      Real.log (Stirling.stirlingSeq (m + 1)) - Real.log (Stirling.stirlingSeq (m + 2)) :=
    le_hasSum hsum 0 (fun j _ => by positivity)
  have hkm : ((m + 1 : ℕ) : ℝ) ≥ 1 := by exact_mod_cast Nat.succ_pos m
  have hpos1 : (0 : ℝ) < 12 * ((m + 1 : ℕ) : ℝ) + 1 := by linarith
  have hpos2 : (0 : ℝ) < 12 * ((m + 2 : ℕ) : ℝ) + 1 := by
    push_cast; linarith
  have hpos3 : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) + 1 := by linarith
  have halg : 1 / (12 * ((m + 1 : ℕ) : ℝ) + 1) - 1 / (12 * ((m + 1 + 1 : ℕ) : ℝ) + 1) ≤
      1 / (2 * ((0 + 1 : ℕ) : ℝ) + 1) * ((1 / (2 * ((m + 1 : ℕ) : ℝ) + 1)) ^ 2) ^ (0 + 1) := by
    have h1 : (1 : ℝ) / (2 * ((0 + 1 : ℕ) : ℝ) + 1) *
        ((1 / (2 * ((m + 1 : ℕ) : ℝ) + 1)) ^ 2) ^ (0 + 1) =
        1 / (3 * (2 * ((m + 1 : ℕ) : ℝ) + 1) ^ 2) := by
      push_cast; field_simp; ring
    rw [h1]
    have h2 : 1 / (12 * ((m + 1 : ℕ) : ℝ) + 1) - 1 / (12 * ((m + 1 + 1 : ℕ) : ℝ) + 1) =
        12 / ((12 * ((m + 1 : ℕ) : ℝ) + 1) * (12 * ((m + 2 : ℕ) : ℝ) + 1)) := by
      have hcast : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := by norm_cast
      rw [hcast]
      field_simp
      push_cast
      ring
    rw [h2, div_le_div_iff₀ (mul_pos hpos1 hpos2) (by positivity)]
    have hcast : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    nlinarith
  exact halg.trans h0

lemma log_stirlingSeq_sdiff_upper {k : ℕ} (hk : 1 ≤ k) :
    Real.log (Stirling.stirlingSeq k) - Real.log (Stirling.stirlingSeq (k + 1)) ≤
      1 / (12 * (k : ℝ)) - 1 / (12 * ((k + 1 : ℕ) : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have h1 := Stirling.log_stirlingSeq_sdiff_le k
  have h2 : (1 : ℝ) / (12 * (k : ℝ) * ((k : ℝ) + 1)) =
      1 / (12 * (k : ℝ)) - 1 / (12 * ((k + 1 : ℕ) : ℝ)) := by
    push_cast
    field_simp
    ring
  linarith

lemma stirlingErr_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 / (12 * (n : ℝ) + 1) ≤ stirlingErr n ∧ stirlingErr n ≤ 1 / (12 * (n : ℝ)) := by
  rw [stirlingErr_eq_log_stirlingSeq hn]
  have hadd : Tendsto (fun N : ℕ => n + N) atTop atTop := by
    simpa [Nat.add_comm] using tendsto_add_atTop_nat n
  have h_lim : Tendsto (fun N : ℕ => Real.log (Stirling.stirlingSeq (n + N)))
      atTop (𝓝 (Real.log (Real.sqrt Real.pi))) := by
    have hcont : ContinuousAt Real.log (Real.sqrt Real.pi) :=
      Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne'
    exact hcont.tendsto.comp
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp hadd)
  have h_sub_lim : Tendsto (fun N : ℕ => Real.log (Stirling.stirlingSeq n) -
      Real.log (Stirling.stirlingSeq (n + N)))
      atTop (𝓝 (Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi))) :=
    tendsto_const_nhds.sub h_lim
  have h_inv1 : Tendsto (fun N : ℕ => 1 / (12 * ((n + N : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => 12 * ((n + N : ℕ) : ℝ) + 1) atTop atTop := by
      refine Tendsto.atTop_add ?_ tendsto_const_nhds
      exact Tendsto.const_mul_atTop (by norm_num)
        (tendsto_natCast_atTop_atTop.comp hadd)
    exact (tendsto_inv_atTop_zero.comp h1).congr fun N => by simp [one_div]
  have h_inv2 : Tendsto (fun N : ℕ => 1 / (12 * ((n + N : ℕ) : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => 12 * ((n + N : ℕ) : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num)
        (tendsto_natCast_atTop_atTop.comp hadd)
    exact (tendsto_inv_atTop_zero.comp h1).congr fun N => by simp [one_div]
  have h_low_N : ∀ N : ℕ,
      1 / (12 * (n : ℝ) + 1) - 1 / (12 * ((n + N : ℕ) : ℝ) + 1) ≤
        Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + N)) := by
    intro N
    have hsum1 : ∑ j ∈ Finset.range N,
        (1 / (12 * ((n + j : ℕ) : ℝ) + 1) - 1 / (12 * ((n + j + 1 : ℕ) : ℝ) + 1)) =
        1 / (12 * (n : ℝ) + 1) - 1 / (12 * ((n + N : ℕ) : ℝ) + 1) := by
      have := Finset.sum_range_sub' (fun j => 1 / (12 * ((n + j : ℕ) : ℝ) + 1)) N
      simpa [Nat.add_assoc] using this
    have hsum2 : ∑ j ∈ Finset.range N,
        (Real.log (Stirling.stirlingSeq (n + j)) - Real.log (Stirling.stirlingSeq (n + j + 1))) =
        Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + N)) := by
      have := Finset.sum_range_sub' (fun j => Real.log (Stirling.stirlingSeq (n + j))) N
      simpa [Nat.add_assoc] using this
    rw [← hsum1, ← hsum2]
    exact Finset.sum_le_sum fun j _ => log_stirlingSeq_sdiff_lower (by omega)
  have h_up_N : ∀ N : ℕ,
      Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + N)) ≤
        1 / (12 * (n : ℝ)) - 1 / (12 * ((n + N : ℕ) : ℝ)) := by
    intro N
    have hsum1 : ∑ j ∈ Finset.range N,
        (Real.log (Stirling.stirlingSeq (n + j)) - Real.log (Stirling.stirlingSeq (n + j + 1))) =
        Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + N)) := by
      have := Finset.sum_range_sub' (fun j => Real.log (Stirling.stirlingSeq (n + j))) N
      simpa [Nat.add_assoc] using this
    have hsum2 : ∑ j ∈ Finset.range N,
        (1 / (12 * ((n + j : ℕ) : ℝ)) - 1 / (12 * ((n + j + 1 : ℕ) : ℝ))) =
        1 / (12 * (n : ℝ)) - 1 / (12 * ((n + N : ℕ) : ℝ)) := by
      have := Finset.sum_range_sub' (fun j => 1 / (12 * ((n + j : ℕ) : ℝ))) N
      simpa [Nat.add_assoc] using this
    rw [← hsum1, ← hsum2]
    exact Finset.sum_le_sum fun j _ => log_stirlingSeq_sdiff_upper (by omega)
  constructor
  · have hlim1 : Tendsto (fun N : ℕ => 1 / (12 * (n : ℝ) + 1) - 1 / (12 * ((n + N : ℕ) : ℝ) + 1))
        atTop (𝓝 (1 / (12 * (n : ℝ) + 1) - 0)) := tendsto_const_nhds.sub h_inv1
    rw [sub_zero] at hlim1
    exact le_of_tendsto_of_tendsto hlim1 h_sub_lim (Eventually.of_forall h_low_N)
  · have hlim2 : Tendsto (fun N : ℕ => 1 / (12 * (n : ℝ)) - 1 / (12 * ((n + N : ℕ) : ℝ)))
        atTop (𝓝 (1 / (12 * (n : ℝ)) - 0)) := tendsto_const_nhds.sub h_inv2
    rw [sub_zero] at hlim2
    exact le_of_tendsto_of_tendsto h_sub_lim hlim2 (Eventually.of_forall h_up_N)

lemma abs_stirlingErr_sub_le {n : ℕ} (hn : 1 ≤ n) :
    |stirlingErr n - 1 / (12 * (n : ℝ))| ≤ 1 / (144 * (n : ℝ) ^ 2) := by
  obtain ⟨hl, hu⟩ := stirlingErr_bounds hn
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [abs_le]
  constructor
  · have h1 : -(1 / (144 * (n : ℝ) ^ 2)) ≤ 1 / (12 * (n : ℝ) + 1) - 1 / (12 * (n : ℝ)) := by
      have hdiff : 1 / (12 * (n : ℝ) + 1) - 1 / (12 * (n : ℝ)) =
          -(1 / (12 * (n : ℝ) * (12 * (n : ℝ) + 1))) := by
        field_simp; ring
      rw [hdiff, neg_le_neg_iff]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    linarith
  · have : (0 : ℝ) ≤ 1 / (144 * (n : ℝ) ^ 2) := by positivity
    linarith

/-! ### Module 2: Elementary Log Taylor Bounds and Binomial Asymptotics -/

noncomputable def Lfun (r : ℝ) : ℝ := Real.log (4 * r / Real.pi)
noncomputable def Psi (r : ℝ) : ℝ := r * Lfun r - (Lfun r) ^ 2 / 12 + Lfun r / 2 - 1 / 4

lemma log_one_sub_add_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ (1 - x) * Real.log (1 - x) + (1 + x) * Real.log (1 + x) - (x ^ 2 + x ^ 4 / 6) ∧
    (1 - x) * Real.log (1 - x) + (1 + x) * Real.log (1 + x) - (x ^ 2 + x ^ 4 / 6) ≤ x ^ 6 / 10 := by
  let h : ℝ → ℝ := fun t => (1 - t) * Real.log (1 - t) + (1 + t) * Real.log (1 + t) - (t ^ 2 + t ^ 4 / 6)
  let h1 : ℝ → ℝ := fun t => Real.log (1 + t) - Real.log (1 - t) - 2 * t - 2 / 3 * t ^ 3
  let h2 : ℝ → ℝ := fun t => 2 * t ^ 4 / (1 - t ^ 2)
  have hh1 : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt h (h1 t) t := by
    intro t ht
    have h1m : 1 - t ≠ 0 := by linarith [ht.2]
    have h1p : 1 + t ≠ 0 := by linarith [ht.1]
    have d1 : HasDerivAt (fun s => (1 - s) * Real.log (1 - s))
        ((-1) * Real.log (1 - t) + (1 - t) * ((-1) / (1 - t))) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
      have hb : HasDerivAt (fun s : ℝ => Real.log (1 - s)) ((-1) / (1 - t)) t :=
        ha.log h1m
      exact ha.mul hb
    have d2 : HasDerivAt (fun s => (1 + s) * Real.log (1 + s))
        (1 * Real.log (1 + t) + (1 + t) * (1 / (1 + t))) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
        simpa using (hasDerivAt_id' t).const_add (1 : ℝ)
      have hb : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t :=
        ha.log h1p
      exact ha.mul hb
    have d3 : HasDerivAt (fun s : ℝ => s ^ 2 + s ^ 4 / 6) (2 * t + 4 * t ^ 3 / 6) t := by
      have hd := (hasDerivAt_pow 2 t).add ((hasDerivAt_pow 4 t).div_const (6 : ℝ))
      rwa [show (↑(2 : ℕ) : ℝ) * t ^ (2 - 1) + (↑(4 : ℕ) : ℝ) * t ^ (4 - 1) / 6 =
        2 * t + 4 * t ^ 3 / 6 by norm_num] at hd
    have hd := (d1.add d2).sub d3
    rwa [show ((-1) * Real.log (1 - t) + (1 - t) * ((-1) / (1 - t)) +
        (1 * Real.log (1 + t) + (1 + t) * (1 / (1 + t))) - (2 * t + 4 * t ^ 3 / 6)) = h1 t by
      dsimp only [h1]; field_simp; ring] at hd
  have hh2 : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt h1 (h2 t) t := by
    intro t ht
    have h1m : 1 - t ≠ 0 := by linarith [ht.2]
    have h1p : 1 + t ≠ 0 := by linarith [ht.1]
    have d1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
        simpa using (hasDerivAt_id' t).const_add (1 : ℝ)
      exact ha.log h1p
    have d2 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) ((-1) / (1 - t)) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
      exact ha.log h1m
    have d3 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
    have d4 : HasDerivAt (fun s : ℝ => 2 / 3 * s ^ 3) (2 * t ^ 2) t := by
      have hd := (hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ)
      rwa [show (2 / 3 : ℝ) * ((↑(3 : ℕ) : ℝ) * t ^ (3 - 1)) = 2 * t ^ 2 by norm_num; ring] at hd
    have hd := ((d1.sub d2).sub d3).sub d4
    have h1m2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    rwa [show 1 / (1 + t) - (-1) / (1 - t) - 2 - 2 * t ^ 2 = h2 t by
      dsimp only [h2]; field_simp; ring] at hd
  have h1_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ h1 t := by
    intro t ht
    have hmono : MonotoneOn h1 (Set.Icc 0 (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
      · exact fun s hs => (hh2 s hs).continuousAt.continuousWithinAt
      · exact fun s hs => (hh2 s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [(hh2 s (interior_subset hs)).deriv]
        dsimp only [h2]
        have hs' := interior_subset hs
        have : 0 < 1 - s ^ 2 := by nlinarith [hs'.1, hs'.2]
        positivity
    have h0 : h1 0 = 0 := by simp [h1]
    rw [← h0]
    exact hmono (by norm_num) ht ht.1
  have h1_upper : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), h1 t ≤ 3 / 5 * t ^ 5 := by
    intro t ht
    let g1 : ℝ → ℝ := fun s => 3 / 5 * s ^ 5 - h1 s
    have hg1 : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt g1 (3 * s ^ 4 - h2 s) s := by
      intro s hs
      have d1 : HasDerivAt (fun u : ℝ => 3 / 5 * u ^ 5) (3 * s ^ 4) s := by
        have hd := (hasDerivAt_pow 5 s).const_mul (3 / 5 : ℝ)
        rwa [show (3 / 5 : ℝ) * ((↑(5 : ℕ) : ℝ) * s ^ (5 - 1)) = 3 * s ^ 4 by norm_num; ring] at hd
      exact d1.sub (hh2 s hs)
    have hmono : MonotoneOn g1 (Set.Icc 0 (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
      · exact fun s hs => (hg1 s hs).continuousAt.continuousWithinAt
      · exact fun s hs => (hg1 s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [(hg1 s (interior_subset hs)).deriv]
        dsimp only [h2]
        have hs' := interior_subset hs
        have hden : 3 / 4 ≤ 1 - s ^ 2 := by nlinarith [hs'.1, hs'.2]
        have hpos : 0 < 1 - s ^ 2 := by linarith
        rw [sub_nonneg, div_le_iff₀ hpos]
        have hs4 : 0 ≤ s ^ 4 := by positivity
        nlinarith
    have h0 : g1 0 = 0 := by simp [g1, h1]
    have hle := hmono (by norm_num) ht ht.1
    rw [h0] at hle
    dsimp only [g1] at hle
    linarith
  constructor
  · have hmono : MonotoneOn h (Set.Icc 0 (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
      · exact fun s hs => (hh1 s hs).continuousAt.continuousWithinAt
      · exact fun s hs => (hh1 s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [(hh1 s (interior_subset hs)).deriv]
        exact h1_nonneg s (interior_subset hs)
    have h0 : h 0 = 0 := by simp [h]
    rw [← h0]
    exact hmono (by norm_num) ⟨hx0, hx1⟩ hx0
  · let g0 : ℝ → ℝ := fun s => s ^ 6 / 10 - h s
    have hg0 : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt g0 (3 / 5 * s ^ 5 - h1 s) s := by
      intro s hs
      have d1 : HasDerivAt (fun u : ℝ => u ^ 6 / 10) (3 / 5 * s ^ 5) s := by
        have hd := (hasDerivAt_pow 6 s).div_const (10 : ℝ)
        rwa [show ((↑(6 : ℕ) : ℝ) * s ^ (6 - 1)) / 10 = 3 / 5 * s ^ 5 by norm_num; ring] at hd
      exact d1.sub (hh1 s hs)
    have hmono : MonotoneOn g0 (Set.Icc 0 (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
      · exact fun s hs => (hg0 s hs).continuousAt.continuousWithinAt
      · exact fun s hs => (hg0 s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [(hg0 s (interior_subset hs)).deriv]
        linarith [h1_upper s (interior_subset hs)]
    have h0 : g0 0 = 0 := by simp [g0, h]
    have hle := hmono (by norm_num) ⟨hx0, hx1⟩ hx0
    rw [h0] at hle
    dsimp only [g0, h] at hle
    linarith

lemma log_one_sub_sq_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -(x ^ 4 / 2) ≤ Real.log (1 - x ^ 2) / 2 + x ^ 2 / 2 ∧
    Real.log (1 - x ^ 2) / 2 + x ^ 2 / 2 ≤ 0 := by
  have ht0 : 0 ≤ x ^ 2 := by positivity
  have ht1 : x ^ 2 ≤ 1 / 4 := by nlinarith
  have hlow : -(x ^ 2) ^ 2 ≤ Real.log (1 - x ^ 2) + x ^ 2 := by
    let g : ℝ → ℝ := fun t => Real.log (1 - t) + t + t ^ 2
    have hg : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4), HasDerivAt g ((-1) / (1 - t) + 1 + 2 * t) t := by
      intro t ht
      have h1m : 1 - t ≠ 0 := by linarith [ht.2]
      have d1 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) ((-1) / (1 - t)) t := by
        have ha : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
          simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
        exact ha.log h1m
      have d2 := hasDerivAt_id' t
      have d3 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        have hd := hasDerivAt_pow 2 t
        rwa [show (↑(2 : ℕ) : ℝ) * t ^ (2 - 1) = 2 * t by norm_num] at hd
      exact (d1.add d2).add d3
    have hmono : MonotoneOn g (Set.Icc 0 (1 / 4)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 4)) ?_ ?_ ?_
      · exact fun s hs => (hg s hs).continuousAt.continuousWithinAt
      · exact fun s hs => (hg s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [(hg s (interior_subset hs)).deriv]
        have hs' := interior_subset hs
        have hpos : 0 < 1 - s := by linarith [hs'.2]
        have hrew : (-1) / (1 - s) + 1 + 2 * s = s * (1 - 2 * s) / (1 - s) := by
          field_simp; ring
        rw [hrew]
        have : 0 ≤ 1 - 2 * s := by linarith [hs'.2]
        have : 0 ≤ s := hs'.1
        positivity
    have h0 : g 0 = 0 := by simp [g]
    have hle := hmono (by norm_num) ⟨ht0, ht1⟩ ht0
    rw [h0] at hle
    dsimp only [g] at hle
    linarith
  have hup : Real.log (1 - x ^ 2) + x ^ 2 ≤ 0 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 - x ^ 2 by nlinarith)
    linarith
  constructor <;> linarith

lemma log_one_add_lower {t : ℝ} (ht : 0 ≤ t) : t - t ^ 2 / 2 ≤ Real.log (1 + t) := by
  let g : ℝ → ℝ := fun s => Real.log (1 + s) - (s - s ^ 2 / 2)
  have hg : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt g (1 / (1 + s) - (1 - s)) s := by
    intro s hs
    have hpos : 1 + s ≠ 0 := by linarith [Set.mem_Ici.mp hs]
    have d1 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + s)) s := by
      have ha : HasDerivAt (fun u : ℝ => 1 + u) 1 s := by
        simpa using (hasDerivAt_id' s).const_add (1 : ℝ)
      exact ha.log hpos
    have d2 : HasDerivAt (fun u : ℝ => u - u ^ 2 / 2) (1 - s) s := by
      have ha := hasDerivAt_id' s
      have hb : HasDerivAt (fun u : ℝ => u ^ 2 / 2) s s := by
        have hd := (hasDerivAt_pow 2 s).div_const (2 : ℝ)
        rwa [show ((↑(2 : ℕ) : ℝ) * s ^ (2 - 1)) / 2 = s by norm_num] at hd
      exact ha.sub hb
    exact d1.sub d2
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun s hs => (hg s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hg s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hg s (interior_subset hs)).deriv]
      have hs' : 0 ≤ s := interior_subset hs
      have hpos : 0 < 1 + s := by linarith
      have hrew : 1 / (1 + s) - (1 - s) = s ^ 2 / (1 + s) := by field_simp; ring
      rw [hrew]
      positivity
  have h0 : g 0 = 0 := by simp [g]
  have hle := hmono (by simp) ht ht
  rw [h0] at hle
  dsimp only [g] at hle
  linarith

lemma choose_in_target_of_psi_window {r d : ℕ}
    (hd1 : 1 ≤ d) (hdr : 2 * d ≤ r) (hr4 : 4 ≤ r)
    (hL10 : 10 ≤ Lfun r) (hrL : 100 * (Lfun r) ^ 3 ≤ (r : ℝ))
    (hwin_lo : (1 : ℝ) / 4 ≤ 2 * (d : ℝ) ^ 2 - Psi r)
    (hwin_hi : 2 * (d : ℝ) ^ 2 - Psi r ≤ 3 / 4) :
    2 * (r - d) < 2 * r ∧
    2 ^ (2 * r) < (2 * r + 1) * Nat.choose (2 * r) (r - d) ∧
    (2 * r) * Nat.choose (2 * r) (r - d) ≤ 2 ^ (2 * r) := by
  have hr_pos : (0 : ℝ) < r := by positivity
  have hrmd_nat : 1 ≤ r - d := by omega
  have hrpd_nat : 1 ≤ r + d := by omega
  have h2r_nat : 1 ≤ 2 * r := by omega
  have hx0 : 0 ≤ (d : ℝ) / r := by positivity
  have hx1 : (d : ℝ) / r ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hr_pos (by norm_num)]
    have : (2 * d : ℝ) ≤ r := by exact_mod_cast hdr
    linarith
  set x : ℝ := (d : ℝ) / r with hx_def
  have hrmd_eq : ((r - d : ℕ) : ℝ) = (r : ℝ) * (1 - x) := by
    rw [Nat.cast_sub (by omega), hx_def]; field_simp
  have hrpd_eq : ((r + d : ℕ) : ℝ) = (r : ℝ) * (1 + x) := by
    rw [Nat.cast_add, hx_def]; field_simp
  have h1mx_pos : 0 < 1 - x := by linarith
  have h1px_pos : 0 < 1 + x := by linarith
  have hchoose_pos : (0 : ℝ) < (Nat.choose (2 * r) (r - d) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  -- Express log (choose (2r) (r - d)) via stirlingErr
  have hchoose_eq : ((Nat.choose (2 * r) (r - d) : ℕ) : ℝ) =
      ((2 * r).factorial : ℝ) / (((r - d).factorial : ℝ) * ((r + d).factorial : ℝ)) := by
    have hmul : Nat.choose (2 * r) (r - d) * (r - d).factorial * (r + d).factorial =
        (2 * r).factorial := by
      have hsub : 2 * r - (r - d) = r + d := by omega
      rw [← hsub]
      exact Nat.choose_mul_factorial_mul_factorial (by omega)
    have hmul' : (Nat.choose (2 * r) (r - d) : ℝ) *
        (((r - d).factorial : ℝ) * ((r + d).factorial : ℝ)) = ((2 * r).factorial : ℝ) := by
      have : ((Nat.choose (2 * r) (r - d) * (r - d).factorial * (r + d).factorial : ℕ) : ℝ) =
          ((2 * r).factorial : ℝ) := by exact_mod_cast hmul
      push_cast at this
      linarith
    have hden : ((r - d).factorial : ℝ) * ((r + d).factorial : ℝ) ≠ 0 := by positivity
    exact eq_div_of_mul_eq hden hmul'
  have hlog_choose : Real.log (Nat.choose (2 * r) (r - d) : ℝ) =
      Real.log ((2 * r).factorial : ℝ) - Real.log ((r - d).factorial : ℝ) -
        Real.log ((r + d).factorial : ℝ) := by
    rw [hchoose_eq, Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
    ring
  -- Let G = 2r log 2 - log (2r) - log choose(2r, r - d)
  set G : ℝ := (2 * r : ℝ) * Real.log 2 - Real.log (2 * r : ℝ) -
      Real.log (Nat.choose (2 * r) (r - d) : ℝ) with hG_def
  have hG_expand : G = -(Lfun r) / 2 +
      (r : ℝ) * ((1 - x) * Real.log (1 - x) + (1 + x) * Real.log (1 + x)) +
      Real.log (1 - x ^ 2) / 2 -
      stirlingErr (2 * r) + stirlingErr (r - d) + stirlingErr (r + d) := by
    rw [hG_def, hlog_choose]
    have hE2r : Real.log ((2 * r).factorial : ℝ) =
        stirlingErr (2 * r) + ((2 * r : ℝ) + 1 / 2) * Real.log (2 * r : ℝ) -
          (2 * r : ℝ) + Real.log (2 * Real.pi) / 2 := by
      unfold stirlingErr; push_cast; ring
    have hErmd : Real.log ((r - d).factorial : ℝ) =
        stirlingErr (r - d) + (((r - d : ℕ) : ℝ) + 1 / 2) * Real.log ((r - d : ℕ) : ℝ) -
          ((r - d : ℕ) : ℝ) + Real.log (2 * Real.pi) / 2 := by
      unfold stirlingErr; ring
    have hErpd : Real.log ((r + d).factorial : ℝ) =
        stirlingErr (r + d) + (((r + d : ℕ) : ℝ) + 1 / 2) * Real.log ((r + d : ℕ) : ℝ) -
          ((r + d : ℕ) : ℝ) + Real.log (2 * Real.pi) / 2 := by
      unfold stirlingErr; ring
    rw [hE2r, hErmd, hErpd, hrmd_eq, hrpd_eq]
    rw [Real.log_mul (by positivity) hr_pos.ne',
        Real.log_mul hr_pos.ne' h1mx_pos.ne',
        Real.log_mul hr_pos.ne' h1px_pos.ne',
        Real.log_mul (by norm_num) Real.pi_pos.ne']
    have h1mx2 : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
    rw [h1mx2, Real.log_mul h1mx_pos.ne' h1px_pos.ne']
    have hL : Lfun r = 2 * Real.log 2 + Real.log r - Real.log Real.pi := by
      unfold Lfun
      rw [Real.log_div (by positivity) Real.pi_pos.ne',
          Real.log_mul (by norm_num) hr_pos.ne']
      have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      rw [h4]
    rw [hL]
    ring
  -- Bound 2r * G - (2 d^2 - Psi r)
  have hR1 := log_one_sub_add_bounds hx0 hx1
  have hR2 := log_one_sub_sq_bounds hx0 hx1
  have hS2r := abs_stirlingErr_sub_le h2r_nat
  have hSrmd := abs_stirlingErr_sub_le hrmd_nat
  have hSrpd := abs_stirlingErr_sub_le hrpd_nat
  -- Bound d^2 in terms of r * Lfun r
  have hLpos : 0 < Lfun r := by linarith
  have hdiff_d2 : |2 * (d : ℝ) ^ 2 - (r : ℝ) * Lfun r| ≤ (Lfun r) ^ 2 := by
    have hPsi : Psi r = (r : ℝ) * Lfun r - (Lfun r) ^ 2 / 12 + Lfun r / 2 - 1 / 4 := rfl
    rw [abs_le]
    constructor <;> nlinarith only [hPsi, hwin_lo, hwin_hi, hL10]
  have hd2_le : (d : ℝ) ^ 2 ≤ (r : ℝ) * Lfun r := by
    have h1 : 2 * (d : ℝ) ^ 2 ≤ (r : ℝ) * Lfun r + (Lfun r) ^ 2 := by
      linarith [(abs_le.mp hdiff_d2).2]
    have h2 : (Lfun r) ^ 2 ≤ (r : ℝ) * Lfun r := by nlinarith only [hL10, hrL]
    linarith
  -- Bound main Stirling 1/(12n) terms
  have hS_main : (2 * r : ℝ) * (-(1 / (12 * ((2 * r : ℕ) : ℝ))) +
      1 / (12 * ((r - d : ℕ) : ℝ)) + 1 / (12 * ((r + d : ℕ) : ℝ))) - 1 / 4 =
      (d : ℝ) ^ 2 / (3 * ((r : ℝ) ^ 2 - (d : ℝ) ^ 2)) := by
    rw [hrmd_eq, hrpd_eq, hx_def]
    push_cast
    have hden1 : (r : ℝ) - (d : ℝ) ≠ 0 := by
      have : (d : ℝ) ≤ (r : ℝ) / 2 := by
        have : (2 * d : ℝ) ≤ r := by exact_mod_cast hdr
        linarith
      linarith
    have hden2 : (r : ℝ) + (d : ℝ) ≠ 0 := by positivity
    have hden3 : (r : ℝ) ^ 2 - (d : ℝ) ^ 2 ≠ 0 := by
      have : (r : ℝ) ^ 2 - (d : ℝ) ^ 2 = ((r : ℝ) - d) * ((r : ℝ) + d) := by ring
      rw [this]; exact mul_ne_zero hden1 hden2
    field_simp
    ring
  have hS_main_bound : 0 ≤ (d : ℝ) ^ 2 / (3 * ((r : ℝ) ^ 2 - (d : ℝ) ^ 2)) ∧
      (d : ℝ) ^ 2 / (3 * ((r : ℝ) ^ 2 - (d : ℝ) ^ 2)) ≤ Lfun r / r := by
    have h2dr : (2 * d : ℝ) ≤ r := by exact_mod_cast hdr
    have hden : 3 / 4 * (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 - (d : ℝ) ^ 2 := by
      nlinarith only [h2dr]
    have hden_pos : 0 < (r : ℝ) ^ 2 - (d : ℝ) ^ 2 := by nlinarith only [hden, hr_pos]
    constructor
    · positivity
    · rw [div_le_div_iff₀ (by positivity) hr_pos]
      nlinarith only [hd2_le, hden, hr_pos, hLpos]
  -- Bound Stirling O(n^-2) errors
  have hS_err_bound : |(2 * r : ℝ) *
      (-(stirlingErr (2 * r) - 1 / (12 * ((2 * r : ℕ) : ℝ))) +
       (stirlingErr (r - d) - 1 / (12 * ((r - d : ℕ) : ℝ))) +
       (stirlingErr (r + d) - 1 / (12 * ((r + d : ℕ) : ℝ))))| ≤ 1 / (r : ℝ) := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have htri : |-(stirlingErr (2 * r) - 1 / (12 * ((2 * r : ℕ) : ℝ))) +
        (stirlingErr (r - d) - 1 / (12 * ((r - d : ℕ) : ℝ))) +
        (stirlingErr (r + d) - 1 / (12 * ((r + d : ℕ) : ℝ)))| ≤
        1 / (144 * ((2 * r : ℕ) : ℝ) ^ 2) +
        1 / (144 * ((r - d : ℕ) : ℝ) ^ 2) +
        1 / (144 * ((r + d : ℕ) : ℝ) ^ 2) := by
      calc _ ≤ |-(stirlingErr (2 * r) - 1 / (12 * ((2 * r : ℕ) : ℝ))) +
              (stirlingErr (r - d) - 1 / (12 * ((r - d : ℕ) : ℝ)))| +
              |stirlingErr (r + d) - 1 / (12 * ((r + d : ℕ) : ℝ))| := abs_add_le _ _
        _ ≤ |-(stirlingErr (2 * r) - 1 / (12 * ((2 * r : ℕ) : ℝ)))| +
              |stirlingErr (r - d) - 1 / (12 * ((r - d : ℕ) : ℝ))| +
              |stirlingErr (r + d) - 1 / (12 * ((r + d : ℕ) : ℝ))| := by
            linarith [abs_add_le (-(stirlingErr (2 * r) - 1 / (12 * ((2 * r : ℕ) : ℝ))))
              (stirlingErr (r - d) - 1 / (12 * ((r - d : ℕ) : ℝ)))]
        _ ≤ _ := by rw [abs_neg]; linarith
    have hrmd_ge : (r : ℝ) / 2 ≤ ((r - d : ℕ) : ℝ) := by
      rw [hrmd_eq]; nlinarith only [hx1, hr_pos]
    have hrpd_ge : (r : ℝ) ≤ ((r + d : ℕ) : ℝ) := by
      rw [hrpd_eq]; nlinarith only [hx0, hr_pos]
    have h1 : 1 / (144 * ((2 * r : ℕ) : ℝ) ^ 2) ≤ 1 / (144 * (r : ℝ) ^ 2) := by
      apply one_div_le_one_div_of_le (by positivity)
      push_cast; nlinarith only [hr_pos]
    have h2 : 1 / (144 * ((r - d : ℕ) : ℝ) ^ 2) ≤ 4 / (144 * (r : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hrmd_ge, hr_pos]
    have h3 : 1 / (144 * ((r + d : ℕ) : ℝ) ^ 2) ≤ 1 / (144 * (r : ℝ) ^ 2) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith only [hrpd_ge, hr_pos]
    calc (2 * r : ℝ) * |-(stirlingErr (2 * r) - 1 / (12 * ((2 * r : ℕ) : ℝ))) +
            (stirlingErr (r - d) - 1 / (12 * ((r - d : ℕ) : ℝ))) +
            (stirlingErr (r + d) - 1 / (12 * ((r + d : ℕ) : ℝ)))|
        ≤ (2 * r : ℝ) * (6 / (144 * (r : ℝ) ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hsum6 : 1 / (144 * (r : ℝ) ^ 2) + 4 / (144 * (r : ℝ) ^ 2) +
              1 / (144 * (r : ℝ) ^ 2) = 6 / (144 * (r : ℝ) ^ 2) := by ring
          linarith
      _ = 1 / (12 * (r : ℝ)) := by field_simp; ring
      _ ≤ 1 / (r : ℝ) := by
          apply one_div_le_one_div_of_le hr_pos; linarith
  -- Bound the algebraic replacement errors
  have herr_d2 : |(d : ℝ) ^ 2 / r - Lfun r / 2| ≤ (Lfun r) ^ 2 / (2 * r) := by
    have hrew : (d : ℝ) ^ 2 / r - Lfun r / 2 = (2 * (d : ℝ) ^ 2 - (r : ℝ) * Lfun r) / (2 * r) := by
      field_simp
    rw [hrew, abs_div, abs_of_pos (show (0 : ℝ) < 2 * r by positivity)]
    exact div_le_div_of_nonneg_right hdiff_d2 (by positivity)
  have herr_d4 : |(d : ℝ) ^ 4 / (3 * (r : ℝ) ^ 2) - (Lfun r) ^ 2 / 12| ≤
      (Lfun r) ^ 3 / (4 * r) := by
    have hrew : (d : ℝ) ^ 4 / (3 * (r : ℝ) ^ 2) - (Lfun r) ^ 2 / 12 =
        (2 * (d : ℝ) ^ 2 - (r : ℝ) * Lfun r) * (2 * (d : ℝ) ^ 2 + (r : ℝ) * Lfun r) /
          (12 * (r : ℝ) ^ 2) := by
      field_simp; ring
    rw [hrew, abs_div, abs_mul,
        abs_of_pos (show (0 : ℝ) < 2 * (d : ℝ) ^ 2 + (r : ℝ) * Lfun r by positivity),
        abs_of_pos (show (0 : ℝ) < 12 * (r : ℝ) ^ 2 by positivity)]
    have hsum_le : 2 * (d : ℝ) ^ 2 + (r : ℝ) * Lfun r ≤ 3 * (r : ℝ) * Lfun r := by linarith
    have hprod : |2 * (d : ℝ) ^ 2 - (r : ℝ) * Lfun r| * (2 * (d : ℝ) ^ 2 + (r : ℝ) * Lfun r) ≤
        (Lfun r) ^ 2 * (3 * (r : ℝ) * Lfun r) :=
      mul_le_mul hdiff_d2 hsum_le (by positivity) (by positivity)
    calc _ ≤ (Lfun r) ^ 2 * (3 * (r : ℝ) * Lfun r) / (12 * (r : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hprod (by positivity)
      _ = (Lfun r) ^ 3 / (4 * r) := by field_simp; ring
  have herr_R1 : 0 ≤ 2 * (r : ℝ) ^ 2 *
      ((1 - x) * Real.log (1 - x) + (1 + x) * Real.log (1 + x) - (x ^ 2 + x ^ 4 / 6)) ∧
      2 * (r : ℝ) ^ 2 *
      ((1 - x) * Real.log (1 - x) + (1 + x) * Real.log (1 + x) - (x ^ 2 + x ^ 4 / 6)) ≤
        (Lfun r) ^ 3 / (5 * r) := by
    constructor
    · exact mul_nonneg (by positivity) hR1.1
    · calc _ ≤ 2 * (r : ℝ) ^ 2 * (x ^ 6 / 10) :=
            mul_le_mul_of_nonneg_left hR1.2 (by positivity)
        _ = ((d : ℝ) ^ 2) ^ 3 / (5 * (r : ℝ) ^ 4) := by rw [hx_def]; field_simp; ring
        _ ≤ ((r : ℝ) * Lfun r) ^ 3 / (5 * (r : ℝ) ^ 4) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact pow_le_pow_left₀ (by positivity) hd2_le 3
        _ = (Lfun r) ^ 3 / (5 * r) := by field_simp
  have herr_R2 : -((Lfun r) ^ 2 / r) ≤ 2 * (r : ℝ) * (Real.log (1 - x ^ 2) / 2 + x ^ 2 / 2) ∧
      2 * (r : ℝ) * (Real.log (1 - x ^ 2) / 2 + x ^ 2 / 2) ≤ 0 := by
    constructor
    · have h1 : -(2 * (r : ℝ) * (x ^ 4 / 2)) ≤
          2 * (r : ℝ) * (Real.log (1 - x ^ 2) / 2 + x ^ 2 / 2) := by
        have := mul_le_mul_of_nonneg_left hR2.1 (by positivity : (0 : ℝ) ≤ 2 * r)
        linarith
      have h2 : 2 * (r : ℝ) * (x ^ 4 / 2) = ((d : ℝ) ^ 2) ^ 2 / (r : ℝ) ^ 3 := by
        rw [hx_def]; field_simp
      have h3 : ((d : ℝ) ^ 2) ^ 2 / (r : ℝ) ^ 3 ≤ ((r : ℝ) * Lfun r) ^ 2 / (r : ℝ) ^ 3 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact pow_le_pow_left₀ (by positivity) hd2_le 2
      have h4 : ((r : ℝ) * Lfun r) ^ 2 / (r : ℝ) ^ 3 = (Lfun r) ^ 2 / r := by field_simp
      linarith
    · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hR2.2
  -- Assemble 2 * r * G - (2 * d^2 - Psi r)
  have h2rG_id : (2 * r : ℝ) * G - (2 * (d : ℝ) ^ 2 - Psi r) =
      2 * (r : ℝ) ^ 2 * ((1 - x) * Real.log (1 - x) + (1 + x) * Real.log (1 + x) - (x ^ 2 + x ^ 4 / 6)) +
      2 * (r : ℝ) * (Real.log (1 - x ^ 2) / 2 + x ^ 2 / 2) +
      ((d : ℝ) ^ 4 / (3 * (r : ℝ) ^ 2) - (Lfun r) ^ 2 / 12) -
      ((d : ℝ) ^ 2 / r - Lfun r / 2) +
      ((2 * r : ℝ) * (-(1 / (12 * ((2 * r : ℕ) : ℝ))) +
        1 / (12 * ((r - d : ℕ) : ℝ)) + 1 / (12 * ((r + d : ℕ) : ℝ))) - 1 / 4) +
      (2 * r : ℝ) *
        (-(stirlingErr (2 * r) - 1 / (12 * ((2 * r : ℕ) : ℝ))) +
         (stirlingErr (r - d) - 1 / (12 * ((r - d : ℕ) : ℝ))) +
         (stirlingErr (r + d) - 1 / (12 * ((r + d : ℕ) : ℝ)))) := by
    rw [hG_expand]
    unfold Psi
    rw [hx_def]
    field_simp
    ring
  -- Bound the total error by 1 / 10
  have hL2_ge : 100 ≤ (Lfun r) ^ 2 := by nlinarith only [hL10]
  have hL3_div_r : (Lfun r) ^ 3 / (r : ℝ) ≤ 1 / 100 := by
    rw [div_le_div_iff₀ hr_pos (by norm_num)]; linarith
  have hL2_div_r : (Lfun r) ^ 2 / (r : ℝ) ≤ 1 / 100 := by
    have : (Lfun r) ^ 2 ≤ (Lfun r) ^ 3 := by nlinarith only [hL10, hL2_ge]
    exact (div_le_div_of_nonneg_right this hr_pos.le).trans hL3_div_r
  have hL_div_r : Lfun r / (r : ℝ) ≤ 1 / 100 := by
    have : Lfun r ≤ (Lfun r) ^ 3 := by nlinarith only [hL10, hL2_ge]
    exact (div_le_div_of_nonneg_right this hr_pos.le).trans hL3_div_r
  have h1_div_r : 1 / (r : ℝ) ≤ 1 / 100 := by
    have : 1 ≤ (Lfun r) ^ 3 := by nlinarith only [hL10, hL2_ge]
    exact (div_le_div_of_nonneg_right this hr_pos.le).trans hL3_div_r
  have herr_total : |(2 * r : ℝ) * G - (2 * (d : ℝ) ^ 2 - Psi r)| ≤ 1 / 10 := by
    rw [h2rG_id, hS_main]
    obtain ⟨h1l, h1u⟩ := abs_le.mp herr_d4
    obtain ⟨h2l, h2u⟩ := abs_le.mp herr_d2
    obtain ⟨h3l, h3u⟩ := abs_le.mp hS_err_bound
    have hr1 : (Lfun r) ^ 3 / (5 * r) = (1 / 5) * ((Lfun r) ^ 3 / r) := by ring
    have hr2 : (Lfun r) ^ 3 / (4 * r) = (1 / 4) * ((Lfun r) ^ 3 / r) := by ring
    have hr3 : (Lfun r) ^ 2 / (2 * r) = (1 / 2) * ((Lfun r) ^ 2 / r) := by ring
    rw [abs_le]
    constructor
    · linarith only [herr_R1.1, herr_R2.1, h1l, h2u, hS_main_bound.1, h3l,
        hL3_div_r, hL2_div_r, h1_div_r, hr2, hr3]
    · linarith only [herr_R1.2, herr_R2.2, h1u, h2l, hS_main_bound.2, h3u,
        hL3_div_r, hL2_div_r, hL_div_r, h1_div_r, hr1, hr2, hr3]
  have h2rG_lo : (1 : ℝ) / 10 ≤ (2 * r : ℝ) * G := by
    linarith only [(abs_le.mp herr_total).1, hwin_lo]
  have h2rG_hi : (2 * r : ℝ) * G ≤ 17 / 20 := by
    linarith only [(abs_le.mp herr_total).2, hwin_hi]
  -- Deduce target inequalities
  refine ⟨by omega, ?_, ?_⟩
  · -- 2^(2r) < (2r + 1) * choose (2r) (r - d)
    have hlog_step : (2 * r : ℝ) * Real.log (1 + 1 / (2 * r : ℝ)) ≥ 7 / 8 := by
      have h1 := log_one_add_lower (show (0 : ℝ) ≤ 1 / (2 * r : ℝ) by positivity)
      have h2 : (2 * r : ℝ) * (1 / (2 * r : ℝ) - (1 / (2 * r : ℝ)) ^ 2 / 2) =
          1 - 1 / (4 * (r : ℝ)) := by field_simp; ring
      have h3 : 1 / (4 * (r : ℝ)) ≤ 1 / 8 := by
        apply one_div_le_one_div_of_le (by norm_num)
        have : (4 : ℝ) ≤ r := by exact_mod_cast hr4
        linarith only [this]
      have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * r)
      linarith only [h2, h3, h4]
    have hG_lt : G < Real.log (1 + 1 / (2 * r : ℝ)) := by
      have hmul : (2 * r : ℝ) * G < (2 * r : ℝ) * Real.log (1 + 1 / (2 * r : ℝ)) := by
        linarith only [h2rG_hi, hlog_step]
      exact lt_of_mul_lt_mul_left hmul (by positivity)
    have hlog_lt : Real.log ((2 : ℝ) ^ (2 * r)) <
        Real.log (((2 * r + 1 : ℕ) : ℝ) * (Nat.choose (2 * r) (r - d) : ℝ)) := by
      rw [Real.log_pow, Real.log_mul (by positivity) hchoose_pos.ne']
      have h1add : Real.log (1 + 1 / (2 * r : ℝ)) =
          Real.log ((2 * r + 1 : ℕ) : ℝ) - Real.log (2 * r : ℝ) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        congr 1; push_cast; field_simp
      rw [h1add, hG_def] at hG_lt
      push_cast at hG_lt ⊢
      linarith only [hG_lt]
    have hreal : ((2 : ℝ) ^ (2 * r)) <
        (((2 * r + 1 : ℕ) : ℝ) * (Nat.choose (2 * r) (r - d) : ℝ)) := by
      exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog_lt
    exact_mod_cast hreal
  · -- (2r) * choose (2r) (r - d) ≤ 2^(2r)
    have hG_nonneg : 0 ≤ G := by
      have : (0 : ℝ) ≤ (2 * r : ℝ) * G := by linarith only [h2rG_lo]
      exact nonneg_of_mul_nonneg_right this (by positivity)
    have hlog_le : Real.log (((2 * r : ℕ) : ℝ) * (Nat.choose (2 * r) (r - d) : ℝ)) ≤
        Real.log ((2 : ℝ) ^ (2 * r)) := by
      rw [Real.log_pow, Real.log_mul (by positivity) hchoose_pos.ne']
      rw [hG_def] at hG_nonneg
      push_cast at hG_nonneg ⊢
      linarith only [hG_nonneg]
    have hreal : (((2 * r : ℕ) : ℝ) * (Nat.choose (2 * r) (r - d) : ℝ)) ≤ ((2 : ℝ) ^ (2 * r)) :=
      (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_le
    exact_mod_cast hreal

/-! ### Module 3: Inverse Curve `rstar` and C³ Asymptotics -/

noncomputable def Psi1 (r : ℝ) : ℝ := Lfun r + 1 - Lfun r / (6 * r) + 1 / (2 * r)
noncomputable def Psi2 (r : ℝ) : ℝ := 1 / r + (Lfun r - 4) / (6 * r ^ 2)
noncomputable def Psi3 (r : ℝ) : ℝ := -(1 / r ^ 2) + (9 - 2 * Lfun r) / (6 * r ^ 3)

lemma hasDerivAt_Lfun {r : ℝ} (hr : 0 < r) : HasDerivAt Lfun (1 / r) r := by
  unfold Lfun
  have h1 : HasDerivAt (fun s : ℝ => 4 * s / Real.pi) (4 / Real.pi) r := by
    simpa using ((hasDerivAt_id' r).const_mul (4 : ℝ)).div_const Real.pi
  have hpos : 4 * r / Real.pi ≠ 0 := by positivity
  have hd := h1.log hpos
  rwa [show 4 / Real.pi / (4 * r / Real.pi) = 1 / r by field_simp] at hd

lemma hasDerivAt_Psi {r : ℝ} (hr : 0 < r) : HasDerivAt Psi (Psi1 r) r := by
  unfold Psi Psi1
  have hL := hasDerivAt_Lfun hr
  have d1 : HasDerivAt (fun s => s * Lfun s) (1 * Lfun r + r * (1 / r)) r :=
    (hasDerivAt_id' r).mul hL
  have d2 : HasDerivAt (fun s => (Lfun s) ^ 2 / 12) (2 * Lfun r * (1 / r) / 12) r := by
    have hd := (hL.pow 2).div_const (12 : ℝ)
    rwa [show ((↑(2 : ℕ) : ℝ) * Lfun r ^ (2 - 1) * (1 / r)) / 12 =
      2 * Lfun r * (1 / r) / 12 by norm_num] at hd
  have d3 : HasDerivAt (fun s => Lfun s / 2) ((1 / r) / 2) r := hL.div_const 2
  have hd := ((d1.sub d2).add d3).sub (hasDerivAt_const r (1 / 4 : ℝ))
  rwa [show 1 * Lfun r + r * (1 / r) - 2 * Lfun r * (1 / r) / 12 + 1 / r / 2 - 0 =
    Lfun r + 1 - Lfun r / (6 * r) + 1 / (2 * r) by field_simp; ring] at hd

lemma hasDerivAt_Psi1 {r : ℝ} (hr : 0 < r) : HasDerivAt Psi1 (Psi2 r) r := by
  unfold Psi1 Psi2
  have hL := hasDerivAt_Lfun hr
  have d1 : HasDerivAt (fun s => Lfun s + 1) (1 / r) r := hL.add_const (1 : ℝ)
  have d2 : HasDerivAt (fun s => Lfun s / (6 * s))
      ((1 / r * (6 * r) - Lfun r * 6) / (6 * r) ^ 2) r := by
    have hden : HasDerivAt (fun s : ℝ => 6 * s) 6 r := by
      have hd := (hasDerivAt_id' r).const_mul (6 : ℝ)
      rwa [mul_one] at hd
    exact hL.div hden (by positivity)
  have d3 : HasDerivAt (fun s => 1 / (2 * s)) (-(2 : ℝ) / (2 * r) ^ 2) r := by
    have hden : HasDerivAt (fun s : ℝ => 2 * s) 2 r := by
      have hd := (hasDerivAt_id' r).const_mul (2 : ℝ)
      rwa [mul_one] at hd
    have hd := (hasDerivAt_const r (1 : ℝ)).div hden (by positivity)
    rwa [show (0 * (2 * r) - 1 * 2) / (2 * r) ^ 2 = -(2 : ℝ) / (2 * r) ^ 2 by ring] at hd
  have hd := (d1.sub d2).add d3
  rwa [show 1 / r - (1 / r * (6 * r) - Lfun r * 6) / (6 * r) ^ 2 + -(2 : ℝ) / (2 * r) ^ 2 =
    1 / r + (Lfun r - 4) / (6 * r ^ 2) by field_simp; ring] at hd

lemma hasDerivAt_Psi2 {r : ℝ} (hr : 0 < r) : HasDerivAt Psi2 (Psi3 r) r := by
  unfold Psi2 Psi3
  have hL := hasDerivAt_Lfun hr
  have d1 : HasDerivAt (fun s : ℝ => 1 / s) (-(1 : ℝ) / r ^ 2) r := by
    have hd := (hasDerivAt_const r (1 : ℝ)).div (hasDerivAt_id' r) hr.ne'
    rwa [show (0 * r - 1 * 1) / r ^ 2 = -(1 : ℝ) / r ^ 2 by ring] at hd
  have d2 : HasDerivAt (fun s => (Lfun s - 4) / (6 * s ^ 2))
      ((1 / r * (6 * r ^ 2) - (Lfun r - 4) * (12 * r)) / (6 * r ^ 2) ^ 2) r := by
    have hnum : HasDerivAt (fun s => Lfun s - 4) (1 / r) r := hL.sub_const (4 : ℝ)
    have hden : HasDerivAt (fun s : ℝ => 6 * s ^ 2) (12 * r) r := by
      have hd := (hasDerivAt_pow 2 r).const_mul (6 : ℝ)
      rwa [show (6 : ℝ) * ((↑(2 : ℕ) : ℝ) * r ^ (2 - 1)) = 12 * r by norm_num; ring] at hd
    exact hnum.div hden (by positivity)
  have hd := d1.add d2
  rwa [show -(1 : ℝ) / r ^ 2 + (1 / r * (6 * r ^ 2) - (Lfun r - 4) * (12 * r)) / (6 * r ^ 2) ^ 2 =
    -(1 / r ^ 2) + (9 - 2 * Lfun r) / (6 * r ^ 3) by field_simp; ring] at hd

lemma Lfun_bounds_of_ge_four {r : ℝ} (hr : 4 ≤ r) :
    1 < Lfun r ∧ Lfun r ≤ 2 * r := by
  unfold Lfun
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  constructor
  · have h1 : Real.exp 1 < 4 * r / Real.pi := by
      have hexp : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      rw [lt_div_iff₀ Real.pi_pos]
      nlinarith
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) h1
  · have h1 := Real.log_le_sub_one_of_pos (show 0 < 4 * r / Real.pi by positivity)
    have h2 : 4 * r / Real.pi ≤ 2 * r := by
      rw [div_le_iff₀ Real.pi_pos]; nlinarith
    linarith

lemma Psi1_bounds_of_ge_four {r : ℝ} (hr : 4 ≤ r) :
    Lfun r ≤ Psi1 r ∧ Psi1 r ≤ Lfun r + 2 ∧ 1 ≤ Psi1 r := by
  obtain ⟨hL1, hL2⟩ := Lfun_bounds_of_ge_four hr
  unfold Psi1
  have hr_pos : 0 < r := by linarith
  have h1 : Lfun r / (6 * r) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h2 : 0 ≤ Lfun r / (6 * r) := by positivity
  have h3 : 1 / (2 * r) ≤ 1 / 8 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith
  have h4 : 0 < 1 / (2 * r) := by positivity
  refine ⟨by linarith, by linarith, by linarith⟩

lemma Psi_four_bounds : 3 < Psi 4 ∧ Psi 4 < 9 := by
  have hL1 : 1 < Lfun 4 := (Lfun_bounds_of_ge_four le_rfl).1
  have hL2 : Lfun 4 < 2 := by
    unfold Lfun
    have h1 : 4 * (4 : ℝ) / Real.pi < Real.exp 2 := by
      have hpi3 : 3 < Real.pi := Real.pi_gt_three
      have hexp : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hexp2 : (2.7 : ℝ) ^ 2 < Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith
      rw [div_lt_iff₀ Real.pi_pos]
      nlinarith
    rw [← Real.log_exp 2]
    exact Real.log_lt_log (by positivity) h1
  unfold Psi
  constructor <;> nlinarith

lemma Psi_sub_ge_sub {r₁ r₂ : ℝ} (h1 : 4 ≤ r₁) (h12 : r₁ ≤ r₂) :
    r₂ - r₁ ≤ Psi r₂ - Psi r₁ := by
  by_cases heq : r₁ = r₂
  · subst heq; simp
  have hlt : r₁ < r₂ := lt_of_le_of_ne h12 heq
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Psi Psi1 hlt
    (fun s hs => (hasDerivAt_Psi (by linarith [hs.1])).continuousAt.continuousWithinAt)
    (fun s hs => hasDerivAt_Psi (by linarith [hs.1]))
  have hge1 : 1 ≤ Psi1 c := (Psi1_bounds_of_ge_four (by linarith [hc.1])).2.2
  rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
  nlinarith

lemma Psi_strictMonoOn : StrictMonoOn Psi (Set.Ici 4) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have := Psi_sub_ge_sub hr₁ hlt.le
  linarith

lemma Psi_ge_sub_one {r : ℝ} (hr : 4 ≤ r) : r - 1 ≤ Psi r := by
  have h1 := Psi_sub_ge_sub le_rfl hr
  have h2 := Psi_four_bounds.1
  linarith

lemma Psi_le_two_sq {r : ℝ} (hr : 4 ≤ r) : Psi r ≤ 2 * r ^ 2 := by
  have hL : Lfun r ≤ 4 * r / Real.pi - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hL2 : Lfun r ≤ 3 / 2 * r := by
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    have : 4 * r / Real.pi ≤ 4 / 3 * r := by
      rw [div_le_iff₀ Real.pi_pos]; nlinarith
    linarith
  have hL0 : 0 ≤ Lfun r := by linarith [(Lfun_bounds_of_ge_four hr).1]
  unfold Psi
  nlinarith

lemma existsUnique_Psi_eq {y : ℝ} (hy : Psi 4 ≤ y) :
    ∃! r : ℝ, 4 ≤ r ∧ Psi r = y := by
  have hcont : ContinuousOn Psi (Set.Ici 4) :=
    fun s hs => (hasDerivAt_Psi (by linarith [Set.mem_Ici.mp hs])).continuousAt.continuousWithinAt
  have hmem : y ∈ Set.Icc (Psi 4) (Psi (y + 5)) := by
    refine ⟨hy, ?_⟩
    have := Psi_ge_sub_one (show (4 : ℝ) ≤ y + 5 by linarith [Psi_four_bounds.1])
    linarith
  have hsub : Set.Icc (4 : ℝ) (y + 5) ⊆ Set.Ici 4 := fun _ hs => hs.1
  obtain ⟨r, hr, hPsi⟩ := intermediate_value_Icc (by linarith [Psi_four_bounds.1])
    (hcont.mono hsub) hmem
  refine ⟨r, ⟨hr.1, hPsi⟩, ?_⟩
  intro r' ⟨hr', hPsi'⟩
  exact Psi_strictMonoOn.injOn hr' hr.1 (hPsi'.trans hPsi.symm)

noncomputable def PsiInv (y : ℝ) : ℝ :=
  if hy : Psi 4 ≤ y then (existsUnique_Psi_eq hy).choose else 4

lemma PsiInv_ge_four {y : ℝ} (hy : Psi 4 ≤ y) : 4 ≤ PsiInv y := by
  simp only [PsiInv, dif_pos hy]
  exact (existsUnique_Psi_eq hy).choose_spec.1.1

lemma Psi_PsiInv {y : ℝ} (hy : Psi 4 ≤ y) : Psi (PsiInv y) = y := by
  simp only [PsiInv, dif_pos hy]
  exact (existsUnique_Psi_eq hy).choose_spec.1.2

lemma PsiInv_Psi {r : ℝ} (hr : 4 ≤ r) : PsiInv (Psi r) = r := by
  have hy : Psi 4 ≤ Psi r := Psi_strictMonoOn.monotoneOn (Set.mem_Ici.mpr le_rfl) hr hr
  exact Psi_strictMonoOn.injOn (PsiInv_ge_four hy) hr (Psi_PsiInv hy)

lemma PsiInv_lipschitz {y₁ y₂ : ℝ} (h1 : Psi 4 ≤ y₁) (h2 : Psi 4 ≤ y₂) :
    |PsiInv y₁ - PsiInv y₂| ≤ |y₁ - y₂| := by
  set r₁ := PsiInv y₁
  set r₂ := PsiInv y₂
  have hr1 : 4 ≤ r₁ := PsiInv_ge_four h1
  have hr2 : 4 ≤ r₂ := PsiInv_ge_four h2
  have hp1 : Psi r₁ = y₁ := Psi_PsiInv h1
  have hp2 : Psi r₂ = y₂ := Psi_PsiInv h2
  rcases le_total r₁ r₂ with hle | hle
  · have h := Psi_sub_ge_sub hr1 hle
    rw [hp1, hp2] at h
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · have h := Psi_sub_ge_sub hr2 hle
    rw [hp1, hp2] at h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

lemma continuousAt_PsiInv {y : ℝ} (hy : Psi 4 < y) : ContinuousAt PsiInv y := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min ε (y - Psi 4), lt_min hε (by linarith), ?_⟩
  intro y' hy'
  rw [Real.dist_eq] at hy' ⊢
  have hy'ge : Psi 4 ≤ y' := by
    have : |y' - y| < y - Psi 4 := lt_of_lt_of_le hy' (min_le_right _ _)
    linarith [(abs_lt.mp this).1]
  calc |PsiInv y' - PsiInv y| ≤ |y' - y| := PsiInv_lipschitz hy'ge hy.le
    _ < ε := lt_of_lt_of_le hy' (min_le_left _ _)

lemma hasDerivAt_PsiInv {y : ℝ} (hy : Psi 4 < y) :
    HasDerivAt PsiInv (Psi1 (PsiInv y))⁻¹ y := by
  have hr4 : 4 ≤ PsiInv y := PsiInv_ge_four hy.le
  have hP1_pos : 0 < Psi1 (PsiInv y) := by linarith [(Psi1_bounds_of_ge_four hr4).2.2]
  have hf : HasDerivAt Psi (Psi1 (PsiInv y)) (PsiInv y) := hasDerivAt_Psi (by linarith)
  have hfg : ∀ᶠ z in 𝓝 y, Psi (PsiInv z) = z := by
    filter_upwards [eventually_gt_nhds hy] with z hz using Psi_PsiInv hz.le
  exact hf.of_local_left_inverse (continuousAt_PsiInv hy) hP1_pos.ne' hfg

noncomputable def rstar (x : ℝ) : ℝ := PsiInv (2 * x ^ 2)
noncomputable def rstar1 (x : ℝ) : ℝ := 4 * x / Psi1 (rstar x)
noncomputable def rstar2 (x : ℝ) : ℝ :=
  (4 - Psi2 (rstar x) * (rstar1 x) ^ 2) / Psi1 (rstar x)
noncomputable def rstar3 (x : ℝ) : ℝ :=
  -(3 * Psi2 (rstar x) * rstar1 x * rstar2 x + Psi3 (rstar x) * (rstar1 x) ^ 3) / Psi1 (rstar x)

lemma two_sq_gt_Psi_four {x : ℝ} (hx : 4 ≤ x) : Psi 4 < 2 * x ^ 2 := by
  have := Psi_four_bounds.2; nlinarith

lemma rstar_ge_four {x : ℝ} (hx : 4 ≤ x) : 4 ≤ rstar x :=
  PsiInv_ge_four (two_sq_gt_Psi_four hx).le

lemma Psi_rstar {x : ℝ} (hx : 4 ≤ x) : Psi (rstar x) = 2 * x ^ 2 :=
  Psi_PsiInv (two_sq_gt_Psi_four hx).le

lemma rstar_ge_self {x : ℝ} (hx : 4 ≤ x) : x ≤ rstar x := by
  have h1 : 2 * x ^ 2 = Psi (rstar x) := (Psi_rstar hx).symm
  have h2 : Psi (rstar x) ≤ 2 * (rstar x) ^ 2 := Psi_le_two_sq (rstar_ge_four hx)
  have h3 : 0 ≤ rstar x := by linarith [rstar_ge_four hx]
  nlinarith

lemma rstar_le_two_sq_add_one {x : ℝ} (hx : 4 ≤ x) : rstar x ≤ 2 * x ^ 2 + 1 := by
  have h1 : rstar x - 1 ≤ Psi (rstar x) := Psi_ge_sub_one (rstar_ge_four hx)
  rw [Psi_rstar hx] at h1
  linarith

lemma rstar_mono {x₁ x₂ : ℝ} (h1 : 4 ≤ x₁) (h12 : x₁ ≤ x₂) : rstar x₁ ≤ rstar x₂ := by
  by_contra hlt
  push Not at hlt
  have hPsi := Psi_strictMonoOn (rstar_ge_four (by linarith)) (rstar_ge_four h1) hlt
  rw [Psi_rstar (by linarith), Psi_rstar h1] at hPsi
  nlinarith

lemma hasDerivAt_rstar {x : ℝ} (hx : 4 ≤ x) : HasDerivAt rstar (rstar1 x) x := by
  have h1 : HasDerivAt PsiInv (Psi1 (rstar x))⁻¹ (2 * x ^ 2) :=
    hasDerivAt_PsiInv (two_sq_gt_Psi_four hx)
  have h2 : HasDerivAt (fun s : ℝ => 2 * s ^ 2) (4 * x) x := by
    have hd := (hasDerivAt_pow 2 x).const_mul (2 : ℝ)
    rwa [show (2 : ℝ) * ((↑(2 : ℕ) : ℝ) * x ^ (2 - 1)) = 4 * x by norm_num; ring] at hd
  have hd := h1.comp x h2
  rwa [show (Psi1 (rstar x))⁻¹ * (4 * x) = rstar1 x by unfold rstar1; ring] at hd

lemma hasDerivAt_rstar1 {x : ℝ} (hx : 4 ≤ x) : HasDerivAt rstar1 (rstar2 x) x := by
  have hr4 : 4 ≤ rstar x := rstar_ge_four hx
  have hP1_pos : 0 < Psi1 (rstar x) := by linarith [(Psi1_bounds_of_ge_four hr4).2.2]
  have hd_u : HasDerivAt rstar (rstar1 x) x := hasDerivAt_rstar hx
  have hd_P1 : HasDerivAt (fun s => Psi1 (rstar s)) (Psi2 (rstar x) * rstar1 x) x :=
    (hasDerivAt_Psi1 (by linarith)).comp x hd_u
  have hd_num : HasDerivAt (fun s : ℝ => 4 * s) 4 x := by
    have hd := (hasDerivAt_id' x).const_mul (4 : ℝ)
    rwa [mul_one] at hd
  have hd := hd_num.div hd_P1 hP1_pos.ne'
  rwa [show (4 * Psi1 (rstar x) - 4 * x * (Psi2 (rstar x) * rstar1 x)) / Psi1 (rstar x) ^ 2 =
    rstar2 x by unfold rstar2 rstar1; field_simp] at hd

lemma hasDerivAt_rstar2 {x : ℝ} (hx : 4 ≤ x) : HasDerivAt rstar2 (rstar3 x) x := by
  have hr4 : 4 ≤ rstar x := rstar_ge_four hx
  have hP1_pos : 0 < Psi1 (rstar x) := by linarith [(Psi1_bounds_of_ge_four hr4).2.2]
  have hd_u := hasDerivAt_rstar hx
  have hd_u1 := hasDerivAt_rstar1 hx
  have hd_P1 : HasDerivAt (fun s => Psi1 (rstar s)) (Psi2 (rstar x) * rstar1 x) x :=
    (hasDerivAt_Psi1 (by linarith)).comp x hd_u
  have hd_P2 : HasDerivAt (fun s => Psi2 (rstar s)) (Psi3 (rstar x) * rstar1 x) x :=
    (hasDerivAt_Psi2 (by linarith)).comp x hd_u
  have hd_u1sq : HasDerivAt (fun s => (rstar1 s) ^ 2) (2 * rstar1 x * rstar2 x) x := by
    have hd := hd_u1.pow 2
    rwa [show (↑(2 : ℕ) : ℝ) * rstar1 x ^ (2 - 1) * rstar2 x = 2 * rstar1 x * rstar2 x by
      norm_num] at hd
  have hd_prod : HasDerivAt (fun s => Psi2 (rstar s) * (rstar1 s) ^ 2)
      (Psi3 (rstar x) * rstar1 x * (rstar1 x) ^ 2 + Psi2 (rstar x) * (2 * rstar1 x * rstar2 x)) x :=
    hd_P2.mul hd_u1sq
  have hd_num : HasDerivAt (fun s => 4 - Psi2 (rstar s) * (rstar1 s) ^ 2)
      (-(Psi3 (rstar x) * rstar1 x * (rstar1 x) ^ 2 +
        Psi2 (rstar x) * (2 * rstar1 x * rstar2 x))) x :=
    hd_prod.const_sub (4 : ℝ)
  have hd := hd_num.div hd_P1 hP1_pos.ne'
  rwa [show (-(Psi3 (rstar x) * rstar1 x * rstar1 x ^ 2 +
        Psi2 (rstar x) * (2 * rstar1 x * rstar2 x)) * Psi1 (rstar x) -
      (4 - Psi2 (rstar x) * rstar1 x ^ 2) * (Psi2 (rstar x) * rstar1 x)) / Psi1 (rstar x) ^ 2 =
    rstar3 x by unfold rstar3 rstar2; field_simp; ring] at hd

/-! ### Asymptotics of `rstar`, `Lfun (rstar x)`, and `rstar3` -/

lemma tendsto_Lfun_pow_div_id (k : ℕ) :
    Tendsto (fun r : ℝ => (Lfun r) ^ k / r) atTop (𝓝 0) := by
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop (Real.pi / 4) 0 k (by positivity)
  have h2 : Tendsto (fun r : ℝ => 4 * r / Real.pi) atTop atTop :=
    Tendsto.atTop_div_const Real.pi_pos (Tendsto.const_mul_atTop (by norm_num) tendsto_id)
  refine (h1.comp h2).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  dsimp [Lfun]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  congr 1
  field_simp
  ring

lemma tendsto_rstar_atTop : Tendsto rstar atTop atTop :=
  tendsto_atTop_mono' atTop (by
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx using rstar_ge_self hx)
    tendsto_id

lemma tendsto_Lfun_atTop : Tendsto Lfun atTop atTop :=
  Real.tendsto_log_atTop.comp
    (Tendsto.atTop_div_const Real.pi_pos (Tendsto.const_mul_atTop (by norm_num) tendsto_id))

lemma tendsto_Lfun_rstar_atTop : Tendsto (fun x => Lfun (rstar x)) atTop atTop :=
  tendsto_Lfun_atTop.comp tendsto_rstar_atTop

lemma tendsto_two_sq_div_rstar_Lfun :
    Tendsto (fun x => 2 * x ^ 2 / (rstar x * Lfun (rstar x))) atTop (𝓝 1) := by
  have h1 : Tendsto (fun r : ℝ => 1 - Lfun r / (12 * r) + 1 / (2 * r) - 1 / (4 * r * Lfun r))
      atTop (𝓝 (1 - 0 + 0 - 0)) := by
    refine ((tendsto_const_nhds.sub ?_).add ?_).sub ?_
    · have h0 := (tendsto_Lfun_pow_div_id 1).div_const (12 : ℝ)
      rw [zero_div] at h0
      exact h0.congr fun r => by ring
    · have h0 := tendsto_inv_atTop_zero.div_const (2 : ℝ)
      rw [zero_div] at h0
      exact h0.congr fun r => by ring
    · have hprod : Tendsto (fun r : ℝ => 4 * r * Lfun r) atTop atTop :=
        (Tendsto.const_mul_atTop (by norm_num) tendsto_id).atTop_mul_atTop₀ tendsto_Lfun_atTop
      exact (tendsto_inv_atTop_zero.comp hprod).congr fun r => by simp [one_div]
  rw [sub_zero, add_zero, sub_zero] at h1
  refine (h1.comp tendsto_rstar_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
  have hr4 := rstar_ge_four hx
  have hL1 := (Lfun_bounds_of_ge_four hr4).1
  rw [← Psi_rstar hx]
  dsimp [Psi]
  have hr_ne : rstar x ≠ 0 := by linarith
  have hL_ne : Lfun (rstar x) ≠ 0 := by linarith
  field_simp

lemma tendsto_rstar3_asymp :
    Tendsto (fun x => -rstar3 x * (x * (Lfun (rstar x)) ^ 2)) atTop (𝓝 8) := by
  have hL_inv : Tendsto (fun x => (Lfun (rstar x))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_Lfun_rstar_atTop
  have hP1_ratio : Tendsto (fun x => Psi1 (rstar x) / Lfun (rstar x)) atTop (𝓝 1) := by
    have h : Tendsto (fun r : ℝ => 1 + (Lfun r)⁻¹ - 1 / (6 * r) + 1 / (2 * r * Lfun r))
        atTop (𝓝 (1 + 0 - 0 + 0)) := by
      refine ((tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_Lfun_atTop)).sub ?_).add ?_
      · have h0 := tendsto_inv_atTop_zero.div_const (6 : ℝ)
        rw [zero_div] at h0
        exact h0.congr fun r => by ring
      · have hprod : Tendsto (fun r : ℝ => 2 * r * Lfun r) atTop atTop :=
          (Tendsto.const_mul_atTop (by norm_num) tendsto_id).atTop_mul_atTop₀ tendsto_Lfun_atTop
        exact (tendsto_inv_atTop_zero.comp hprod).congr fun r => by simp [one_div]
    rw [add_zero, sub_zero, add_zero] at h
    refine (h.comp tendsto_rstar_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
    have hr4 := rstar_ge_four hx
    have hL1 := (Lfun_bounds_of_ge_four hr4).1
    dsimp [Psi1]
    have hr_ne : rstar x ≠ 0 := by linarith
    have hL_ne : Lfun (rstar x) ≠ 0 := by linarith
    field_simp
  have hL_div_P1 : Tendsto (fun x => Lfun (rstar x) / Psi1 (rstar x)) atTop (𝓝 1) := by
    have h0 := hP1_ratio.inv₀ one_ne_zero
    rw [inv_one] at h0
    exact h0.congr fun x => by simp
  have hP2_ratio : Tendsto (fun x => rstar x * Psi2 (rstar x)) atTop (𝓝 1) := by
    have h : Tendsto (fun r : ℝ => 1 + Lfun r / (6 * r) - 4 / (6 * r))
        atTop (𝓝 (1 + 0 - 0)) := by
      refine (tendsto_const_nhds.add ?_).sub ?_
      · have h0 := (tendsto_Lfun_pow_div_id 1).div_const (6 : ℝ)
        rw [zero_div] at h0
        exact h0.congr fun r => by ring
      · have h0 := tendsto_inv_atTop_zero.const_mul (4 / 6 : ℝ)
        rw [mul_zero] at h0
        exact h0.congr fun r => by ring
    rw [add_zero, sub_zero] at h
    refine (h.comp tendsto_rstar_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
    have hr4 := rstar_ge_four hx
    dsimp [Psi2]
    have hr_ne : rstar x ≠ 0 := by linarith
    field_simp
    ring
  have hP3_ratio : Tendsto (fun x => (rstar x) ^ 2 * Psi3 (rstar x)) atTop (𝓝 (-1)) := by
    have h : Tendsto (fun r : ℝ => -1 + 9 / (6 * r) - 2 * (Lfun r / (6 * r)))
        atTop (𝓝 (-1 + 0 - 0)) := by
      refine (tendsto_const_nhds.add ?_).sub ?_
      · have h0 := tendsto_inv_atTop_zero.const_mul (9 / 6 : ℝ)
        rw [mul_zero] at h0
        exact h0.congr fun r => by ring
      · have h0 := ((tendsto_Lfun_pow_div_id 1).div_const (6 : ℝ)).const_mul (2 : ℝ)
        rw [zero_div, mul_zero] at h0
        exact h0.congr fun r => by ring
    rw [add_zero, sub_zero] at h
    refine (h.comp tendsto_rstar_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
    have hr4 := rstar_ge_four hx
    dsimp [Psi3]
    have hr_ne : rstar x ≠ 0 := by linarith
    field_simp
    ring
  have hQ : Tendsto (fun x => 2 * x ^ 2 / (rstar x * Lfun (rstar x))) atTop (𝓝 1) :=
    tendsto_two_sq_div_rstar_Lfun
  have hr2_ratio : Tendsto (fun x => rstar2 x * Lfun (rstar x) / 4) atTop (𝓝 1) := by
    have hsub : Tendsto (fun x =>
        (1 - (rstar x * Psi2 (rstar x)) * (2 * x ^ 2 / (rstar x * Lfun (rstar x))) *
          2 * (Lfun (rstar x) / Psi1 (rstar x)) ^ 2 * (Lfun (rstar x))⁻¹) *
          (Lfun (rstar x) / Psi1 (rstar x))) atTop (𝓝 ((1 - 1 * 1 * 2 * 1 ^ 2 * 0) * 1)) := by
      refine (tendsto_const_nhds.sub ?_).mul hL_div_P1
      exact (((hP2_ratio.mul hQ).mul tendsto_const_nhds).mul (hL_div_P1.pow 2)).mul hL_inv
    norm_num at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
    have hr4 := rstar_ge_four hx
    have hL1 := (Lfun_bounds_of_ge_four hr4).1
    have hP1 := (Psi1_bounds_of_ge_four hr4).2.2
    dsimp [rstar2, rstar1]
    have hr_ne : rstar x ≠ 0 := by linarith
    have hL_ne : Lfun (rstar x) ≠ 0 := by linarith
    have hP1_ne : Psi1 (rstar x) ≠ 0 := by linarith
    field_simp
    ring
  have hmain : Tendsto (fun x =>
      (Lfun (rstar x) / Psi1 (rstar x)) *
      (24 * (rstar x * Psi2 (rstar x)) * (Lfun (rstar x) / Psi1 (rstar x)) *
        (rstar2 x * Lfun (rstar x) / 4) * (2 * x ^ 2 / (rstar x * Lfun (rstar x))) +
       16 * ((rstar x) ^ 2 * Psi3 (rstar x)) * (Lfun (rstar x) / Psi1 (rstar x)) ^ 3 *
        (2 * x ^ 2 / (rstar x * Lfun (rstar x))) ^ 2))
      atTop (𝓝 (1 * (24 * 1 * 1 * 1 * 1 + 16 * (-1) * 1 ^ 3 * 1 ^ 2))) := by
    refine hL_div_P1.mul (Tendsto.add ?_ ?_)
    · exact ((((tendsto_const_nhds.mul hP2_ratio).mul hL_div_P1).mul hr2_ratio).mul hQ)
    · exact (((tendsto_const_nhds.mul hP3_ratio).mul (hL_div_P1.pow 3)).mul (hQ.pow 2))
  norm_num at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
  have hr4 := rstar_ge_four hx
  have hL1 := (Lfun_bounds_of_ge_four hr4).1
  have hP1 := (Psi1_bounds_of_ge_four hr4).2.2
  dsimp [rstar3, rstar1]
  have hx_ne : x ≠ 0 := by linarith
  have hr_ne : rstar x ≠ 0 := by linarith
  have hL_ne : Lfun (rstar x) ≠ 0 := by linarith
  have hP1_ne : Psi1 (rstar x) ≠ 0 := by linarith
  field_simp
  ring

lemma Psi_four_mul_ge {r : ℝ} (hr : 100 ≤ r) : 4 * Psi r ≤ Psi (4 * r) := by
  have hL4 : Lfun (4 * r) = Lfun r + Real.log 4 := by
    unfold Lfun
    rw [show 4 * (4 * r) / Real.pi = 4 * (4 * r / Real.pi) by ring,
        Real.log_mul (by norm_num) (by positivity)]
    ring
  have hlog4_ge : 1 < Real.log 4 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlog4_le : Real.log 4 < 2 := by
    rw [← Real.log_exp 2]
    have hexp : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hexp2 : (2.7 : ℝ) ^ 2 < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    exact Real.log_lt_log (by norm_num) (by linarith)
  have hL_le : Lfun r ≤ 2 * r := (Lfun_bounds_of_ge_four (by linarith)).2
  have hL_ge : 1 < Lfun r := (Lfun_bounds_of_ge_four (by linarith)).1
  unfold Psi
  rw [hL4]
  nlinarith

lemma rstar_two_mul_le {x : ℝ} (hx : 100 ≤ x) : rstar (2 * x) ≤ 4 * rstar x := by
  have hr100 : 100 ≤ rstar x := le_trans hx (rstar_ge_self (by linarith))
  have h1 : Psi (rstar (2 * x)) ≤ Psi (4 * rstar x) := by
    rw [Psi_rstar (by linarith)]
    calc 2 * (2 * x) ^ 2 = 4 * (2 * x ^ 2) := by ring
      _ = 4 * Psi (rstar x) := by rw [Psi_rstar (by linarith)]
      _ ≤ Psi (4 * rstar x) := Psi_four_mul_ge hr100
  by_contra hgt
  push Not at hgt
  have h2 := Psi_strictMonoOn (Set.mem_Ici.mpr (by linarith)) (rstar_ge_four (by linarith)) hgt
  linarith

/-! ### Module 4: Complex Exponential and Finite Fejér Kernel -/

noncomputable def eC (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

lemma eC_norm (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC
  rw [show (2 : ℂ) * Real.pi * Complex.I * x = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

lemma eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

lemma eC_sub (x y : ℝ) : eC (x - y) = eC x * starRingEnd ℂ (eC y) := by
  unfold eC
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

lemma eC_neg (x : ℝ) : eC (-x) = starRingEnd ℂ (eC x) := by
  unfold eC
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

lemma eC_int (n : ℤ) : eC (n : ℝ) = 1 := by
  unfold eC
  rw [show (2 : ℂ) * Real.pi * Complex.I * ((n : ℝ) : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

lemma eC_add_int (x : ℝ) (n : ℤ) : eC (x + n) = eC x := by
  rw [eC_add, eC_int, mul_one]

lemma eC_sub_one_norm (x : ℝ) : ‖eC x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  have h1 : eC x - 1 = eC (x / 2) * (eC (x / 2) - eC (-(x / 2))) := by
    rw [mul_sub, ← eC_add, ← eC_add]
    have ha : x / 2 + x / 2 = x := by ring
    have hb : x / 2 + -(x / 2) = 0 := by ring
    rw [ha, hb]
    simp [eC]
  have h2 : eC (x / 2) - eC (-(x / 2)) = 2 * Complex.I * (Real.sin (Real.pi * x) : ℂ) := by
    unfold eC
    rw [show (2 : ℂ) * Real.pi * Complex.I * ((x / 2 : ℝ) : ℂ) =
          ((Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show (2 : ℂ) * Real.pi * Complex.I * ((-(x / 2) : ℝ) : ℂ) =
          ((-(Real.pi * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [h1, norm_mul, eC_norm, one_mul, h2, norm_mul, norm_mul,
      Complex.norm_I, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, mul_one]

lemma two_mul_le_abs_sin_pi {x δ : ℝ} (_hδ0 : 0 ≤ δ) (_hδ : δ ≤ 1 / 2)
    (hdist : ∀ r : ℤ, δ ≤ |x - r|) : 2 * δ ≤ |Real.sin (Real.pi * x)| := by
  set r : ℤ := round x
  have hr_le : |x - r| ≤ 1 / 2 := abs_sub_round x
  have hr_ge : δ ≤ |x - r| := hdist r
  set y : ℝ := |x - r|
  have hsin_eq : |Real.sin (Real.pi * x)| = Real.sin (Real.pi * y) := by
    have hsplit : Real.pi * x = Real.pi * (x - r) + r * Real.pi := by ring
    rw [hsplit, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    rcases le_total 0 (x - r) with hpos | hneg
    · have hy : y = x - r := abs_of_nonneg hpos
      rw [hy, abs_of_nonneg]
      apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      have : x - r ≤ 1 / 2 := by rw [← hy]; exact hr_le
      nlinarith [Real.pi_pos]
    · have hy : y = -(x - r) := abs_of_nonpos hneg
      have hneg_sin : Real.sin (Real.pi * (x - r)) = -Real.sin (Real.pi * y) := by
        rw [hy, mul_neg, Real.sin_neg, neg_neg]
      rw [hneg_sin, abs_neg, abs_of_nonneg]
      apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      nlinarith [Real.pi_pos]
  rw [hsin_eq]
  have hml : 2 / Real.pi * (Real.pi * y) ≤ Real.sin (Real.pi * y) :=
    Real.mul_le_sin (by positivity) (by nlinarith [Real.pi_pos])
  have hcancel : 2 / Real.pi * (Real.pi * y) = 2 * y := by
    field_simp [Real.pi_pos.ne']
  linarith

lemma fejer_sum_identity (H : ℕ) (x : ℝ) :
    ‖∑ j ∈ Finset.range H, eC ((j : ℝ) * x)‖ ^ 2 =
      (H : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 H, ((H - h : ℕ) : ℝ) * (eC ((h : ℝ) * x)).re := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Finset.sum_range_succ, ← Complex.normSq_eq_norm_sq, Complex.normSq_add,
        Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, eC_norm, one_pow, ih]
    have hcross : ((∑ j ∈ Finset.range H, eC ((j : ℝ) * x)) *
        starRingEnd ℂ (eC ((H : ℝ) * x))).re =
        ∑ h ∈ Finset.Ico 1 (H + 1), (eC ((h : ℝ) * x)).re := by
      rw [Finset.sum_mul, Complex.re_sum]
      have hterm : ∀ j ∈ Finset.range H,
          (eC ((j : ℝ) * x) * starRingEnd ℂ (eC ((H : ℝ) * x))).re =
            (eC (((H - j : ℕ) : ℝ) * x)).re := by
        intro j hj
        have hjlt : j < H := Finset.mem_range.mp hj
        rw [← eC_sub]
        have harg : (j : ℝ) * x - (H : ℝ) * x = -(((H - j : ℕ) : ℝ) * x) := by
          rw [Nat.cast_sub hjlt.le]; ring
        rw [harg, eC_neg, Complex.conj_re]
      rw [Finset.sum_congr rfl hterm]
      refine Finset.sum_nbij' (fun j => H - j) (fun h => H - h) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        have := Finset.mem_range.mp hj
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro h hh
        have := Finset.mem_Ico.mp hh
        exact Finset.mem_range.mpr (by omega)
      · intro j hj
        have := Finset.mem_range.mp hj
        omega
      · intro h hh
        have := Finset.mem_Ico.mp hh
        omega
      · intro j _; rfl
    rw [hcross]
    -- Combine ∑_{h=1}^{H-1} (H - h) * re + ∑_{h=1}^{H} re = ∑_{h=1}^{H} (H + 1 - h) * re
    have hsplit : ∑ h ∈ Finset.Ico 1 (H + 1), ((H + 1 - h : ℕ) : ℝ) * (eC ((h : ℝ) * x)).re =
        (∑ h ∈ Finset.Ico 1 H, ((H - h : ℕ) : ℝ) * (eC ((h : ℝ) * x)).re) +
          ∑ h ∈ Finset.Ico 1 (H + 1), (eC ((h : ℝ) * x)).re := by
      rcases H with _ | H
      · simp
      · have hIco : Finset.Ico 1 (H + 1 + 1) = insert (H + 1) (Finset.Ico 1 (H + 1)) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnotmem : H + 1 ∉ Finset.Ico 1 (H + 1) := by simp
        rw [hIco, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
        have hsub : ∑ h ∈ Finset.Ico 1 (H + 1),
            ((H + 1 + 1 - h : ℕ) : ℝ) * (eC ((h : ℝ) * x)).re =
            ∑ h ∈ Finset.Ico 1 (H + 1),
              (((H + 1 - h : ℕ) : ℝ) * (eC ((h : ℝ) * x)).re + (eC ((h : ℝ) * x)).re) := by
          refine Finset.sum_congr rfl fun h hh => ?_
          have hh' := Finset.mem_Ico.mp hh
          have hcast : ((H + 1 + 1 - h : ℕ) : ℝ) = ((H + 1 - h : ℕ) : ℝ) + 1 := by
            have : H + 1 + 1 - h = (H + 1 - h) + 1 := by omega
            rw [this]; push_cast; ring
          rw [hcast]; ring
        rw [hsub, Finset.sum_add_distrib]
        have htop : ((H + 1 + 1 - (H + 1) : ℕ) : ℝ) = 1 := by norm_num
        rw [htop]
        ring
    rw [hsplit]
    push_cast
    ring

lemma fejer_kernel_le {H : ℕ} (hH : 1 ≤ H) {x δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (hdist : ∀ r : ℤ, δ ≤ |x - r|) :
    1 + 2 * ∑ h ∈ Finset.Ico 1 H, (1 - (h : ℝ) / H) * (eC ((h : ℝ) * x)).re ≤
      1 / (4 * (H : ℝ) * δ ^ 2) := by
  have hH_pos : (0 : ℝ) < H := by positivity
  have hgeom : (eC x - 1) * ∑ j ∈ Finset.range H, eC ((j : ℝ) * x) = eC ((H : ℝ) * x) - 1 := by
    rw [Finset.mul_sum]
    have hstep : ∀ j ∈ Finset.range H,
        (eC x - 1) * eC ((j : ℝ) * x) = eC (((j + 1 : ℕ) : ℝ) * x) - eC ((j : ℝ) * x) := by
      intro j _
      rw [sub_mul, one_mul, ← eC_add]
      congr 2; push_cast; ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub (fun j => eC ((j : ℝ) * x)) H]
    simp [eC]
  have hsin := two_mul_le_abs_sin_pi hδ0.le hδ hdist
  have hden_ge : 4 * δ ≤ ‖eC x - 1‖ := by
    rw [eC_sub_one_norm]; linarith
  have hden_pos : 0 < ‖eC x - 1‖ := by linarith
  have hnum_le : ‖eC ((H : ℝ) * x) - 1‖ ≤ 2 := by
    calc ‖eC ((H : ℝ) * x) - 1‖ ≤ ‖eC ((H : ℝ) * x)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [eC_norm, norm_one]; norm_num
  have hsum_le : ‖∑ j ∈ Finset.range H, eC ((j : ℝ) * x)‖ ≤ 1 / (2 * δ) := by
    have hmul : 4 * δ * ‖∑ j ∈ Finset.range H, eC ((j : ℝ) * x)‖ ≤ 2 := by
      calc 4 * δ * ‖∑ j ∈ Finset.range H, eC ((j : ℝ) * x)‖
          ≤ ‖eC x - 1‖ * ‖∑ j ∈ Finset.range H, eC ((j : ℝ) * x)‖ :=
            mul_le_mul_of_nonneg_right hden_ge (norm_nonneg _)
        _ = ‖(eC x - 1) * ∑ j ∈ Finset.range H, eC ((j : ℝ) * x)‖ := (norm_mul _ _).symm
        _ = ‖eC ((H : ℝ) * x) - 1‖ := by rw [hgeom]
        _ ≤ 2 := hnum_le
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hsq : ‖∑ j ∈ Finset.range H, eC ((j : ℝ) * x)‖ ^ 2 ≤ 1 / (4 * δ ^ 2) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
    calc _ ≤ (1 / (2 * δ)) ^ 2 := h1
      _ = 1 / (4 * δ ^ 2) := by field_simp; ring
  have hid := fejer_sum_identity H x
  have hdiv : 1 + 2 * ∑ h ∈ Finset.Ico 1 H, (1 - (h : ℝ) / H) * (eC ((h : ℝ) * x)).re =
      ‖∑ j ∈ Finset.range H, eC ((j : ℝ) * x)‖ ^ 2 / (H : ℝ) := by
    rw [hid, add_div, div_self hH_pos.ne', mul_div_assoc, Finset.sum_div]
    congr 2
    refine Finset.sum_congr rfl fun h hh => ?_
    have hh' := Finset.mem_Ico.mp hh
    rw [Nat.cast_sub hh'.2.le]
    field_simp
  rw [hdiv]
  calc ‖∑ j ∈ Finset.range H, eC ((j : ℝ) * x)‖ ^ 2 / (H : ℝ)
      ≤ (1 / (4 * δ ^ 2)) / (H : ℝ) := div_le_div_of_nonneg_right hsq hH_pos.le
    _ = 1 / (4 * (H : ℝ) * δ ^ 2) := by ring

lemma fejer_exists_close {N H : ℕ} (hN : 1 ≤ N) (hH : 1 ≤ H) {f : ℕ → ℝ} {c δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (hHδ : 1 / (4 * (H : ℝ) * δ ^ 2) ≤ 1 / 4)
    (hexp : ∀ h ∈ Finset.Ico 1 H, ‖∑ n ∈ Finset.range N, eC ((h : ℝ) * f n)‖ ≤ (N : ℝ) / (4 * H)) :
    ∃ n ∈ Finset.range N, ∃ r : ℤ, |f n - c - r| < δ := by
  by_contra hnone
  push Not at hnone
  have hN_pos : (0 : ℝ) < N := by positivity
  have hH_pos : (0 : ℝ) < H := by positivity
  have hupper : ∑ n ∈ Finset.range N,
      (1 + 2 * ∑ h ∈ Finset.Ico 1 H, (1 - (h : ℝ) / H) * (eC ((h : ℝ) * (f n - c))).re) ≤
      (N : ℝ) / 4 := by
    calc ∑ n ∈ Finset.range N,
          (1 + 2 * ∑ h ∈ Finset.Ico 1 H, (1 - (h : ℝ) / H) * (eC ((h : ℝ) * (f n - c))).re)
        ≤ ∑ _n ∈ Finset.range N, ((1 : ℝ) / 4) := by
          refine Finset.sum_le_sum fun n hn => ?_
          exact (fejer_kernel_le hH hδ0 hδ (hnone n hn)).trans hHδ
      _ = (N : ℝ) / 4 := by simp [div_eq_mul_inv]
  have hrew : ∑ n ∈ Finset.range N,
      (1 + 2 * ∑ h ∈ Finset.Ico 1 H, (1 - (h : ℝ) / H) * (eC ((h : ℝ) * (f n - c))).re) =
      (N : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 H,
        (1 - (h : ℝ) / H) * (∑ n ∈ Finset.range N, eC ((h : ℝ) * (f n - c))).re := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        ← Finset.mul_sum, Finset.sum_comm]
    congr 2
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Finset.mul_sum, Complex.re_sum]
  have hlower : (N : ℝ) / 2 ≤
      (N : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 H,
        (1 - (h : ℝ) / H) * (∑ n ∈ Finset.range N, eC ((h : ℝ) * (f n - c))).re := by
    have hterm : ∀ h ∈ Finset.Ico 1 H,
        -((N : ℝ) / (4 * H)) ≤
          (1 - (h : ℝ) / H) * (∑ n ∈ Finset.range N, eC ((h : ℝ) * (f n - c))).re := by
      intro h hh
      have hh' := Finset.mem_Ico.mp hh
      have hw0 : 0 ≤ 1 - (h : ℝ) / H := by
        rw [sub_nonneg, div_le_one hH_pos]
        exact_mod_cast hh'.2.le
      have hw1 : 1 - (h : ℝ) / H ≤ 1 := by
        have : 0 ≤ (h : ℝ) / H := by positivity
        linarith
      have hfactor : ∑ n ∈ Finset.range N, eC ((h : ℝ) * (f n - c)) =
          eC (-((h : ℝ) * c)) * ∑ n ∈ Finset.range N, eC ((h : ℝ) * f n) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [← eC_add]; congr 1; ring
      have hnorm : ‖∑ n ∈ Finset.range N, eC ((h : ℝ) * (f n - c))‖ ≤ (N : ℝ) / (4 * H) := by
        rw [hfactor, norm_mul, eC_norm, one_mul]
        exact hexp h hh
      have hre : -((N : ℝ) / (4 * H)) ≤ (∑ n ∈ Finset.range N, eC ((h : ℝ) * (f n - c))).re := by
        have := Complex.abs_re_le_norm (∑ n ∈ Finset.range N, eC ((h : ℝ) * (f n - c)))
        linarith [(abs_le.mp (this.trans hnorm)).1]
      have hpos_rhs : 0 ≤ (N : ℝ) / (4 * H) := by positivity
      nlinarith only [hw0, hw1, hre, hpos_rhs]
    have hsum_ge : -((H - 1 : ℕ) : ℝ) * ((N : ℝ) / (4 * H)) ≤
        ∑ h ∈ Finset.Ico 1 H,
          (1 - (h : ℝ) / H) * (∑ n ∈ Finset.range N, eC ((h : ℝ) * (f n - c))).re := by
      calc -((H - 1 : ℕ) : ℝ) * ((N : ℝ) / (4 * H))
          = ∑ _h ∈ Finset.Ico 1 H, -((N : ℝ) / (4 * H)) := by
            simp [Nat.card_Ico]
        _ ≤ _ := Finset.sum_le_sum hterm
    have hH1 : ((H - 1 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H 1
    have hbound : -((N : ℝ) / 4) ≤ -((H - 1 : ℕ) : ℝ) * ((N : ℝ) / (4 * H)) := by
      have : ((H - 1 : ℕ) : ℝ) * ((N : ℝ) / (4 * H)) ≤ (H : ℝ) * ((N : ℝ) / (4 * H)) :=
        mul_le_mul_of_nonneg_right hH1 (by positivity)
      have heq : (H : ℝ) * ((N : ℝ) / (4 * H)) = (N : ℝ) / 4 := by field_simp
      linarith
    linarith
  linarith

/-! ### Module 5: Weyl A-Process, Kusmin-Landau, and Van der Corput k = 2, 3 -/

lemma weyl_van_der_corput_A {z : ℕ → ℂ} (hz : ∀ n, ‖z n‖ ≤ 1) {N M : ℕ}
    (hM : 1 ≤ M) (hMN : M ≤ N) :
    ‖∑ n ∈ Finset.range N, z n‖ ^ 2 ≤
      (2 * (N : ℝ) / (M : ℝ)) *
        ((N : ℝ) + 2 * ∑ m ∈ Finset.Ico 1 M,
          ‖∑ n ∈ Finset.range (N - m), z (n + m) * starRingEnd ℂ (z n)‖) := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let w : ℤ → ℂ := fun k => if 0 ≤ k ∧ k < N then z k.toNat else 0
  -- Step 1: M * ∑ z = ∑_{j < N + M} ∑_{r < M} w(j - r)
  have hshift_single : ∀ r ∈ Finset.range M,
      ∑ j ∈ Finset.range (N + M), w ((j : ℤ) - r) = ∑ n ∈ Finset.range N, z n := by
    intro r hr
    have hrlt : r < M := Finset.mem_range.mp hr
    have hsub : Finset.Ico r (r + N) ⊆ Finset.range (N + M) := by
      intro j hj
      have := Finset.mem_Ico.mp hj
      exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_Ico_eq_sum_range]
      have hlen : r + N - r = N := by omega
      rw [hlen]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hnlt : n < N := Finset.mem_range.mp hn
      have hk : ((r + n : ℕ) : ℤ) - (r : ℤ) = (n : ℤ) := by push_cast; ring
      simp only [w, hk]
      rw [if_pos ⟨Int.natCast_nonneg n, Int.ofNat_lt.mpr hnlt⟩, Int.toNat_natCast]
    · intro j hj hnot
      have hj1 := Finset.mem_range.mp hj
      simp only [Finset.mem_Ico, not_and, not_lt] at hnot
      simp only [w]
      rw [if_neg]
      omega
  have hdouble : (M : ℂ) * ∑ n ∈ Finset.range N, z n =
      ∑ j ∈ Finset.range (N + M), ∑ r ∈ Finset.range M, w ((j : ℤ) - r) := by
    rw [Finset.sum_comm]
    calc (M : ℂ) * ∑ n ∈ Finset.range N, z n
        = ∑ _r ∈ Finset.range M, ∑ n ∈ Finset.range N, z n := by simp
      _ = ∑ r ∈ Finset.range M, ∑ j ∈ Finset.range (N + M), w ((j : ℤ) - r) :=
          Finset.sum_congr rfl fun r hr => (hshift_single r hr).symm
  -- Step 2: Cauchy-Schwarz
  have hCS : ((M : ℝ) * ‖∑ n ∈ Finset.range N, z n‖) ^ 2 ≤
      ((N + M : ℕ) : ℝ) * ∑ j ∈ Finset.range (N + M), ‖∑ r ∈ Finset.range M, w ((j : ℤ) - r)‖ ^ 2 := by
    have htri : (M : ℝ) * ‖∑ n ∈ Finset.range N, z n‖ ≤
        ∑ j ∈ Finset.range (N + M), ‖∑ r ∈ Finset.range M, w ((j : ℤ) - r)‖ := by
      calc (M : ℝ) * ‖∑ n ∈ Finset.range N, z n‖
          = ‖(M : ℂ) * ∑ n ∈ Finset.range N, z n‖ := by simp
        _ = ‖∑ j ∈ Finset.range (N + M), ∑ r ∈ Finset.range M, w ((j : ℤ) - r)‖ := by rw [hdouble]
        _ ≤ _ := norm_sum_le _ _
    have hsq1 := pow_le_pow_left₀ (by positivity) htri 2
    have hsq2 := sq_sum_le_card_mul_sum_sq (s := Finset.range (N + M))
      (f := fun j => ‖∑ r ∈ Finset.range M, w ((j : ℤ) - r)‖)
    simp only [Finset.card_range] at hsq2
    exact hsq1.trans hsq2
  -- Step 3: Expand inner squared norm
  have hexpand : ∑ j ∈ Finset.range (N + M), ‖∑ r ∈ Finset.range M, w ((j : ℤ) - r)‖ ^ 2 =
      ∑ r ∈ Finset.range M, ∑ s ∈ Finset.range M,
        (∑ j ∈ Finset.range (N + M), w ((j : ℤ) - r) * starRingEnd ℂ (w ((j : ℤ) - s))).re := by
    have hinner : ∀ j ∈ Finset.range (N + M),
        ‖∑ r ∈ Finset.range M, w ((j : ℤ) - r)‖ ^ 2 =
        ∑ r ∈ Finset.range M, ∑ s ∈ Finset.range M,
          (w ((j : ℤ) - r) * starRingEnd ℂ (w ((j : ℤ) - s))).re := by
      intro j _
      rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
          Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Complex.conj_re]
      simp [map_mul, mul_comm]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Complex.re_sum]
  -- Step 4: Evaluate/bound each (r, s) term
  let B : ℕ → ℝ := fun m => ‖∑ n ∈ Finset.range (N - m), z (n + m) * starRingEnd ℂ (z n)‖
  have hdiag : ∀ r ∈ Finset.range M,
      (∑ j ∈ Finset.range (N + M), w ((j : ℤ) - r) * starRingEnd ℂ (w ((j : ℤ) - r))).re ≤ (N : ℝ) := by
    intro r hr
    have hrlt : r < M := Finset.mem_range.mp hr
    rw [Complex.re_sum]
    have hsub : Finset.Ico r (r + N) ⊆ Finset.range (N + M) := by
      intro j hj; have := Finset.mem_Ico.mp hj; exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_Ico_eq_sum_range, show r + N - r = N by omega]
      calc ∑ n ∈ Finset.range N,
            (w (((r + n : ℕ) : ℤ) - r) * starRingEnd ℂ (w (((r + n : ℕ) : ℤ) - r))).re
          ≤ ∑ _n ∈ Finset.range N, (1 : ℝ) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hnlt := Finset.mem_range.mp hn
            have hk : ((r + n : ℕ) : ℤ) - (r : ℤ) = (n : ℤ) := by push_cast; ring
            have hwn : w (((r + n : ℕ) : ℤ) - (r : ℤ)) = z n := by
              simp only [w, hk]
              rw [if_pos ⟨Int.natCast_nonneg n, Int.ofNat_lt.mpr hnlt⟩, Int.toNat_natCast]
            rw [hwn, mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
                Complex.normSq_eq_norm_sq]
            have := pow_le_pow_left₀ (norm_nonneg (z n)) (hz n) 2
            simpa using this
        _ = (N : ℝ) := by simp
    · intro j hj hnot
      have hj1 := Finset.mem_range.mp hj
      simp only [Finset.mem_Ico, not_and, not_lt] at hnot
      have h0 : w ((j : ℤ) - r) = 0 := by simp only [w]; rw [if_neg]; omega
      simp [h0]
  have hoff_lt : ∀ r ∈ Finset.range M, ∀ s ∈ Finset.range M, r < s →
      (∑ j ∈ Finset.range (N + M), w ((j : ℤ) - r) * starRingEnd ℂ (w ((j : ℤ) - s))).re ≤ B (s - r) := by
    intro r hr s hs hrs
    have hrlt := Finset.mem_range.mp hr
    have hslt := Finset.mem_range.mp hs
    have hsub : Finset.Ico s (N + r) ⊆ Finset.range (N + M) := by
      intro j hj; have := Finset.mem_Ico.mp hj; exact Finset.mem_range.mpr (by omega)
    have hsum_eq : ∑ j ∈ Finset.range (N + M), w ((j : ℤ) - r) * starRingEnd ℂ (w ((j : ℤ) - s)) =
        ∑ n ∈ Finset.range (N - (s - r)), z (n + (s - r)) * starRingEnd ℂ (z n) := by
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_Ico_eq_sum_range, show N + r - s = N - (s - r) by omega]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hnlt := Finset.mem_range.mp hn
        have hk1 : ((s + n : ℕ) : ℤ) - (r : ℤ) = ((n + (s - r) : ℕ) : ℤ) := by
          have : s + n = n + (s - r) + r := by omega
          omega
        have hk2 : ((s + n : ℕ) : ℤ) - (s : ℤ) = (n : ℤ) := by push_cast; ring
        simp only [w, hk1, hk2]
        rw [if_pos ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (by omega)⟩,
            if_pos ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (by omega)⟩,
            Int.toNat_natCast, Int.toNat_natCast]
      · intro j hj hnot
        have hj1 := Finset.mem_range.mp hj
        simp only [Finset.mem_Ico, not_and, not_lt] at hnot
        by_cases hjs : j < s
        · have h0 : w ((j : ℤ) - s) = 0 := by simp only [w]; rw [if_neg]; omega
          simp [h0]
        · have h0 : w ((j : ℤ) - r) = 0 := by simp only [w]; rw [if_neg]; omega
          simp [h0]
    rw [hsum_eq]
    exact Complex.re_le_norm _
  have hrow : ∀ r ∈ Finset.range M,
      ∑ s ∈ Finset.range M,
        (∑ j ∈ Finset.range (N + M), w ((j : ℤ) - r) * starRingEnd ℂ (w ((j : ℤ) - s))).re ≤
      (N : ℝ) + 2 * ∑ m ∈ Finset.Ico 1 M, B m := by
    intro r hr
    have hrlt := Finset.mem_range.mp hr
    let T : ℕ → ℝ := fun s =>
      (∑ j ∈ Finset.range (N + M), w ((j : ℤ) - r) * starRingEnd ℂ (w ((j : ℤ) - s))).re
    have hsplit : ∑ s ∈ Finset.range M, T s =
        (∑ s ∈ Finset.range r, T s) + T r + ∑ s ∈ Finset.Ico (r + 1) M, T s := by
      have h1 : Finset.range M = Finset.range (r + 1) ∪ Finset.Ico (r + 1) M := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hd1 : Disjoint (Finset.range (r + 1)) (Finset.Ico (r + 1) M) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega
      rw [h1, Finset.sum_union hd1, Finset.sum_range_succ]
    rw [show ∑ s ∈ Finset.range M, _ = ∑ s ∈ Finset.range M, T s from rfl, hsplit]
    have hmid : T r ≤ (N : ℝ) := hdiag r hr
    have hright : ∑ s ∈ Finset.Ico (r + 1) M, T s ≤ ∑ m ∈ Finset.Ico 1 M, B m := by
      calc ∑ s ∈ Finset.Ico (r + 1) M, T s
          ≤ ∑ s ∈ Finset.Ico (r + 1) M, B (s - r) := by
            refine Finset.sum_le_sum fun s hs => ?_
            have hs' := Finset.mem_Ico.mp hs
            exact hoff_lt r hr s (Finset.mem_range.mpr hs'.2) (by omega)
        _ = ∑ m ∈ Finset.Ico 1 (M - r), B m := by
            refine Finset.sum_nbij' (fun s => s - r) (fun m => r + m) ?_ ?_ ?_ ?_ ?_
            · intro s hs; have := Finset.mem_Ico.mp hs; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
            · intro m hm; have := Finset.mem_Ico.mp hm; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
            · intro s hs; have := Finset.mem_Ico.mp hs; omega
            · intro m hm; omega
            · intro s _; rfl
        _ ≤ ∑ m ∈ Finset.Ico 1 M, B m :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Ico_subset_Ico_right (Nat.sub_le M r))
              (fun _ _ _ => norm_nonneg _)
    have hleft : ∑ s ∈ Finset.range r, T s ≤ ∑ m ∈ Finset.Ico 1 M, B m := by
      have hsym : ∀ s ∈ Finset.range r, T s ≤ B (r - s) := by
        intro s hs
        have hslt := Finset.mem_range.mp hs
        have hconj : T s = (∑ j ∈ Finset.range (N + M),
            w ((j : ℤ) - s) * starRingEnd ℂ (w ((j : ℤ) - r))).re := by
          dsimp only [T]
          rw [← Complex.conj_re, map_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [map_mul, mul_comm]
        rw [hconj]
        exact hoff_lt s (Finset.mem_range.mpr (by omega)) r hr hslt
      calc ∑ s ∈ Finset.range r, T s
          ≤ ∑ s ∈ Finset.range r, B (r - s) := Finset.sum_le_sum hsym
        _ = ∑ m ∈ Finset.Ico 1 (r + 1), B m := by
            refine Finset.sum_nbij' (fun s => r - s) (fun m => r - m) ?_ ?_ ?_ ?_ ?_
            · intro s hs; have := Finset.mem_range.mp hs; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
            · intro m hm; have := Finset.mem_Ico.mp hm; exact Finset.mem_range.mpr (by omega)
            · intro s hs; have := Finset.mem_range.mp hs; omega
            · intro m hm; have := Finset.mem_Ico.mp hm; omega
            · intro s _; rfl
        _ ≤ ∑ m ∈ Finset.Ico 1 M, B m :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Ico_subset_Ico_right (by omega))
              (fun _ _ _ => norm_nonneg _)
    linarith
  have hsum_bound : ∑ j ∈ Finset.range (N + M), ‖∑ r ∈ Finset.range M, w ((j : ℤ) - r)‖ ^ 2 ≤
      (M : ℝ) * ((N : ℝ) + 2 * ∑ m ∈ Finset.Ico 1 M, B m) := by
    rw [hexpand]
    calc ∑ r ∈ Finset.range M, _
        ≤ ∑ _r ∈ Finset.range M, ((N : ℝ) + 2 * ∑ m ∈ Finset.Ico 1 M, B m) :=
          Finset.sum_le_sum hrow
      _ = (M : ℝ) * ((N : ℝ) + 2 * ∑ m ∈ Finset.Ico 1 M, B m) := by simp; ring
  -- Step 5: Divide by M^2 and use N + M ≤ 2 N
  have hNM : ((N + M : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    have : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMN
    push_cast; linarith
  have hRHS_nn : 0 ≤ (N : ℝ) + 2 * ∑ m ∈ Finset.Ico 1 M, B m := by
    have : 0 ≤ ∑ m ∈ Finset.Ico 1 M, B m := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hcomb : (M : ℝ) ^ 2 * ‖∑ n ∈ Finset.range N, z n‖ ^ 2 ≤
      2 * (N : ℝ) * ((M : ℝ) * ((N : ℝ) + 2 * ∑ m ∈ Finset.Ico 1 M, B m)) := by
    calc (M : ℝ) ^ 2 * ‖∑ n ∈ Finset.range N, z n‖ ^ 2
        = ((M : ℝ) * ‖∑ n ∈ Finset.range N, z n‖) ^ 2 := by ring
      _ ≤ ((N + M : ℕ) : ℝ) *
            ∑ j ∈ Finset.range (N + M), ‖∑ r ∈ Finset.range M, w ((j : ℤ) - r)‖ ^ 2 := hCS
      _ ≤ ((N + M : ℕ) : ℝ) * ((M : ℝ) * ((N : ℝ) + 2 * ∑ m ∈ Finset.Ico 1 M, B m)) :=
            mul_le_mul_of_nonneg_left hsum_bound (by positivity)
      _ ≤ 2 * (N : ℝ) * ((M : ℝ) * ((N : ℝ) + 2 * ∑ m ∈ Finset.Ico 1 M, B m)) :=
            mul_le_mul_of_nonneg_right hNM (mul_nonneg hM_pos.le hRHS_nn)
  have hdiv : ‖∑ n ∈ Finset.range N, z n‖ ^ 2 ≤
      2 * (N : ℝ) * ((M : ℝ) * ((N : ℝ) + 2 * ∑ m ∈ Finset.Ico 1 M, B m)) / (M : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  calc ‖∑ n ∈ Finset.range N, z n‖ ^ 2
      ≤ 2 * (N : ℝ) * ((M : ℝ) * ((N : ℝ) + 2 * ∑ m ∈ Finset.Ico 1 M, B m)) / (M : ℝ) ^ 2 := hdiv
    _ = (2 * (N : ℝ) / (M : ℝ)) * ((N : ℝ) + 2 * ∑ m ∈ Finset.Ico 1 M, B m) := by
        field_simp

/-! #### Kusmin-Landau (`k = 1`) -/

noncomputable def cotPi (a : ℝ) : ℝ := Real.cos (Real.pi * a) / Real.sin (Real.pi * a)
noncomputable def bC (a : ℝ) : ℂ := (-1 - Complex.I * (cotPi a : ℂ)) / 2

lemma sin_pi_pos_of_Ioo {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : 0 < Real.sin (Real.pi * a) :=
  Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])

lemma two_mul_le_sin_pi_of_Icc {a θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 2)
    (ha1 : θ ≤ a) (ha2 : a ≤ 1 - θ) : 2 * θ ≤ Real.sin (Real.pi * a) := by
  have hsin_pos : 0 < Real.sin (Real.pi * a) := sin_pi_pos_of_Ioo (by linarith) (by linarith)
  have hdist : ∀ r : ℤ, θ ≤ |a - r| := by
    intro r
    by_cases hr0 : r ≤ 0
    · have : (r : ℝ) ≤ 0 := by exact_mod_cast hr0
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hr1 : 1 ≤ r := by omega
      have : (1 : ℝ) ≤ r := by exact_mod_cast hr1
      rw [abs_of_nonpos (by linarith)]; linarith
  have h := two_mul_le_abs_sin_pi hθ0.le hθ hdist
  rwa [abs_of_pos hsin_pos] at h

lemma eC_sub_one_mul_bC {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : (eC a - 1) * bC a = 1 := by
  have hsin : Real.sin (Real.pi * a) ≠ 0 := (sin_pi_pos_of_Ioo ha0 ha1).ne'
  have hsinC : (Real.sin (Real.pi * a) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have h1 : eC a - 1 = eC (a / 2) * (2 * Complex.I * (Real.sin (Real.pi * a) : ℂ)) := by
    rw [show eC a - 1 = eC (a / 2) * (eC (a / 2) - eC (-(a / 2))) by
      rw [mul_sub, ← eC_add, ← eC_add, show a / 2 + a / 2 = a by ring,
          show a / 2 + -(a / 2) = 0 by ring]; simp [eC]]
    congr 1
    unfold eC
    rw [show (2 : ℂ) * Real.pi * Complex.I * ((a / 2 : ℝ) : ℂ) =
          ((Real.pi * a : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show (2 : ℂ) * Real.pi * Complex.I * ((-(a / 2) : ℝ) : ℂ) =
          ((-(Real.pi * a) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
  have h2 : eC (a / 2) = (Real.cos (Real.pi * a) : ℂ) + (Real.sin (Real.pi * a) : ℂ) * Complex.I := by
    unfold eC
    rw [show (2 : ℂ) * Real.pi * Complex.I * ((a / 2 : ℝ) : ℂ) =
          ((Real.pi * a : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
    push_cast; ring
  rw [h1, h2]
  unfold bC cotPi
  set s : ℂ := (Real.sin (Real.pi * a) : ℂ)
  set c : ℂ := (Real.cos (Real.pi * a) : ℂ)
  have hsc : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]; exact_mod_cast Real.cos_sq_add_sin_sq (Real.pi * a)
  have hdiv : ((Real.cos (Real.pi * a) / Real.sin (Real.pi * a) : ℝ) : ℂ) = c / s := by
    simp [c, s]
  rw [hdiv]
  have halg : (c + s * Complex.I) * (2 * Complex.I * s) * ((-1 - Complex.I * (c / s)) / 2) =
      -(c ^ 2 + s ^ 2) * Complex.I ^ 2 - c * s * Complex.I * (1 + Complex.I ^ 2) := by
    field_simp [hsinC]
    ring
  rw [halg, hsc, Complex.I_sq]
  ring

lemma norm_bC_le {a θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 2)
    (ha1 : θ ≤ a) (ha2 : a ≤ 1 - θ) : ‖bC a‖ ≤ 1 / (4 * θ) := by
  have hsin_ge := two_mul_le_sin_pi_of_Icc hθ0 hθ ha1 ha2
  have hsin_pos : 0 < Real.sin (Real.pi * a) := by linarith
  have hnormSq : Complex.normSq (bC a) = 1 / (4 * Real.sin (Real.pi * a) ^ 2) := by
    have hrew : bC a = ((-1 / 2 : ℝ) : ℂ) + ((-cotPi a / 2 : ℝ) : ℂ) * Complex.I := by
      unfold bC; push_cast; ring
    rw [hrew, Complex.normSq_add_mul_I]
    unfold cotPi
    have hsc := Real.cos_sq_add_sin_sq (Real.pi * a)
    field_simp [hsin_pos.ne']
    nlinarith
  have hnorm : ‖bC a‖ = 1 / (2 * Real.sin (Real.pi * a)) := by
    have hsq : ‖bC a‖ ^ 2 = (1 / (2 * Real.sin (Real.pi * a))) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, hnormSq]; ring
    have h1 := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1
  rw [hnorm]
  apply one_div_le_one_div_of_le (by positivity)
  linarith

lemma abs_cotPi_le {a θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 2)
    (ha1 : θ ≤ a) (ha2 : a ≤ 1 - θ) : |cotPi a| ≤ 1 / (2 * θ) := by
  have hsin_ge := two_mul_le_sin_pi_of_Icc hθ0 hθ ha1 ha2
  have hsin_pos : 0 < Real.sin (Real.pi * a) := by linarith
  unfold cotPi
  rw [abs_div, abs_of_pos hsin_pos]
  calc |Real.cos (Real.pi * a)| / Real.sin (Real.pi * a)
      ≤ 1 / Real.sin (Real.pi * a) :=
        div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hsin_pos.le
    _ ≤ 1 / (2 * θ) := one_div_le_one_div_of_le (by positivity) hsin_ge

lemma cotPi_sub_nonneg {a₁ a₂ : ℝ} (h0 : 0 < a₂) (hle : a₂ ≤ a₁) (h1 : a₁ < 1) :
    0 ≤ cotPi a₂ - cotPi a₁ := by
  have hs1 : 0 < Real.sin (Real.pi * a₁) := sin_pi_pos_of_Ioo (by linarith) h1
  have hs2 : 0 < Real.sin (Real.pi * a₂) := sin_pi_pos_of_Ioo h0 (by linarith)
  have hrew : cotPi a₂ - cotPi a₁ =
      Real.sin (Real.pi * (a₁ - a₂)) / (Real.sin (Real.pi * a₁) * Real.sin (Real.pi * a₂)) := by
    unfold cotPi
    rw [mul_sub, Real.sin_sub]
    field_simp [hs1.ne', hs2.ne']
  rw [hrew]
  have hnum : 0 ≤ Real.sin (Real.pi * (a₁ - a₂)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  positivity

lemma sum_by_parts (b u : ℕ → ℂ) (K : ℕ) :
    ∑ n ∈ Finset.range (K + 1), b n * (u (n + 1) - u n) =
      b K * u (K + 1) - b 0 * u 0 - ∑ n ∈ Finset.range K, (b (n + 1) - b n) * u (n + 1) := by
  induction K with
  | zero => simp; ring
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

lemma kusmin_landau {φ : ℕ → ℝ} {L : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 2)
    (hdec : ∀ n, n + 2 < L → φ (n + 2) - φ (n + 1) ≤ φ (n + 1) - φ n)
    (hin : ∀ n, n + 1 < L → θ ≤ φ (n + 1) - φ n ∧ φ (n + 1) - φ n ≤ 1 - θ) :
    ‖∑ n ∈ Finset.range L, eC (φ n)‖ ≤ 2 / θ := by
  rcases L with _ | L
  · simp; positivity
  rcases L with _ | K
  · simp [eC_norm]
    rw [le_div_iff₀ hθ0]; linarith
  -- Now L = K + 2
  let α : ℕ → ℝ := fun n => φ (n + 1) - φ n
  rw [Finset.sum_range_succ]
  have hstep : ∀ n ∈ Finset.range (K + 1),
      eC (φ n) = bC (α n) * (eC (φ (n + 1)) - eC (φ n)) := by
    intro n hn
    have hnlt := Finset.mem_range.mp hn
    have hα := hin n (by omega)
    have hmul : eC (φ (n + 1)) - eC (φ n) = eC (φ n) * (eC (α n) - 1) := by
      rw [mul_sub, mul_one, ← eC_add]; congr 2; dsimp [α]; ring
    rw [hmul, mul_left_comm, mul_comm (bC (α n)), eC_sub_one_mul_bC (by linarith) (by linarith), mul_one]
  rw [Finset.sum_congr rfl hstep, sum_by_parts (fun n => bC (α n)) (fun n => eC (φ n)) K]
  have htri : ‖bC (α K) * eC (φ (K + 1)) - bC (α 0) * eC (φ 0) -
        ∑ n ∈ Finset.range K, (bC (α (n + 1)) - bC (α n)) * eC (φ (n + 1)) + eC (φ (K + 1))‖ ≤
      ‖bC (α K) * eC (φ (K + 1))‖ + ‖bC (α 0) * eC (φ 0)‖ +
        ‖∑ n ∈ Finset.range K, (bC (α (n + 1)) - bC (α n)) * eC (φ (n + 1))‖ + ‖eC (φ (K + 1))‖ := by
    calc _ ≤ ‖bC (α K) * eC (φ (K + 1)) - bC (α 0) * eC (φ 0) -
              ∑ n ∈ Finset.range K, (bC (α (n + 1)) - bC (α n)) * eC (φ (n + 1))‖ +
              ‖eC (φ (K + 1))‖ := norm_add_le _ _
      _ ≤ ‖bC (α K) * eC (φ (K + 1)) - bC (α 0) * eC (φ 0)‖ +
            ‖∑ n ∈ Finset.range K, (bC (α (n + 1)) - bC (α n)) * eC (φ (n + 1))‖ +
            ‖eC (φ (K + 1))‖ := by
            have h1 := norm_sub_le (bC (α K) * eC (φ (K + 1)) - bC (α 0) * eC (φ 0))
              (∑ n ∈ Finset.range K, (bC (α (n + 1)) - bC (α n)) * eC (φ (n + 1)))
            linarith
      _ ≤ _ := by linarith [norm_sub_le (bC (α K) * eC (φ (K + 1))) (bC (α 0) * eC (φ 0))]
  have hbK : ‖bC (α K) * eC (φ (K + 1))‖ ≤ 1 / (4 * θ) := by
    rw [norm_mul, eC_norm, mul_one]
    have hα := hin K (by omega)
    exact norm_bC_le hθ0 hθ hα.1 hα.2
  have hb0 : ‖bC (α 0) * eC (φ 0)‖ ≤ 1 / (4 * θ) := by
    rw [norm_mul, eC_norm, mul_one]
    have hα := hin 0 (by omega)
    exact norm_bC_le hθ0 hθ hα.1 hα.2
  have hsum_cot : ‖∑ n ∈ Finset.range K, (bC (α (n + 1)) - bC (α n)) * eC (φ (n + 1))‖ ≤
      1 / (2 * θ) := by
    calc _ ≤ ∑ n ∈ Finset.range K, ‖(bC (α (n + 1)) - bC (α n)) * eC (φ (n + 1))‖ :=
          norm_sum_le _ _
      _ = ∑ n ∈ Finset.range K, (cotPi (α (n + 1)) - cotPi (α n)) / 2 := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hnlt := Finset.mem_range.mp hn
          have hα1 := hin n (by omega)
          have hα2 := hin (n + 1) (by omega)
          have hle := hdec n (by omega)
          have hdiff : bC (α (n + 1)) - bC (α n) =
              -(Complex.I / 2) * ((cotPi (α (n + 1)) - cotPi (α n) : ℝ) : ℂ) := by
            unfold bC; push_cast; ring
          rw [norm_mul, eC_norm, mul_one, hdiff, norm_mul, norm_neg, norm_div,
              Complex.norm_I, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (cotPi_sub_nonneg (by linarith) hle (by linarith))]
          ring
      _ = (cotPi (α K) - cotPi (α 0)) / 2 := by
          rw [← Finset.sum_div, Finset.sum_range_sub (fun n => cotPi (α n)) K]
      _ ≤ (1 / (2 * θ) + 1 / (2 * θ)) / 2 := by
          have hcK := abs_le.mp (abs_cotPi_le hθ0 hθ (hin K (by omega)).1 (hin K (by omega)).2)
          have hc0 := abs_le.mp (abs_cotPi_le hθ0 hθ (hin 0 (by omega)).1 (hin 0 (by omega)).2)
          linarith
      _ = 1 / (2 * θ) := by ring
  have h1_le : (1 : ℝ) ≤ 1 / (2 * θ) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hsum_all : 1 / (4 * θ) + 1 / (4 * θ) + 1 / (2 * θ) + 1 / (2 * θ) ≤ 2 / θ := by
    have : 1 / (4 * θ) + 1 / (4 * θ) + 1 / (2 * θ) + 1 / (2 * θ) = 3 / (2 * θ) := by ring
    rw [this, div_le_div_iff₀ (by positivity) hθ0]; linarith
  rw [eC_norm] at htri
  linarith

/-! #### Van der Corput `k = 2` -/

lemma card_le_of_step_gap {S : Finset ℕ} {μ θ : ℝ} (hμ : 0 < μ) (hθ : 0 ≤ θ)
    (hgap : ∀ i ∈ S, ∀ j ∈ S, i < j → ((j - i : ℕ) : ℝ) * μ ≤ θ) :
    (S.card : ℝ) ≤ θ / μ + 1 := by
  by_cases hne : S.Nonempty
  · set a := S.min' hne
    set b := S.max' hne
    have ha : a ∈ S := Finset.min'_mem S hne
    have hb : b ∈ S := Finset.max'_mem S hne
    have hab : a ≤ b := Finset.min'_le S b hb
    have hsub : S ⊆ Finset.Icc a b := fun x hx =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le S x hx, Finset.le_max' S x hx⟩
    have hcard : S.card ≤ b - a + 1 := by
      calc S.card ≤ (Finset.Icc a b).card := Finset.card_le_card hsub
        _ = b - a + 1 := by rw [Nat.card_Icc]; omega
    have hba : ((b - a : ℕ) : ℝ) ≤ θ / μ := by
      rcases eq_or_lt_of_le hab with heq | hlt
      · simp [heq]; positivity
      · rw [le_div_iff₀ hμ]
        exact hgap a ha b hb hlt
    have hcardR : (S.card : ℝ) ≤ ((b - a : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp; positivity

lemma van_der_corput_k2 {φ : ℕ → ℝ} {L : ℕ} {μ₁ μ₂ : ℝ}
    (hμ1 : 0 < μ₁) (hμ1_le : μ₁ ≤ 1) (hμ12 : μ₁ ≤ μ₂)
    (hstep : ∀ n, n + 2 < L →
      μ₁ ≤ (φ (n + 1) - φ n) - (φ (n + 2) - φ (n + 1)) ∧
      (φ (n + 1) - φ n) - (φ (n + 2) - φ (n + 1)) ≤ μ₂) :
    ‖∑ n ∈ Finset.range L, eC (φ n)‖ ≤ 12 * ((L : ℝ) * μ₂ + 2) / Real.sqrt μ₁ := by
  have hμ2_nn : 0 ≤ μ₂ := by linarith
  have hsq_pos : 0 < Real.sqrt μ₁ := Real.sqrt_pos.mpr hμ1
  have hsq_le1 : Real.sqrt μ₁ ≤ 1 := by
    calc Real.sqrt μ₁ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hμ1_le
      _ = 1 := Real.sqrt_one
  rcases L with _ | L'
  · simp; positivity
  rcases L' with _ | L''
  · simp only [Nat.zero_add, Finset.sum_range_one, eC_norm, Nat.cast_one]
    rw [le_div_iff₀ hsq_pos]
    nlinarith
  -- Now L = L'' + 2 ≥ 2
  set L := L'' + 2
  let α : ℕ → ℝ := fun n => φ (n + 1) - φ n
  have hα_gap : ∀ i j, i ≤ j → j + 1 < L →
      ((j - i : ℕ) : ℝ) * μ₁ ≤ α i - α j ∧ α i - α j ≤ ((j - i : ℕ) : ℝ) * μ₂ := by
    intro i j hij hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [show i + k - i = k by omega]
    induction k with
    | zero => simp
    | succ k ih =>
      have hk1 := ih (by omega) (by omega)
      have hs := hstep (i + k) (by omega)
      have hdiff : α i - α (i + (k + 1)) = (α i - α (i + k)) + (α (i + k) - α (i + k + 1)) := by
        dsimp [α]; ring
      rw [hdiff, Nat.cast_add, Nat.cast_one]
      constructor <;> linarith [hk1.1, hk1.2, hs.1, hs.2]
  -- Split off last term L - 1
  rw [show Finset.range L = insert (L - 1) (Finset.range (L - 1)) by
        rw [← Finset.range_add_one, show L - 1 + 1 = L by omega],
      Finset.sum_insert (by simp)]
  have htri_last : ‖eC (φ (L - 1)) + ∑ n ∈ Finset.range (L - 1), eC (φ n)‖ ≤
      1 + ‖∑ n ∈ Finset.range (L - 1), eC (φ n)‖ := by
    calc _ ≤ ‖eC (φ (L - 1))‖ + ‖∑ n ∈ Finset.range (L - 1), eC (φ n)‖ := norm_add_le _ _
      _ = _ := by rw [eC_norm]
  -- Fiberwise partition of range (L - 1) by q = ⌊α n⌋
  set q_min : ℤ := ⌊α 0 - (L : ℝ) * μ₂⌋
  set q_max : ℤ := ⌊α 0⌋
  have hmaps : ∀ n ∈ Finset.range (L - 1), ⌊α n⌋ ∈ Finset.Icc q_min q_max := by
    intro n hn
    have hnlt : n < L - 1 := Finset.mem_range.mp hn
    have hgap := hα_gap 0 n (Nat.zero_le n) (by omega)
    rw [Nat.sub_zero] at hgap
    have hnL : (n : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show n ≤ L by omega)
    have hμ2_nn : 0 ≤ μ₂ := by linarith
    refine Finset.mem_Icc.mpr ⟨Int.floor_mono ?_, Int.floor_mono ?_⟩
    · nlinarith [hgap.2]
    · have : (0 : ℝ) ≤ (n : ℝ) * μ₁ := by positivity
      linarith [hgap.1]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps] at htri_last
  -- Bound each fiber S_q by 11 / √μ₁
  set θ : ℝ := Real.sqrt μ₁ / 4
  have hθ0 : 0 < θ := by positivity
  have hθ_le : θ ≤ 1 / 2 := by dsimp [θ]; linarith
  have hfiber : ∀ q ∈ Finset.Icc q_min q_max,
      ‖∑ n ∈ (Finset.range (L - 1)).filter (fun n => ⌊α n⌋ = q), eC (φ n)‖ ≤
        11 / Real.sqrt μ₁ := by
    intro q _
    set Sq := (Finset.range (L - 1)).filter (fun n => ⌊α n⌋ = q)
    set A₁ := Sq.filter (fun n => (q : ℝ) + 1 - θ < α n)
    set A₂ := Sq.filter (fun n => (q : ℝ) + θ ≤ α n ∧ α n ≤ (q : ℝ) + 1 - θ)
    set A₃ := Sq.filter (fun n => α n < (q : ℝ) + θ)
    have hpart : ∑ n ∈ Sq, eC (φ n) =
        (∑ n ∈ A₁, eC (φ n)) + (∑ n ∈ A₂, eC (φ n)) + ∑ n ∈ A₃, eC (φ n) := by
      have hdisj12 : Disjoint A₁ A₂ := by
        rw [Finset.disjoint_left]; intro n hn1 hn2
        simp only [A₁, A₂, Finset.mem_filter] at hn1 hn2; linarith
      have hdisj123 : Disjoint (A₁ ∪ A₂) A₃ := by
        rw [Finset.disjoint_left]; intro n hn12 hn3
        simp only [A₁, A₂, A₃, Finset.mem_union, Finset.mem_filter] at hn12 hn3
        rcases hn12 with h | h <;> linarith
      have hunion : Sq = (A₁ ∪ A₂) ∪ A₃ := by
        ext n
        simp only [A₁, A₂, A₃, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hn
          by_cases h1 : (q : ℝ) + 1 - θ < α n
          · exact Or.inl (Or.inl ⟨hn, h1⟩)
          · by_cases h2 : α n < (q : ℝ) + θ
            · exact Or.inr ⟨hn, h2⟩
            · push Not at h1 h2; exact Or.inl (Or.inr ⟨hn, h2, h1⟩)
        · rintro ((⟨hn, _⟩ | ⟨hn, _⟩) | ⟨hn, _⟩) <;> exact hn
      rw [hunion, Finset.sum_union hdisj123, Finset.sum_union hdisj12]
    -- Bound A₁
    have hA1 : ‖∑ n ∈ A₁, eC (φ n)‖ ≤ θ / μ₁ + 1 := by
      calc ‖∑ n ∈ A₁, eC (φ n)‖ ≤ ∑ n ∈ A₁, ‖eC (φ n)‖ := norm_sum_le _ _
        _ = (A₁.card : ℝ) := by simp [eC_norm]
        _ ≤ θ / μ₁ + 1 := by
            refine card_le_of_step_gap hμ1 hθ0.le fun i hi j hj hij => ?_
            simp only [A₁, Sq, Finset.mem_filter, Finset.mem_range] at hi hj
            have hgap := (hα_gap i j hij.le (by omega)).1
            have hi_lt : α i < (q : ℝ) + 1 := by rw [← hi.1.2]; exact Int.lt_floor_add_one (α i)
            linarith
    -- Bound A₃
    have hA3 : ‖∑ n ∈ A₃, eC (φ n)‖ ≤ θ / μ₁ + 1 := by
      calc ‖∑ n ∈ A₃, eC (φ n)‖ ≤ ∑ n ∈ A₃, ‖eC (φ n)‖ := norm_sum_le _ _
        _ = (A₃.card : ℝ) := by simp [eC_norm]
        _ ≤ θ / μ₁ + 1 := by
            refine card_le_of_step_gap hμ1 hθ0.le fun i hi j hj hij => ?_
            simp only [A₃, Sq, Finset.mem_filter, Finset.mem_range] at hi hj
            have hgap := (hα_gap i j hij.le (by omega)).1
            have hj_ge : (q : ℝ) ≤ α j := by rw [← hj.1.2]; exact Int.floor_le (α j)
            linarith
    -- Bound A₂ via Kusmin-Landau
    have hA2 : ‖∑ n ∈ A₂, eC (φ n)‖ ≤ 2 / θ := by
      by_cases hne : A₂.Nonempty
      · set c := A₂.min' hne
        set d := A₂.max' hne + 1
        have hc_mem : c ∈ A₂ := Finset.min'_mem A₂ hne
        have hd_mem : d - 1 ∈ A₂ := by
          have : d - 1 = A₂.max' hne := by omega
          rw [this]; exact Finset.max'_mem A₂ hne
        have hA2_eq : A₂ = Finset.Ico c d := by
          ext n
          simp only [Finset.mem_Ico]
          constructor
          · intro hn
            exact ⟨Finset.min'_le A₂ n hn, Nat.lt_succ_of_le (Finset.le_max' A₂ n hn)⟩
          · intro ⟨hcn, hnd⟩
            simp only [A₂, Sq, Finset.mem_filter, Finset.mem_range] at hc_mem hd_mem ⊢
            have hnlt : n < L - 1 := by omega
            have hgap1 := (hα_gap c n hcn (by omega)).1
            have hgap2 := (hα_gap n (d - 1) (by omega) (by omega)).1
            have hα_le : α n ≤ (q : ℝ) + 1 - θ := by
              have : 0 ≤ ((n - c : ℕ) : ℝ) * μ₁ := by positivity
              linarith [hc_mem.2.2]
            have hα_ge : (q : ℝ) + θ ≤ α n := by
              have : 0 ≤ (((d - 1) - n : ℕ) : ℝ) * μ₁ := by positivity
              linarith [hd_mem.2.1]
            have hfl : ⌊α n⌋ = q := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
            exact ⟨⟨hnlt, hfl⟩, hα_ge, hα_le⟩
        rw [hA2_eq, Finset.sum_Ico_eq_sum_range]
        let ψ : ℕ → ℝ := fun k => φ (c + k) - (q : ℝ) * ((c + k : ℕ) : ℝ)
        have hsum_eq : ∑ k ∈ Finset.range (d - c), eC (φ (c + k)) =
            ∑ k ∈ Finset.range (d - c), eC (ψ k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [ψ]
          have harg : φ (c + k) = φ (c + k) - (q : ℝ) * ((c + k : ℕ) : ℝ) +
              ((q * ((c + k : ℕ) : ℤ) : ℤ) : ℝ) := by push_cast; ring
          conv_lhs => rw [harg]
          exact eC_add_int _ _
        rw [hsum_eq]
        refine kusmin_landau hθ0 hθ_le ?_ ?_
        · intro k hk
          simp only [A₂, Sq, Finset.mem_filter, Finset.mem_range] at hd_mem
          have hs := (hstep (c + k) (by omega)).1
          dsimp only [ψ]
          push_cast
          have h1 : c + (k + 2) = c + k + 2 := by omega
          have h2 : c + (k + 1) = c + k + 1 := by omega
          rw [h1, h2]; linarith
        · intro k hk
          have hmem : c + k ∈ A₂ := by
            rw [hA2_eq]; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          simp only [A₂, Sq, Finset.mem_filter] at hmem
          dsimp only [ψ]
          push_cast
          have h1 : c + (k + 1) = c + k + 1 := by omega
          rw [h1]
          constructor <;> linarith [hmem.2.1, hmem.2.2]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp; positivity
    have htri_q : ‖∑ n ∈ Sq, eC (φ n)‖ ≤
        (θ / μ₁ + 1) + (2 / θ) + (θ / μ₁ + 1) := by
      rw [hpart]
      calc _ ≤ ‖(∑ n ∈ A₁, eC (φ n)) + ∑ n ∈ A₂, eC (φ n)‖ + ‖∑ n ∈ A₃, eC (φ n)‖ := norm_add_le _ _
        _ ≤ ‖∑ n ∈ A₁, eC (φ n)‖ + ‖∑ n ∈ A₂, eC (φ n)‖ + ‖∑ n ∈ A₃, eC (φ n)‖ := by
              linarith [norm_add_le (∑ n ∈ A₁, eC (φ n)) (∑ n ∈ A₂, eC (φ n))]
        _ ≤ _ := by linarith
    have hcomb : (θ / μ₁ + 1) + (2 / θ) + (θ / μ₁ + 1) ≤ 11 / Real.sqrt μ₁ := by
      have h1 : θ / μ₁ = 1 / (4 * Real.sqrt μ₁) := by
        dsimp [θ]
        have hsq2 : Real.sqrt μ₁ * Real.sqrt μ₁ = μ₁ := Real.mul_self_sqrt hμ1.le
        field_simp [hsq_pos.ne', hμ1.ne']
        nlinarith
      have h2 : 2 / θ = 8 / Real.sqrt μ₁ := by
        dsimp [θ]; field_simp [hsq_pos.ne']; ring
      have h3 : (2 : ℝ) ≤ 2 / Real.sqrt μ₁ := by
        rw [le_div_iff₀ hsq_pos]; linarith
      have h4 : 1 / (4 * Real.sqrt μ₁) + 1 / (4 * Real.sqrt μ₁) + 8 / Real.sqrt μ₁ + 2 / Real.sqrt μ₁ =
          21 / (2 * Real.sqrt μ₁) := by ring
      have h5 : 21 / (2 * Real.sqrt μ₁) ≤ 11 / Real.sqrt μ₁ := by
        rw [div_le_div_iff₀ (by positivity) hsq_pos]; linarith
      linarith
    exact htri_q.trans hcomb
  -- Sum over q ∈ Icc q_min q_max
  have hcard_q : ((Finset.Icc q_min q_max).card : ℝ) ≤ (L : ℝ) * μ₂ + 2 := by
    have hq_le : q_min ≤ q_max := Int.floor_mono (by
      have : 0 ≤ (L : ℝ) * μ₂ := by positivity
      linarith)
    have hcard_int : ((Finset.Icc q_min q_max).card : ℤ) = q_max - q_min + 1 := by
      rw [Int.card_Icc]; omega
    have hcard_R : ((Finset.Icc q_min q_max).card : ℝ) = (q_max : ℝ) - (q_min : ℝ) + 1 := by
      exact_mod_cast hcard_int
    rw [hcard_R]
    have h1 : (q_max : ℝ) ≤ α 0 := Int.floor_le (α 0)
    have h2 : α 0 - (L : ℝ) * μ₂ - 1 < (q_min : ℝ) := by
      linarith [Int.lt_floor_add_one (α 0 - (L : ℝ) * μ₂)]
    linarith
  have hsum_q : ‖∑ q ∈ Finset.Icc q_min q_max,
      ∑ n ∈ (Finset.range (L - 1)).filter (fun n => ⌊α n⌋ = q), eC (φ n)‖ ≤
      ((L : ℝ) * μ₂ + 2) * (11 / Real.sqrt μ₁) := by
    calc _ ≤ ∑ q ∈ Finset.Icc q_min q_max,
            ‖∑ n ∈ (Finset.range (L - 1)).filter (fun n => ⌊α n⌋ = q), eC (φ n)‖ := norm_sum_le _ _
      _ ≤ ∑ _q ∈ Finset.Icc q_min q_max, (11 / Real.sqrt μ₁) := Finset.sum_le_sum hfiber
      _ = ((Finset.Icc q_min q_max).card : ℝ) * (11 / Real.sqrt μ₁) := by simp
      _ ≤ ((L : ℝ) * μ₂ + 2) * (11 / Real.sqrt μ₁) :=
            mul_le_mul_of_nonneg_right hcard_q (by positivity)
  have h1_le : (1 : ℝ) ≤ ((L : ℝ) * μ₂ + 2) / Real.sqrt μ₁ := by
    rw [le_div_iff₀ hsq_pos]
    have : 0 ≤ (L : ℝ) * μ₂ := by positivity
    linarith
  have hfinal : 1 + ((L : ℝ) * μ₂ + 2) * (11 / Real.sqrt μ₁) ≤
      12 * ((L : ℝ) * μ₂ + 2) / Real.sqrt μ₁ := by
    have : ((L : ℝ) * μ₂ + 2) * (11 / Real.sqrt μ₁) + ((L : ℝ) * μ₂ + 2) / Real.sqrt μ₁ =
        12 * ((L : ℝ) * μ₂ + 2) / Real.sqrt μ₁ := by ring
    linarith
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  linarith

/-! #### Van der Corput `k = 3` -/

lemma sum_inv_sqrt_Ico_le (M : ℕ) :
    ∑ m ∈ Finset.Ico 1 M, (Real.sqrt (m : ℝ))⁻¹ ≤ 2 * Real.sqrt (M : ℝ) := by
  rcases M with _ | M
  · simp
  rw [Finset.sum_Ico_eq_sum_range]
  have hterm : ∀ k ∈ Finset.range M,
      (Real.sqrt ((1 + k : ℕ) : ℝ))⁻¹ ≤
        2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
    intro k _
    have hk1 : (1 + k : ℕ) = k + 1 := by omega
    rw [hk1]
    have hs1 : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := by positivity
    have hs0 : 0 ≤ Real.sqrt (k : ℝ) := Real.sqrt_nonneg _
    have hdiff_sq : (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
        (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by
      have h1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = (k : ℝ) + 1 := by
        rw [Real.sq_sqrt (by positivity)]; push_cast; rfl
      have h2 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (by positivity)
      nlinarith
    have hsum_le : Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) ≤
        2 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
      have : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
      linarith
    rw [inv_eq_one_div, div_le_iff₀ hs1]
    have hpos : 0 ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ) := by
      have : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
      linarith
    nlinarith
  calc ∑ k ∈ Finset.range M, (Real.sqrt ((1 + k : ℕ) : ℝ))⁻¹
      ≤ ∑ k ∈ Finset.range M, 2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = 2 * ∑ k ∈ Finset.range M, (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) :=
        (Finset.mul_sum _ _ _).symm
    _ = 2 * (Real.sqrt (M : ℝ) - Real.sqrt (0 : ℝ)) := by
        rw [Finset.sum_range_sub (fun k => Real.sqrt (k : ℝ)) M]; simp
    _ = 2 * Real.sqrt (M : ℝ) := by simp
    _ ≤ 2 * Real.sqrt ((M + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ M)) (by norm_num)

lemma mvt_third_diff {g g1 g2 g3 : ℝ → ℝ} {a b : ℝ} {lam C : ℝ}
    (hderiv : ∀ x ∈ Set.Icc a b,
      HasDerivAt g (g1 x) x ∧ HasDerivAt g1 (g2 x) x ∧ HasDerivAt g2 (g3 x) x)
    (hbound : ∀ x ∈ Set.Icc a b, lam ≤ -g3 x ∧ -g3 x ≤ C * lam)
    {t : ℝ} {m : ℕ} (hm : 1 ≤ m) (ht1 : a ≤ t) (ht2 : t + (m : ℝ) + 2 ≤ b) :
    (m : ℝ) * lam ≤
      ((g (t + m + 1) - g (t + 1)) - (g (t + m) - g t)) -
      ((g (t + m + 2) - g (t + 2)) - (g (t + m + 1) - g (t + 1))) ∧
    ((g (t + m + 1) - g (t + 1)) - (g (t + m) - g t)) -
      ((g (t + m + 2) - g (t + 2)) - (g (t + m + 1) - g (t + 1))) ≤
      C * (m : ℝ) * lam := by
  let ψ : ℝ → ℝ := fun s => g (s + m) - g s
  let ψ1 : ℝ → ℝ := fun s => g1 (s + m) - g1 s
  let ψ2 : ℝ → ℝ := fun s => g2 (s + m) - g2 s
  have hψ1 : ∀ s ∈ Set.Icc t (t + 2), HasDerivAt ψ (ψ1 s) s := by
    intro s hs
    have hd1 : HasDerivAt (fun u => g (u + m)) (g1 (s + m)) s := by
      have ha : HasDerivAt (fun u : ℝ => u + (m : ℝ)) 1 s := (hasDerivAt_id' s).add_const (m : ℝ)
      have hd := (hderiv (s + m) ⟨by linarith [hs.1], by linarith [hs.2]⟩).1.comp s ha
      rwa [mul_one] at hd
    have hd2 : HasDerivAt g (g1 s) s := (hderiv s ⟨by linarith [hs.1], by linarith [hs.2]⟩).1
    exact hd1.sub hd2
  have hψ2 : ∀ s ∈ Set.Icc t (t + 2), HasDerivAt ψ1 (ψ2 s) s := by
    intro s hs
    have hd1 : HasDerivAt (fun u => g1 (u + m)) (g2 (s + m)) s := by
      have ha : HasDerivAt (fun u : ℝ => u + (m : ℝ)) 1 s := (hasDerivAt_id' s).add_const (m : ℝ)
      have hd := (hderiv (s + m) ⟨by linarith [hs.1], by linarith [hs.2]⟩).2.1.comp s ha
      rwa [mul_one] at hd
    have hd2 : HasDerivAt g1 (g2 s) s := (hderiv s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2.1
    exact hd1.sub hd2
  -- First MVT on F(s) = ψ(s + 1) - ψ(s) over [t, t + 1]
  let F : ℝ → ℝ := fun s => ψ (s + 1) - ψ s
  let F1 : ℝ → ℝ := fun s => ψ1 (s + 1) - ψ1 s
  have hF1 : ∀ s ∈ Set.Icc t (t + 1), HasDerivAt F (F1 s) s := by
    intro s hs
    have hd1 : HasDerivAt (fun u => ψ (u + 1)) (ψ1 (s + 1)) s := by
      have ha : HasDerivAt (fun u : ℝ => u + 1) 1 s := (hasDerivAt_id' s).add_const (1 : ℝ)
      have hd := (hψ1 (s + 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩).comp s ha
      rwa [mul_one] at hd
    have hd2 := hψ1 s ⟨hs.1, by linarith [hs.2]⟩
    exact hd1.sub hd2
  obtain ⟨c₁, hc1, hslope1⟩ := exists_hasDerivAt_eq_slope F F1 (show t < t + 1 by linarith)
    (fun s hs => (hF1 s hs).continuousAt.continuousWithinAt)
    (fun s hs => hF1 s ⟨hs.1.le, hs.2.le⟩)
  -- Second MVT on ψ1 over [c₁, c₁ + 1]
  obtain ⟨c₂, hc2, hslope2⟩ := exists_hasDerivAt_eq_slope ψ1 ψ2 (show c₁ < c₁ + 1 by linarith)
    (fun s hs => (hψ2 s ⟨by linarith [hc1.1, hs.1], by linarith [hc1.2, hs.2]⟩).continuousAt.continuousWithinAt)
    (fun s hs => hψ2 s ⟨by linarith [hc1.1, hs.1], by linarith [hc1.2, hs.2]⟩)
  -- Third MVT on g2 over [c₂, c₂ + m]
  have hm_pos : (0 : ℝ) < m := by positivity
  obtain ⟨c₃, hc3, hslope3⟩ := exists_hasDerivAt_eq_slope g2 g3 (show c₂ < c₂ + m by linarith)
    (fun s hs => (hderiv s ⟨by linarith [hc1.1, hc2.1, hs.1], by linarith [hc1.2, hc2.2, hs.2]⟩).2.2.continuousAt.continuousWithinAt)
    (fun s hs => (hderiv s ⟨by linarith [hc1.1, hc2.1, hs.1], by linarith [hc1.2, hc2.2, hs.2]⟩).2.2)
  have hgoal_eq : ((g (t + m + 1) - g (t + 1)) - (g (t + m) - g t)) -
      ((g (t + m + 2) - g (t + 2)) - (g (t + m + 1) - g (t + 1))) =
      (m : ℝ) * (-g3 c₃) := by
    have h1 : F (t + 1) - F t = F1 c₁ := by
      have : t + 1 - t = 1 := by ring
      rw [this, div_one] at hslope1; linarith
    have h2 : ψ1 (c₁ + 1) - ψ1 c₁ = ψ2 c₂ := by
      have : c₁ + 1 - c₁ = 1 := by ring
      rw [this, div_one] at hslope2; linarith
    have h3 : g2 (c₂ + m) - g2 c₂ = (m : ℝ) * g3 c₃ := by
      have : c₂ + (m : ℝ) - c₂ = (m : ℝ) := by ring
      rw [this, eq_div_iff hm_pos.ne'] at hslope3; linarith
    have hF_eval : -(F (t + 1) - F t) =
        ((g (t + m + 1) - g (t + 1)) - (g (t + m) - g t)) -
        ((g (t + m + 2) - g (t + 2)) - (g (t + m + 1) - g (t + 1))) := by
      dsimp only [F, ψ]
      have ha : t + 1 + 1 + (m : ℝ) = t + (m : ℝ) + 2 := by ring
      have hb : t + 1 + (m : ℝ) = t + (m : ℝ) + 1 := by ring
      have hc : t + 1 + 1 = t + 2 := by ring
      rw [ha, hb, hc]; ring
    rw [← hF_eval, h1]
    dsimp only [F1]
    rw [h2]
    dsimp only [ψ2]
    rw [h3]
    ring
  rw [hgoal_eq]
  have hb3 := hbound c₃ ⟨by linarith [hc1.1, hc2.1, hc3.1], by linarith [hc1.2, hc2.2, hc3.2]⟩
  constructor
  · exact mul_le_mul_of_nonneg_left hb3.1 hm_pos.le
  · calc (m : ℝ) * (-g3 c₃) ≤ (m : ℝ) * (C * lam) := mul_le_mul_of_nonneg_left hb3.2 hm_pos.le
      _ = C * (m : ℝ) * lam := by ring

lemma van_der_corput_k3 {g g1 g2 g3 : ℝ → ℝ} {N M : ℕ} {lam C : ℝ}
    (hM : 1 ≤ M) (hMN : M ≤ N) (hlam : 0 < lam) (hC : 1 ≤ C) (hMlam : (M : ℝ) * lam ≤ 1)
    (hderiv : ∀ x ∈ Set.Icc (0 : ℝ) (N : ℝ),
      HasDerivAt g (g1 x) x ∧ HasDerivAt g1 (g2 x) x ∧ HasDerivAt g2 (g3 x) x)
    (hbound : ∀ x ∈ Set.Icc (0 : ℝ) (N : ℝ), lam ≤ -g3 x ∧ -g3 x ≤ C * lam) :
    ‖∑ n ∈ Finset.range N, eC (g n)‖ ^ 2 ≤
      2 * (N : ℝ) ^ 2 / (M : ℝ) +
      48 * C * (N : ℝ) ^ 2 * Real.sqrt (lam * M) +
      192 * (N : ℝ) / Real.sqrt (lam * M) := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hA := weyl_van_der_corput_A (z := fun n => eC (g n)) (fun n => by rw [eC_norm]) hM hMN
  have hshift : ∀ m ∈ Finset.Ico 1 M,
      ‖∑ n ∈ Finset.range (N - m), eC (g ((n + m : ℕ) : ℝ)) * starRingEnd ℂ (eC (g (n : ℝ)))‖ ≤
        12 * C * (N : ℝ) * Real.sqrt (lam * m) + 24 / Real.sqrt (lam * m) := by
    intro m hm
    have hm' := Finset.mem_Ico.mp hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hmlam_pos : 0 < (m : ℝ) * lam := by positivity
    have hmlam_le1 : (m : ℝ) * lam ≤ 1 := by
      have : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm'.2.le
      nlinarith
    have hsum_eq : ∑ n ∈ Finset.range (N - m), eC (g ((n + m : ℕ) : ℝ)) * starRingEnd ℂ (eC (g (n : ℝ))) =
        ∑ n ∈ Finset.range (N - m), eC (g ((n + m : ℕ) : ℝ) - g (n : ℝ)) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [eC_sub]
    rw [hsum_eq]
    have hk2 := van_der_corput_k2 (φ := fun n => g ((n + m : ℕ) : ℝ) - g (n : ℝ))
      (L := N - m) (μ₁ := (m : ℝ) * lam) (μ₂ := C * (m : ℝ) * lam)
      hmlam_pos hmlam_le1 (by nlinarith) (by
        intro n hn
        have hstep := mvt_third_diff hderiv hbound hm'.1 (t := (n : ℝ)) (by positivity) (by
          have : n + m + 2 ≤ N := by omega
          exact_mod_cast this)
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc, add_comm, add_left_comm] using hstep)
    have hNm_le : ((N - m : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N m
    have hsq_eq : Real.sqrt ((m : ℝ) * lam) = Real.sqrt (lam * m) := by rw [mul_comm]
    rw [hsq_eq] at hk2
    have hsq_pos : 0 < Real.sqrt (lam * m) := Real.sqrt_pos.mpr (by positivity)
    have halg : 12 * (((N - m : ℕ) : ℝ) * (C * (m : ℝ) * lam) + 2) / Real.sqrt (lam * m) ≤
        12 * C * (N : ℝ) * Real.sqrt (lam * m) + 24 / Real.sqrt (lam * m) := by
      have h1 : ((N - m : ℕ) : ℝ) * (C * (m : ℝ) * lam) ≤ (N : ℝ) * (C * (m : ℝ) * lam) :=
        mul_le_mul_of_nonneg_right hNm_le (by positivity)
      have h2 : 12 * ((N : ℝ) * (C * (m : ℝ) * lam) + 2) / Real.sqrt (lam * m) =
          12 * C * (N : ℝ) * Real.sqrt (lam * m) + 24 / Real.sqrt (lam * m) := by
        have hsq2 : (m : ℝ) * lam = Real.sqrt (lam * m) ^ 2 := by
          rw [Real.sq_sqrt (by positivity), mul_comm]
        rw [show C * (m : ℝ) * lam = C * ((m : ℝ) * lam) by ring, hsq2]
        field_simp [hsq_pos.ne']
        ring
      calc _ ≤ 12 * ((N : ℝ) * (C * (m : ℝ) * lam) + 2) / Real.sqrt (lam * m) :=
            div_le_div_of_nonneg_right (by linarith) hsq_pos.le
        _ = _ := h2
    exact hk2.trans halg
  have hsum_m : ∑ m ∈ Finset.Ico 1 M,
      ‖∑ n ∈ Finset.range (N - m), eC (g ((n + m : ℕ) : ℝ)) * starRingEnd ℂ (eC (g (n : ℝ)))‖ ≤
      12 * C * (N : ℝ) * Real.sqrt lam * ((M : ℝ) * Real.sqrt (M : ℝ)) +
      48 * Real.sqrt (M : ℝ) / Real.sqrt lam := by
    calc _ ≤ ∑ m ∈ Finset.Ico 1 M,
            (12 * C * (N : ℝ) * Real.sqrt (lam * m) + 24 / Real.sqrt (lam * m)) :=
          Finset.sum_le_sum hshift
      _ = 12 * C * (N : ℝ) * Real.sqrt lam * (∑ m ∈ Finset.Ico 1 M, Real.sqrt (m : ℝ)) +
          (24 / Real.sqrt lam) * (∑ m ∈ Finset.Ico 1 M, (Real.sqrt (m : ℝ))⁻¹) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun m _ => ?_
            rw [Real.sqrt_mul hlam.le]; ring
          · refine Finset.sum_congr rfl fun m _ => ?_
            rw [Real.sqrt_mul hlam.le]; ring
      _ ≤ 12 * C * (N : ℝ) * Real.sqrt lam * ((M : ℝ) * Real.sqrt (M : ℝ)) +
          (24 / Real.sqrt lam) * (2 * Real.sqrt (M : ℝ)) := by
          have h1 : ∑ m ∈ Finset.Ico 1 M, Real.sqrt (m : ℝ) ≤ (M : ℝ) * Real.sqrt (M : ℝ) := by
            calc ∑ m ∈ Finset.Ico 1 M, Real.sqrt (m : ℝ)
                ≤ ∑ _m ∈ Finset.Ico 1 M, Real.sqrt (M : ℝ) :=
                  Finset.sum_le_sum fun m hm => Real.sqrt_le_sqrt (by exact_mod_cast (Finset.mem_Ico.mp hm).2.le)
              _ = ((M - 1 : ℕ) : ℝ) * Real.sqrt (M : ℝ) := by simp [Nat.card_Ico]
              _ ≤ (M : ℝ) * Real.sqrt (M : ℝ) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le M 1) (Real.sqrt_nonneg _)
          have h2 := sum_inv_sqrt_Ico_le M
          gcongr
      _ = 12 * C * (N : ℝ) * Real.sqrt lam * ((M : ℝ) * Real.sqrt (M : ℝ)) +
          48 * Real.sqrt (M : ℝ) / Real.sqrt lam := by ring
  calc ‖∑ n ∈ Finset.range N, eC (g n)‖ ^ 2
      ≤ (2 * (N : ℝ) / (M : ℝ)) *
          ((N : ℝ) + 2 * (12 * C * (N : ℝ) * Real.sqrt lam * ((M : ℝ) * Real.sqrt (M : ℝ)) +
            48 * Real.sqrt (M : ℝ) / Real.sqrt lam)) := by
        exact hA.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    _ = 2 * (N : ℝ) ^ 2 / (M : ℝ) +
        48 * C * (N : ℝ) ^ 2 * Real.sqrt (lam * M) +
        192 * (N : ℝ) / Real.sqrt (lam * M) := by
        rw [Real.sqrt_mul hlam.le]
        set sM := Real.sqrt (M : ℝ)
        have hsqM : (M : ℝ) = sM ^ 2 := (Real.sq_sqrt hM_pos.le).symm
        have hsqM_pos : 0 < sM := Real.sqrt_pos.mpr hM_pos
        have hsqlam_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
        rw [hsqM]
        field_simp [hsqM_pos.ne', hsqlam_pos.ne']
        ring

/-! ### Module 6: Final Assembly -/

lemma block_exp_sum_bound {D H M : ℕ} {L0 : ℝ}
    (hD1000 : 1000 ≤ D) (hH1 : 1 ≤ H) (hM2 : 2 ≤ M) (hM_le_D : M ≤ D)
    (hL0_ge : 101 ≤ L0) (hH_le : (H : ℝ) ≤ 101 * L0 ^ 2)
    (hL0_le_H : L0 ≤ (H : ℝ)) (hM4_le : (M : ℝ) ^ 4 ≤ (D : ℝ))
    (hH2_lt_M : 10000 * (H : ℝ) ^ 2 ≤ (M : ℝ))
    (hr3_block : ∀ x ∈ Set.Icc (D : ℝ) (2 * D : ℝ),
      1 / ((D : ℝ) * L0 ^ 2) ≤ -rstar3 x ∧ -rstar3 x ≤ 32 / ((D : ℝ) * L0 ^ 2)) :
    ∀ h ∈ Finset.Ico 1 H,
      ‖∑ n ∈ Finset.range D, eC ((h : ℝ) * rstar ((D + n : ℕ) : ℝ))‖ ≤ (D : ℝ) / (4 * H) := by
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hL0_pos : 0 < L0 := by linarith
  have hH_ge1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
  have hM_ge10000 : (10000 : ℝ) ≤ (M : ℝ) := by
    have : (1 : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith only [hH_ge1]
    linarith
  intro h hh
  have hh' := Finset.mem_Ico.mp hh
  have hh_pos : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hh_le : (h : ℝ) ≤ (H : ℝ) := by exact_mod_cast hh'.2.le
  set lam : ℝ := (h : ℝ) / ((D : ℝ) * L0 ^ 2)
  have hlam_pos : 0 < lam := by positivity
  have hlam_hi : lam ≤ 101 / (D : ℝ) := by
    dsimp [lam]
    rw [div_le_div_iff₀ (by positivity) hD_pos]
    nlinarith only [hh_le, hH_le, hD_pos]
  have hlam_lo : 1 / ((D : ℝ) * L0 ^ 2) ≤ lam := by
    dsimp [lam]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hh'.1) (by positivity)
  have hMlam_le : (M : ℝ) * lam ≤ 101 / (M : ℝ) ^ 3 := by
    have h1 : (M : ℝ) * lam ≤ (M : ℝ) * (101 / (D : ℝ)) :=
      mul_le_mul_of_nonneg_left hlam_hi hM_pos.le
    have h2 : (M : ℝ) * (101 / (D : ℝ)) ≤ 101 / (M : ℝ) ^ 3 := by
      rw [mul_div_assoc', div_le_div_iff₀ hD_pos (by positivity)]
      have : (M : ℝ) * (M : ℝ) ^ 3 = (M : ℝ) ^ 4 := by ring
      nlinarith only [hM4_le, this]
    exact h1.trans h2
  have hMlam_le1 : (M : ℝ) * lam ≤ 1 := by
    have hM3 : (10000 : ℝ) ≤ (M : ℝ) ^ 3 := by
      have hM2_sq : 10000 ≤ (M : ℝ) ^ 2 := by nlinarith only [hM_ge10000]
      nlinarith only [hM_ge10000, hM2_sq]
    have : 101 / (M : ℝ) ^ 3 ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    exact hMlam_le.trans this
  have hk3 := van_der_corput_k3
    (g := fun x => (h : ℝ) * rstar ((D : ℝ) + x))
    (g1 := fun x => (h : ℝ) * rstar1 ((D : ℝ) + x))
    (g2 := fun x => (h : ℝ) * rstar2 ((D : ℝ) + x))
    (g3 := fun x => (h : ℝ) * rstar3 ((D : ℝ) + x))
    (N := D) (M := M) (lam := lam) (C := 32)
    (by omega) hM_le_D hlam_pos (by norm_num) hMlam_le1
    (by
      intro x hx
      have hxD : 4 ≤ (D : ℝ) + x := by
        have : (1000 : ℝ) ≤ D := by exact_mod_cast hD1000
        linarith [hx.1]
      have hshift : HasDerivAt (fun s : ℝ => (D : ℝ) + s) 1 x :=
        (hasDerivAt_id' x).const_add (D : ℝ)
      refine ⟨?_, ?_, ?_⟩
      · have hd := ((hasDerivAt_rstar hxD).comp x hshift).const_mul (h : ℝ)
        rwa [mul_one] at hd
      · have hd := ((hasDerivAt_rstar1 hxD).comp x hshift).const_mul (h : ℝ)
        rwa [mul_one] at hd
      · have hd := ((hasDerivAt_rstar2 hxD).comp x hshift).const_mul (h : ℝ)
        rwa [mul_one] at hd)
    (by
      intro x hx
      have hDx : (D : ℝ) + x ∈ Set.Icc (D : ℝ) (2 * D : ℝ) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hr3 := hr3_block ((D : ℝ) + x) hDx
      have hneg : -((h : ℝ) * rstar3 ((D : ℝ) + x)) = (h : ℝ) * (-rstar3 ((D : ℝ) + x)) := by ring
      rw [hneg]
      constructor
      · calc lam = (h : ℝ) * (1 / ((D : ℝ) * L0 ^ 2)) := by dsimp [lam]; ring
          _ ≤ (h : ℝ) * (-rstar3 ((D : ℝ) + x)) := mul_le_mul_of_nonneg_left hr3.1 hh_pos.le
      · calc (h : ℝ) * (-rstar3 ((D : ℝ) + x))
            ≤ (h : ℝ) * (32 / ((D : ℝ) * L0 ^ 2)) := mul_le_mul_of_nonneg_left hr3.2 hh_pos.le
          _ = 32 * lam := by dsimp [lam]; ring)
  have hsum_cast : ∑ n ∈ Finset.range D, eC ((h : ℝ) * rstar ((D + n : ℕ) : ℝ)) =
      ∑ n ∈ Finset.range D, eC ((h : ℝ) * rstar ((D : ℝ) + (n : ℝ))) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Nat.cast_add]
  rw [hsum_cast]
  have ht1 : 2 * (D : ℝ) ^ 2 / (M : ℝ) ≤ (D : ℝ) ^ 2 / (48 * (H : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ hM_pos (by positivity)]
    nlinarith only [hH2_lt_M, sq_nonneg (D : ℝ)]
  have ht2 : 48 * 32 * (D : ℝ) ^ 2 * Real.sqrt (lam * (M : ℝ)) ≤ (D : ℝ) ^ 2 / (48 * (H : ℝ) ^ 2) := by
    have hsq : Real.sqrt (lam * (M : ℝ)) ≤ 1 / (48 * 48 * 32 * (H : ℝ) ^ 2) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [mul_comm]
      have hM3 : (M : ℝ) ^ 3 ≥ 10 ^ 12 * (H : ℝ) ^ 4 := by
        have h1 : (10000 * (H : ℝ) ^ 2) ^ 3 ≤ (M : ℝ) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hH2_lt_M 3
        have hH6 : (H : ℝ) ^ 4 ≤ (H : ℝ) ^ 6 := by
          have hH2 : (1 : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith only [hH_ge1]
          have hH4 : (0 : ℝ) ≤ (H : ℝ) ^ 4 := by positivity
          have : (H : ℝ) ^ 6 = (H : ℝ) ^ 4 * (H : ℝ) ^ 2 := by ring
          nlinarith only [hH2, hH4, this]
        have hring : (10000 * (H : ℝ) ^ 2) ^ 3 = 10 ^ 12 * (H : ℝ) ^ 6 := by ring
        nlinarith only [h1, hH6, hring]
      have hbound : 101 / (M : ℝ) ^ 3 ≤ (1 / (48 * 48 * 32 * (H : ℝ) ^ 2)) ^ 2 := by
        have hring : (1 / (48 * 48 * 32 * (H : ℝ) ^ 2)) ^ 2 =
            1 / (5435817984 * (H : ℝ) ^ 4) := by ring
        rw [hring, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hM3, show (0 : ℝ) ≤ (H : ℝ) ^ 4 by positivity]
      exact hMlam_le.trans hbound
    calc 48 * 32 * (D : ℝ) ^ 2 * Real.sqrt (lam * (M : ℝ))
        ≤ 48 * 32 * (D : ℝ) ^ 2 * (1 / (48 * 48 * 32 * (H : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (D : ℝ) ^ 2 / (48 * (H : ℝ) ^ 2) := by ring
  have ht3 : 192 * (D : ℝ) / Real.sqrt (lam * (M : ℝ)) ≤ (D : ℝ) ^ 2 / (48 * (H : ℝ) ^ 2) := by
    have hden_ge : 192 * 48 * (H : ℝ) ^ 2 ≤ (D : ℝ) * Real.sqrt (lam * (M : ℝ)) := by
      have hsq_ge : (192 * 48 * (H : ℝ) ^ 2) ^ 2 ≤ ((D : ℝ) * Real.sqrt (lam * (M : ℝ))) ^ 2 := by
        rw [mul_pow (D : ℝ) (Real.sqrt (lam * (M : ℝ))) 2, Real.sq_sqrt (by positivity)]
        have hDM : (D : ℝ) ^ 2 * (lam * (M : ℝ)) ≥ (D : ℝ) * (M : ℝ) / L0 ^ 2 := by
          have : (D : ℝ) ^ 2 * (1 / ((D : ℝ) * L0 ^ 2) * (M : ℝ)) = (D : ℝ) * (M : ℝ) / L0 ^ 2 := by
            field_simp
          rw [← this]
          gcongr
        have hDM2 : (D : ℝ) * (M : ℝ) / L0 ^ 2 ≥ (M : ℝ) ^ 5 / (H : ℝ) ^ 2 := by
          have h1 : (M : ℝ) ^ 5 ≤ (D : ℝ) * (M : ℝ) := by
            have : (M : ℝ) ^ 5 = (M : ℝ) ^ 4 * (M : ℝ) := by ring
            nlinarith only [hM4_le, hM_pos, this]
          have h2 : L0 ^ 2 ≤ (H : ℝ) ^ 2 := by nlinarith only [hL0_le_H, hL0_pos]
          calc (M : ℝ) ^ 5 / (H : ℝ) ^ 2 ≤ (D : ℝ) * (M : ℝ) / (H : ℝ) ^ 2 :=
                div_le_div_of_nonneg_right h1 (by positivity)
            _ ≤ (D : ℝ) * (M : ℝ) / L0 ^ 2 :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) h2
        have hM5 : (192 * 48 * (H : ℝ) ^ 2) ^ 2 * (H : ℝ) ^ 2 ≤ (M : ℝ) ^ 5 := by
          have hM3 : (10000 * (H : ℝ) ^ 2) ^ 3 ≤ (M : ℝ) ^ 3 :=
            pow_le_pow_left₀ (by positivity) hH2_lt_M 3
          have hM5_ge : (10000 * (H : ℝ) ^ 2) ^ 3 ≤ (M : ℝ) ^ 5 := by
            have hM2_ge : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith only [hM_ge10000]
            have hM5eq : (M : ℝ) ^ 5 = (M : ℝ) ^ 3 * (M : ℝ) ^ 2 := by ring
            nlinarith only [hM3, hM2_ge, hM5eq, show (0 : ℝ) ≤ (M : ℝ) ^ 3 by positivity]
          have hring1 : (192 * 48 * (H : ℝ) ^ 2) ^ 2 * (H : ℝ) ^ 2 = 84934656 * (H : ℝ) ^ 6 := by ring
          have hring2 : (10000 * (H : ℝ) ^ 2) ^ 3 = 10 ^ 12 * (H : ℝ) ^ 6 := by ring
          nlinarith only [hM5_ge, hring1, hring2, show (0 : ℝ) ≤ (H : ℝ) ^ 6 by positivity]
        have hdiv : (192 * 48 * (H : ℝ) ^ 2) ^ 2 ≤ (M : ℝ) ^ 5 / (H : ℝ) ^ 2 := by
          rw [le_div_iff₀ (by positivity)]; exact hM5
        linarith only [hDM, hDM2, hdiv]
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq_ge
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (by positivity)]
    nlinarith only [hden_ge, hD_pos]
  have hsq_final : ‖∑ n ∈ Finset.range D, eC ((h : ℝ) * rstar ((D : ℝ) + (n : ℝ)))‖ ^ 2 ≤
      ((D : ℝ) / (4 * (H : ℝ))) ^ 2 := by
    have hring : ((D : ℝ) / (4 * (H : ℝ))) ^ 2 =
        (D : ℝ) ^ 2 / (48 * (H : ℝ) ^ 2) + (D : ℝ) ^ 2 / (48 * (H : ℝ) ^ 2) +
          (D : ℝ) ^ 2 / (48 * (H : ℝ) ^ 2) := by ring
    linarith only [hk3, ht1, ht2, ht3, hring]
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq_final

lemma solution_from_close_rstar {D d : ℕ} {r_int : ℤ} {L0 : ℝ}
    (hD1000 : 1000 ≤ D) (hd_lo : D ≤ d) (hd_hi : d ≤ 2 * D)
    (hL0_eq : L0 = Lfun (rstar (D : ℝ)) + 1) (hLD_ge : 100 ≤ Lfun (rstar (D : ℝ)))
    (hLb : Lfun (rstar (D : ℝ)) ≤ Lfun (rstar (d : ℝ)) ∧
      Lfun (rstar (d : ℝ)) ≤ Lfun (rstar (D : ℝ)) + 2)
    (hclose : |rstar (d : ℝ) - 1 / (2 * L0) - (r_int : ℝ)| < 1 / (10 * L0))
    (hrL3_fn : ∀ r : ℝ, (D : ℝ) - 1 ≤ r → 100 * (Lfun r) ^ 3 ≤ r) :
    ∃ p : ℕ × ℕ, D ≤ p.1 ∧
      2 * p.2 < p.1 ∧
      2 ^ p.1 < (p.1 + 1) * Nat.choose p.1 p.2 ∧
      p.1 * Nat.choose p.1 p.2 ≤ 2 ^ p.1 := by
  have hL0_ge : 101 ≤ L0 := by linarith
  have hL0_pos : 0 < L0 := by linarith
  have hD1000R : (1000 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1000
  have hd_ge : (D : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_lo
  have hd_le : (d : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast hd_hi
  have hrstar_d_ge : (D : ℝ) ≤ rstar (d : ℝ) :=
    le_trans hd_ge (rstar_ge_self (by linarith))
  have hr_int_pos : 0 < r_int := by
    have h1 := (abs_lt.mp hclose).2
    have h2 : 1 / (2 * L0) + 1 / (10 * L0) ≤ 1 := by
      have ha : 1 / (2 * L0) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      have hb : 1 / (10 * L0) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have h3 : (0 : ℝ) < (r_int : ℝ) := by linarith
    exact_mod_cast h3
  set r : ℕ := r_int.toNat
  have hr_cast : (r : ℝ) = (r_int : ℝ) := by
    have : (r : ℤ) = r_int := Int.toNat_of_nonneg hr_int_pos.le
    exact_mod_cast this
  have hdiff_r : 2 / (5 * L0) < rstar (d : ℝ) - (r : ℝ) ∧
      rstar (d : ℝ) - (r : ℝ) < 3 / (5 * L0) := by
    rw [hr_cast]
    obtain ⟨h1, h2⟩ := abs_lt.mp hclose
    have ha : 1 / (2 * L0) - 1 / (10 * L0) = 2 / (5 * L0) := by ring
    have hb : 1 / (2 * L0) + 1 / (10 * L0) = 3 / (5 * L0) := by ring
    constructor <;> linarith
  have hr_ge_Dsub1 : (D : ℝ) - 1 ≤ (r : ℝ) := by
    have : 3 / (5 * L0) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith [hdiff_r.2]
  have hr4_nat : 4 ≤ r := by
    have : (4 : ℝ) ≤ (r : ℝ) := by linarith
    exact_mod_cast this
  have hr4R : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr4_nat
  have hlog2 : Real.log 2 < 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (by norm_num) (by linarith [Real.exp_one_gt_d9])
  -- MVT on Psi between r and rstar d
  have hPsi_win : (1 : ℝ) / 4 ≤ 2 * (d : ℝ) ^ 2 - Psi (r : ℝ) ∧
      2 * (d : ℝ) ^ 2 - Psi (r : ℝ) ≤ 3 / 4 := by
    have hr_lt : (r : ℝ) < rstar (d : ℝ) := by
      have : 0 < 2 / (5 * L0) := by positivity
      linarith [hdiff_r.1]
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Psi Psi1 hr_lt
      (fun s hs => (hasDerivAt_Psi (by linarith [hs.1])).continuousAt.continuousWithinAt)
      (fun s hs => hasDerivAt_Psi (by linarith [hs.1]))
    have hPsi_eq : 2 * (d : ℝ) ^ 2 - Psi (r : ℝ) = (rstar (d : ℝ) - (r : ℝ)) * Psi1 ξ := by
      rw [← Psi_rstar (by linarith)]
      rw [eq_div_iff (sub_ne_zero.mpr hr_lt.ne')] at hslope
      linarith
    rw [hPsi_eq]
    have hξ4 : 4 ≤ ξ := by linarith [hξ.1]
    have hξ_pos : 0 < ξ := by linarith
    have hP1 := Psi1_bounds_of_ge_four hξ4
    have hLξ_hi : Lfun ξ ≤ Lfun (rstar (d : ℝ)) :=
      Real.log_le_log (by positivity) (by gcongr; exact hξ.2.le)
    have hLξ_lo : Lfun (rstar (d : ℝ)) - 1 ≤ Lfun ξ := by
      have hrstar_d_pos : 0 < rstar (d : ℝ) := by linarith
      have hξ_ge : rstar (d : ℝ) / 2 ≤ ξ := by
        have h1 : 3 / (5 * L0) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith [hξ.1, hdiff_r.2]
      have h2 : Lfun (rstar (d : ℝ) / 2) ≤ Lfun ξ :=
        Real.log_le_log (by positivity) (by gcongr)
      have h3 : Lfun (rstar (d : ℝ) / 2) = Lfun (rstar (d : ℝ)) - Real.log 2 := by
        unfold Lfun
        rw [show 4 * (rstar (d : ℝ) / 2) / Real.pi = (4 * rstar (d : ℝ) / Real.pi) / 2 by ring,
            Real.log_div (by positivity) (by norm_num)]
      linarith
    have hP1_lo : 0.9 * L0 ≤ Psi1 ξ := by linarith [hP1.1, hLξ_lo, hLb.1]
    have hP1_hi : Psi1 ξ ≤ 1.1 * L0 := by linarith [hP1.2.1, hLξ_hi, hLb.2]
    have hd_lo_pos : 0 < rstar (d : ℝ) - (r : ℝ) := by
      have : 0 < 2 / (5 * L0) := by positivity
      linarith [hdiff_r.1]
    constructor
    · have hval : (2 / (5 * L0)) * (0.9 * L0) = 0.36 := by field_simp; ring
      calc (1 : ℝ) / 4 ≤ (2 / (5 * L0)) * (0.9 * L0) := by linarith
        _ ≤ (rstar (d : ℝ) - (r : ℝ)) * Psi1 ξ :=
            mul_le_mul hdiff_r.1.le hP1_lo (by positivity) hd_lo_pos.le
    · have hval : (3 / (5 * L0)) * (1.1 * L0) = 0.66 := by field_simp; ring
      calc (rstar (d : ℝ) - (r : ℝ)) * Psi1 ξ
          ≤ (3 / (5 * L0)) * (1.1 * L0) :=
            mul_le_mul hdiff_r.2.le hP1_hi (by linarith) (by positivity)
        _ ≤ 3 / 4 := by linarith
  have hLr_ge10 : 10 ≤ Lfun (r : ℝ) := by
    have hrD_pos : 0 < rstar (D : ℝ) := by linarith [rstar_ge_four (by linarith : (4 : ℝ) ≤ D)]
    have hr_ge : rstar (D : ℝ) / 2 ≤ (r : ℝ) := by
      have h1 : 3 / (5 * L0) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have h2 : rstar (D : ℝ) ≤ rstar (d : ℝ) := rstar_mono (by linarith) hd_ge
      linarith [hdiff_r.2, rstar_ge_self (by linarith : (4 : ℝ) ≤ D)]
    have h2 : Lfun (rstar (D : ℝ) / 2) ≤ Lfun (r : ℝ) :=
      Real.log_le_log (by positivity) (by gcongr)
    have h3 : Lfun (rstar (D : ℝ) / 2) = Lfun (rstar (D : ℝ)) - Real.log 2 := by
      unfold Lfun
      rw [show 4 * (rstar (D : ℝ) / 2) / Real.pi = (4 * rstar (D : ℝ) / Real.pi) / 2 by ring,
          Real.log_div (by positivity) (by norm_num)]
    linarith
  have hrL3 : 100 * (Lfun (r : ℝ)) ^ 3 ≤ (r : ℝ) := hrL3_fn (r : ℝ) hr_ge_Dsub1
  have h2d_le_r : 2 * d ≤ r := by
    have hPsi_eq : Psi (r : ℝ) = (r : ℝ) * Lfun (r : ℝ) - (Lfun (r : ℝ)) ^ 2 / 12 + Lfun (r : ℝ) / 2 - 1 / 4 := rfl
    have hL2_ge : 100 ≤ (Lfun (r : ℝ)) ^ 2 := by nlinarith only [hLr_ge10]
    have h2d2 : 2 * (d : ℝ) ^ 2 ≤ (r : ℝ) * Lfun (r : ℝ) + (Lfun (r : ℝ)) ^ 2 := by
      nlinarith only [hPsi_win.2, hPsi_eq, hLr_ge10]
    have hL_le_r : Lfun (r : ℝ) ≤ (r : ℝ) / 100 := by
      have : Lfun (r : ℝ) ≤ (Lfun (r : ℝ)) ^ 3 := by nlinarith only [hLr_ge10, hL2_ge]
      linarith
    have hL2_le_r : (Lfun (r : ℝ)) ^ 2 ≤ (r : ℝ) := by
      have : (Lfun (r : ℝ)) ^ 2 ≤ (Lfun (r : ℝ)) ^ 3 := by nlinarith only [hLr_ge10, hL2_ge]
      linarith
    have h4d2 : (2 * (d : ℝ)) ^ 2 ≤ (r : ℝ) ^ 2 := by
      nlinarith only [h2d2, hL_le_r, hL2_le_r, hr4R]
    have hreal : 2 * (d : ℝ) ≤ (r : ℝ) := by
      nlinarith only [h4d2, show (0 : ℝ) ≤ d by positivity, show (0 : ℝ) ≤ r by positivity]
    exact_mod_cast hreal
  have htarget := choose_in_target_of_psi_window (r := r) (d := d)
    (by omega) h2d_le_r hr4_nat hLr_ge10 hrL3 hPsi_win.1 hPsi_win.2
  refine ⟨(2 * r, r - d), ?_, htarget⟩
  have : (D : ℝ) ≤ (2 * r : ℝ) := by linarith
  exact_mod_cast this

lemma eventually_exists_solution :
    ∀ᶠ D : ℕ in atTop,
      ∃ p : ℕ × ℕ, D ≤ p.1 ∧
        2 * p.2 < p.1 ∧
        2 ^ p.1 < (p.1 + 1) * Nat.choose p.1 p.2 ∧
        p.1 * Nat.choose p.1 p.2 ≤ 2 ^ p.1 := by
  have hev_r3 : ∀ᶠ x : ℝ in atTop,
      4 / (x * (Lfun (rstar x)) ^ 2) ≤ -rstar3 x ∧
      -rstar3 x ≤ 16 / (x * (Lfun (rstar x)) ^ 2) := by
    have h := tendsto_rstar3_asymp.eventually (Icc_mem_nhds (by norm_num : (4 : ℝ) < 8) (by norm_num : (8 : ℝ) < 16))
    filter_upwards [h, eventually_ge_atTop (4 : ℝ)] with x hx hx4
    have hL1 := (Lfun_bounds_of_ge_four (rstar_ge_four hx4)).1
    have hden : 0 < x * (Lfun (rstar x)) ^ 2 := by positivity
    rw [div_le_iff₀ hden, le_div_iff₀ hden]
    exact ⟨hx.1, hx.2⟩
  have hev_L3_r : ∀ᶠ r : ℝ in atTop, 100 * (Lfun r) ^ 3 ≤ r := by
    have h := (tendsto_Lfun_pow_div_id 3).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100))
    filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with r hr hr0
    have : (Lfun r) ^ 3 / r < 1 / 100 := hr
    rw [div_lt_div_iff₀ hr0 (by norm_num)] at this
    linarith
  have hev_log_D : ∀ᶠ D : ℕ in atTop,
      (Real.log (D : ℝ)) ^ 16 / (D : ℝ) < (1 : ℝ) / 10 ^ 42 := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 16 one_ne_zero).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10 ^ 42))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with D hD
    simpa using hD
  rw [Filter.eventually_atTop] at hev_r3 hev_L3_r
  obtain ⟨X1, hX1⟩ := hev_r3
  obtain ⟨X2, hX2⟩ := hev_L3_r
  have hev_L_big : ∀ᶠ D : ℕ in atTop, 100 ≤ Lfun (rstar (D : ℝ)) :=
    (tendsto_Lfun_rstar_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 100)
  have hev_log_big : ∀ᶠ D : ℕ in atTop, 10 ≤ Real.log (D : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 10)
  filter_upwards [hev_log_D, hev_L_big, hev_log_big,
      eventually_ge_atTop (max 1000 (max (Nat.ceil X1 + 10) (Nat.ceil X2 + 10)))] with
    D hlogD hLD_ge hlog_ge hD_big
  have hD1000 : 1000 ≤ D := le_trans (le_max_left _ _) hD_big
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hD4 : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show 4 ≤ D by omega)
  have hD100 : (100 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show 100 ≤ D by omega)
  have hDX1 : X1 ≤ (D : ℝ) := by
    have h1 : Nat.ceil X1 + 10 ≤ D :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hD_big
    have h2 : (Nat.ceil X1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show Nat.ceil X1 ≤ D by omega)
    exact (Nat.le_ceil X1).trans h2
  have hDX2 : X2 + 5 ≤ (D : ℝ) := by
    have h1 : Nat.ceil X2 + 10 ≤ D :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hD_big
    have h2 : (Nat.ceil X2 : ℝ) + 5 ≤ (D : ℝ) := by exact_mod_cast (show Nat.ceil X2 + 5 ≤ D by omega)
    linarith [Nat.le_ceil X2]
  set L0 : ℝ := Lfun (rstar (D : ℝ)) + 1 with hL0_def
  have hL0_ge : 101 ≤ L0 := by linarith
  have hL0_pos : 0 < L0 := by linarith
  have hlog4 : Real.log 4 < 2 := by
    rw [← Real.log_exp 2]
    have hexp : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hexp2 : (2.7 : ℝ) ^ 2 < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    exact Real.log_lt_log (by norm_num) (by linarith)
  have hL0_le : L0 ≤ 3 * Real.log (D : ℝ) := by
    have hr_le : rstar (D : ℝ) ≤ 2 * (D : ℝ) ^ 2 + 1 := rstar_le_two_sq_add_one hD4
    have h1 : 4 * rstar (D : ℝ) / Real.pi ≤ 4 * (D : ℝ) ^ 2 := by
      have hpi3 : 3 < Real.pi := Real.pi_gt_three
      have hD2 : (1000 : ℝ) ≤ D := by exact_mod_cast hD1000
      rw [div_le_iff₀ Real.pi_pos]
      nlinarith only [hr_le, hpi3, hD2]
    have h2 : Lfun (rstar (D : ℝ)) ≤ Real.log (4 * (D : ℝ) ^ 2) :=
      Real.log_le_log (by have := rstar_ge_four hD4; positivity) h1
    have h3 : Real.log (4 * (D : ℝ) ^ 2) = Real.log 4 + 2 * Real.log (D : ℝ) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; ring
    linarith
  set c : ℝ := 1 / (2 * L0)
  set δ : ℝ := 1 / (10 * L0)
  have hδ0 : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 2 := by
    dsimp [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set H : ℕ := Nat.ceil (δ⁻¹ ^ 2) + 1
  have hH1 : 1 ≤ H := Nat.le_add_left 1 _
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hδ_inv_sq : δ⁻¹ ^ 2 = 100 * L0 ^ 2 := by dsimp [δ]; rw [inv_div]; ring
  have hH_ge_inv : δ⁻¹ ^ 2 ≤ (H : ℝ) := by
    have := Nat.le_ceil (δ⁻¹ ^ 2); push_cast [H]; linarith
  have hHδ : 1 / (4 * (H : ℝ) * δ ^ 2) ≤ 1 / 4 := by
    have h2 : 1 ≤ (H : ℝ) * δ ^ 2 := by
      have : 1 = δ⁻¹ ^ 2 * δ ^ 2 := by field_simp [hδ0.ne']
      rw [this]
      exact mul_le_mul_of_nonneg_right hH_ge_inv (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hH_le : (H : ℝ) ≤ 101 * L0 ^ 2 := by
    have h1 : (Nat.ceil (δ⁻¹ ^ 2) : ℝ) < δ⁻¹ ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h3 : (H : ℝ) = (Nat.ceil (δ⁻¹ ^ 2) : ℝ) + 1 := by push_cast [H]; rfl
    nlinarith only [h1, hδ_inv_sq, h3, hL0_ge]
  have hL0_le_H : L0 ≤ (H : ℝ) := by nlinarith only [hH_ge_inv, hδ_inv_sq, hL0_ge]
  have hL_block : ∀ x ∈ Set.Icc (D : ℝ) (2 * D : ℝ),
      Lfun (rstar (D : ℝ)) ≤ Lfun (rstar x) ∧ Lfun (rstar x) ≤ Lfun (rstar (D : ℝ)) + 2 := by
    intro x hx
    have h1 : rstar (D : ℝ) ≤ rstar x := rstar_mono hD4 hx.1
    have h2 : rstar x ≤ 4 * rstar (D : ℝ) :=
      (rstar_mono (by linarith [hx.1]) hx.2).trans (rstar_two_mul_le hD100)
    have hrD_pos : 0 < rstar (D : ℝ) := by linarith [rstar_ge_four hD4]
    have hrx_pos : 0 < rstar x := by linarith
    constructor
    · exact Real.log_le_log (by positivity) (by gcongr)
    · have h3 : Lfun (rstar x) ≤ Lfun (4 * rstar (D : ℝ)) :=
        Real.log_le_log (by positivity) (by gcongr)
      have h4 : Lfun (4 * rstar (D : ℝ)) = Lfun (rstar (D : ℝ)) + Real.log 4 := by
        unfold Lfun
        rw [show 4 * (4 * rstar (D : ℝ)) / Real.pi = 4 * (4 * rstar (D : ℝ) / Real.pi) by ring,
            Real.log_mul (by norm_num) (by positivity)]
        ring
      linarith
  have hr3_block : ∀ x ∈ Set.Icc (D : ℝ) (2 * D : ℝ),
      1 / ((D : ℝ) * L0 ^ 2) ≤ -rstar3 x ∧ -rstar3 x ≤ 32 / ((D : ℝ) * L0 ^ 2) := by
    intro x hx
    have hx_pos : 0 < x := by linarith [hx.1]
    have hr3 := hX1 x (le_trans hDX1 hx.1)
    have hLb := hL_block x hx
    have hLx_pos : 0 < Lfun (rstar x) := by linarith
    have hLx_hi : Lfun (rstar x) ≤ 1.02 * L0 := by linarith
    have hLx_lo : 0.98 * L0 ≤ Lfun (rstar x) := by linarith
    constructor
    · refine le_trans ?_ hr3.1
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : (Lfun (rstar x)) ^ 2 ≤ (1.02 * L0) ^ 2 := by nlinarith only [hLx_pos, hLx_hi, hL0_pos]
      nlinarith only [hx.2, hsq, hD_pos, hL0_pos]
    · refine le_trans hr3.2 ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : (0.98 * L0) ^ 2 ≤ (Lfun (rstar x)) ^ 2 := by nlinarith only [hLx_pos, hLx_lo, hL0_pos]
      nlinarith only [hx.1, hsq, hD_pos, hL0_pos]
  set M : ℕ := Nat.sqrt (Nat.sqrt D)
  have hM_le_D : M ≤ D := le_trans (Nat.sqrt_le_self _) (Nat.sqrt_le_self _)
  have hM4_le : (M : ℝ) ^ 4 ≤ (D : ℝ) := by
    have h1 : M * M ≤ Nat.sqrt D := Nat.sqrt_le (Nat.sqrt D)
    have h2 : Nat.sqrt D * Nat.sqrt D ≤ D := Nat.sqrt_le D
    have h3 : M ^ 4 ≤ D := by
      calc M ^ 4 = (M * M) * (M * M) := by ring
        _ ≤ Nat.sqrt D * Nat.sqrt D := Nat.mul_le_mul h1 h1
        _ ≤ D := h2
    exact_mod_cast h3
  have hM_ge_2 : 2 ≤ M := by
    have h1 : 16 ≤ Nat.sqrt D := by rw [Nat.le_sqrt]; omega
    rw [Nat.le_sqrt]; omega
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hD_le_16M4 : (D : ℝ) ≤ 16 * (M : ℝ) ^ 4 := by
    have h1 : D < (Nat.sqrt D + 1) * (Nat.sqrt D + 1) := Nat.lt_succ_sqrt D
    have h2 : Nat.sqrt D < (M + 1) * (M + 1) := Nat.lt_succ_sqrt (Nat.sqrt D)
    have h3 : Nat.sqrt D + 1 ≤ (M + 1) * (M + 1) := h2
    have h4 : (M + 1) ≤ 2 * M := by omega
    have h5 : D ≤ 16 * M ^ 4 := by
      calc D ≤ (Nat.sqrt D + 1) * (Nat.sqrt D + 1) := h1.le
        _ ≤ ((M + 1) * (M + 1)) * ((M + 1) * (M + 1)) := Nat.mul_le_mul h3 h3
        _ ≤ ((2 * M) * (2 * M)) * ((2 * M) * (2 * M)) := by
            have := Nat.mul_le_mul h4 h4; exact Nat.mul_le_mul this this
        _ = 16 * M ^ 4 := by ring
    exact_mod_cast h5
  have hH2_lt_M : 10000 * (H : ℝ) ^ 2 ≤ (M : ℝ) := by
    have hH_log : (H : ℝ) ≤ 1000 * (Real.log (D : ℝ)) ^ 2 := by
      have : L0 ^ 2 ≤ (3 * Real.log (D : ℝ)) ^ 2 := by nlinarith only [hL0_le, hL0_pos]
      nlinarith only [hH_le, this]
    have hlogD_lt : (Real.log (D : ℝ)) ^ 16 < (D : ℝ) / 10 ^ 42 := by
      rw [div_lt_div_iff₀ hD_pos (by positivity)] at hlogD
      linarith
    have hpow4 : (10000 * (H : ℝ) ^ 2) ^ 4 ≤ (M : ℝ) ^ 4 := by
      have h1 : 10000 * (H : ℝ) ^ 2 ≤ 10 ^ 10 * (Real.log (D : ℝ)) ^ 4 := by
        have hHsq : (H : ℝ) ^ 2 ≤ (1000 * (Real.log (D : ℝ)) ^ 2) ^ 2 :=
          pow_le_pow_left₀ hH_pos.le hH_log 2
        have hring : (1000 * (Real.log (D : ℝ)) ^ 2) ^ 2 = 10 ^ 6 * (Real.log (D : ℝ)) ^ 4 := by ring
        linarith only [hHsq, hring]
      calc (10000 * (H : ℝ) ^ 2) ^ 4
          ≤ (10 ^ 10 * (Real.log (D : ℝ)) ^ 4) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
        _ = 10 ^ 40 * (Real.log (D : ℝ)) ^ 16 := by ring
        _ ≤ 10 ^ 40 * ((D : ℝ) / 10 ^ 42) := by linarith only [hlogD_lt]
        _ = (D : ℝ) / 100 := by ring
        _ ≤ (D : ℝ) / 16 := by linarith only [hD_pos]
        _ ≤ (M : ℝ) ^ 4 := by linarith only [hD_le_16M4]
    exact le_of_pow_le_pow_left₀ (by norm_num) hM_pos.le hpow4
  have hexp := block_exp_sum_bound hD1000 hH1 hM_ge_2 hM_le_D hL0_ge hH_le hL0_le_H hM4_le hH2_lt_M hr3_block
  obtain ⟨n, hn, r_int, hr_close⟩ := fejer_exists_close (N := D) (H := H)
    (by omega) hH1 (f := fun n => rstar ((D + n : ℕ) : ℝ)) (c := c) (δ := δ)
    hδ0 hδ_le hHδ hexp
  have hnlt : n < D := Finset.mem_range.mp hn
  have hLb := hL_block ((D + n : ℕ) : ℝ) ⟨by exact_mod_cast (show D ≤ D + n by omega),
    by exact_mod_cast (show D + n ≤ 2 * D by omega)⟩
  exact solution_from_close_rstar hD1000 (by omega) (by omega) hL0_def hLD_ge hLb hr_close
    (fun r hr => hX2 r (by linarith))

end OEISA229484

theorem OMA.solution : type_of% @OMA.S_oeis_a229484.main := by
  intro hfin
  have hev := OEISA229484.eventually_exists_solution
  rw [Filter.eventually_atTop] at hev
  obtain ⟨D0, hD0⟩ := hev
  let S := hfin.toFinset
  let B := S.sup Prod.fst + 1
  obtain ⟨q, hq1, hq2⟩ := hD0 (max D0 B) (le_max_left _ _)
  have hqS : q ∈ S := hfin.mem_toFinset.mpr hq2
  have hq_le : q.1 ≤ S.sup Prod.fst := Finset.le_sup (f := Prod.fst) hqS
  have hB_le : B ≤ q.1 := le_trans (le_max_right _ _) hq1
  omega

