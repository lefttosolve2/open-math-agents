import OMAStatements.S_arxiv_2210_14073

namespace OMA.P_arxiv_2210_14073

open OMA.S_arxiv_2210_14073

theorem solution : type_of% @OMA.S_arxiv_2210_14073.main := by
  intro b hb
  have hb1 : 0 < b - 1 := by linarith
  have hb0 : 0 < b := by linarith
  refine ⟨1 + 1 / (b - 1), by positivity, fun k => ?_⟩
  dsimp only
  have hsum : Summable (fun j : ℕ => 1 / (((j + k + 1 : ℕ) : ℝ) ^ b)) := by
    have h := (Real.summable_nat_rpow_inv.mpr hb)
    have hshift := (summable_nat_add_iff (k + 1)).mpr h
    refine hshift.congr fun j => ?_
    simp [one_div, add_assoc]
  -- Helper: antiderivative of x^(-b) is x^(1-b)/(1-b), so
  -- (m+1)^(1-b)/(1-b) - m^(1-b)/(1-b) = (m^(1-b) - (m+1)^(1-b))/(b-1)
  -- and by MVT on [m, m+1]:
  -- 1 / (m + 1)^b ≤ (m^(1-b) - (m+1)^(1-b)) / (b - 1) ≤ 1 / m^b!
  have hmvt : ∀ m : ℕ, 1 ≤ m →
      1 / ((m + 1 : ℝ) ^ b) ≤ ((m : ℝ) ^ (1 - b) - ((m + 1 : ℝ) ^ (1 - b))) / (b - 1) ∧
      ((m : ℝ) ^ (1 - b) - ((m + 1 : ℝ) ^ (1 - b))) / (b - 1) ≤ 1 / ((m : ℝ) ^ b) := by
    intro m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    let g : ℝ → ℝ := fun x => -(x ^ (1 - b)) / (b - 1)
    have hg_deriv : ∀ x ∈ Set.Icc (m : ℝ) (m + 1), HasDerivAt g (x ^ (-b)) x := by
      intro x hx
      have hx_pos : 0 < x := hm_pos.trans_le hx.1
      have h1 : HasDerivAt (fun t : ℝ => t ^ (1 - b)) ((1 - b) * x ^ (1 - b - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')
      have h2 := (h1.neg).div_const (b - 1)
      refine h2.congr_deriv ?_
      have hsub : 1 - b - 1 = -b := by ring
      rw [hsub]
      field_simp [hb1.ne']
      ring
    obtain ⟨c, hc, hderiv_eq⟩ := exists_hasDerivAt_eq_slope g (fun x => x ^ (-b))
      (by linarith : (m : ℝ) < m + 1)
      (fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx => hg_deriv x (Set.Ioo_subset_Icc_self hx))
    have hslope : (g (m + 1) - g m) / ((m + 1 : ℝ) - m) =
        ((m : ℝ) ^ (1 - b) - (m + 1 : ℝ) ^ (1 - b)) / (b - 1) := by
      dsimp only [g]
      have hden : (m + 1 : ℝ) - m = 1 := by ring
      rw [hden, div_one]
      ring
    rw [hslope] at hderiv_eq
    rw [← hderiv_eq]
    have hc_pos : 0 < c := hm_pos.trans hc.1
    rw [Real.rpow_neg hc_pos.le, ← one_div]
    constructor
    · exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hc_pos b)
        (Real.rpow_le_rpow hc_pos.le hc.2.le hb0.le)
    · exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hm_pos b)
        (Real.rpow_le_rpow hm_pos.le hc.1.le hb0.le)
  -- Telescoping sum of ((j + k + 1)^(1-b) - (j + k + 2)^(1-b)) / (b - 1) equals (k + 1)^(1-b) / (b - 1)!
  let diff : ℕ → ℝ := fun j =>
    ((((j + k + 1 : ℕ) : ℝ) ^ (1 - b) - ((j + k + 2 : ℕ) : ℝ) ^ (1 - b)) / (b - 1))
  have hdiff_sum : HasSum diff ((1 / (b - 1)) * ((k : ℝ) + 1) ^ (1 - b)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have htel : ∀ N : ℕ, (∑ j ∈ Finset.range N, diff j) =
          (((k : ℝ) + 1) ^ (1 - b) - ((N + k + 1 : ℕ) : ℝ) ^ (1 - b)) / (b - 1) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          dsimp only [diff]
          push_cast
          ring
      simp_rw [htel]
      have h0 : Filter.Tendsto (fun N : ℕ => ((N + k + 1 : ℕ) : ℝ) ^ (1 - b)) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun x : ℝ => x ^ (1 - b)) Filter.atTop (nhds 0) :=
          tendsto_rpow_neg_atTop (by linarith : 0 < -(1 - b)) |>.congr fun x => by
            congr 1; ring
        have h2 : Filter.Tendsto (fun N : ℕ => ((N + k + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
          rw [Filter.tendsto_atTop_atTop]
          intro B
          obtain ⟨M, hM⟩ := exists_nat_ge B
          exact ⟨M, fun n hn => hM.trans (by exact_mod_cast (by omega : M ≤ n + k + 1))⟩
        exact h1.comp h2
      have hlim := ((tendsto_const_nhds (x := ((k : ℝ) + 1) ^ (1 - b))).sub h0).div_const (b - 1)
      convert hlim using 1
      ring
    · intro j
      have hcast : (((j + k + 1 : ℕ) : ℝ) + 1) = ((j + k + 2 : ℕ) : ℝ) := by push_cast; ring
      have h1 := (hmvt (j + k + 1) (by omega)).1
      rw [hcast] at h1
      have hnn : (0 : ℝ) ≤ 1 / (((j + k + 2 : ℕ) : ℝ) ^ b) := by positivity
      dsimp only [diff]
      exact hnn.trans h1
  constructor
  · -- Lower bound: ∑' diff j ≤ ∑' 1 / (j + k + 1)^b
    rw [← hdiff_sum.tsum_eq]
    refine hdiff_sum.summable.tsum_le_tsum (fun j => ?_) hsum
    have h1 := (hmvt (j + k + 1) (by omega)).2
    have hcast : (((j + k + 1 : ℕ) : ℝ) + 1) = ((j + k + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast] at h1
    exact h1
  · -- Upper bound: ∑' 1 / (j + k + 1)^b = 1/(k+1)^b + ∑' 1/(j + k + 2)^b ≤ (k+1)^(-b) + (k+1)^(1-b)/(b-1)
    have hsplit := hsum.tsum_eq_zero_add
    rw [hsplit]
    have htail_le : (∑' j : ℕ, 1 / ((((j + 1) + k + 1 : ℕ) : ℝ) ^ b)) ≤
        (1 / (b - 1)) * ((k : ℝ) + 1) ^ (1 - b) := by
      rw [← hdiff_sum.tsum_eq]
      have hsum1 : Summable fun j : ℕ => 1 / ((((j + 1) + k + 1 : ℕ) : ℝ) ^ b) :=
        (summable_nat_add_iff 1).mpr hsum
      refine hsum1.tsum_le_tsum (fun j => ?_) hdiff_sum.summable
      have h1 := (hmvt (j + k + 1) (by omega)).1
      have hcast : (((j + k + 1 : ℕ) : ℝ) + 1) = ((j + k + 2 : ℕ) : ℝ) := by push_cast; ring
      have hcast2 : (((j + 1 + k + 1 : ℕ) : ℝ)) = ((j + k + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast] at h1
      dsimp only [diff]
      rw [hcast2]
      exact h1
    have hfirst_le : 1 / (((0 + k + 1 : ℕ) : ℝ) ^ b) ≤ ((k : ℝ) + 1) ^ (1 - b) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
      push_cast
      rw [zero_add, one_div, ← Real.rpow_neg hk_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
    linarith

end OMA.P_arxiv_2210_14073

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_14073.main :=
  OMA.P_arxiv_2210_14073.solution
