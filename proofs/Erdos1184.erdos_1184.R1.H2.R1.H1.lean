import OMAReductions.R_Erdos1184_erdos_1184_R1_H2_R1

open Filter

theorem OMA.solution : OMA.R_Erdos1184_erdos_1184_R1_H2_R1.H1 := by
  intro F G hG h α hα m hm
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  obtain ⟨M, hM⟩ := exists_nat_gt α
  obtain ⟨δ, hδ, hδG⟩ := Metric.continuousAt_iff.1 (hG α hα)
    (1 / (2 * (m : ℝ))) (by positivity)
  let η := min δ (min (α - 1) ((M : ℝ) - α))
  have hη : 0 < η := lt_min hδ (lt_min (sub_pos.2 hα) (sub_pos.2 hM))
  obtain ⟨d, hd⟩ := exists_nat_gt (1 / η)
  have hdr : (0 : ℝ) < d := (by positivity : (0 : ℝ) < 1 / η).trans hd
  have hdn : 1 ≤ d := by exact_mod_cast hdr
  have hsmall : 1 / (d : ℝ) < η := by
    apply (div_lt_iff₀ hdr).2
    linarith [(div_lt_iff₀ hη).1 hd]
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((h M (2*m) (by omega)).and (eventually_ge_atTop 2))
  refine ⟨d, K, hdn, fun k hk n hn => ?_⟩
  obtain ⟨hkn, hk2⟩ := hK k hk
  let x := Real.log (n : ℝ) / Real.log (k : ℝ)
  have hx : |x - α| < η := hn.trans hsmall
  have hlk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  have hxlo : 1 < x := by
    have hb := (abs_lt.1 (hx.trans_le (le_trans (min_le_right _ _) (min_le_left _ _)))).1
    linarith
  have hxhi : x < M := by
    have hb := (abs_lt.1 (hx.trans_le (le_trans (min_le_right _ _) (min_le_right _ _)))).2
    linarith
  have hlow : k < n := by
    by_contra! hc
    have hlog : Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
      by_cases h0 : n = 0
      · simpa [h0] using hlk.le
      · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h0) (by exact_mod_cast hc)
    have hcontra := (le_div_iff₀ hlk).1 hxlo.le
    have hstrict := (lt_div_iff₀ hlk).1 hxlo
    linarith
  have hhigh : n ≤ k^M := by
    have hlog : Real.log (n : ℝ) < Real.log ((k : ℝ)^M) := by
      rw [Real.log_pow]
      simpa [x] using (div_lt_iff₀ hlk).1 hxhi
    have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hlt := (Real.log_lt_log_iff hpos (by positivity)).1 hlog
    exact_mod_cast hlt.le
  have he := hkn n hlow hhigh
  have hg : |G x - G α| < 1 / (2 * (m : ℝ)) := by
    simpa [Real.dist_eq] using hδG (x := x) (by simpa [Real.dist_eq] using hx.trans_le (min_le_left _ _))
  push_cast at he
  calc
    |F n k - G α| = |(F n k - G x) + (G x - G α)| := by congr 1 <;> ring
    _ ≤ |F n k - G x| + |G x - G α| := abs_add_le _ _
    _ ≤ 1 / (m : ℝ) := by
      have hh : 1 / (2 * (m : ℝ)) + 1 / (2 * (m : ℝ)) = 1 / (m : ℝ) := by field_simp <;> norm_num
      linarith [he, hg.le]
