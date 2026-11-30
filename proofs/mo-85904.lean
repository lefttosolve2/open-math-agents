import OMAStatements.S_mo_85904

open OMA.S_mo_85904
open scoped BigOperators

open scoped Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_85904.main) := by
  intro h
  obtain ⟨s, y, hs, h0, hy0, hv0, hy⟩ :=
    h 0 le_rfl (by norm_num) (fun _ => 1) id
      ⟨0, LipschitzWith.const _⟩ ⟨1, LipschitzWith.id⟩ 0 0 1
  have hd : HasDerivAt y 1 0 := hv0 ▸ (hy 0 h0).1.hasDerivAt
  have hI : ∃ r > 0, Set.Icc (-r) r ⊆ s := by
    obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.1 hs 0 h0
    refine ⟨e / 2, by linarith, fun t ht => hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsl : Filter.Tendsto (fun t => (y t - y 0) / (t - 0))
      (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    rw [← show slope y 0 = (fun t => (y t - y 0) / (t - 0)) from
      funext (slope_def_field y 0)]
    exact hasDerivAt_iff_tendsto_slope.1 hd
  have hpos : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < (y t - y 0) / (t - 0) :=
    hsl.eventually (lt_mem_nhds (by norm_num))
  obtain ⟨e, he, hepos⟩ := Metric.mem_nhdsWithin_iff.1 hpos
  obtain ⟨r, hr, hrs⟩ := hI
  let d := min e r / 2
  have hdpos : 0 < d := by dsimp [d]; positivity
  have hde : d < e := by dsimp [d]; linarith [min_le_left e r]
  have hdr : d ≤ r := by dsimp [d]; linarith [min_le_right e r]
  have hdmem (t) (ht : t ∈ Set.Icc (-d) d) : t ∈ s :=
    hrs ⟨by linarith [ht.1], le_trans ht.2 hdr⟩
  have hp (t : ℝ) (ht : t = d ∨ t = -d) :
      0 < y t / t := by
    have hb : t ∈ Metric.ball 0 e ∩ ({0}ᶜ : Set ℝ) := by
      rcases ht with rfl | rfl <;>
        simp [Metric.mem_ball, abs_of_pos hdpos, hde, ne_of_gt hdpos, ne_of_lt (neg_neg_of_pos hdpos)]
    simpa [hy0] using hepos hb
  have hminus : y (-d) < 0 := by
    exact (div_pos_iff.mp (hp (-d) (Or.inr rfl))).resolve_left
      (fun h => (not_lt_of_gt hdpos) (by linarith [h.2])) |>.1
  have hplus : 0 < y d := by
    exact (div_pos_iff.mp (hp d (Or.inl rfl))).resolve_right
      (fun h => (not_lt_of_gt hdpos) h.2) |>.1
  let H : ℝ → ℝ := fun t => heaviside 0 (y t)
  have hD (t : ℝ) (ht : t ∈ Set.Icc (-d) d) :
      HasDerivWithinAt (deriv y) (H t) (Set.Icc (-d) d) t := by
    simpa [H] using (hy t (hdmem t ht)).2.hasDerivWithinAt
  have hHminus : H (-d) = 0 := by simp [H, heaviside, hminus]
  have hHplus : H d = 1 := by simp [H, heaviside, hplus, not_lt_of_gt hplus]
  obtain ⟨c, _, hc⟩ := exists_hasDerivWithinAt_eq_of_ge_of_le
    (show -d ≤ d by linarith) hD
    (show H (-d) ≤ 1 / 2 by norm_num [hHminus]) (show 1 / 2 ≤ H d by norm_num [hHplus])
  dsimp [H, heaviside] at hc
  split at hc
  · norm_num at hc
  · split at hc <;> norm_num at hc
