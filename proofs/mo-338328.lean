import OMAStatements.S_mo_338328

open Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_338328.main := by
  classical
  let a : ℝ := 5 / 4
  let Q : Set ℝ := Set.range ((↑) : ℚ → ℝ)
  let f : ℝ → ℝ := fun x => if x ∈ Q then 1 else 0
  refine ⟨a, f, f, by norm_num [a], by norm_num [a], ⟨fun _ _ => rfl, ?_⟩, ?_⟩
  · intro x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 / 2 := hx.2
    have h1 : a * x ∈ Q ↔ x ∈ Q := by
      constructor
      · rintro ⟨q, hq⟩
        refine ⟨(4 / 5 : ℚ) * q, ?_⟩
        push_cast
        dsimp [a] at hq
        linarith
      · rintro ⟨q, rfl⟩
        refine ⟨(5 / 4 : ℚ) * q, ?_⟩
        dsimp [a]; push_cast; rfl
    have h2 : a * x / (1 - x) ∈ Q ↔ x ∈ Q := by
      constructor
      · rintro ⟨q, hq⟩
        have h1mx : 0 < 1 - x := by linarith
        have hq_pos : 0 < (q : ℝ) := by
          rw [hq]
          have : 0 < a * x := by dsimp [a]; positivity
          exact div_pos this h1mx
        have hden : (q : ℝ) + 5 / 4 ≠ 0 := by linarith
        refine ⟨q / (q + 5 / 4), ?_⟩
        push_cast
        have hmul : (q : ℝ) * (1 - x) = (5 / 4 : ℝ) * x := by
          have := (eq_div_iff h1mx.ne').mp hq
          dsimp [a] at this
          linarith
        rw [div_eq_iff hden]
        linarith
      · rintro ⟨q, rfl⟩
        refine ⟨(5 / 4 : ℚ) * q / (1 - q), ?_⟩
        dsimp [a]; push_cast; rfl
    have h3 : a * x / (1 + x) ∈ Q ↔ x ∈ Q := by
      constructor
      · rintro ⟨q, hq⟩
        have h1px : 0 < 1 + x := by linarith
        have hq_lt : (q : ℝ) < 5 / 4 := by
          rw [hq]
          dsimp [a]
          rw [div_lt_iff₀ h1px]
          linarith
        have hden : (5 / 4 : ℝ) - (q : ℝ) ≠ 0 := by linarith
        refine ⟨q / (5 / 4 - q), ?_⟩
        push_cast
        have hmul : (q : ℝ) * (1 + x) = (5 / 4 : ℝ) * x := by
          have := (eq_div_iff h1px.ne').mp hq
          dsimp [a] at this
          linarith
        rw [div_eq_iff hden]
        linarith
      · rintro ⟨q, rfl⟩
        refine ⟨(5 / 4 : ℚ) * q / (1 + q), ?_⟩
        dsimp [a]; push_cast; rfl
    by_cases hxQ : x ∈ Q
    · have h1' : a * x ∈ Q := h1.mpr hxQ
      have h2' : a * x / (1 - x) ∈ Q := h2.mpr hxQ
      have h3' : a * x / (1 + x) ∈ Q := h3.mpr hxQ
      simp only [f, if_pos hxQ, if_pos h1', if_pos h2', if_pos h3']
      ring
    · have h1' : a * x ∉ Q := fun h => hxQ (h1.mp h)
      have h2' : a * x / (1 - x) ∉ Q := fun h => hxQ (h2.mp h)
      have h3' : a * x / (1 + x) ∉ Q := fun h => hxQ (h3.mp h)
      simp only [f, if_neg hxQ, if_neg h1', if_neg h2', if_neg h3']
      ring
  · rintro ⟨L, hL⟩
    have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), |f x - L| < 1 / 2 := by
      have hball : Metric.ball L (1 / 2) ∈ 𝓝 L := Metric.ball_mem_nhds L (by norm_num)
      filter_upwards [hL hball] with x hx
      simpa [Metric.mem_ball, Real.dist_eq] using hx
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hev
    -- Pick a rational r ∈ (0, δ) and an irrational w ∈ (0, δ)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hδ
    have hq_mem : (q : ℝ) ∈ Metric.ball (0 : ℝ) δ ∩ Ioi 0 := by
      refine ⟨?_, hq1⟩
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hq1]
      exact hq2
    have hfq : f (q : ℝ) = 1 := by
      simp [f, Q]
    have h1 : |f (q : ℝ) - L| < 1 / 2 := hsub hq_mem
    rw [hfq] at h1
    -- Pick an irrational w ∈ (0, δ) via exists_irrational_btwn
    obtain ⟨w, hw_irr, hw1, hw2⟩ := exists_irrational_btwn hδ
    have hw_notQ : w ∉ Q := by
      rintro ⟨r, rfl⟩
      exact hw_irr ⟨r, rfl⟩
    have hw_mem : w ∈ Metric.ball (0 : ℝ) δ ∩ Ioi 0 := by
      refine ⟨?_, hw1⟩
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hw1]
      exact hw2
    have hfw : f w = 0 := by
      simp [f, hw_notQ]
    have h2 : |f w - L| < 1 / 2 := hsub hw_mem
    rw [hfw] at h2
    have h1' := abs_lt.mp h1
    have h2' := abs_lt.mp h2
    linarith
