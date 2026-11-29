import OMAStatements.S_mo_186949

open OMA.S_mo_186949 Filter Topology

lemma approx (x x' : unitInterval → ℝ) (h : rho x x' = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ l : unitInterval → unitInterval, IsTimeChange l ∧
      ∀ t, dist (x (l t)) (x' t) < ε ∧ dist (l t) t < ε := by
  have hpos : (0 : ENNReal) < ENNReal.ofReal ε := by simpa using hε
  have : rho x x' < ENNReal.ofReal ε := by rw [h]; exact hpos
  unfold rho at this
  obtain ⟨l, hl⟩ := iInf_lt_iff.mp this
  refine ⟨l.1, l.2, fun t => ?_⟩
  have h1 := lt_of_le_of_lt (le_iSup _ t) hl
  have h2 := max_lt_iff.mp h1
  constructor
  · simp only [edist_dist] at h2
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mp h2.1
  · simp only [edist_dist] at h2
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mp h2.2

theorem OMA.solution : type_of% @OMA.S_mo_186949.main := by
  intro x x' hx hx' h
  funext t
  by_contra hne
  have hd : 0 < dist (x t) (x' t) := dist_pos.mpr hne
  set η := dist (x t) (x' t) / 4 with hη
  have hη0 : 0 < η := by positivity
  by_cases ht1 : t = 1
  · obtain ⟨l, hl, hlt⟩ := approx x x' h η hη0
    obtain ⟨u, hu⟩ := hl.2.2 1
    have : l t = 1 := by
      subst ht1
      have hle : u ≤ 1 := u.2.2
      have h3 := hl.1 hle
      rw [hu] at h3
      exact le_antisymm (l 1).2.2 h3
    have := (hlt t).1
    rw [‹l t = 1›, ← ht1] at this
    linarith
  · have htl : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun h => ht1 (Subtype.ext h))
    -- right continuity
    have c1 := Metric.continuousWithinAt_iff.mp (hx.1 t) η hη0
    have c2 := Metric.continuousWithinAt_iff.mp (hx'.1 t) η hη0
    obtain ⟨r, hr, hr1⟩ := c1
    obtain ⟨r', hr', hr2⟩ := c2
    set m := min r r' with hm
    have hm0 : 0 < m := lt_min hr hr'
    set s' : ℝ := min ((t : ℝ) + m / 2) 1 with hs'
    have hs'0 : (t : ℝ) < s' := lt_min (by linarith) htl
    have hs'1 : s' ≤ 1 := min_le_right _ _
    have hs'2 : s' ≤ (t : ℝ) + m / 2 := min_le_left _ _
    let s : unitInterval := ⟨s', ⟨by linarith [t.2.1], hs'1⟩⟩
    have hts : t ≤ s := hs'0.le
    have hsd : dist s t < r' := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by simp [s]; linarith)]
      simp only [s]; have : m ≤ r' := min_le_right _ _
      linarith
    have hx's := hr2 (Set.mem_Ici.mpr hts) hsd
    set ε := min (min η (s' - t)) (r / 2) with hε
    have hε0 : 0 < ε := lt_min (lt_min hη0 (by linarith)) (by linarith)
    obtain ⟨l, hl, hlt⟩ := approx x x' h ε hε0
    have hd1 := (hlt s).1
    have hd2 := (hlt s).2
    have hεη : ε ≤ η := le_trans (min_le_left _ _) (min_le_left _ _)
    have hεs : ε ≤ s' - t := le_trans (min_le_left _ _) (min_le_right _ _)
    have hεr : ε ≤ r / 2 := min_le_right _ _
    rw [Subtype.dist_eq, Real.dist_eq] at hd2
    have hd2' := abs_lt.mp hd2
    have hts2 : t ≤ l s := by
      show (t : ℝ) ≤ (l s : ℝ)
      simp only [s] at hd2'
      have := hd2'.1
      have hls : (t : ℝ) < (l s : ℝ) := by
        have : (s : ℝ) = s' := rfl
        linarith
      exact hls.le
    have hlsd : dist (l s) t < r := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by
        have : (t:ℝ) ≤ l s := hts2
        linarith)]
      have : (s : ℝ) = s' := rfl
      have : m ≤ r := min_le_left _ _
      linarith [hd2'.2]
    have hxl := hr1 (Set.mem_Ici.mpr hts2) hlsd
    have : dist (x t) (x' t) < 4 * η := by
      calc dist (x t) (x' t) ≤ dist (x t) (x (l s)) + dist (x (l s)) (x' s) + dist (x' s) (x' t) :=
            dist_triangle4 _ _ _ _
        _ < η + η + η := by
          have := dist_comm (x t) (x (l s))
          linarith [hxl, hd1.trans_le hεη, hx's]
        _ ≤ 4 * η := by linarith
    linarith
