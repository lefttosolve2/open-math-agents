import OMAReductions.R_Erdos951_erdos_951_R2_H2_R1

open Filter

theorem OMA.solution : OMA.R_Erdos951_erdos_951_R2_H2_R1.H1 := by
  intro a P F ha h
  by_cases hu : ∀ y : ℝ, ∃ i, y < a i
  · obtain ⟨Q, hQ⟩ := eventually_atTop.1 h
    filter_upwards [eventually_ge_atTop (max (Q : ℝ) 0)] with x hx hxP
    have h0 : 0 ≤ x := (le_max_right _ _).trans hx
    have hqx : (Q : ℝ) ≤ x := (le_max_left _ _).trans hx
    obtain ⟨y, hxy, hy⟩ := exists_rat_btwn (Nat.lt_floor_add_one x)
    have hy0 : 0 ≤ (y : ℝ) := h0.trans hxy.le
    have hfy : ⌊(y : ℝ)⌋₊ = ⌊x⌋₊ :=
      (Nat.floor_eq_iff hy0).2 ⟨(Nat.floor_le h0).trans hxy.le, hy⟩
    have hqy : Q ≤ y := by exact_mod_cast hqx.trans hxy.le
    obtain ⟨i, hi, hPi⟩ := hxP
    have hB := hQ y hqy ⟨i, hi.trans hxy.le, hfy ▸ hPi⟩
    rw [hfy] at hB
    obtain ⟨j, hj⟩ := hu (y : ℝ)
    have hfinite : {i : ℕ | a i ≤ (y : ℝ)}.Finite := by
      refine (Set.finite_lt_nat j).subset ?_
      intro u hu'
      exact ha.lt_iff_lt.1 (lt_of_le_of_lt hu' hj)
    refine (Set.ncard_le_ncard ?_ hfinite).trans hB
    exact fun i (hi : a i ≤ x) => hi.trans hxy.le
  · push_neg at hu
    obtain ⟨b, hb⟩ := hu
    filter_upwards [eventually_ge_atTop b] with x hx _
    have hu' : {i : ℕ | a i ≤ x} = Set.univ := by
      ext i
      simp [(hb i).trans hx]
    rw [hu', Set.infinite_univ.ncard]
    exact Nat.zero_le _
