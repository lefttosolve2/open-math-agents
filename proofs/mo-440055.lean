import OMAStatements.S_mo_440055

open Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_440055.main := by
  let u : ℕ → ℝ := fun n => Int.fract (2 ^ n * Real.sqrt 2)
  have hpos (n : ℕ) : 0 < u n := by
    apply Int.fract_pos.mpr
    intro h
    have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
    let q : ℚ := (⌊(2 : ℝ) ^ n * Real.sqrt 2⌋ : ℤ) / (2 : ℚ)^n
    have he : Real.sqrt 2 = (q : ℝ) := by
      dsimp [q]
      push_cast
      apply (eq_div_iff hpow).2
      rw [mul_comm]
      exact h
    exact (irrational_sqrt_two.ne_rat q) he
  have hlt (n : ℕ) : u n < 1 := Int.fract_lt_one _
  have hstep (n : ℕ) : u (n + 1) = if u n < 1/2 then 2 * u n else 2 * u n - 1 := by
    have hfr : u (n + 1) = Int.fract (2 * u n) := by
      have he : (2 : ℝ) ^ (n + 1) * Real.sqrt 2 =
          2 * u n + (((2 : ℤ) * ⌊(2 : ℝ)^n * Real.sqrt 2⌋ : ℤ) : ℝ) := by
        simp only [u, Int.fract, Int.cast_mul, Int.cast_ofNat, pow_succ]
        ring
      change Int.fract ((2 : ℝ) ^ (n + 1) * Real.sqrt 2) = _
      rw [he, Int.fract_add_intCast]
    rw [hfr]
    split_ifs with h
    · exact Int.fract_eq_self.2 ⟨by linarith [hpos n], by linarith⟩
    · conv_lhs => rw [show 2 * u n = (2 * u n - 1) + 1 by ring, Int.fract_add_one]
      have hz : 0 ≤ 2 * u n - 1 := by linarith [le_of_not_gt h]
      have ho : 2 * u n - 1 < 1 := by linarith [hlt n]
      exact Int.fract_eq_self.2 ⟨hz, ho⟩
  have hmem : ∀ᶠ n in atTop, u n ∈ Icc (0 : ℝ) 1 :=
    Eventually.of_forall fun n => ⟨(hpos n).le, (hlt n).le⟩
  obtain ⟨a, _, ha⟩ := isCompact_Icc.exists_mapClusterPt_of_frequently hmem.frequently
  by_contra! h
  have ht : Tendsto u atTop (𝓝 a) :=
    isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt hmem
      (fun b _ hb => not_ne_iff.mp fun hn => h a b (Ne.symm hn) ha hb)
  have hsucc : Tendsto (fun n => u (n+1)) atTop (𝓝 a) :=
    ht.comp (tendsto_add_atTop_nat 1)
  have hd : Tendsto (fun n => 2 * u n - u (n+1)) atTop (𝓝 a) := by
    have hc : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
    have he : 2 * a - a = a := by ring
    simpa only [he] using (hc.mul ht).sub hsucc
  have h01 : a ∈ ({0, 1} : Set ℝ) := by
    apply (show IsClosed ({0, 1} : Set ℝ) by
      rw [insert_eq]
      exact isClosed_singleton.union isClosed_singleton).mem_of_tendsto hd
    filter_upwards with n
    rw [hstep]
    split_ifs
    · left
      ring
    · right
      change 2 * u n - (2 * u n - 1) = 1
      ring
  rcases h01 with h0 | h1
  · have hz : a = 0 := h0
    have he : ∀ᶠ n in atTop, u n < 1/2 :=
      ht.eventually_lt_const (by rw [hz]; norm_num)
    obtain ⟨N, hN⟩ := eventually_atTop.1 he
    have hm : ∀ n ≥ N, u N ≤ u n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact le_rfl
      | succ n hn hi =>
        rw [hstep, if_pos (hN n hn)]
        linarith [hpos n]
    have ha' : u N ≤ a := ge_of_tendsto ht (eventually_atTop.2 ⟨N, hm⟩)
    linarith [hpos N]
  · have hz : a = 1 := h1
    have he : ∀ᶠ n in atTop, 1/2 < u n :=
      ht.eventually_const_lt (by rw [hz]; norm_num)
    obtain ⟨N, hN⟩ := eventually_atTop.1 he
    have hm : ∀ n ≥ N, u n ≤ u N := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact le_rfl
      | succ n hn hi =>
        rw [hstep, if_neg (not_lt_of_gt (hN n hn))]
        linarith [hlt n]
    have ha' : a ≤ u N := le_of_tendsto ht (eventually_atTop.2 ⟨N, hm⟩)
    linarith [hlt N]
