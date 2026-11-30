import OMAReductions.R_Erdos805_erdos_805_parts_ii_R1

/-!
Verifies the floor/ceiling brackets for `m = ⌊(log n)^3⌋₊` and `k = ⌈log n⌉₊` (`n ≥ 2`) and
converts exact `k`-cliques in `G` and `Gᶜ` into `Erdos805.IsLocallyRamsey G m k`.
-/

theorem OMA.solution : OMA.R_Erdos805_erdos_805_parts_ii_R1.H1 := by
  rintro ⟨N₀, hN₀⟩
  unfold Erdos805.HasRamseyGraphs
  refine Filter.eventually_atTop.mpr ⟨max N₀ 2, fun n hn => ?_⟩
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  set m : ℕ := ⌊Real.log (n : ℝ) ^ 3⌋₊
  set k : ℕ := ⌈Real.log (n : ℝ)⌉₊
  have hm_le : (m : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := Nat.floor_le (by positivity)
  have hm_lt : (Real.log (n : ℝ)) ^ 3 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk_pos : 1 ≤ k := by
    have : 0 < k := Nat.ceil_pos.mpr hlog_pos
    omega
  have hk_le : Real.log (n : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_gt : (k : ℝ) - 1 < Real.log (n : ℝ) := by
    have hsub : ((k - 1 : ℕ) : ℝ) < Real.log (n : ℝ) := by
      have : k - 1 < ⌈Real.log (n : ℝ)⌉₊ := by omega
      exact (Nat.lt_ceil).mp this
    rw [Nat.cast_sub hk_pos, Nat.cast_one] at hsub
    exact hsub
  have hexp_lt : Real.exp ((k : ℝ) - 1) < (n : ℝ) := by
    have h := Real.exp_lt_exp.mpr hk_gt
    rwa [Real.exp_log hn_pos] at h
  have hexp_le : (n : ℝ) ≤ Real.exp (k : ℝ) := by
    have h := Real.exp_le_exp.mpr hk_le
    rwa [Real.exp_log hn_pos] at h
  obtain ⟨G, hG⟩ := hN₀ n hn0 m k hm_le hm_lt hexp_lt hexp_le
  refine ⟨G, fun S hS => ?_⟩
  obtain ⟨⟨C, hCS, hC⟩, ⟨I, hIS, hI⟩⟩ := hG S hS
  refine ⟨⟨C, hCS, hC.card_eq.ge, hC.isClique⟩, ⟨I, hIS, hI.card_eq.ge, ?_⟩⟩
  intro x hx y hy hxy hadj
  exact (hI.isClique hx hy hxy).2 hadj
