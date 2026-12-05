import OMAReductions.R_oeis_a331784_R1_H2_R1

open OMA.S_oeis_a331784 Filter Asymptotics
open scoped Classical Topology

theorem OMA.solution : OMA.R_oeis_a331784_R1_H2_R1.H1 := by
  intro h P hP_iff
  obtain rfl : P = P2 := OMA.R_oeis_a331784_R1.unique_distinct P hP_iff
  have hloglog_pos : ∀ x : ℕ, 3 ≤ x → 0 < Real.log (Real.log (x : ℝ)) := by
    intro x hx
    have he3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hx3 : (3 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have hlog1 : 1 < Real.log (x : ℝ) := by
      have h1 := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le he3 hx3)
      rwa [Real.log_exp] at h1
    exact Real.log_pos hlog1
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt (1 / ε)
    set k : ℕ := max 2 k₀
    have hk2 : 2 ≤ k := le_max_left 2 k₀
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk_gt : 1 / ε < (k : ℝ) := lt_of_lt_of_le hk₀ (by exact_mod_cast le_max_right 2 k₀)
    have hk_eps : 1 / (k : ℝ) < ε := by
      rw [div_lt_iff₀ hk_pos]
      have h1 := (div_lt_iff₀ hε).mp hk_gt
      linarith
    obtain ⟨X, hX⟩ := h k hk2
    refine ⟨max X 3, fun x hx => ?_⟩
    have hxX : X ≤ x := le_trans (le_max_left X 3) hx
    have hx3 : 3 ≤ x := le_trans (le_max_right X 3) hx
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hll_pos : 0 < Real.log (Real.log (x : ℝ)) := hloglog_pos x hx3
    obtain ⟨hlo, hhi⟩ := hX x hxX
    have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
    have hadd : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hsub] at hlo
    rw [hadd] at hhi
    rw [Real.dist_eq, abs_lt]
    simp only [Pi.div_apply]
    have hratio : (Nat.count P2 (x + 1) : ℝ) / ((x : ℝ) / Real.log (Real.log (x : ℝ))) =
        (Nat.count P2 (x + 1) : ℝ) * Real.log (Real.log (x : ℝ)) / (x : ℝ) := by
      field_simp [hx_pos.ne', hll_pos.ne']
    rw [hratio]
    have hupper : (Nat.count P2 (x + 1) : ℝ) * Real.log (Real.log (x : ℝ)) / (x : ℝ) - 1 ≤
        1 / (k : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hx_pos]
      have h1 : (k : ℝ) * ((Nat.count P2 (x + 1) : ℝ) * Real.log (Real.log (x : ℝ))) ≤
          (k : ℝ) * ((1 / (k : ℝ) + 1) * (x : ℝ)) := by
        have h2 : (k : ℝ) * ((1 / (k : ℝ) + 1) * (x : ℝ)) = ((k : ℝ) + 1) * (x : ℝ) := by
          field_simp [hk_pos.ne']; ring
        linarith
      exact le_of_mul_le_mul_left h1 hk_pos
    have hlower : -(1 / (k : ℝ)) ≤
        (Nat.count P2 (x + 1) : ℝ) * Real.log (Real.log (x : ℝ)) / (x : ℝ) - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ hx_pos]
      have h1 : (k : ℝ) * ((-(1 / (k : ℝ)) + 1) * (x : ℝ)) ≤
          (k : ℝ) * ((Nat.count P2 (x + 1) : ℝ) * Real.log (Real.log (x : ℝ))) := by
        have h2 : (k : ℝ) * ((-(1 / (k : ℝ)) + 1) * (x : ℝ)) = ((k : ℝ) - 1) * (x : ℝ) := by
          field_simp [hk_pos.ne']; ring
        linarith
      exact le_of_mul_le_mul_left h1 hk_pos
    constructor <;> linarith
  · rw [Filter.eventually_atTop]
    refine ⟨3, fun x hx h0 => ?_⟩
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hll_pos : 0 < Real.log (Real.log (x : ℝ)) := hloglog_pos x hx
    exact absurd h0 (div_pos hx_pos hll_pos).ne'
