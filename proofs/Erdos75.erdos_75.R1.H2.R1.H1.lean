import OMAReductions.R_Erdos75_erdos_75_R1_H2_R1

-- Step Erdos75.erdos_75.R1.H2.R1.H1: hypothesis H1 of reduction Erdos75.erdos_75.R1.H2.R1

/-! see research11 note -/

namespace OMA.P3Erdos75

/-- If `n^(k-1) < c^k` in `ℕ` with `k ≥ 1`, then `c > n^(1 - 1/k)` in `ℝ`. -/
theorem real_bound (n c k : ℕ) (hk : 1 ≤ k) (h : n ^ (k - 1) < c ^ k) :
    (c : ℝ) > (n : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ)) := by
  have hlt : ((n : ℝ)) ^ (k - 1) < (c : ℝ) ^ k := by exact_mod_cast h
  by_contra hle
  push_neg at hle
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg c) hle k
  rw [← Real.rpow_natCast ((n : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ))) k,
    ← Real.rpow_mul (Nat.cast_nonneg n)] at hp
  have hkr : (k : ℝ) ≠ 0 := by positivity
  have e : (1 - (1 : ℝ) / (k : ℝ)) * (k : ℝ) = ((k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk]; field_simp; push_cast; ring
  rw [e, Real.rpow_natCast] at hp
  linarith

end OMA.P3Erdos75

open Filter in

theorem OMA.solution : OMA.R_Erdos75_erdos_75_R1_H2_R1.H1 := by
  rintro ⟨V, G, hchi, hcard, hk⟩
  refine ⟨V, G, hchi, hcard, fun k hk1 => ?_⟩
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · -- k = 1: use the k = 2 hypothesis
    have k1 : k = 1 := by omega
    subst k1
    obtain ⟨N, hN⟩ := hk 2 le_rfl
    refine Filter.eventually_atTop.2 ⟨max N 1, fun n hn S hS => ?_⟩
    obtain ⟨I, hIS, hI, hlt⟩ := hN n (le_of_max_le_left hn) S hS
    refine ⟨I, hIS, hI, ?_⟩
    have hn1 : 1 ≤ n := le_of_max_le_right hn
    have h2 : n ^ (1 - 1) < I.card ^ 1 := by
      simp only [Nat.sub_self, pow_zero, pow_one]
      by_contra hc
      push_neg at hc
      have : I.card ^ 2 ≤ 1 := by
        rcases Nat.lt_or_ge I.card 1 with h0 | h0
        · have : I.card = 0 := by omega
          simp [this]
        · have : I.card = 1 := by omega
          simp [this]
      simp at hlt
      omega
    exact OMA.P3Erdos75.real_bound n I.card 1 le_rfl h2
  · obtain ⟨N, hN⟩ := hk k hk2
    refine Filter.eventually_atTop.2 ⟨N, fun n hn S hS => ?_⟩
    obtain ⟨I, hIS, hI, hlt⟩ := hN n hn S hS
    exact ⟨I, hIS, hI, OMA.P3Erdos75.real_bound n I.card k hk1 hlt⟩
