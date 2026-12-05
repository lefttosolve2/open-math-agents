import OMAReductions.R_Erdos408_erdos_408_parts_ii_R1_H2_R1_H2_R1

open Filter Finset
open scoped Topology

theorem OMA.solution : OMA.R_Erdos408_erdos_408_parts_ii_R1_H2_R1_H2_R1.H1 := by
  intro h
  dsimp only at h ⊢
  obtain ⟨M, N, hN16, hN⟩ := h
  refine ⟨32 * (M : ℝ), ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨(N : ℝ), fun x hx => ?_⟩
  set n : ℕ := ⌊x⌋₊
  have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg N) hx
  have hnN : N ≤ n := Nat.le_floor hx
  have hn16 : 16 ≤ n := le_trans hN16 hnN
  have hnx : (n : ℝ) ≤ x := Nat.floor_le hx0
  have hx_lt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hnx
  have hn_ge16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
  have hx_le_sq : x ≤ (n : ℝ) ^ 2 := by nlinarith
  have hlog_n_le_x : Real.log (n : ℝ) ≤ Real.log x := Real.log_le_log hn_pos hnx
  have hlog_x_le : Real.log x ≤ 2 * Real.log (n : ℝ) := by
    have h1 := Real.log_le_log hx_pos hx_le_sq
    rw [Real.log_pow] at h1
    simpa using h1
  have h2_lt_log_n : (2 : ℝ) < Real.log (n : ℝ) := by
    have he3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have he2 : Real.exp 2 < 16 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 1]
    have h16_lt : Real.exp 2 < (n : ℝ) := lt_of_lt_of_le he2 hn_ge16
    have := Real.log_lt_log (Real.exp_pos 2) h16_lt
    rwa [Real.log_exp] at this
  have hlog_n_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlog_x_pos : 0 < Real.log x := lt_of_lt_of_le hlog_n_pos hlog_n_le_x
  have hlog2_le : Real.log 2 ≤ Real.log (Real.log (n : ℝ)) :=
    Real.log_le_log (by norm_num) (le_of_lt h2_lt_log_n)
  have hloglog_n_pos : 0 < Real.log (Real.log (n : ℝ)) :=
    Real.log_pos (by linarith)
  have hloglog_x_pos : 0 < Real.log (Real.log x) :=
    lt_of_lt_of_le hloglog_n_pos (Real.log_le_log hlog_n_pos hlog_n_le_x)
  have hloglog_x_le : Real.log (Real.log x) ≤ 2 * Real.log (Real.log (n : ℝ)) := by
    have h1 : Real.log (Real.log x) ≤ Real.log (2 * Real.log (n : ℝ)) :=
      Real.log_le_log hlog_x_pos hlog_x_le
    rw [Real.log_mul (by norm_num) hlog_n_pos.ne'] at h1
    linarith
  have hpow5 : Real.log (Real.log x) ^ 5 ≤ 32 * Real.log (Real.log (n : ℝ)) ^ 5 := by
    have h1 := pow_le_pow_left₀ hloglog_x_pos.le hloglog_x_le 5
    have h2 : (2 * Real.log (Real.log (n : ℝ))) ^ 5 = 32 * Real.log (Real.log (n : ℝ)) ^ 5 := by
      ring
    linarith
  have hmain := hN n hnN
  rw [le_div_iff₀ (pow_pos hloglog_x_pos 5)]
  have hS_nn : 0 ≤ ∑ p ∈ Nat.primesLE n,
      (Real.log p / ((p : ℝ) - 1)) *
        (((if p = 2 then 1 else Erdos408.f p - 1 : ℕ) : ℝ) / Real.log p -
          (∑ p ∈ Nat.primesLE n,
            Real.log p / ((p : ℝ) - 1) *
              (((if p = 2 then 1 else Erdos408.f p - 1 : ℕ) : ℝ) / Real.log p)) /
            ∑ p ∈ Nat.primesLE n, Real.log p / ((p : ℝ) - 1)) ^ 2 := by
    apply Finset.sum_nonneg
    intro p hp
    have hp2 : 2 ≤ p := (Nat.mem_primesLE.mp hp).2.two_le
    have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      linarith
    positivity
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  calc
    (∑ p ∈ Nat.primesLE n,
        (Real.log p / ((p : ℝ) - 1)) *
          (((if p = 2 then 1 else Erdos408.f p - 1 : ℕ) : ℝ) / Real.log p -
            (∑ p ∈ Nat.primesLE n,
              Real.log p / ((p : ℝ) - 1) *
                (((if p = 2 then 1 else Erdos408.f p - 1 : ℕ) : ℝ) / Real.log p)) /
              ∑ p ∈ Nat.primesLE n, Real.log p / ((p : ℝ) - 1)) ^ 2) *
        Real.log (Real.log x) ^ 5
      ≤ (∑ p ∈ Nat.primesLE n,
          (Real.log p / ((p : ℝ) - 1)) *
            (((if p = 2 then 1 else Erdos408.f p - 1 : ℕ) : ℝ) / Real.log p -
              (∑ p ∈ Nat.primesLE n,
                Real.log p / ((p : ℝ) - 1) *
                  (((if p = 2 then 1 else Erdos408.f p - 1 : ℕ) : ℝ) / Real.log p)) /
                ∑ p ∈ Nat.primesLE n, Real.log p / ((p : ℝ) - 1)) ^ 2) *
          (32 * Real.log (Real.log (n : ℝ)) ^ 5) :=
        mul_le_mul_of_nonneg_left hpow5 hS_nn
    _ = 32 * ((∑ p ∈ Nat.primesLE n,
          (Real.log p / ((p : ℝ) - 1)) *
            (((if p = 2 then 1 else Erdos408.f p - 1 : ℕ) : ℝ) / Real.log p -
              (∑ p ∈ Nat.primesLE n,
                Real.log p / ((p : ℝ) - 1) *
                  (((if p = 2 then 1 else Erdos408.f p - 1 : ℕ) : ℝ) / Real.log p)) /
                ∑ p ∈ Nat.primesLE n, Real.log p / ((p : ℝ) - 1)) ^ 2) *
          Real.log (Real.log (n : ℝ)) ^ 5) := by ring
    _ ≤ 32 * ((M : ℝ) * Real.log (n : ℝ)) := by nlinarith
    _ ≤ 32 * (M : ℝ) * Real.log x := by nlinarith
