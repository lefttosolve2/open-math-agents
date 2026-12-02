import OMAReductions.R_Erdos852_erdos_852_parts_ii_R1_H1_R1

open Erdos852 Filter

theorem OMA.solution : OMA.R_Erdos852_erdos_852_parts_ii_R1_H1_R1.H1 := by
  change (∃ C K : ℕ, 0 < C ∧ ∀ k : ℕ, K ≤ k → ∀ n : ℕ, n < 2 ^ k →
    ∀ H : ℕ, DistinctGapRun n H → H * Nat.log 2 k ≤ C * k) → _
  rintro ⟨C, K, hC, hcore⟩
  refine ⟨4 * (C : ℝ), by positivity, Filter.eventually_atTop.2 ?_⟩
  refine ⟨(2 : ℝ) ^ (K + 2), ?_⟩
  intro x hx n hn H hH
  have h4pow : (4 : ℝ) ≤ (2 : ℝ) ^ (K + 2) := by
    rw [pow_add]; norm_num
    have : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
    linarith
  have hx4 : 4 ≤ x := h4pow.trans hx
  have hx0 : 0 ≤ x := by linarith
  let q := ⌊x⌋₊
  let k := Nat.log 2 q + 1
  let l := Nat.log 2 k
  have hpowQ : 2 ^ (K + 2) ≤ q := Nat.le_floor (by exact_mod_cast hx)
  have hq0 : q ≠ 0 := by
    have : 0 < 2 ^ (K + 2) := by positivity
    omega
  have hK : K + 2 ≤ Nat.log 2 q := (Nat.le_log_iff_pow_le (by decide) hq0).2 hpowQ
  have hqk : q < 2 ^ k := Nat.lt_pow_succ_log_self (by decide) q
  have hnq : n ≤ q := Nat.le_floor hn.le
  have hxq : x < (q : ℝ) + 1 := Nat.lt_floor_add_one x
  have hx2k : x < (2 : ℝ) ^ k := hxq.trans_le (by exact_mod_cast (show q + 1 ≤ 2 ^ k by omega))
  have h2k : 2 ≤ k := by dsimp [k]; omega
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hlogx : Real.log x ≤ (k : ℝ) * Real.log 2 := by
    simpa only [Real.log_pow, mul_comm] using Real.log_le_log (by linarith : 0 < x) hx2k.le
  have hlogxk : Real.log x ≤ (k : ℝ) := hlogx.trans (by nlinarith [show (0 : ℝ) ≤ k by positivity])
  have hlow : (2 : ℝ) ^ (Nat.log 2 q) ≤ x := by
    have A : (2 : ℝ) ^ Nat.log 2 q ≤ (q : ℝ) := by
      exact_mod_cast (Nat.pow_log_le_self 2 hq0)
    exact A.trans (Nat.floor_le hx0)
  have hlowlog : ((Nat.log 2 q : ℕ) : ℝ) * Real.log 2 ≤ Real.log x := by
    simpa only [Real.log_pow, mul_comm] using Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ Nat.log 2 q) hlow
  have hklog : (k : ℝ) * Real.log 2 ≤ 2 * Real.log x := by
    have hlogq1 : (1 : ℝ) ≤ (Nat.log 2 q : ℝ) := by exact_mod_cast (show 1 ≤ Nat.log 2 q by omega)
    simp only [k, Nat.cast_add, Nat.cast_one]
    nlinarith
  have hl : 1 ≤ l := (Nat.le_log_iff_pow_le (by decide) (by omega)).2 (by simpa using h2k)
  have hk2l : (k : ℝ) < (2 : ℝ) ^ (l + 1) := by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide) k)
  have hll : Real.log (Real.log x) ≤ (2 * (l : ℝ)) * Real.log 2 := by
    have A := Real.log_le_log (Real.log_pos (by linarith : 1 < x)) hlogxk
    have B := Real.log_le_log (by positivity : (0 : ℝ) < k) hk2l.le
    rw [Real.log_pow] at B
    have B' : Real.log (k : ℝ) ≤ ((l : ℝ) + 1) * Real.log 2 := by
      simpa only [Nat.cast_add, Nat.cast_one] using B
    have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
    exact A.trans (B'.trans (mul_le_mul_of_nonneg_right (by linarith) hlog2.le))
  have hllpos : 0 < Real.log (Real.log x) := Real.log_pos (by
    have h4log : Real.log 4 ≤ Real.log x := Real.log_le_log (by norm_num) hx4
    have h4gt : 1 < Real.log 4 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
    linarith)
  have hcore' : (H : ℝ) * l ≤ (C : ℝ) * k := by
    exact_mod_cast hcore k (by dsimp [k]; omega) n (hnq.trans_lt hqk) H hH
  apply (le_div_iff₀ hllpos).2
  calc
    (H : ℝ) * Real.log (Real.log x) ≤ H * ((2 * (l : ℝ)) * Real.log 2) :=
      mul_le_mul_of_nonneg_left hll (by positivity)
    _ = 2 * (H * (l : ℝ)) * Real.log 2 := by ring
    _ ≤ 2 * ((C : ℝ) * k) * Real.log 2 := by gcongr
    _ = 2 * (C : ℝ) * ((k : ℝ) * Real.log 2) := by ring
    _ ≤ (2 * (C : ℝ)) * (2 * Real.log x) := by gcongr
    _ = 4 * (C : ℝ) * Real.log x := by ring
