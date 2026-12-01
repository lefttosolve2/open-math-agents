import OMAReductions.R_Erdos878_erdos_878_parts_vi_R1_H2_R1

/-!
# Erdos878 step `parts.vi.R1.H2.R1.H1`: the triple binary logarithm is below four triple logs.

For `m >= 1`, `2 ^ (Nat.log 2 m) <= m` gives `Nat.log 2 m <= log m / log 2`, and
`m < 2 ^ (Nat.log 2 m + 1)` gives `log m <= Nat.log 2 m + 1`. Iterating the first estimate three
times and the second once turns the triple binary log into `(log(log(log k)) + 2) / log 2`, which is
at most `4 * log(log(log k))` once `log(log(log k)) >= 2` because `log 2 >= 0.693`.
-/

open Filter

private theorem e5_log2_le (m : ℕ) (hm : 1 ≤ m) :
    (Nat.log 2 m : ℝ) ≤ Real.log (m : ℝ) / Real.log 2 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hp : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hcast : (2 : ℝ) ^ (Nat.log 2 m) ≤ (m : ℝ) := by exact_mod_cast hp
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 m) := by positivity
  have h := Real.log_le_log hpos hcast
  rw [Real.log_pow] at h
  exact (le_div_iff₀ hlog2).mpr h

private theorem e5_log_le_log2_succ (m : ℕ) (hm : 1 ≤ m) :
    Real.log (m : ℝ) ≤ (Nat.log 2 m : ℝ) + 1 := by
  have hlog2le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlt : m < 2 ^ (Nat.log 2 m).succ := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
  have hcast : (m : ℝ) < (2 : ℝ) ^ ((Nat.log 2 m).succ) := by exact_mod_cast hlt
  have hpos : (0 : ℝ) < (m : ℝ) := by positivity
  have h := Real.log_lt_log hpos hcast
  rw [Real.log_pow] at h
  have hsucc : (((Nat.log 2 m).succ : ℕ) : ℝ) = (Nat.log 2 m : ℝ) + 1 := by
    push_cast
    ring
  rw [hsucc] at h
  have hL0 : (0 : ℝ) ≤ (Nat.log 2 m : ℝ) := by positivity
  nlinarith [h, hlog2le, hL0]

private theorem e5_neg_log_log_two : (-1 : ℝ) ≤ Real.log (Real.log 2) := by
  have h1 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2 : Real.log (1 / 2 : ℝ) ≤ Real.log (Real.log 2) := Real.log_le_log (by norm_num) h1
  have h3 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    have hinv : (1 / 2 : ℝ) = 2⁻¹ := by norm_num
    rw [hinv, Real.log_inv]
  rw [h3] at h2
  linarith [Real.log_two_lt_d9]

theorem OMA.solution : OMA.R_Erdos878_erdos_878_parts_vi_R1_H2_R1.H1 := by
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2ge : (0.693 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hll2 : (-1 : ℝ) ≤ Real.log (Real.log 2) := e5_neg_log_log_two
  have t1 : Tendsto (fun k : ℕ => Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have t2 : Tendsto (fun k : ℕ => Real.log (Real.log (k : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp t1
  have t3 : Tendsto (fun k : ℕ => Real.log (Real.log (Real.log (k : ℝ)))) atTop atTop :=
    Real.tendsto_log_atTop.comp t2
  filter_upwards [t1.eventually_ge_atTop 3, t2.eventually_ge_atTop 3,
    t3.eventually_ge_atTop 2] with k hS1 hS2 hS3
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      norm_num at hS1
    · exact_mod_cast h0
  have hk2 : 2 ≤ k := by
    have hlog2k : Real.log 2 ≤ Real.log (k : ℝ) := by linarith [Real.log_two_lt_d9]
    have h2k : (2 : ℝ) ≤ (k : ℝ) := by
      have := (Real.log_le_log_iff (by norm_num : (0 : ℝ) < 2) hkpos).mp hlog2k
      exact this
    exact_mod_cast h2k
  have hk1 : 1 ≤ k := by omega
  have haA : (Nat.log 2 k : ℝ) ≤ Real.log (k : ℝ) / Real.log 2 := e5_log2_le k hk1
  have haB : Real.log (k : ℝ) ≤ (Nat.log 2 k : ℝ) + 1 := e5_log_le_log2_succ k hk1
  have ha1 : 1 ≤ Nat.log 2 k :=
    Nat.le_log_of_pow_le (b := 2) (x := 1) (y := k) (by norm_num) (by simpa using hk2)
  have ha2 : 2 ≤ Nat.log 2 k := by
    have h : (2 : ℝ) ≤ (Nat.log 2 k : ℝ) := by linarith
    exact_mod_cast h
  have hapos : (0 : ℝ) < (Nat.log 2 k : ℝ) := by exact_mod_cast (by omega : 0 < Nat.log 2 k)
  have hb1 : 1 ≤ Nat.log 2 (Nat.log 2 k) := by
    apply Nat.le_log_of_pow_le (b := 2) (x := 1) (y := Nat.log 2 k) (by norm_num)
    simpa using ha2
  have hbA : (Nat.log 2 (Nat.log 2 k) : ℝ)
      ≤ Real.log ((Nat.log 2 k : ℕ) : ℝ) / Real.log 2 := e5_log2_le _ ha1
  have hcA : (Nat.log 2 (Nat.log 2 (Nat.log 2 k)) : ℝ)
      ≤ Real.log ((Nat.log 2 (Nat.log 2 k) : ℕ) : ℝ) / Real.log 2 := e5_log2_le _ hb1
  have hlog_a_le : Real.log ((Nat.log 2 k : ℕ) : ℝ) ≤ Real.log (Real.log (k : ℝ)) + 1 := by
    have h1 : Real.log ((Nat.log 2 k : ℕ) : ℝ)
        ≤ Real.log (Real.log (k : ℝ) / Real.log 2) :=
      Real.log_le_log hapos haA
    rw [Real.log_div (ne_of_gt (by linarith : (0 : ℝ) < Real.log (k : ℝ)))
      (ne_of_gt hlog2pos)] at h1
    linarith
  have hlog_a_pos : (0 : ℝ) < Real.log ((Nat.log 2 k : ℕ) : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (by omega : 1 < Nat.log 2 k)
  have hlog_b_le : Real.log ((Nat.log 2 (Nat.log 2 k) : ℕ) : ℝ)
      ≤ Real.log (Real.log (Real.log (k : ℝ)) + 1) + 1 := by
    have h1 : Real.log ((Nat.log 2 (Nat.log 2 k) : ℕ) : ℝ)
        ≤ Real.log (Real.log ((Nat.log 2 k : ℕ) : ℝ) / Real.log 2) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < Nat.log 2 (Nat.log 2 k))) hbA
    rw [Real.log_div (ne_of_gt hlog_a_pos) (ne_of_gt hlog2pos)] at h1
    have h2 : Real.log (Real.log ((Nat.log 2 k : ℕ) : ℝ))
        ≤ Real.log (Real.log (Real.log (k : ℝ)) + 1) := by
      apply Real.log_le_log hlog_a_pos
      linarith
    linarith
  have hlogS2 : Real.log (Real.log (Real.log (k : ℝ)) + 1)
      ≤ Real.log (Real.log (Real.log (k : ℝ))) + 1 := by
    have hS2pos : (0 : ℝ) < Real.log (Real.log (k : ℝ)) := by linarith
    calc Real.log (Real.log (Real.log (k : ℝ)) + 1)
        ≤ Real.log (2 * Real.log (Real.log (k : ℝ))) := by
          apply Real.log_le_log (by linarith)
          linarith
      _ = Real.log 2 + Real.log (Real.log (Real.log (k : ℝ))) := by
          rw [Real.log_mul (by norm_num) (ne_of_gt hS2pos)]
      _ ≤ Real.log (Real.log (Real.log (k : ℝ))) + 1 := by
          linarith [Real.log_two_lt_d9]
  have hmain : (Nat.log 2 (Nat.log 2 (Nat.log 2 k)) : ℝ)
      ≤ (Real.log (Real.log (Real.log (k : ℝ))) + 2) / Real.log 2 := by
    calc (Nat.log 2 (Nat.log 2 (Nat.log 2 k)) : ℝ)
        ≤ Real.log ((Nat.log 2 (Nat.log 2 k) : ℕ) : ℝ) / Real.log 2 := hcA
      _ ≤ (Real.log (Real.log (Real.log (k : ℝ))) + 2) / Real.log 2 := by
          apply div_le_div_of_nonneg_right _ hlog2pos.le
          linarith
  have hfin : (Real.log (Real.log (Real.log (k : ℝ))) + 2) / Real.log 2
      ≤ 4 * Real.log (Real.log (Real.log (k : ℝ))) := by
    rw [div_le_iff₀ hlog2pos]
    have h1 : (2 : ℝ) * Real.log (Real.log (Real.log (k : ℝ)))
        ≤ 4 * Real.log (Real.log (Real.log (k : ℝ))) * Real.log 2 := by
      have h2 : (0 : ℝ) ≤ Real.log (Real.log (Real.log (k : ℝ))) := by linarith
      nlinarith [hS3, hlog2ge, h2]
    have h3 : Real.log (Real.log (Real.log (k : ℝ))) + 2
        ≤ 2 * Real.log (Real.log (Real.log (k : ℝ))) := by linarith
    linarith
  linarith [hmain, hfin]

