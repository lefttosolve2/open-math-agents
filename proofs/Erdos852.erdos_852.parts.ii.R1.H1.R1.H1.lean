import OMAReductions.R_Erdos852_erdos_852_parts_ii_R1_H1_R1

/-!
# Erdos852 step `parts.ii.R1.H1.R1.H1`: the dyadic run bound implies the real-variable one.

Assume `H * Nat.log 2 k <= C * k` whenever a distinct-gap run of length `H` starts below `2 ^ k`.
Given a real `x` and `n < x`, take `k = max (Nat.log 2 n + 1) (K + 2)`. Then `n < 2 ^ k`, so
`H <= C * k / Nat.log 2 k`. On the one hand `k` is at most `2 * log x / log 2`; on the other
`Nat.log 2 k >= log k / log 2 - 1` and `log k >= log(log x) - log(log(log x))`. Comparing
`k` with the boundary `Q = log x / log(log x)` splits the two regimes, and in both
`k / Nat.log 2 k <= 8 * Q`, which is all the conclusion needs.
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

theorem OMA.solution : OMA.R_Erdos852_erdos_852_parts_ii_R1_H1_R1.H1 := by
  rintro ⟨C, K, hC, hall⟩
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le1 : Real.log 2 ≤ 1 := le_of_lt (by linarith [Real.log_two_lt_d9])
  have hC0 : (0 : ℝ) ≤ (C : ℝ) := by positivity
  refine ⟨8 * (C : ℝ) + 1, by positivity, ?_⟩
  have t1 : Tendsto (fun x : ℝ => Real.log x) atTop atTop := Real.tendsto_log_atTop
  have t2 : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp t1
  filter_upwards [t1.eventually_ge_atTop ((K : ℝ) + 20), t2.eventually_ge_atTop 16]
    with x hu hv
  intro n hn H hrun
  have hu0 : (0 : ℝ) < Real.log x := by linarith
  have hv0 : (0 : ℝ) < Real.log (Real.log x) := by linarith
  -- the dyadic scale
  have hKk : K ≤ max (Nat.log 2 n + 1) (K + 2) := le_trans (by omega) (le_max_right _ _)
  have hk2 : 2 ≤ max (Nat.log 2 n + 1) (K + 2) :=
    le_trans (by omega) (le_max_right _ _)
  have ha1k : Nat.log 2 n + 1 ≤ max (Nat.log 2 n + 1) (K + 2) := le_max_left _ _
  have hnlt : n < 2 ^ max (Nat.log 2 n + 1) (K + 2) := by
    have h1 : n < 2 ^ (Nat.log 2 n + 1) := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
      simpa [Nat.succ_eq_add_one] using this
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) ha1k)
  have hL1 : 1 ≤ Nat.log 2 (max (Nat.log 2 n + 1) (K + 2)) :=
    Nat.le_log_of_pow_le (b := 2) (x := 1) (y := max (Nat.log 2 n + 1) (K + 2))
      (by norm_num) (by simpa using hk2)
  have hLpos : (0 : ℝ) < (Nat.log 2 (max (Nat.log 2 n + 1) (K + 2)) : ℝ) := by
    exact_mod_cast (by omega : 0 < Nat.log 2 (max (Nat.log 2 n + 1) (K + 2)))
  have hhyp := hall (max (Nat.log 2 n + 1) (K + 2)) hKk n hnlt H hrun
  have hcast : (H : ℝ) * (Nat.log 2 (max (Nat.log 2 n + 1) (K + 2)) : ℝ)
      ≤ (C : ℝ) * ((max (Nat.log 2 n + 1) (K + 2) : ℕ) : ℝ) := by
    exact_mod_cast hhyp
  have hHle : (H : ℝ) ≤ (C : ℝ)
      * (((max (Nat.log 2 n + 1) (K + 2) : ℕ) : ℝ)
        / (Nat.log 2 (max (Nat.log 2 n + 1) (K + 2)) : ℝ)) := by
    have heq : (C : ℝ) * (((max (Nat.log 2 n + 1) (K + 2) : ℕ) : ℝ)
        / (Nat.log 2 (max (Nat.log 2 n + 1) (K + 2)) : ℝ))
        = ((C : ℝ) * ((max (Nat.log 2 n + 1) (K + 2) : ℕ) : ℝ))
          / (Nat.log 2 (max (Nat.log 2 n + 1) (K + 2)) : ℝ) := by ring
    rw [heq]
    exact (le_div_iff₀ hLpos).mpr hcast
  -- upper bound for the dyadic scale
  have hka : (Nat.log 2 n : ℝ) ≤ Real.log x / Real.log 2 := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · have hz : Nat.log 2 n = 0 := by
        rw [h0]
        exact Nat.log_eq_zero_iff.mpr (Or.inl (by norm_num))
      rw [hz]
      simpa using div_nonneg hu0.le hlog2.le
    · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast h0
      have h1 : Real.log (n : ℝ) ≤ Real.log x := Real.log_le_log hnpos (le_of_lt hn)
      have h2 : (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := e5_log2_le n h0
      have h3 : Real.log (n : ℝ) / Real.log 2 ≤ Real.log x / Real.log 2 := by
        apply div_le_div_of_nonneg_right _ hlog2.le
        simpa using h1
      linarith
  have hbig : ((K : ℝ) + 3) ≤ Real.log x / Real.log 2 := by
    rw [le_div_iff₀ hlog2]
    nlinarith [hu, hlog2le1, (by positivity : (0 : ℝ) ≤ (K : ℝ))]
  have hk_le : ((max (Nat.log 2 n + 1) (K + 2) : ℕ) : ℝ)
      ≤ 2 * (Real.log x / Real.log 2) := by
    have hmax : ((max (Nat.log 2 n + 1) (K + 2) : ℕ) : ℝ)
        ≤ (Nat.log 2 n : ℝ) + 1 + ((K : ℝ) + 2) := by
      have h1 : max (Nat.log 2 n + 1) (K + 2) ≤ (Nat.log 2 n + 1) + (K + 2) :=
        Nat.max_le.mpr ⟨by omega, by omega⟩
      have h2 : ((max (Nat.log 2 n + 1) (K + 2) : ℕ) : ℝ)
          ≤ (((Nat.log 2 n + 1) + (K + 2) : ℕ) : ℝ) := by exact_mod_cast h1
      calc ((max (Nat.log 2 n + 1) (K + 2) : ℕ) : ℝ)
          ≤ (((Nat.log 2 n + 1) + (K + 2) : ℕ) : ℝ) := h2
        _ = (Nat.log 2 n : ℝ) + 1 + ((K : ℝ) + 2) := by push_cast; ring
    linarith
  -- lower bound for `Nat.log 2 k`
  have hL_low : Real.log (((max (Nat.log 2 n + 1) (K + 2) : ℕ) : ℝ)) / Real.log 2 - 1
      ≤ (Nat.log 2 (max (Nat.log 2 n + 1) (K + 2)) : ℝ) := by
    have hlt : (max (Nat.log 2 n + 1) (K + 2))
        < 2 ^ (Nat.log 2 (max (Nat.log 2 n + 1) (K + 2))).succ :=
      Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _
    have hcast2 : (((max (Nat.log 2 n + 1) (K + 2) : ℕ) : ℝ))
        < (2 : ℝ) ^ ((Nat.log 2 (max (Nat.log 2 n + 1) (K + 2))).succ) := by
      exact_mod_cast hlt
    have hlogk : Real.log (((max (Nat.log 2 n + 1) (K + 2) : ℕ) : ℝ))
        < (((Nat.log 2 (max (Nat.log 2 n + 1) (K + 2)) : ℕ).succ : ℕ) : ℝ) * Real.log 2 := by
      have hpos : (0 : ℝ) < (((max (Nat.log 2 n + 1) (K + 2) : ℕ) : ℝ)) := by
        exact_mod_cast (by omega : 0 < max (Nat.log 2 n + 1) (K + 2))
      have h := Real.log_lt_log hpos hcast2
      rwa [Real.log_pow] at h
    have hsucc : (((Nat.log 2 (max (Nat.log 2 n + 1) (K + 2)) : ℕ).succ : ℕ) : ℝ)
        = (Nat.log 2 (max (Nat.log 2 n + 1) (K + 2)) : ℝ) + 1 := by
      push_cast
      ring
    rw [hsucc] at hlogk
    rw [div_sub_one hlog2.ne']
    rw [div_le_iff₀ hlog2]
    nlinarith [hlogk]
  -- the logarithmic lower bound on `log k`
  have hlogv : Real.log (Real.log x / Real.log (Real.log x))
      = Real.log (Real.log x) - Real.log (Real.log (Real.log x)) := by
    rw [Real.log_div (ne_of_gt hu0) (ne_of_gt hv0)]
  have hlogv_le : Real.log (Real.log (Real.log x))
      ≤ Real.log (Real.log x) / 2 - Real.log 2 := by
    have h1 : Real.log (Real.log (Real.log x) / 4)
        ≤ Real.log (Real.log x) / 4 - 1 := by
      apply Real.log_le_sub_one_of_pos
      linarith
    rw [Real.log_div (ne_of_gt hv0) (by norm_num : (4 : ℝ) ≠ 0)] at h1
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    rw [h4] at h1
    nlinarith [h1, hv, hlog2le1]

  -- now the two regimes
  have hq0 : (0 : ℝ) ≤ Real.log x / Real.log (Real.log x) := div_nonneg hu0.le hv0.le
  have hquot_small : ((max (Nat.log 2 n + 1) (K + 2) : ℕ) : ℝ)
      / (Nat.log 2 (max (Nat.log 2 n + 1) (K + 2)) : ℝ)
      ≤ 8 * (Real.log x / Real.log (Real.log x)) := by
    by_cases hcase : ((max (Nat.log 2 n + 1) (K + 2) : ℕ) : ℝ)
        ≤ Real.log x / Real.log (Real.log x)
    · -- small scale: the quotient is at most `k` itself
      rw [div_le_iff₀ hLpos]
      have hL1' : (1 : ℝ) ≤ (Nat.log 2 (max (Nat.log 2 n + 1) (K + 2)) : ℝ) := by
        exact_mod_cast hL1
      have h1 : ((max (Nat.log 2 n + 1) (K + 2) : ℕ) : ℝ)
          ≤ (Real.log x / Real.log (Real.log x))
            * (Nat.log 2 (max (Nat.log 2 n + 1) (K + 2)) : ℝ) := by
        nlinarith [hcase, hq0, hL1']
      nlinarith [h1, hq0]
    · -- large scale: `log k` is comparable to `log(log x)`
      have hgt : Real.log x / Real.log (Real.log x)
          < ((max (Nat.log 2 n + 1) (K + 2) : ℕ) : ℝ) := not_le.mp hcase
      have hlogk_low : Real.log (Real.log x) - Real.log (Real.log (Real.log x))
          ≤ Real.log (((max (Nat.log 2 n + 1) (K + 2) : ℕ) : ℝ)) := by
        have h1 : Real.log (Real.log x / Real.log (Real.log x))
            < Real.log (((max (Nat.log 2 n + 1) (K + 2) : ℕ) : ℝ)) :=
          Real.log_lt_log (div_pos hu0 hv0) hgt
        linarith [hlogv]
      have hL_low2 : Real.log (Real.log x) / (4 * Real.log 2)
          ≤ (Nat.log 2 (max (Nat.log 2 n + 1) (K + 2)) : ℝ) := by
        have h1 : Real.log (Real.log x) - Real.log (Real.log (Real.log x))
            ≥ Real.log (Real.log x) / 2 := by linarith [hlogv_le]
        have hlog_k : Real.log (Real.log x) / 2
            ≤ Real.log (((max (Nat.log 2 n + 1) (K + 2) : ℕ) : ℝ)) := by
          linarith [hlogk_low, h1]
        have h2 : Real.log (Real.log x) / 2 / Real.log 2 - 1
            ≤ (Nat.log 2 (max (Nat.log 2 n + 1) (K + 2)) : ℝ) := by
          have h3 : Real.log (Real.log x) / 2 / Real.log 2
              ≤ Real.log (((max (Nat.log 2 n + 1) (K + 2) : ℕ) : ℝ)) / Real.log 2 :=
            div_le_div_of_nonneg_right hlog_k hlog2.le
          linarith [hL_low]
        have h4 : Real.log (Real.log x) / (4 * Real.log 2)
            ≤ Real.log (Real.log x) / 2 / Real.log 2 - 1 := by
          have he : Real.log (Real.log x) / 2 / Real.log 2
              = 2 * (Real.log (Real.log x) / (4 * Real.log 2)) := by ring
          rw [he]
          have hpos : (1 : ℝ) ≤ Real.log (Real.log x) / (4 * Real.log 2) := by
            rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * Real.log 2)]
            nlinarith [hv, hlog2le1]
          linarith
        linarith
      have hR : 8 * (Real.log x / Real.log (Real.log x))
          = 8 * Real.log x / Real.log (Real.log x) := by ring
      rw [hR, div_le_div_iff₀ hLpos hv0]
      have h1 : ((max (Nat.log 2 n + 1) (K + 2) : ℕ) : ℝ) * Real.log (Real.log x)
          ≤ 2 * Real.log x * Real.log (Real.log x) / Real.log 2 := by
        have h := mul_le_mul_of_nonneg_right hk_le hv0.le
        calc ((max (Nat.log 2 n + 1) (K + 2) : ℕ) : ℝ) * Real.log (Real.log x)
            ≤ (2 * (Real.log x / Real.log 2)) * Real.log (Real.log x) := h
          _ = 2 * Real.log x * Real.log (Real.log x) / Real.log 2 := by ring
      have h2' : 2 * Real.log x * Real.log (Real.log x) / Real.log 2
          ≤ 8 * Real.log x
            * (Nat.log 2 (max (Nat.log 2 n + 1) (K + 2)) : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hL_low2 (by positivity : (0 : ℝ) ≤ 8 * Real.log x)
        calc 2 * Real.log x * Real.log (Real.log x) / Real.log 2
            = 8 * Real.log x * (Real.log (Real.log x) / (4 * Real.log 2)) := by
              field_simp
              ring
          _ ≤ 8 * Real.log x
              * (Nat.log 2 (max (Nat.log 2 n + 1) (K + 2)) : ℝ) := h
      linarith [h1, h2']
  have hA : (C : ℝ) * (((max (Nat.log 2 n + 1) (K + 2) : ℕ) : ℝ)
      / (Nat.log 2 (max (Nat.log 2 n + 1) (K + 2)) : ℝ))
      ≤ (8 * (C : ℝ) + 1) * (Real.log x / Real.log (Real.log x)) := by
    have s1 := mul_le_mul_of_nonneg_left hquot_small hC0
    have s2 : (C : ℝ) * (8 * (Real.log x / Real.log (Real.log x)))
        ≤ (8 * (C : ℝ) + 1) * (Real.log x / Real.log (Real.log x)) := by
      nlinarith [hq0, hC0]
    calc (C : ℝ) * (((max (Nat.log 2 n + 1) (K + 2) : ℕ) : ℝ)
        / (Nat.log 2 (max (Nat.log 2 n + 1) (K + 2)) : ℝ))
        ≤ (C : ℝ) * (8 * (Real.log x / Real.log (Real.log x))) := s1
      _ ≤ (8 * (C : ℝ) + 1) * (Real.log x / Real.log (Real.log x)) := s2
  have hfinal : (8 * (C : ℝ) + 1) * (Real.log x / Real.log (Real.log x))
      = (8 * (C : ℝ) + 1) * Real.log x / Real.log (Real.log x) := by ring
  linarith [hHle, hA, hfinal]



