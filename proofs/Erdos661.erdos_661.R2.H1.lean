import OMAReductions.R_Erdos661_erdos_661_R2

-- Step Erdos661.erdos_661.R2.H1: hypothesis H1 of reduction Erdos661.erdos_661.R2
-- Credit: @xor2k

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos661_erdos_661_R2.H1 := by
  intro n hn
  dsimp only
  set k := Nat.log 2 n + 1 with hk_def
  have hpow_le : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn_lt : n < 2 ^ k := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hn_le : n ≤ 2 ^ k := le_of_lt hn_lt
  constructor
  · obtain ⟨P, hP⟩ := Infinite.exists_subset_card_eq ℝ² (2 * 2 ^ k)
    obtain ⟨A0, hA0P, hA0⟩ := Finset.exists_subset_card_eq (show 2 ^ k ≤ P.card by omega)
    have hB0 : (P \ A0).card = 2 ^ k := by
      rw [Finset.card_sdiff_of_subset hA0P]
      omega
    have hne : {m : ℕ | ∃ A B : Finset ℝ², A.card = 2 ^ k ∧ B.card = 2 ^ k ∧ Disjoint A B ∧
        (Erdos661.crossDistanceSet A B).card = m}.Nonempty :=
      ⟨_, A0, P \ A0, hA0, hB0, Finset.disjoint_sdiff, rfl⟩
    obtain ⟨A, B, hA, hB, hdisj, hcard⟩ := Nat.sInf_mem hne
    obtain ⟨A', hA'A, hA'⟩ := Finset.exists_subset_card_eq (show n ≤ A.card by omega)
    obtain ⟨B', hB'B, hB'⟩ := Finset.exists_subset_card_eq (show n ≤ B.card by omega)
    have hdisj' : Disjoint A' B' := hdisj.mono hA'A hB'B
    have hinf : Erdos661.minimalCrossDistances ℝ² n ≤ (Erdos661.crossDistanceSet A' B').card :=
      Nat.sInf_le ⟨A', B', hA', hB', hdisj', rfl⟩
    have hsub : Erdos661.crossDistanceSet A' B' ⊆ Erdos661.crossDistanceSet A B := by
      intro d hd
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
      exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hA'A hx, hB'B hy⟩, rfl⟩
    exact hinf.trans ((Finset.card_le_card hsub).trans (le_of_eq hcard))
  · have h2k_le : (2 ^ k : ℝ) ≤ 2 * (n : ℝ) := by
      have hnat : 2 ^ k ≤ 2 * n := by
        rw [hk_def, pow_succ']
        exact Nat.mul_le_mul_left 2 hpow_le
      exact_mod_cast hnat
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hlog2_lt : Real.log 2 < 1 := by
      have h2e : (2 : ℝ) < Real.exp 1 := by
        have := Real.exp_one_gt_d9
        linarith
      calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h2e
        _ = 1 := Real.log_exp 1
    have hlog_le_k : Real.log (n : ℝ) ≤ (k : ℝ) := by
      have hn_lt_r : (n : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast hn_lt
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      calc Real.log (n : ℝ)
          ≤ Real.log ((2 : ℝ) ^ k) := le_of_lt (Real.log_lt_log hn_pos hn_lt_r)
        _ = (k : ℝ) * Real.log 2 := by rw [Real.log_pow]
        _ ≤ (k : ℝ) * 1 := mul_le_mul_of_nonneg_left (le_of_lt hlog2_lt) (le_of_lt hk_pos)
        _ = (k : ℝ) := mul_one _
    have hsqrt_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
    have hsqrt_le : Real.sqrt (Real.log (n : ℝ)) ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt hlog_le_k
    have hsqrt_k_pos : 0 < Real.sqrt (k : ℝ) := lt_of_lt_of_le hsqrt_pos hsqrt_le
    calc (2 ^ k : ℝ) / Real.sqrt (k : ℝ)
        ≤ (2 * (n : ℝ)) / Real.sqrt (k : ℝ) :=
          div_le_div_of_nonneg_right h2k_le (le_of_lt hsqrt_k_pos)
      _ ≤ (2 * (n : ℝ)) / Real.sqrt (Real.log (n : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) hsqrt_pos hsqrt_le
