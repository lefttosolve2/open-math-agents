import OMAReductions.R_Erdos365_erdos_365_parts_ii_R1

-- Credit: @Oceanswave
/-! Monotone dyadic-scale, `Set.ncard`-to-`Finset.card`, and log bridge
(`Erdos365.erdos_365.parts.ii.R1.H1`). -/

open Filter
open scoped Classical

private lemma ncard_eq_filter_card (x : ℕ) :
    ({n : ℕ | 0 < n ∧ n ≤ x ∧ Nat.Powerful n ∧ Nat.Powerful (n + 1)} : Set ℕ).ncard =
    ((Finset.Icc 1 x).filter (fun n => Nat.Powerful n ∧ Nat.Powerful (n + 1))).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨by omega, h2⟩, h3, h4⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨by omega, h2, h3, h4⟩

theorem OMA.solution : OMA.R_Erdos365_erdos_365_parts_ii_R1.H1 := by
  rintro ⟨k, M, hdyadic⟩
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(2 / Real.log 2) ^ k, by positivity, k, ?_⟩
  filter_upwards [eventually_ge_atTop (max (2 ^ M) 4)] with x hx
  have hxM : 2 ^ M ≤ x := (le_max_left _ _).trans hx
  have hx4 : 4 ≤ x := (le_max_right _ _).trans hx
  set m : ℕ := Nat.log 2 x
  have hmM : M ≤ m := Nat.le_log_of_pow_le (by norm_num) hxM
  have hm2 : 2 ≤ m := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 2 ≤ x)
  have h2m_le : 2 ^ m ≤ x := Nat.pow_log_le_self 2 (by omega)
  have hx_le : x ≤ 2 ^ (m + 1) := (Nat.lt_pow_succ_log_self (by norm_num) x).le
  have hmono :
      ((Finset.Icc 1 x).filter (fun n => Nat.Powerful n ∧ Nat.Powerful (n + 1))).card ≤
      ((Finset.Icc 1 (2 ^ (m + 1))).filter (fun n => Nat.Powerful n ∧ Nat.Powerful (n + 1))).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hx_le))
  have hbound_nat :
      ((Finset.Icc 1 x).filter (fun n => Nat.Powerful n ∧ Nat.Powerful (n + 1))).card ≤
      (2 * m) ^ k := by
    have h1 := hdyadic (m + 1) (by omega)
    have h2 : (m + 1) ^ k ≤ (2 * m) ^ k := Nat.pow_le_pow_left (by omega) k
    exact hmono.trans (h1.trans h2)
  have h2m_r : ((2 ^ m : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast h2m_le
  have h2m_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  have hlog_le : (m : ℝ) * Real.log 2 ≤ Real.log (x : ℝ) := by
    calc (m : ℝ) * Real.log 2
        = Real.log ((2 : ℝ) ^ m) := by rw [Real.log_pow]
      _ = Real.log ((2 ^ m : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ Real.log (x : ℝ) := Real.log_le_log h2m_pos h2m_r
  rw [ncard_eq_filter_card]
  have hbound_r : (((Finset.Icc 1 x).filter (fun n => Nat.Powerful n ∧ Nat.Powerful (n + 1))).card : ℝ) ≤
      (2 * (m : ℝ)) ^ k := by exact_mod_cast hbound_nat
  calc (((Finset.Icc 1 x).filter (fun n => Nat.Powerful n ∧ Nat.Powerful (n + 1))).card : ℝ)
      ≤ (2 * (m : ℝ)) ^ k := hbound_r
    _ = ((2 / Real.log 2) * ((m : ℝ) * Real.log 2)) ^ k := by
        congr 1
        field_simp
    _ = (2 / Real.log 2) ^ k * ((m : ℝ) * Real.log 2) ^ k := mul_pow _ _ _
    _ ≤ (2 / Real.log 2) ^ k * (Real.log (x : ℝ)) ^ k := by
        gcongr
