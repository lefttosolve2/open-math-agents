import OMAReductions.R_Erdos32_erdos_32_R2

-- Step Erdos32.erdos_32.R2.H1: hypothesis H1 of reduction Erdos32.erdos_32.R2
-- Credit: @xor2k

open Filter Asymptotics
open scoped Classical

theorem OMA.solution : OMA.R_Erdos32_erdos_32_R2.H1 := by
  intro B hBsub hBo
  rw [isLittleO_iff] at hBo ⊢
  intro c hc
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc' : 0 < c * (Real.log 2) ^ 2 := by positivity
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hBo hc')
  refine eventually_atTop.mpr ⟨max (2 ^ max K 1) 2, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hNKpow : 2 ^ max K 1 ≤ N := (le_max_left _ _).trans hN
  set k := Nat.log 2 N with hk_def
  have hkK : K ≤ k := (le_max_left K 1).trans (Nat.le_log_of_pow_le (by decide : 1 < 2) hNKpow)
  have hsub : (Finset.Icc 1 N).filter (· ∈ (({0} : Set ℕ) ∪ ⋃ m : ℕ, (B m : Set ℕ))) ⊆
      (Finset.range (k + 1)).biUnion B := by
    intro n hn
    obtain ⟨hnIcc, hnMem⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hnIcc
    rcases hnMem with hn0 | hnU
    · simp only [Set.mem_singleton_iff] at hn0
      omega
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hnU
      have hmIco := hBsub m hm
      have h2m : 2 ^ m ≤ n := (Finset.mem_Ico.mp hmIco).1
      have hmk : m ≤ k := Nat.le_log_of_pow_le (by decide : 1 < 2) (h2m.trans hnN)
      exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (by omega), hm⟩
  have hcard : ((Finset.Icc 1 N).filter (· ∈ (({0} : Set ℕ) ∪ ⋃ m : ℕ, (B m : Set ℕ)))).card ≤
      ∑ j ∈ Finset.range (k + 1), (B j).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hcardR : (((Finset.Icc 1 N).filter (· ∈ (({0} : Set ℕ) ∪ ⋃ m : ℕ, (B m : Set ℕ)))).card : ℝ) ≤
      ((∑ j ∈ Finset.range (k + 1), (B j).card : ℕ) : ℝ) := by
    exact_mod_cast hcard
  have hKk := hK k hkK
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)] at hKk
  have h2kN : ((2 : ℝ) ^ k) ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have hklog_le : (k : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    calc (k : ℝ) * Real.log 2
        = Real.log ((2 : ℝ) ^ k) := (Real.log_pow 2 k).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) h2kN
  have hsq_le : ((k : ℝ) * Real.log 2) ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hklog_le 2
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  calc (((Finset.Icc 1 N).filter (· ∈ (({0} : Set ℕ) ∪ ⋃ m : ℕ, (B m : Set ℕ)))).card : ℝ)
      ≤ ((∑ j ∈ Finset.range (k + 1), (B j).card : ℕ) : ℝ) := hcardR
    _ ≤ c * (Real.log 2) ^ 2 * (k : ℝ) ^ 2 := hKk
    _ = c * ((k : ℝ) * Real.log 2) ^ 2 := by ring
    _ ≤ c * (Real.log (N : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hsq_le (le_of_lt hc)
