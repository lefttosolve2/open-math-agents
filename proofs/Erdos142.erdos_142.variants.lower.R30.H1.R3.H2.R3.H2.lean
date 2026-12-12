import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H1_R3_H2_R3

/-! The logarithmic weight on an AP-free set is bounded shell by shell. -/

open Real Erdos142
open scoped BigOperators

private lemma shell_card {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨U, hU, _, rfl⟩
    exact (Finset.card_mono hU).trans_eq (Nat.card_Icc 1 N)
  · exact ⟨S, hS, hf, rfl⟩

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R3_H2_R3.H2 := by
  classical
  intro s hs k _ A hA
  let B := A.erase 0
  let J := B.sup (Nat.log 2) + 1
  refine ⟨J, ?_⟩
  have he : (∑ n ∈ B, log (n : ℝ) ^ s / (n : ℝ)) =
      ∑ n ∈ A, log (n : ℝ) ^ s / (n : ℝ) := by
    by_cases h : 0 ∈ A
    · simpa [B] using A.sum_erase_add (fun n : ℕ ↦ log (n : ℝ) ^ s / n) h
    · simp [B, Finset.erase_eq_of_notMem h]
  rw [← he]
  have hm : ∀ n ∈ B, Nat.log 2 n ∈ Finset.range J :=
    fun n hn ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hn))
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  apply Finset.sum_le_sum
  intro j _
  let S := B.filter (fun n ↦ Nat.log 2 n = j)
  have bounds {n} (hn : n ∈ S) : 1 ≤ n ∧ 2 ^ j ≤ n ∧ n < 2 ^ (j+1) := by
    obtain ⟨hb, hj⟩ := Finset.mem_filter.mp hn
    have hn0 := (Finset.mem_erase.mp hb).1
    rw [← hj]
    exact ⟨Nat.one_le_iff_ne_zero.mpr hn0, Nat.pow_log_le_self _ hn0,
      Nat.lt_pow_succ_log_self (by decide) n⟩
  have hc : S.card ≤ r k (2 ^ (j+1)) := shell_card
    (fun n hn ↦ Finset.mem_Icc.mpr ⟨(bounds hn).1, (bounds hn).2.2.le⟩)
    (fun T hT ↦ hA T (fun n hn ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp (hT hn)).1).2))
  calc
    ∑ n ∈ S, log (n : ℝ) ^ s / n ≤ ∑ _n ∈ S, ((j : ℝ)+1)^s / (2:ℝ)^j := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨h1, hlo, hhi⟩ := bounds hn
      have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast h1
      have hl : (2:ℝ)^j ≤ n := by exact_mod_cast hlo
      have hu : (n:ℝ) ≤ (2:ℝ)^(j+1) := by exact_mod_cast hhi.le
      have hlog := Real.log_le_log (by linarith : 0 < (n:ℝ)) hu
      rw [Real.log_pow, Nat.cast_add_one] at hlog
      have htwo : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
      have htop : Real.log n ≤ (j:ℝ)+1 := by
        nlinarith [mul_nonneg (show 0 ≤ (j:ℝ)+1 by positivity) (sub_nonneg.mpr htwo)]
      exact div_le_div₀ (by positivity) (Real.rpow_le_rpow (Real.log_nonneg hn1) htop hs.le)
        (by positivity) hl
    _ = (S.card : ℝ) * (((j : ℝ)+1)^s / (2:ℝ)^j) := by simp
    _ ≤ (r k (2^(j+1)) : ℝ) * (((j : ℝ)+1)^s / (2:ℝ)^j) := by
      gcongr
    _ = _ := by ring
