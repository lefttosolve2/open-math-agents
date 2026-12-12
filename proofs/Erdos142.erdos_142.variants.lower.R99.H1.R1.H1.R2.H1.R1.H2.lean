import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H1_R1_H1_R2_H1_R1

-- Credit: @NathanNT
open Finset Real

-- Group the positive terms by floor(log₂ n). The block has at most
-- D 2^j/(j+1)^5 terms, and each weight costs at most ((j+1) log 2)^3 / 2^j.
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R1_H1_R2_H1_R1.H2 := by
  intro D hD A hA
  let f := fun n : ℕ => log (n : ℝ) ^ 3 / n
  let S := A.erase 0
  let J := S.image (Nat.log 2)
  let F := fun j => S.filter fun n => Nat.log 2 n = j
  have grp : ∑ j ∈ J, ∑ n ∈ F j, f n = ∑ n ∈ A, f n := by
    have hm : ∀ n ∈ S, Nat.log 2 n ∈ J := fun _ h => mem_image_of_mem _ h
    refine (sum_fiberwise_of_maps_to hm f).trans ?_
    by_cases hz : 0 ∈ A
    · simpa [S, f] using sum_erase_add _ f hz
    · simp [S, erase_eq_of_notMem hz]
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have bound (j : ℕ) :
      ∑ n ∈ F j, f n ≤ D * log 2 ^ 3 * (1 / ((j : ℝ) + 1) ^ 2) := by
    have sub : F j ⊆ A ∩ Ico (2 ^ j) (2 ^ (j + 1)) := by
      intro n hn
      obtain ⟨hnS, he⟩ := mem_filter.mp hn
      obtain ⟨hn0, hnA⟩ := mem_erase.mp hnS
      rw [← he]
      exact mem_inter.mpr ⟨hnA, mem_Ico.mpr
        ⟨Nat.pow_log_le_self _ hn0, Nat.lt_pow_succ_log_self (by decide) _⟩⟩
    have hcard := (Nat.cast_le (α := ℝ) |>.mpr (card_le_card sub)).trans (hA j)
    let w := (((j : ℝ) + 1) * log 2) ^ 3 / 2 ^ j
    have hw : 0 ≤ w := by unfold w; positivity
    have term : ∀ n ∈ F j, f n ≤ w := by
      intro n hn
      obtain ⟨hl, hu⟩ := mem_Ico.mp (mem_inter.mp (sub hn)).2
      have hl' : (2 : ℝ) ^ j ≤ n := by exact_mod_cast hl
      have hu' : (n : ℝ) < 2 ^ (j + 1) := by exact_mod_cast hu
      have hn1 : 1 ≤ (n : ℝ) := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hl'
      have hn0 := lt_of_lt_of_le zero_lt_one hn1
      have huLog := Real.log_le_log hn0 hu'.le
      rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at huLog
      exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (log_nonneg hn1) huLog 3)
        (by positivity) hl'
    calc
      _ ≤ ∑ _n ∈ F j, w := sum_le_sum term
      _ = ((F j).card : ℝ) * w := by simp
      _ ≤ D * (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ 5 * w :=
        mul_le_mul_of_nonneg_right hcard hw
      _ = _ := by
        dsimp [w]
        have hj : (j : ℝ) + 1 ≠ 0 := by positivity
        have h2 : (2 : ℝ) ^ j ≠ 0 := by positivity
        field_simp
  have hs : Summable (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1) ^ 2) := by
    have h := Real.summable_one_div_nat_pow.mpr (show 1 < (2 : ℕ) by decide)
    simpa using (summable_nat_add_iff 1).mpr h
  change ∑ n ∈ A, f n ≤ _
  rw [← grp]
  refine (sum_le_sum (fun j _ => bound j)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum J (fun j _ => by positivity)) (by positivity)
