import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H2_R3_H1_R1

-- Credit: @NathanNT
open Finset

-- Bound every finite subsum. In the j-th dyadic interval we may use the
-- prefix count at j+1 and the reciprocal weight at the left endpoint.
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R3_H1_R1.H2 := by
  classical
  intro A b hcount hb
  let f := A.indicator (fun n : ℕ => (n : ℝ)⁻¹)
  let d := fun j : ℕ => (b (j+1) : ℝ) / 2 ^ (j+1)
  have hd : Summable d := (summable_nat_add_iff 1).mpr hb
  refine summable_of_sum_le (c := 2 * ∑' j, d j) ?_ ?_
  · intro n
    by_cases h : n ∈ A
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  intro U
  let S := U.filter fun n => n ∈ A ∧ n ≠ 0
  let J := S.image (Nat.log 2)
  let F := fun j => S.filter fun n => Nat.log 2 n = j
  have grp : ∑ j ∈ J, ∑ n ∈ F j, f n = ∑ n ∈ U, f n := by
    have hm : ∀ n ∈ S, Nat.log 2 n ∈ J := fun _ h => mem_image_of_mem _ h
    refine (sum_fiberwise_of_maps_to hm f).trans (sum_subset (filter_subset _ _) ?_)
    intro n hn h
    by_cases ha : n ∈ A
    · have h0 : n = 0 := by
        by_contra hn0
        exact h (mem_filter.mpr ⟨hn,ha,hn0⟩)
      rw [show f n = (n : ℝ)⁻¹ from Set.indicator_of_mem ha _, h0]
      simp
    · exact Set.indicator_of_notMem ha _
  have bound (j : ℕ) : ∑ n ∈ F j, f n ≤ 2 * d j := by
    have hm {n} (hn : n ∈ F j) : n ∈ A ∧ 2 ^ j ≤ n ∧ n < 2 ^ (j + 1) := by
      obtain ⟨h, rfl⟩ := mem_filter.mp hn
      obtain ⟨ha,h0⟩ := (mem_filter.mp h).2
      exact ⟨ha, Nat.pow_log_le_self _ h0, Nat.lt_pow_succ_log_self (by decide) _⟩
    have hcard : (F j).card ≤ b (j+1) := by
      refine hcount (j+1) (F j) ?_ (fun _ hn => (hm hn).1)
      intro n hn
      obtain ⟨_, hl, hu⟩ := hm hn
      exact mem_Icc.mpr ⟨(one_le_pow₀ (by decide : 1 ≤ (2 : ℕ))).trans hl, hu.le⟩
    have term : ∀ n ∈ F j, f n ≤ ((2 : ℝ) ^ j)⁻¹ := by
      intro n hn
      rw [show f n = (n : ℝ)⁻¹ from Set.indicator_of_mem (hm hn).1 _]
      exact inv_anti₀ (by positivity) (by exact_mod_cast (hm hn).2.1)
    calc
      _ ≤ ∑ _n ∈ F j, ((2 : ℝ) ^ j)⁻¹ := sum_le_sum term
      _ = ((F j).card : ℝ) * ((2 : ℝ) ^ j)⁻¹ := by simp
      _ ≤ (b (j+1) : ℝ) * ((2 : ℝ) ^ j)⁻¹ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 2 * d j := by unfold d; rw [pow_succ]; field_simp
  change ∑ n ∈ U, f n ≤ _
  rw [← grp]
  refine (sum_le_sum (fun j _ => bound j)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hd.sum_le_tsum J (fun j _ => by unfold d; positivity))
    (by norm_num)
