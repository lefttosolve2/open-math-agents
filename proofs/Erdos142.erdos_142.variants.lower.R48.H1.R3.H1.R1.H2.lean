import OMAReductions.R_Erdos142_erdos_142_variants_lower_R48_H1_R3_H1_R1

-- Credit: @NathanNT
open Finset Real Filter Topology

-- On block j the logarithm is at most 2^(j+1). A small positive
-- moment therefore preserves the geometric decay of reciprocal mass.
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R3_H1_R1.H2 := by
  intro q D hq hq1 hD
  have hc : ContinuousAt (fun s : ℝ => 2 ^ s * q) 0 :=
    (Real.continuousAt_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).mul continuousAt_const
  have he : ∀ᶠ s in 𝓝[>] (0 : ℝ), 2 ^ s * q < 1 :=
    (hc.tendsto.eventually (gt_mem_nhds (by simpa using hq1))).filter_mono
      nhdsWithin_le_nhds
  have hp : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  obtain ⟨s, hs, hsq⟩ := (hp.and he).exists
  let r : ℝ := 2 ^ s * q
  have hr : Summable (fun j : ℕ => r ^ j) :=
    summable_geometric_of_lt_one (by unfold r; positivity) hsq
  refine ⟨s, 2 ^ s * D * ∑' j : ℕ, r ^ j, hs, ?_⟩
  intro A hA
  let f := fun n : ℕ => log (n : ℝ) ^ s / n
  let S := A.filter (2 ≤ ·)
  let b := fun n => Nat.log 2 (Nat.log 2 n)
  let J := S.image b
  let F := fun j => S.filter fun n => b n = j
  let B := fun j : ℕ => A ∩ Ico (2 ^ (2 ^ j : ℕ)) (2 ^ (2 ^ (j + 1) : ℕ))
  have group : ∑ j ∈ J, ∑ n ∈ F j, f n = ∑ n ∈ A, f n := by
    have hm : ∀ n ∈ S, b n ∈ J := fun _ h => mem_image_of_mem _ h
    refine (sum_fiberwise_of_maps_to hm f).trans (sum_subset (filter_subset _ _) ?_)
    intro n hn h
    have hlt : n < 2 := lt_of_not_ge (fun t => h (mem_filter.mpr ⟨hn,t⟩))
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;>
      simp [f, Real.zero_rpow hs.ne']
  have bound (j : ℕ) : ∑ n ∈ F j, f n ≤ (2 : ℝ) ^ s * D * r ^ j := by
    have sub : F j ⊆ B j := by
      intro n hn
      obtain ⟨hm, hj⟩ := mem_filter.mp hn
      obtain ⟨ha, hn2⟩ := mem_filter.mp hm
      have hl := Nat.log_pos (by decide : 1 < 2) hn2
      refine mem_inter.mpr ⟨ha, mem_Ico.mpr ?_⟩
      rw [← hj]
      exact ⟨(Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.pow_log_le_self 2 hl.ne')).trans (Nat.pow_log_le_self 2 (by omega : n ≠ 0)),
        (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le
          (Nat.pow_le_pow_right (by decide)
            (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.log 2 n)))⟩
    let w := ((2 : ℝ) ^ s) ^ (j + 1)
    have term : ∀ n ∈ F j, f n ≤ w * (1 / (n : ℝ)) := by
      intro n hn
      have hn2 : 2 ≤ n := (mem_filter.mp (mem_filter.mp hn).1).2
      have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      have hu := (mem_Ico.mp (mem_inter.mp (sub hn)).2).2
      have hu' : (n : ℝ) ≤ 2 ^ (2 ^ (j+1) : ℕ) := by exact_mod_cast hu.le
      have hlog : log (n : ℝ) ≤ 2 ^ (j + 1) := by
        have h := Real.log_le_log (zero_lt_one.trans_le hn1) hu'
        rw [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat] at h
        exact h.trans (mul_le_of_le_one_right (by positivity)
          ((Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)))
      rw [mul_one_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      refine (Real.rpow_le_rpow (Real.log_nonneg hn1) hlog hs.le).trans_eq ?_
      rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
        Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ ∑ n ∈ F j, w * (1 / (n : ℝ)) := sum_le_sum term
      _ ≤ ∑ n ∈ B j, w * (1 / (n : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg sub fun n _ _ => by unfold w; positivity
      _ = w * ∑ n ∈ B j, (1 : ℝ) / n := (mul_sum _ _ _).symm
      _ ≤ w * (D * q ^ j) := mul_le_mul_of_nonneg_left (hA j) (by unfold w; positivity)
      _ = _ := by unfold w r; rw [pow_succ, mul_pow]; ring
  change ∑ n ∈ A, f n ≤ _
  rw [← group]
  refine (sum_le_sum (fun j _ => bound j)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    (hr.sum_le_tsum J (fun j _ => by unfold r; positivity)) (by positivity)
