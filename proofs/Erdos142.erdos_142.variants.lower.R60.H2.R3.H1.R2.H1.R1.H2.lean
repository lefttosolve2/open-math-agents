import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H2_R3_H1_R2_H1_R1

-- Credit: @NathanNT
open Finset Real

-- Compare the sum at the right endpoints of unit intervals to the
-- integral of the decreasing function x ↦ x^(-(1+d)).
private theorem power_tail (J : Finset ℕ) {d t : ℝ} (hd : 0 < d) (ht : 0 < t)
    (hj : ∀ j ∈ J, t / 2 ≤ (j : ℝ)) :
    ∑ j ∈ J, ((j : ℝ) + 1) ^ (-(1 + d)) ≤ (2 ^ d / t ^ d) / d := by
  let m := ⌈t / 2⌉₊
  let b := m + J.sup id + 1
  have hm : t / 2 ≤ (m : ℝ) := Nat.le_ceil _
  have hm0 : 0 < (m : ℝ) := lt_of_lt_of_le (by positivity) hm
  have hmb : m ≤ b := by unfold b; omega
  have hmb' : (m : ℝ) ≤ b := by exact_mod_cast hmb
  have hsub : J ⊆ Ico m b := by
    intro j h
    have hu : j ≤ J.sup id := le_sup (f := id) h
    exact mem_Ico.mpr ⟨Nat.ceil_le.mpr (hj j h), by unfold b; omega⟩
  let f := fun x : ℝ => x ^ (-(1 + d))
  have hanti : AntitoneOn f (Set.Icc (m : ℝ) b) :=
    fun _ hx _ _ hxy => Real.rpow_le_rpow_of_nonpos (hm0.trans_le hx.1) hxy (by linarith)
  have hz : (0 : ℝ) ∉ Set.uIcc (m : ℝ) b := by
    rw [Set.uIcc_of_le hmb']
    exact fun h => hm0.not_ge h.1
  have hpow : (m : ℝ) ^ (-d) ≤ 2 ^ d / t ^ d := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < t / 2) hm (by linarith : -d ≤ 0)).trans_eq ?_
    rw [Real.rpow_neg (by positivity), Real.div_rpow ht.le (by norm_num), inv_div]
  calc
    _ ≤ ∑ j ∈ Ico m b, ((j : ℝ) + 1) ^ (-(1 + d)) :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ ∫ x in (m : ℝ)..(b : ℝ), x ^ (-(1 + d)) := by
      simpa only [f, Nat.cast_add, Nat.cast_one] using hanti.sum_le_integral_Ico hmb
    _ = ((m : ℝ) ^ (-d) - (b : ℝ) ^ (-d)) / d := by
      rw [integral_rpow (Or.inr ⟨by linarith, hz⟩), show -(1 + d) + 1 = -d by ring]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right ((sub_le_self _ (by positivity)).trans hpow) hd.le

-- A dyadic interval beginning at 2^j costs at most C/(j+1)^(1+d).
-- For a term with log n ≥ t ≥ 1 we have j ≥ 1 and t ≤ j+1 ≤ 2j.
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R3_H1_R2_H1_R1.H2 := by
  intro d C hd hC
  refine ⟨C * 2 ^ d / d, by positivity, ?_⟩
  intro A hA t ht
  let S := A.filter fun n : ℕ => t ≤ log (n : ℝ)
  let J := S.image (Nat.log 2)
  let F := fun j => S.filter fun n => Nat.log 2 n = j
  let f := fun n : ℕ => (n : ℝ)⁻¹
  have hm : ∀ n ∈ S, Nat.log 2 n ∈ J := fun _ h => mem_image_of_mem _ h
  have grp : ∑ j ∈ J, ∑ n ∈ F j, f n = ∑ n ∈ S, f n := sum_fiberwise_of_maps_to hm f
  have ht0 := zero_lt_one.trans_le ht
  have info {j n} (hn : n ∈ F j) :
      n ∈ A ∧ 2 ^ j ≤ n ∧ n < 2 ^ (j+1) ∧ t / 2 ≤ (j : ℝ) := by
    obtain ⟨hs,hj⟩ := mem_filter.mp hn
    obtain ⟨ha,hlog⟩ := mem_filter.mp hs
    have hn0 : n ≠ 0 := by intro h; simp [h] at hlog; linarith
    have hn1 : n ≠ 1 := by intro h; simp [h] at hlog; linarith
    have h2 : 2 ≤ n := by omega
    have hj0 : 1 ≤ (j : ℝ) := by
      rw [← hj]
      exact_mod_cast (show 1 ≤ Nat.log 2 n from Nat.log_pos (by decide) h2)
    have hu : n < 2 ^ (j+1) := by rw [← hj]; exact Nat.lt_pow_succ_log_self (by decide) n
    refine ⟨ha, by rw [← hj]; exact Nat.pow_log_le_self _ hn0, hu, ?_⟩
    have he := hlog.trans (Real.log_le_log (by positivity)
      (show (n : ℝ) ≤ 2 ^ (j+1) by exact_mod_cast hu.le))
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at he
    have h1 := he.trans (mul_le_of_le_one_right (by positivity)
      ((Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)))
    linarith
  have hj : ∀ j ∈ J, t / 2 ≤ (j : ℝ) := by
    intro j hj
    obtain ⟨n,hn,he⟩ := mem_image.mp hj
    exact (info (show n ∈ F j from mem_filter.mpr ⟨hn,he⟩)).2.2.2
  have bound (j : ℕ) : ∑ n ∈ F j, f n ≤ C * ((j : ℝ) + 1) ^ (-(1+d)) := by
    have sub : F j ⊆ A.filter (fun n => 2 ^ j ≤ n ∧ n < 2 ^ (j+1)) := by
      intro n hn
      obtain ⟨ha,hl,hu,_⟩ := info hn
      exact mem_filter.mpr ⟨ha,hl,hu⟩
    have hcard := (Nat.cast_le (α := ℝ) |>.mpr (card_le_card sub)).trans (hA j)
    calc
      _ ≤ ∑ _n ∈ F j, ((2 : ℝ) ^ j)⁻¹ :=
        sum_le_sum fun n hn => inv_anti₀ (by positivity) (by exact_mod_cast (info hn).2.1)
      _ = ((F j).card : ℝ) * ((2 : ℝ) ^ j)⁻¹ := by simp
      _ ≤ C * 2 ^ j / ((j : ℝ) + 1) ^ (1+d) * ((2 : ℝ) ^ j)⁻¹ :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by rw [Real.rpow_neg (by positivity)]; field_simp
  change ∑ n ∈ S, f n ≤ _
  rw [← grp]
  refine (sum_le_sum (fun j _ => bound j)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (power_tail J hd ht0 hj) hC.le).trans_eq ?_
  ring
