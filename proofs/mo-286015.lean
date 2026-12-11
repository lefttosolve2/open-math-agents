import OMAStatements.S_mo_286015

open OMA.S_mo_286015
open Set MeasureTheory Filter
open scoped FourierTransform Topology ENNReal

namespace OMA.P_mo_286015

noncomputable def ψ (n : ℕ) (t : ℝ) : ℝ :=
  if 2 ≤ n then
    max 0 (min ((t - (1 / 2 : ℝ) ^ (n + 1)) / (1 / 2 : ℝ) ^ (n + 1))
               (((1 / 2 : ℝ) ^ (n - 1) - t) / (1 / 2 : ℝ) ^ n))
  else 0

lemma continuous_ψ (n : ℕ) : Continuous (ψ n) := by
  unfold ψ
  split_ifs
  · fun_prop
  · exact continuous_const

lemma ψ_nonneg (n : ℕ) (t : ℝ) : 0 ≤ ψ n t := by
  unfold ψ
  split_ifs
  · exact le_max_left _ _
  · rfl

lemma ψ_le_one (n : ℕ) (t : ℝ) : ψ n t ≤ 1 := by
  unfold ψ
  split_ifs with hn
  · refine max_le (by norm_num) ?_
    have hpos1 : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    have hpos2 : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    have hrel1 : (1 / 2 : ℝ) ^ n = 2 * (1 / 2 : ℝ) ^ (n + 1) := by
      rw [pow_succ]; ring
    have hrel2 : (1 / 2 : ℝ) ^ (n - 1) = 4 * (1 / 2 : ℝ) ^ (n + 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      rw [pow_succ, pow_succ]; ring
    by_cases ht : t ≤ (1 / 2 : ℝ) ^ n
    · refine min_le_of_left_le ?_
      rw [div_le_one hpos1]
      linarith [hrel1]
    · refine min_le_of_right_le ?_
      rw [div_le_one hpos2]
      push Not at ht
      linarith [hrel1, hrel2]
  · norm_num

lemma ψ_eq_zero_of_le {n : ℕ} {t : ℝ} (ht : t ≤ (1 / 2 : ℝ) ^ (n + 1)) : ψ n t = 0 := by
  unfold ψ
  split_ifs with hn
  · have hpos1 : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    have h1 : (t - (1 / 2 : ℝ) ^ (n + 1)) / (1 / 2 : ℝ) ^ (n + 1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hpos1.le
    exact max_eq_left (min_le_of_left_le h1)
  · rfl

lemma ψ_eq_zero_of_ge {n : ℕ} {t : ℝ} (ht : (1 / 2 : ℝ) ^ (n - 1) ≤ t) : ψ n t = 0 := by
  unfold ψ
  split_ifs with hn
  · have hpos2 : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    have h2 : ((1 / 2 : ℝ) ^ (n - 1) - t) / (1 / 2 : ℝ) ^ n ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hpos2.le
    exact max_eq_left (min_le_of_right_le h2)
  · rfl

lemma ψ_eq_zero_of_nonpos {n : ℕ} {t : ℝ} (ht : t ≤ 0) : ψ n t = 0 :=
  ψ_eq_zero_of_le (ht.trans (by positivity))

lemma ψ_eq_zero_of_half_le {n : ℕ} {t : ℝ} (ht : (1 / 2 : ℝ) ≤ t) : ψ n t = 0 := by
  by_cases hn : 2 ≤ n
  · apply ψ_eq_zero_of_ge
    refine le_trans ?_ ht
    have hm : 1 ≤ n - 1 := by omega
    calc (1 / 2 : ℝ) ^ (n - 1) ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
      _ = 1 / 2 := by norm_num
  · simp [ψ, hn]

lemma ψ_ne_zero_bounds {n : ℕ} {t : ℝ} (h : ψ n t ≠ 0) :
    2 ≤ n ∧ (1 / 2 : ℝ) ^ (n + 1) < t ∧ t < (1 / 2 : ℝ) ^ (n - 1) := by
  have hn : 2 ≤ n := by
    by_contra hc
    exact h (by simp [ψ, hc])
  refine ⟨hn, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    exact h (ψ_eq_zero_of_le hc)
  · by_contra hc
    push Not at hc
    exact h (ψ_eq_zero_of_ge hc)

lemma ψ_partition_unit {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 4) :
    ∃ k : ℕ, 2 ≤ k ∧ (1 / 2 : ℝ) ^ (k + 1) < t ∧ t ≤ (1 / 2 : ℝ) ^ k ∧
      ψ k t + ψ (k + 1) t = 1 ∧ (∀ n, n ≠ k → n ≠ k + 1 → ψ n t = 0) := by
  have hex : ∃ m : ℕ, (1 / 2 : ℝ) ^ (m + 1) < t := by
    have htend : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds ht0)).exists
    exact ⟨m, hm.trans_le' (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ m))⟩
  classical
  let k := Nat.find hex
  have hk_lt : (1 / 2 : ℝ) ^ (k + 1) < t := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0, zero_add, pow_one] at hk_lt
    linarith
  have hk1 : k ≠ 1 := by
    intro h1
    rw [h1] at hk_lt
    norm_num at hk_lt
    linarith
  have hk2 : 2 ≤ k := by omega
  have hk_le : t ≤ (1 / 2 : ℝ) ^ k := by
    have hmin := Nat.find_min hex (show k - 1 < k by omega)
    push Not at hmin
    rwa [show k - 1 + 1 = k by omega] at hmin
  refine ⟨k, hk2, hk_lt, hk_le, ?_, ?_⟩
  · have hpos1 : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
    have hpos2 : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    have hpos3 : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 2) := by positivity
    have hrel_k : (1 / 2 : ℝ) ^ k = 2 * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
    have hrel_km : (1 / 2 : ℝ) ^ (k - 1) = 4 * (1 / 2 : ℝ) ^ (k + 1) := by
      have hk_eq : k + 1 = (k - 1) + 2 := by omega
      rw [hk_eq, pow_add]
      norm_num
      ring
    have hrel_kp : (1 / 2 : ℝ) ^ (k + 1) = 2 * (1 / 2 : ℝ) ^ (k + 2) := by rw [pow_succ]; ring
    have hψk : ψ k t = (t - (1 / 2 : ℝ) ^ (k + 1)) / (1 / 2 : ℝ) ^ (k + 1) := by
      unfold ψ
      rw [if_pos hk2]
      have hA_nonneg : 0 ≤ (t - (1 / 2 : ℝ) ^ (k + 1)) / (1 / 2 : ℝ) ^ (k + 1) :=
        div_nonneg (sub_nonneg.mpr hk_lt.le) hpos1.le
      have hA_le_B : (t - (1 / 2 : ℝ) ^ (k + 1)) / (1 / 2 : ℝ) ^ (k + 1) ≤
          ((1 / 2 : ℝ) ^ (k - 1) - t) / (1 / 2 : ℝ) ^ k := by
        rw [div_le_div_iff₀ hpos1 hpos2]
        nlinarith [hrel_k, hrel_km]
      rw [min_eq_left hA_le_B, max_eq_right hA_nonneg]
    have hψkp : ψ (k + 1) t = ((1 / 2 : ℝ) ^ k - t) / (1 / 2 : ℝ) ^ (k + 1) := by
      unfold ψ
      rw [if_pos (by omega : 2 ≤ k + 1)]
      simp only [Nat.add_sub_cancel]
      have hB_nonneg : 0 ≤ ((1 / 2 : ℝ) ^ k - t) / (1 / 2 : ℝ) ^ (k + 1) :=
        div_nonneg (sub_nonneg.mpr hk_le) hpos1.le
      have hB_le_A : ((1 / 2 : ℝ) ^ k - t) / (1 / 2 : ℝ) ^ (k + 1) ≤
          (t - (1 / 2 : ℝ) ^ (k + 2)) / (1 / 2 : ℝ) ^ (k + 2) := by
        rw [div_le_div_iff₀ hpos1 hpos3]
        nlinarith [hrel_k, hrel_kp]
      rw [min_eq_right hB_le_A, max_eq_right hB_nonneg]
    rw [hψk, hψkp, hrel_k]
    field_simp
    ring
  · intro n hn1 hn2
    rcases lt_trichotomy n k with hlt | rfl | hgt
    · apply ψ_eq_zero_of_le
      refine hk_le.trans ?_
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    · exact absurd rfl hn1
    · by_cases hn_ge : n ≥ k + 2
      · apply ψ_eq_zero_of_ge
        refine le_trans ?_ hk_lt.le
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      · omega

lemma ψ_sum_Ico_le_one (t : ℝ) (N : ℕ) : ∑ n ∈ Finset.Ico 2 N, ψ n t ≤ 1 := by
  by_cases ht0 : t ≤ 0
  · simp [Finset.sum_eq_zero fun n _ => ψ_eq_zero_of_nonpos ht0]
  push Not at ht0
  by_cases ht1 : t ≤ 1 / 4
  · obtain ⟨k, hk2, _, _, hsum, hzero⟩ := ψ_partition_unit ht0 ht1
    calc ∑ n ∈ Finset.Ico 2 N, ψ n t
        ≤ ∑ n ∈ Finset.Ico 2 (max N (k + 2)), ψ n t := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (le_max_left _ _)) ?_
          intro n _ _; exact ψ_nonneg n t
      _ = ψ k t + ψ (k + 1) t := by
          have hsub : ({k, k + 1} : Finset ℕ) ⊆ Finset.Ico 2 (max N (k + 2)) := by
            intro n hn
            simp only [Finset.mem_insert, Finset.mem_singleton] at hn
            rcases hn with rfl | rfl
            · exact Finset.mem_Ico.mpr ⟨hk2, lt_of_lt_of_le (by omega) (le_max_right _ _)⟩
            · exact Finset.mem_Ico.mpr ⟨by omega, lt_of_lt_of_le (by omega) (le_max_right _ _)⟩
          rw [← Finset.sum_subset hsub (fun n _ hn => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
            exact hzero n hn.1 hn.2), Finset.sum_pair (Nat.ne_of_lt (Nat.lt_succ_self k))]
      _ = 1 := hsum
  push Not at ht1
  by_cases h2 : 2 < N
  · calc ∑ n ∈ Finset.Ico 2 N, ψ n t
        = ψ 2 t := by
          refine Finset.sum_eq_single 2 (fun n hn_mem hn => ?_)
            (fun h => absurd (Finset.mem_Ico.mpr ⟨le_rfl, h2⟩) h)
          have hn2 : 2 ≤ n := (Finset.mem_Ico.mp hn_mem).1
          have hn3 : 3 ≤ n := by omega
          apply ψ_eq_zero_of_ge
          have : (1 / 2 : ℝ) ^ (n - 1) ≤ (1 / 2 : ℝ) ^ 2 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          linarith [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
      _ ≤ 1 := ψ_le_one 2 t
  · have hIco : Finset.Ico 2 N = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    simp [hIco]

lemma ψ_sum_Ico_eq_one {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 4)
    {N : ℕ} (hNt : (1 / 2 : ℝ) ^ (N - 1) ≤ t) :
    ∑ n ∈ Finset.Ico 2 N, ψ n t = 1 := by
  obtain ⟨k, hk2, hlt, hle, hsum, hzero⟩ := ψ_partition_unit ht0 ht1
  have hk_le_N : k + 1 ≤ N := by
    have hpow : (1 / 2 : ℝ) ^ (N - 1) ≤ (1 / 2 : ℝ) ^ k := hNt.trans hle
    have hle_exp : k ≤ N - 1 := by
      by_contra hgt; push Not at hgt
      have : (1 / 2 : ℝ) ^ k < (1 / 2 : ℝ) ^ (N - 1) :=
        pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hgt
      linarith
    omega
  by_cases hltN : k + 1 < N
  · have hsub : ({k, k + 1} : Finset ℕ) ⊆ Finset.Ico 2 N := by
      intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl | rfl
      · exact Finset.mem_Ico.mpr ⟨hk2, by omega⟩
      · exact Finset.mem_Ico.mpr ⟨by omega, hltN⟩
    rw [← Finset.sum_subset hsub (fun n _ hn => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact hzero n hn.1 hn.2), Finset.sum_pair (Nat.ne_of_lt (Nat.lt_succ_self k)), hsum]
  · have hkN : k + 1 = N := by omega
    have hψN : ψ (k + 1) t = 0 := by
      apply ψ_eq_zero_of_ge
      rw [Nat.add_sub_cancel, show k = N - 1 by omega]
      exact hNt
    rw [hψN, add_zero] at hsum
    rw [← hsum]
    refine Finset.sum_eq_single k (fun n _ hnk => ?_)
      (fun h => absurd (Finset.mem_Ico.mpr ⟨hk2, by omega⟩) h)
    by_cases hnk1 : n = k + 1
    · rw [hnk1, hψN]
    · exact hzero n hnk hnk1

noncomputable def blockTerm (n : ℕ) (x : ℝ) : ℝ :=
  if 2 ≤ n then
    (1 / (n : ℝ)) * ∑ j ∈ Finset.range n, ψ n (x - ((n * n + j : ℕ) : ℝ))
  else 0

noncomputable def fReal (x : ℝ) : ℝ :=
  ∑' n : ℕ, blockTerm n x

noncomputable def f (x : ℝ) : ℂ :=
  (fReal x : ℂ)

lemma block_index_unique {n₁ n₂ j₁ j₂ : ℕ} {x : ℝ}
    (hn₁ : 2 ≤ n₁) (hj₁ : j₁ < n₁) (hn₂ : 2 ≤ n₂) (hj₂ : j₂ < n₂)
    (h₁ : ψ n₁ (x - ((n₁ * n₁ + j₁ : ℕ) : ℝ)) ≠ 0)
    (h₂ : ψ n₂ (x - ((n₂ * n₂ + j₂ : ℕ) : ℝ)) ≠ 0) :
    n₁ = n₂ ∧ j₁ = j₂ := by
  have hb₁ := ψ_ne_zero_bounds h₁
  have hb₂ := ψ_ne_zero_bounds h₂
  have h01 : (0 : ℝ) < x - ((n₁ * n₁ + j₁ : ℕ) : ℝ) := lt_trans (by positivity) hb₁.2.1
  have h11 : x - ((n₁ * n₁ + j₁ : ℕ) : ℝ) < 1 / 2 := by
    refine hb₁.2.2.trans_le ?_
    have : (1 / 2 : ℝ) ^ (n₁ - 1) ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith [show (1 / 2 : ℝ) ^ 1 = 1 / 2 by norm_num]
  have h02 : (0 : ℝ) < x - ((n₂ * n₂ + j₂ : ℕ) : ℝ) := lt_trans (by positivity) hb₂.2.1
  have h12 : x - ((n₂ * n₂ + j₂ : ℕ) : ℝ) < 1 / 2 := by
    refine hb₂.2.2.trans_le ?_
    have : (1 / 2 : ℝ) ^ (n₂ - 1) ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith [show (1 / 2 : ℝ) ^ 1 = 1 / 2 by norm_num]
  have heq : n₁ * n₁ + j₁ = n₂ * n₂ + j₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : ((n₁ * n₁ + j₁ : ℕ) : ℝ) + 1 ≤ ((n₂ * n₂ + j₂ : ℕ) : ℝ) := by exact_mod_cast hlt
      linarith
    · have hle : ((n₂ * n₂ + j₂ : ℕ) : ℝ) + 1 ≤ ((n₁ * n₁ + j₁ : ℕ) : ℝ) := by exact_mod_cast hgt
      linarith
  have hn_eq : n₁ = n₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : n₁ * n₁ + j₁ < (n₁ + 1) * (n₁ + 1) := by nlinarith
      have : (n₁ + 1) * (n₁ + 1) ≤ n₂ * n₂ := Nat.mul_self_le_mul_self (by omega)
      omega
    · have : n₂ * n₂ + j₂ < (n₂ + 1) * (n₂ + 1) := by nlinarith
      have : (n₂ + 1) * (n₂ + 1) ≤ n₁ * n₁ := Nat.mul_self_le_mul_self (by omega)
      omega
  subst hn_eq
  exact ⟨rfl, by omega⟩

lemma blockTerm_nonneg (n : ℕ) (x : ℝ) : 0 ≤ blockTerm n x := by
  unfold blockTerm
  split_ifs
  · refine mul_nonneg (by positivity) ?_
    exact Finset.sum_nonneg fun j _ => ψ_nonneg n _
  · rfl

lemma blockTerm_eq_zero_of_lt {n : ℕ} {x : ℝ} (hx : x ≤ (n * n : ℝ)) : blockTerm n x = 0 := by
  unfold blockTerm
  split_ifs with hn
  · suffices h : ∑ j ∈ Finset.range n, ψ n (x - ((n * n + j : ℕ) : ℝ)) = 0 by
      rw [h, mul_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    apply ψ_eq_zero_of_nonpos
    have : (n * n : ℝ) ≤ ((n * n + j : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
    linarith
  · rfl

lemma blockTerm_eq_zero_of_ge {n : ℕ} {x : ℝ} (hx : ((n + 1) * (n + 1) : ℝ) ≤ x) :
    blockTerm n x = 0 := by
  unfold blockTerm
  split_ifs with hn
  · suffices h : ∑ j ∈ Finset.range n, ψ n (x - ((n * n + j : ℕ) : ℝ)) = 0 by
      rw [h, mul_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    apply ψ_eq_zero_of_half_le
    have hle : ((n * n + j : ℕ) : ℝ) + 1 ≤ ((n + 1) * (n + 1) : ℝ) := by
      exact_mod_cast (show n * n + j + 1 ≤ (n + 1) * (n + 1) by nlinarith)
    linarith
  · rfl

lemma blockTerm_unique {n₁ n₂ : ℕ} {x : ℝ}
    (h₁ : blockTerm n₁ x ≠ 0) (h₂ : blockTerm n₂ x ≠ 0) : n₁ = n₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : x < ((n₁ + 1) * (n₁ + 1) : ℝ) := by
      by_contra hc
      push Not at hc
      exact h₁ (blockTerm_eq_zero_of_ge hc)
    have h2 : ((n₂ * n₂ : ℕ) : ℝ) < x := by
      by_contra hc
      push Not at hc
      exact h₂ (blockTerm_eq_zero_of_lt (by simpa using hc))
    have hle : (n₁ + 1) * (n₁ + 1) ≤ n₂ * n₂ := Nat.mul_self_le_mul_self (by omega)
    have : ((n₁ + 1) * (n₁ + 1) : ℝ) ≤ ((n₂ * n₂ : ℕ) : ℝ) := by exact_mod_cast hle
    linarith
  · have h2 : x < ((n₂ + 1) * (n₂ + 1) : ℝ) := by
      by_contra hc
      push Not at hc
      exact h₂ (blockTerm_eq_zero_of_ge hc)
    have h1 : ((n₁ * n₁ : ℕ) : ℝ) < x := by
      by_contra hc
      push Not at hc
      exact h₁ (blockTerm_eq_zero_of_lt (by simpa using hc))
    have hle : (n₂ + 1) * (n₂ + 1) ≤ n₁ * n₁ := Nat.mul_self_le_mul_self (by omega)
    have : ((n₂ + 1) * (n₂ + 1) : ℝ) ≤ ((n₁ * n₁ : ℕ) : ℝ) := by exact_mod_cast hle
    linarith

lemma blockTerm_le_inv (n : ℕ) (x : ℝ) : blockTerm n x ≤ 1 / (n : ℝ) := by
  unfold blockTerm
  split_ifs with hn
  · by_cases hzero : ∀ j ∈ Finset.range n, ψ n (x - ((n * n + j : ℕ) : ℝ)) = 0
    · rw [Finset.sum_eq_zero hzero, mul_zero]
      positivity
    push Not at hzero
    obtain ⟨j₀, hj₀, hne⟩ := hzero
    rw [Finset.mem_range] at hj₀
    have hsum : ∑ j ∈ Finset.range n, ψ n (x - ((n * n + j : ℕ) : ℝ)) =
        ψ n (x - ((n * n + j₀ : ℕ) : ℝ)) := by
      refine Finset.sum_eq_single j₀ (fun j hj hjj => ?_) (fun h => absurd (Finset.mem_range.mpr hj₀) h)
      rw [Finset.mem_range] at hj
      by_contra hc
      have := (block_index_unique hn hj₀ hn hj hne hc).2
      exact hjj this.symm
    rw [hsum]
    calc (1 / (n : ℝ)) * ψ n (x - ((n * n + j₀ : ℕ) : ℝ))
        ≤ (1 / (n : ℝ)) * 1 := mul_le_mul_of_nonneg_left (ψ_le_one n _) (by positivity)
      _ = 1 / (n : ℝ) := mul_one _
  · by_cases hn0 : n = 0
    · simp [hn0]
    · positivity

lemma fReal_eq_sum_range (N : ℕ) {x : ℝ} (hx : x ≤ (N * N : ℝ)) :
    fReal x = ∑ n ∈ Finset.range N, blockTerm n x := by
  unfold fReal
  refine tsum_eq_sum fun n hn => ?_
  rw [Finset.mem_range, not_lt] at hn
  apply blockTerm_eq_zero_of_lt
  have hle : N * N ≤ n * n := Nat.mul_self_le_mul_self hn
  have : (N * N : ℝ) ≤ (n * n : ℝ) := by exact_mod_cast hle
  linarith

lemma continuous_blockTerm (n : ℕ) : Continuous (blockTerm n) := by
  unfold blockTerm
  split_ifs
  · refine continuous_const.mul (continuous_finsetSum _ fun j _ => ?_)
    exact (continuous_ψ n).comp (continuous_id.sub continuous_const)
  · exact continuous_const

lemma continuous_fReal : Continuous fReal := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨N, hN⟩ : ∃ N : ℕ, x < (N * N : ℝ) := by
    obtain ⟨N, hN⟩ := exists_nat_gt x
    refine ⟨N + 1, lt_of_lt_of_le hN ?_⟩
    exact_mod_cast (show N ≤ (N + 1) * (N + 1) by nlinarith)
  have hev : fReal =ᶠ[𝓝 x] fun y => ∑ n ∈ Finset.range N, blockTerm n y := by
    filter_upwards [Iio_mem_nhds hN] with y hy
    exact fReal_eq_sum_range N hy.le
  exact ContinuousAt.congr
    (continuous_finsetSum _ fun n _ => continuous_blockTerm n).continuousAt hev.symm

lemma continuous_f : Continuous f :=
  Complex.continuous_ofReal.comp continuous_fReal

lemma fReal_nonneg (x : ℝ) : 0 ≤ fReal x := by
  unfold fReal
  exact tsum_nonneg fun n => blockTerm_nonneg n x

lemma fReal_le_inv_of_ge {N : ℕ} (hN : 2 ≤ N) {x : ℝ}
    (hx : x ≤ 0 ∨ (N * N : ℝ) ≤ x) : fReal x ≤ 1 / (N : ℝ) := by
  by_cases hz : ∀ n, blockTerm n x = 0
  · simp [fReal, hz]
  push Not at hz
  obtain ⟨n, hn⟩ := hz
  have huniq : ∀ m, m ≠ n → blockTerm m x = 0 := by
    intro m hm
    by_contra hc
    exact hm (blockTerm_unique hc hn)
  have hfx : fReal x = blockTerm n x := by
    unfold fReal
    rw [tsum_eq_single n huniq]
  have hx_ge : (n * n : ℝ) < x := by
    by_contra hc
    push Not at hc
    exact hn (blockTerm_eq_zero_of_lt hc)
  rcases hx with hx0 | hxN
  · have : (n * n : ℝ) ≥ 0 := by positivity
    linarith
  · have hn_ge_N : N ≤ n := by
      by_contra hlt
      push Not at hlt
      have : (n + 1) * (n + 1) ≤ N * N := Nat.mul_self_le_mul_self (by omega)
      have : ((n + 1) * (n + 1) : ℝ) ≤ (N * N : ℝ) := by exact_mod_cast this
      exact hn (blockTerm_eq_zero_of_ge (by linarith))
    rw [hfx]
    refine (blockTerm_le_inv n x).trans ?_
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hn_ge_N)

lemma fReal_le_half (x : ℝ) : fReal x ≤ 1 / 2 := by
  by_cases hz : ∀ n, blockTerm n x = 0
  · simp [fReal, hz]
  push Not at hz
  obtain ⟨n, hn⟩ := hz
  have hn2 : 2 ≤ n := by
    by_contra hc
    exact hn (by simp [blockTerm, hc])
  have huniq : ∀ m, m ≠ n → blockTerm m x = 0 := by
    intro m hm
    by_contra hc
    exact hm (blockTerm_unique hc hn)
  rw [show fReal x = blockTerm n x by unfold fReal; exact tsum_eq_single n huniq]
  refine (blockTerm_le_inv n x).trans ?_
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn2)

lemma norm_f_le_one (x : ℝ) : ‖f x‖ ≤ 1 := by
  rw [f, Complex.norm_real, Real.norm_of_nonneg (fReal_nonneg x)]
  linarith [fReal_le_half x]

lemma tendsto_f_cocompact : Tendsto f (cocompact ℝ) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / ε)
  let M := max 2 N
  have hM2 : 2 ≤ M := le_max_left 2 N
  have hM_inv : 1 / (M : ℝ) < ε := by
    have hM_pos : (0 : ℝ) < M := by positivity
    have hN_le_M : (N : ℝ) ≤ M := by exact_mod_cast le_max_right 2 N
    have h1 : 1 / ε < M := lt_of_lt_of_le hN_gt hN_le_M
    rw [one_div, inv_lt_comm₀ hM_pos hε]
    simpa [one_div] using h1
  change {x : ℝ | dist (f x) 0 < ε} ∈ cocompact ℝ
  rw [Filter.mem_cocompact]
  refine ⟨Icc 0 (M * M : ℝ), isCompact_Icc, fun x hx => ?_⟩
  rw [Set.mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hx
  have hle : fReal x ≤ 1 / (M : ℝ) := fReal_le_inv_of_ge hM2 (hx.imp le_of_lt le_of_lt)
  rw [Set.mem_ofPred_eq, dist_zero_right, f, Complex.norm_real, Real.norm_of_nonneg (fReal_nonneg x)]
  exact hle.trans_lt hM_inv

lemma uniformContinuous_vmo {g : ℝ → ℂ} (hg : UniformContinuous g) : VMO g := by
  intro ε hε
  obtain ⟨δ₀, hδ₀, huc⟩ := Metric.uniformContinuous_iff.1 hg (ε / 2) (by positivity)
  refine ⟨δ₀ / 2, by positivity, fun x r hr0 hrδ => ⟨g x, ?_⟩⟩
  have hconst_int : IntegrableOn (fun _ : ℝ => ε / 2) (segment x r) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hg_int : IntegrableOn (fun t : ℝ => ‖g t - g x‖) (segment x r) :=
    (hg.continuous.sub continuous_const).norm.integrableOn_Icc
  have hle : (∫ t in segment x r, ‖g t - g x‖) ≤ ∫ _ in segment x r, (ε / 2 : ℝ) := by
    refine setIntegral_mono_on hg_int hconst_int measurableSet_Icc fun t ht => ?_
    have hdist : dist t x < δ₀ := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      rcases ht with ⟨h1, h2⟩
      constructor <;> linarith
    rw [← dist_eq_norm]
    exact (huc hdist).le
  have hvol : (volume (segment x r)).toReal = 2 * r := by
    rw [S_mo_286015.segment, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  calc ∫ t in segment x r, ‖g t - g x‖
      ≤ ∫ _ in segment x r, (ε / 2 : ℝ) := hle
    _ = (ε / 2) * (volume (segment x r)).toReal := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
    _ < ε * (volume (segment x r)).toReal := by
        rw [hvol]
        nlinarith

lemma blockTerm_integral_norm_le (n : ℕ) :
    ∫ x, ‖blockTerm n x‖ ≤ if 2 ≤ n then (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n - 1) else 0 := by
  split_ifs with hn
  · have hnn : ∀ x, ‖blockTerm n x‖ = blockTerm n x := fun x =>
      Real.norm_of_nonneg (blockTerm_nonneg n x)
    simp_rw [hnn]
    have hψ_supp : ∀ t, ψ n t ≤ (Icc ((1 / 2 : ℝ) ^ (n + 1)) ((1 / 2 : ℝ) ^ (n - 1))).indicator
        (fun _ => (1 : ℝ)) t := by
      intro t
      by_cases ht : t ∈ Icc ((1 / 2 : ℝ) ^ (n + 1)) ((1 / 2 : ℝ) ^ (n - 1))
      · rw [Set.indicator_of_mem ht]; exact ψ_le_one n t
      · rw [Set.indicator_of_notMem ht]
        rw [mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with hlt | hgt
        · exact (ψ_eq_zero_of_le hlt.le).le
        · exact (ψ_eq_zero_of_ge hgt.le).le
    have hψ_int : Integrable (ψ n) := by
      refine ((continuous_ψ n).integrable_of_hasCompactSupport ?_)
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1)) ?_
      intro t ht
      rw [Function.mem_support] at ht
      have hb := ψ_ne_zero_bounds ht
      refine ⟨(lt_trans (by positivity) hb.2.1).le, ?_⟩
      exact hb.2.2.le.trans (pow_le_one₀ (by norm_num) (by norm_num))
    have h_trans : ∀ j : ℕ, Integrable (fun x => ψ n (x - ((n * n + j : ℕ) : ℝ))) ∧
        ∫ x, ψ n (x - ((n * n + j : ℕ) : ℝ)) = ∫ t, ψ n t := fun j =>
      ⟨hψ_int.comp_sub_right _, integral_sub_right_eq_self (ψ n) ((n * n + j : ℕ) : ℝ)⟩
    have hbt_eq : (fun x => blockTerm n x) =
        fun x => (1 / (n : ℝ)) * ∑ j ∈ Finset.range n, ψ n (x - ((n * n + j : ℕ) : ℝ)) := by
      ext x; simp [blockTerm, hn]
    rw [hbt_eq, integral_const_mul, integral_finsetSum _ (fun j _ => (h_trans j).1)]
    simp_rw [fun j => (h_trans j).2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hnpos : (n : ℝ) ≠ 0 := by positivity
    rw [show (1 / (n : ℝ)) * ((n : ℝ) * ∫ t, ψ n t) = ∫ t, ψ n t by field_simp]
    have hint_ind : Integrable ((Icc ((1 / 2 : ℝ) ^ (n + 1)) ((1 / 2 : ℝ) ^ (n - 1))).indicator
        (fun _ => (1 : ℝ))) :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    calc ∫ t, ψ n t
        ≤ ∫ t, (Icc ((1 / 2 : ℝ) ^ (n + 1)) ((1 / 2 : ℝ) ^ (n - 1))).indicator
            (fun _ => (1 : ℝ)) t :=
          integral_mono hψ_int hint_ind hψ_supp
      _ = (volume (Icc ((1 / 2 : ℝ) ^ (n + 1)) ((1 / 2 : ℝ) ^ (n - 1)))).toReal := by
          rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
            Measure.real_def]
      _ = (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n - 1) := by
          have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ (n - 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hpow)]
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          simp only [Nat.add_sub_cancel]
          rw [pow_succ, pow_succ]; ring
  · have hbt : blockTerm n = 0 := by ext x; simp [blockTerm, hn]
    simp [hbt]

lemma blockTerm_integrable (n : ℕ) : Integrable (blockTerm n) := by
  by_cases hn : 2 ≤ n
  · refine (continuous_blockTerm n).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := (n * n : ℝ)) (b := ((n + 1) * (n + 1) : ℝ))) ?_
    intro x hx
    rw [Function.mem_support] at hx
    refine ⟨?_, ?_⟩
    · by_contra hc; push Not at hc; exact hx (blockTerm_eq_zero_of_lt hc.le)
    · by_contra hc; push Not at hc; exact hx (blockTerm_eq_zero_of_ge hc.le)
  · have hbt : blockTerm n = 0 := by ext x; simp [blockTerm, hn]
    rw [hbt]; exact integrable_zero _ _ _

lemma f_integrable_and_norm_le : Integrable f ∧ ∫ x, ‖f x‖ ≤ 1 := by
  let b : ℕ → ℝ := fun n => if 2 ≤ n then (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n - 1) else 0
  have hb_sum : Summable b := by
    have hgeom : Summable (fun n : ℕ => (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n - 1)) := by
      have h1 : Summable (fun n : ℕ => (3 / 4 : ℝ) * 2 * (1 / 2 : ℝ) ^ n) :=
        (summable_geometric_two).mul_left _
      refine h1.congr_atTop ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [Nat.add_sub_cancel, pow_succ]; ring
    exact hgeom.of_nonneg_of_le (fun n => by dsimp [b]; split_ifs <;> positivity)
      (fun n => by dsimp [b]; split_ifs <;> [rfl; positivity])
  have h_enorm_le : ∀ x, ‖fReal x‖ₑ ≤ ∑' n, ‖blockTerm n x‖ₑ := by
    intro x
    by_cases hz : ∀ n, blockTerm n x = 0
    · simp [fReal, hz]
    push Not at hz
    obtain ⟨n, hn⟩ := hz
    have huniq : ∀ m, m ≠ n → blockTerm m x = 0 := fun m hm => by
      by_contra hc; exact hm (blockTerm_unique hc hn)
    rw [show fReal x = blockTerm n x by unfold fReal; exact tsum_eq_single n huniq]
    exact ENNReal.le_tsum n
  have h_lint : ∫⁻ x, ‖fReal x‖ₑ ∂volume ≤ ENNReal.ofReal (3 / 4 : ℝ) := by
    calc ∫⁻ x, ‖fReal x‖ₑ ∂volume
        ≤ ∫⁻ x, ∑' n, ‖blockTerm n x‖ₑ ∂volume := lintegral_mono h_enorm_le
      _ = ∑' n, ∫⁻ x, ‖blockTerm n x‖ₑ ∂volume :=
          lintegral_tsum (fun n => (continuous_blockTerm n).aemeasurable.enorm)
      _ ≤ ∑' n, ENNReal.ofReal (b n) := by
          refine ENNReal.tsum_le_tsum fun n => ?_
          rw [← ofReal_integral_norm_eq_lintegral_enorm (blockTerm_integrable n)]
          exact ENNReal.ofReal_le_ofReal (blockTerm_integral_norm_le n)
      _ = ENNReal.ofReal (∑' n, b n) := (ENNReal.ofReal_tsum_of_nonneg
          (fun n => by dsimp [b]; split_ifs <;> positivity) hb_sum).symm
      _ ≤ ENNReal.ofReal (3 / 4 : ℝ) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hshift : (fun n : ℕ => b (n + 2)) = fun n : ℕ => (3 / 4 : ℝ) * (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
            ext n; simp [b, pow_succ]; ring
          have h_tsum_eq : ∑' n, b n = ∑' n, b (n + 2) := by
            have h01 := hb_sum.sum_add_tsum_nat_add 2
            have h0 : ∑ i ∈ Finset.range 2, b i = 0 := by
              simp [b, Finset.sum_range_succ]
            rw [h0, zero_add] at h01
            exact h01.symm
          rw [h_tsum_eq, hshift, tsum_mul_left, tsum_geometric_two]
          norm_num
  have hen : (fun x => ‖f x‖ₑ) = (fun x => ‖fReal x‖ₑ) := funext fun x => by
    rw [← enorm_norm (f x), f, Complex.norm_real, enorm_norm]
  have hf_int : Integrable f := by
    refine ⟨continuous_f.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, hen]
    exact h_lint.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hf_int, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1)]
  rw [ofReal_integral_norm_eq_lintegral_enorm hf_int]
  calc ∫⁻ x, ‖f x‖ₑ ∂volume = ∫⁻ x, ‖fReal x‖ₑ ∂volume := by rw [hen]
    _ ≤ ENNReal.ofReal (3 / 4 : ℝ) := h_lint
    _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (by norm_num)

lemma f_memLp_two (hf : Integrable f) : MemLp f 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm hf.1]
  refine hf.norm.mono' (hf.1.norm.pow 2) (Eventually.of_forall fun x => ?_)
  have h1 := norm_f_le_one x
  have h0 : 0 ≤ ‖f x‖ := norm_nonneg _
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith

lemma fReal_add_nat_sq {n j : ℕ} (hn : 2 ≤ n) (hj : j < n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    fReal (((n * n + j : ℕ) : ℝ) + t) = (1 / (n : ℝ)) * ψ n t := by
  let x := ((n * n + j : ℕ) : ℝ) + t
  by_cases hψ : ψ n t = 0
  · rw [hψ, mul_zero]
    have hzero : ∀ m : ℕ, blockTerm m x = 0 := by
      intro m
      by_contra hbt
      have hm2 : 2 ≤ m := by by_contra hc; exact hbt (by simp [blockTerm, hc])
      have hj_ex : ∃ j' ∈ Finset.range m, ψ m (x - ((m * m + j' : ℕ) : ℝ)) ≠ 0 := by
        by_contra hc; push Not at hc
        exact hbt (by rw [blockTerm, if_pos hm2, Finset.sum_eq_zero hc, mul_zero])
      obtain ⟨j', hj', hψ'⟩ := hj_ex
      rw [Finset.mem_range] at hj'
      have hb := ψ_ne_zero_bounds hψ'
      have hx0 : (0 : ℝ) < x - ((m * m + j' : ℕ) : ℝ) := lt_trans (by positivity) hb.2.1
      have hx1 : x - ((m * m + j' : ℕ) : ℝ) < 1 / 2 := by
        refine hb.2.2.trans_le ?_
        have : (1 / 2 : ℝ) ^ (m - 1) ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith [show (1 / 2 : ℝ) ^ 1 = 1 / 2 by norm_num]
      have heq : n * n + j = m * m + j' := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : ((n * n + j : ℕ) : ℝ) + 1 ≤ ((m * m + j' : ℕ) : ℝ) := by exact_mod_cast hlt
          linarith
        · have : ((m * m + j' : ℕ) : ℝ) + 1 ≤ ((n * n + j : ℕ) : ℝ) := by exact_mod_cast hgt
          linarith
      have hnm : n = m := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : n * n + j < (n + 1) * (n + 1) := by nlinarith
          have : (n + 1) * (n + 1) ≤ m * m := Nat.mul_self_le_mul_self (by omega)
          omega
        · have : m * m + j' < (m + 1) * (m + 1) := by nlinarith
          have : (m + 1) * (m + 1) ≤ n * n := Nat.mul_self_le_mul_self (by omega)
          omega
      subst hnm
      have hjj' : j = j' := by omega
      subst hjj'
      have : x - ((n * n + j : ℕ) : ℝ) = t := by dsimp [x]; ring
      rw [this] at hψ'
      exact hψ' hψ
    have hx_eq : ((n * n + j : ℕ) : ℝ) + t = x := rfl
    rw [hx_eq, fReal]
    simp [hzero]
  · have hbt_n : blockTerm n x = (1 / (n : ℝ)) * ψ n t := by
      unfold blockTerm
      rw [if_pos hn]
      congr 1
      have hxt : x - ((n * n + j : ℕ) : ℝ) = t := by dsimp [x]; ring
      rw [← hxt]
      refine Finset.sum_eq_single j (fun j' hj' hjj => ?_) (fun h => absurd (Finset.mem_range.mpr hj) h)
      rw [Finset.mem_range] at hj'
      by_contra hψ'
      have hψ1 : ψ n (x - ((n * n + j : ℕ) : ℝ)) ≠ 0 := by rwa [hxt]
      exact hjj ((block_index_unique hn hj hn hj' hψ1 hψ').2).symm
    have huniq : ∀ m, m ≠ n → blockTerm m x = 0 := by
      intro m hm
      by_contra hc
      have hbt_nz : blockTerm n x ≠ 0 := by
        rw [hbt_n]
        exact mul_ne_zero (by positivity) hψ
      exact hm (blockTerm_unique hc hbt_nz)
    unfold fReal
    rw [tsum_eq_single n huniq, hbt_n]

lemma f_add_int_support {x : ℝ} {N : ℕ} (hN2 : 2 ≤ N)
    (hNt : 0 < x - (Int.floor x : ℝ) → (1 / 2 : ℝ) ^ (N - 1) ≤ x - (Int.floor x : ℝ))
    {k : ℤ} (hf : f (x + (k : ℝ)) ≠ 0) :
    ∃ n ∈ Finset.Ico 2 N, ∃ j ∈ Finset.range n, k + Int.floor x = (n * n + j : ℤ) := by
  let m := Int.floor x
  let t := x - (m : ℝ)
  have ht0 : 0 ≤ t := sub_nonneg.mpr (Int.floor_le x)
  have ht1 : t < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)
  have hfkR : fReal (x + (k : ℝ)) ≠ 0 := fun h0 => hf (by simp [f, h0])
  have hbt_ex : ∃ n : ℕ, blockTerm n (x + (k : ℝ)) ≠ 0 := by
    by_contra hc; push Not at hc; exact hfkR (by simp [fReal, hc])
  obtain ⟨n, hn_bt⟩ := hbt_ex
  have hn2 : 2 ≤ n := by by_contra hc; exact hn_bt (by simp [blockTerm, hc])
  have hj_ex : ∃ j ∈ Finset.range n, ψ n (x + (k : ℝ) - ((n * n + j : ℕ) : ℝ)) ≠ 0 := by
    by_contra hc; push Not at hc
    exact hn_bt (by rw [blockTerm, if_pos hn2, Finset.sum_eq_zero hc, mul_zero])
  obtain ⟨j, hj, hψ⟩ := hj_ex
  rw [Finset.mem_range] at hj
  have hb := ψ_ne_zero_bounds hψ
  have hpos : (0 : ℝ) < x + (k : ℝ) - ((n * n + j : ℕ) : ℝ) := lt_trans (by positivity) hb.2.1
  have hlt1 : x + (k : ℝ) - ((n * n + j : ℕ) : ℝ) < 1 / 2 := by
    refine hb.2.2.trans_le ?_
    have : (1 / 2 : ℝ) ^ (n - 1) ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith [show (1 / 2 : ℝ) ^ 1 = 1 / 2 by norm_num]
  have hkm : k + m = (n * n + j : ℤ) := by
    by_contra hne
    have hx_eq : x + (k : ℝ) = ((k + m : ℤ) : ℝ) + t := by push_cast [m, t]; ring
    have hsub : ((k + m : ℤ) : ℝ) - ((n * n + j : ℕ) : ℝ) =
        ((k + m - (n * n + j : ℤ) : ℤ) : ℝ) := by push_cast; ring
    have h1 : (1 : ℝ) ≤ |((k + m : ℤ) : ℝ) - ((n * n + j : ℕ) : ℝ)| := by
      rw [hsub, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
    have hlt_abs : |((k + m : ℤ) : ℝ) - ((n * n + j : ℕ) : ℝ)| < 1 := by
      rw [abs_sub_lt_iff]; constructor <;> linarith
    linarith
  have ht_eq : x + (k : ℝ) - ((n * n + j : ℕ) : ℝ) = t := by
    have hx_eq : x + (k : ℝ) = ((k + m : ℤ) : ℝ) + t := by push_cast [m, t]; ring
    rw [hx_eq, hkm]; push_cast; ring
  rw [ht_eq] at hψ
  have htp : 0 < t := by rw [← ht_eq]; exact lt_trans (by positivity) hb.2.1
  have hnN : n < N := by
    by_contra hge; push Not at hge
    have hle1 : (1 / 2 : ℝ) ^ (n - 1) ≤ (1 / 2 : ℝ) ^ (N - 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact hψ (ψ_eq_zero_of_ge (hle1.trans (hNt htp)))
  exact ⟨n, Finset.mem_Ico.mpr ⟨hn2, hnN⟩, j, Finset.mem_range.mpr hj, hkm⟩

lemma exists_N_for_zak (x : ℝ) : ∃ N : ℕ, 2 ≤ N ∧
    (0 < x - (Int.floor x : ℝ) → (1 / 2 : ℝ) ^ (N - 1) ≤ x - (Int.floor x : ℝ)) := by
  let t := x - (Int.floor x : ℝ)
  by_cases htp : 0 < t
  · have htend : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨M, hM⟩ := (htend.eventually (gt_mem_nhds htp)).exists
    exact ⟨M + 2, by omega, fun _ => hM.le.trans' (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))⟩
  · exact ⟨2, le_rfl, fun h => absurd h htp⟩

lemma f_zak_eq_of_le (x y : ℝ) {N : ℕ} (hN2 : 2 ≤ N)
    (hNt : 0 < x - (Int.floor x : ℝ) → (1 / 2 : ℝ) ^ (N - 1) ≤ x - (Int.floor x : ℝ)) :
    Summable (fun k : ℤ => f (x + (k : ℝ)) * Complex.exp (- (2 * ↑Real.pi * ↑k * ↑y) * Complex.I)) ∧
    zak f (x, y) = ∑ n ∈ Finset.Ico 2 N, ∑ j ∈ Finset.range n,
      (((1 / (n : ℝ)) * ψ n (x - (Int.floor x : ℝ)) : ℝ) : ℂ) *
        Complex.exp (- (2 * ↑Real.pi * ↑((n * n + j : ℤ) - Int.floor x) * ↑y) * Complex.I) := by
  let m := Int.floor x
  let t := x - (m : ℝ)
  have ht0 : 0 ≤ t := sub_nonneg.mpr (Int.floor_le x)
  have ht1 : t < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)
  let S : Finset ℤ := (Finset.Ico 2 N).biUnion fun n =>
    (Finset.range n).image fun (j : ℕ) => ((n * n + j : ℕ) : ℤ) - m
  have hsupp : ∀ k : ℤ, k ∉ S → f (x + (k : ℝ)) = 0 := by
    intro k hkS
    by_contra hfk
    obtain ⟨n, hn, j, hj, hkm⟩ := f_add_int_support hN2 hNt hfk
    apply hkS
    rw [Finset.mem_biUnion]
    refine ⟨n, hn, Finset.mem_image.mpr ⟨j, hj, ?_⟩⟩
    push_cast at hkm ⊢
    omega
  have hfin_zero : ∀ k ∉ S, f (x + (k : ℝ)) *
      Complex.exp (- (2 * ↑Real.pi * ↑k * ↑y) * Complex.I) = 0 := fun k hk => by
    rw [hsupp k hk, zero_mul]
  refine ⟨summable_of_ne_finset_zero hfin_zero, ?_⟩
  unfold zak
  rw [tsum_eq_sum hfin_zero]
  have hdisj : (Finset.Ico 2 N : Set ℕ).PairwiseDisjoint fun n =>
      (Finset.range n).image fun (j : ℕ) => ((n * n + j : ℕ) : ℤ) - m := by
    intro n₁ _ n₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    rw [Finset.mem_image] at hk₁ hk₂
    obtain ⟨j₁, hj₁, rfl⟩ := hk₁
    obtain ⟨j₂, hj₂, heq⟩ := hk₂
    rw [Finset.mem_range] at hj₁ hj₂
    have heq' : n₁ * n₁ + j₁ = n₂ * n₂ + j₂ := by omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : n₁ * n₁ + j₁ < (n₁ + 1) * (n₁ + 1) := by nlinarith
      have : (n₁ + 1) * (n₁ + 1) ≤ n₂ * n₂ := Nat.mul_self_le_mul_self (by omega)
      omega
    · have : n₂ * n₂ + j₂ < (n₂ + 1) * (n₂ + 1) := by nlinarith
      have : (n₂ + 1) * (n₂ + 1) ≤ n₁ * n₁ := Nat.mul_self_le_mul_self (by omega)
      omega
  rw [Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn2 : 2 ≤ n := (Finset.mem_Ico.mp hn).1
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hxk : x + ((((n * n + j : ℕ) : ℤ) - m : ℤ) : ℝ) = ((n * n + j : ℕ) : ℝ) + t := by
      push_cast [m, t]; ring
    rw [hxk, f, fReal_add_nat_sq hn2 hj ht0 ht1]
    push_cast; rfl
  · intro j₁ _ j₂ _ heq
    dsimp only at heq
    push_cast at heq
    omega

lemma norm_zak_le_one (p : ℝ × ℝ) : ‖zak f p‖ ≤ 1 := by
  rcases p with ⟨x, y⟩
  let t := x - (Int.floor x : ℝ)
  obtain ⟨N, hN2, hNt⟩ := exists_N_for_zak x
  rw [(f_zak_eq_of_le x y hN2 hNt).2]
  calc ‖∑ n ∈ Finset.Ico 2 N, ∑ j ∈ Finset.range n,
          (((1 / (n : ℝ)) * ψ n t : ℝ) : ℂ) *
            Complex.exp (- (2 * ↑Real.pi * ↑((n * n + j : ℤ) - Int.floor x) * ↑y) * Complex.I)‖
      ≤ ∑ n ∈ Finset.Ico 2 N, ‖∑ j ∈ Finset.range n,
          (((1 / (n : ℝ)) * ψ n t : ℝ) : ℂ) *
            Complex.exp (- (2 * ↑Real.pi * ↑((n * n + j : ℤ) - Int.floor x) * ↑y) * Complex.I)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Ico 2 N, ∑ j ∈ Finset.range n,
          ‖(((1 / (n : ℝ)) * ψ n t : ℝ) : ℂ) *
            Complex.exp (- (2 * ↑Real.pi * ↑((n * n + j : ℤ) - Int.floor x) * ↑y) * Complex.I)‖ :=
        Finset.sum_le_sum fun n _ => norm_sum_le _ _
    _ = ∑ n ∈ Finset.Ico 2 N, ψ n t := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn2 : 2 ≤ n := (Finset.mem_Ico.mp hn).1
        have hterm : ∀ j : ℕ, ‖(((1 / (n : ℝ)) * ψ n t : ℝ) : ℂ) *
            Complex.exp (- (2 * ↑Real.pi * ↑((n * n + j : ℤ) - Int.floor x) * ↑y) * Complex.I)‖ =
            (1 / (n : ℝ)) * ψ n t := by
          intro j
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by positivity) (ψ_nonneg n t))]
          have hexp : ‖Complex.exp (- (2 * ↑Real.pi * ↑((n * n + j : ℤ) - Int.floor x) * ↑y) * Complex.I)‖ = 1 := by
            rw [show - (2 * ↑Real.pi * ↑((n * n + j : ℤ) - Int.floor x) * ↑y) * Complex.I =
                ((-(2 * Real.pi * ↑((n * n + j : ℤ) - Int.floor x) * y) : ℝ) : ℂ) * Complex.I by
              push_cast; ring]
            exact Complex.norm_exp_ofReal_mul_I _
          rw [hexp, mul_one]
        simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hnpos : (n : ℝ) ≠ 0 := by positivity
        field_simp
    _ ≤ 1 := ψ_sum_Ico_le_one t N

lemma measurable_zak_f : Measurable (zak f) := by
  have hlim : ∀ p : ℝ × ℝ, Tendsto
      (fun M : ℕ => ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
        f (p.1 + (k : ℝ)) * Complex.exp (- (2 * ↑Real.pi * ↑k * ↑p.2) * Complex.I))
      atTop (𝓝 (zak f p)) := by
    intro p
    obtain ⟨N, hN2, hNt⟩ := exists_N_for_zak p.1
    let M₀ := (Int.floor p.1).natAbs + N * N + N
    refine tendsto_atTop_of_eventually_const (i₀ := M₀) fun M hM => ?_
    unfold zak
    symm
    refine tsum_eq_sum fun k hk => ?_
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
    by_cases hfk : f (p.1 + (k : ℝ)) = 0
    · simp [hfk]
    · exfalso
      obtain ⟨n, hn, j, hj, hkm⟩ := f_add_int_support hN2 hNt hfk
      have hnN : n < N := (Finset.mem_Ico.mp hn).2
      have hjn : j < n := Finset.mem_range.mp hj
      have hle1 : n * n + j ≤ N * N + N := by nlinarith
      have hk_bound : k.natAbs ≤ M₀ := by
        have hk_eq : k = ((n * n + j : ℕ) : ℤ) - Int.floor p.1 := by
          omega
        rw [hk_eq]
        refine (Int.natAbs_sub_le _ _).trans ?_
        rw [Int.natAbs_natCast]
        dsimp [M₀]
        omega
      rcases hk with hlt | hgt <;> omega
  refine measurable_of_tendsto_metrizable (fun M => Continuous.measurable ?_) (tendsto_pi_nhds.2 hlim)
  refine continuous_finsetSum _ fun k _ => ?_
  refine Continuous.mul (continuous_f.comp (continuous_fst.add continuous_const)) ?_
  exact Complex.continuous_exp.comp (by fun_prop)

lemma cube_le_two_pow (n : ℕ) (hn : 10 ≤ n) : n * n * n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      have hk1 : (k + 1) * (k + 1) * (k + 1) ≤ 2 * (k * k * k) := by nlinarith
      calc (k + 1) * (k + 1) * (k + 1) ≤ 2 * (k * k * k) := hk1
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) := by ring

lemma not_localVMO_zak : ¬ LocalVMO (zak f) := by
  intro hloc
  obtain ⟨δ, hδ, hosc⟩ := hloc 1 zero_lt_one (1 / 8) (by norm_num)
  let r : ℝ := min (δ / 2) ((1 / 2 : ℝ) ^ 200)
  have hr0 : 0 < r := lt_min (by positivity) (by positivity)
  have hrδ : r < δ := (min_le_left _ _).trans_lt (by linarith)
  have hr200 : r ≤ (1 / 2 : ℝ) ^ 200 := min_le_right _ _
  have hr_quarter : r < 1 / 4 := by
    refine hr200.trans_lt ?_
    exact (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by norm_num : 2 < 200)).trans_eq
      (by norm_num)
  obtain ⟨c, hc⟩ := hosc (0, 0) (by norm_num) (by norm_num) r hr0 hrδ
  let A : Set (ℝ × ℝ) := Icc (-r) 0 ×ˢ Icc (-r) r
  let B : Set (ℝ × ℝ) := Icc (r / 2) r ×ˢ Icc (-r) r
  have hA_sub : A ⊆ square (0, 0) r := by
    intro p hp
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hB_sub : B ⊆ square (0, 0) r := by
    intro p hp
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hAB_disj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro p hpA hpB
    linarith [hpA.1.2, hpB.1.1]
  have hA_meas : MeasurableSet A := measurableSet_Icc.prod measurableSet_Icc
  have hB_meas : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  have h_int_sq : IntegrableOn (fun p : ℝ × ℝ => ‖zak f p - c‖) (square (0, 0) r) := by
    refine IntegrableOn.of_bound ?_ ((measurable_zak_f.sub_const c).norm.aestronglyMeasurable.restrict)
      (1 + ‖c‖) (Eventually.of_forall fun p => ?_)
    · unfold square S_mo_286015.segment
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
    · rw [Real.norm_of_nonneg (norm_nonneg _)]
      linarith [norm_sub_le (zak f p) c, norm_zak_le_one p]
  have h_zak_A : ∀ p ∈ A, zak f p = 0 := by
    intro p hp
    rcases p with ⟨x, y⟩
    have hx_lo : -r ≤ x := hp.1.1
    have hx_hi : x ≤ 0 := hp.1.2
    have hN2 : 0 < x - (Int.floor x : ℝ) → (1 / 2 : ℝ) ^ (2 - 1) ≤ x - (Int.floor x : ℝ) := by
      intro hpos
      by_cases hx0 : x = 0
      · subst hx0; simp at hpos
      · have hfl : Int.floor x = -1 := by
          rw [Int.floor_eq_iff]
          exact ⟨by push_cast; linarith, by push_cast; linarith [lt_of_le_of_ne hx_hi hx0]⟩
        rw [hfl]
        push_cast
        linarith
    have hze := (f_zak_eq_of_le x y le_rfl hN2).2
    simpa using hze
  have hex_N : ∃ N : ℕ, (1 / 2 : ℝ) ^ (N - 1) ≤ r / 2 := by
    have htend : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨M, hM⟩ := (htend.eventually (gt_mem_nhds (by positivity : 0 < r / 2))).exists
    exact ⟨M + 1, by simpa using hM.le⟩
  classical
  let N := Nat.find hex_N
  have hN_le : (1 / 2 : ℝ) ^ (N - 1) ≤ r / 2 := Nat.find_spec hex_N
  have hN_ge : 202 ≤ N := by
    by_contra hlt; push Not at hlt
    have h1 : (1 / 2 : ℝ) ^ 200 ≤ (1 / 2 : ℝ) ^ (N - 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  have hN_min : r / 2 < (1 / 2 : ℝ) ^ (N - 2) := by
    have hmin := Nat.find_min hex_N (show N - 1 < N by omega)
    push Not at hmin
    rwa [show N - 1 - 1 = N - 2 by omega] at hmin
  have hN_sq_r : (N : ℝ) * (N : ℝ) * r < 8 / (N : ℝ) := by
    have h2N : (2 : ℝ) ^ N * r < 8 := by
      have hpow_eq : (1 / 2 : ℝ) ^ (N - 2) = 4 / (2 : ℝ) ^ N := by
        have hN_eq : N = (N - 2) + 2 := by omega
        conv_rhs => rw [hN_eq, pow_add]
        rw [one_div, inv_pow]
        norm_num
        field_simp
      rw [hpow_eq] at hN_min
      have hpos2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
      rw [lt_div_iff₀ hpos2N] at hN_min
      linarith
    have hcube : (N : ℝ) * (N : ℝ) * (N : ℝ) ≤ (2 : ℝ) ^ N := by
      exact_mod_cast cube_le_two_pow N (by omega)
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    calc (N : ℝ) * (N : ℝ) * r = ((N : ℝ) * (N : ℝ) * (N : ℝ) * r) / (N : ℝ) := by field_simp
      _ ≤ ((2 : ℝ) ^ N * r) / (N : ℝ) := by
          gcongr
      _ < 8 / (N : ℝ) := by gcongr
  have h_zak_B : ∀ p ∈ B, ‖zak f p - 1‖ ≤ 1 / 2 := by
    intro p hp
    rcases p with ⟨x, y⟩
    have hx_lo : r / 2 ≤ x := hp.1.1
    have hx_hi : x ≤ r := hp.1.2
    have hy_lo : -r ≤ y := hp.2.1
    have hy_hi : y ≤ r := hp.2.2
    have hfl : Int.floor x = 0 := by
      rw [Int.floor_eq_iff]
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hNt : 0 < x - (Int.floor x : ℝ) → (1 / 2 : ℝ) ^ (N - 1) ≤ x - (Int.floor x : ℝ) := by
      intro _; rw [hfl]; push_cast; linarith
    have hzak := (f_zak_eq_of_le x y (by omega) hNt).2
    rw [hzak, hfl]
    simp only [Int.cast_zero, sub_zero]
    have hψ_one : ∑ n ∈ Finset.Ico 2 N, ψ n x = 1 :=
      ψ_sum_Ico_eq_one (by linarith) (by linarith) (hN_le.trans hx_lo)
    have h1_eq : (1 : ℂ) = ∑ n ∈ Finset.Ico 2 N, ∑ _j ∈ Finset.range n,
        (((1 / (n : ℝ)) * ψ n x : ℝ) : ℂ) := by
      have : ∀ n ∈ Finset.Ico 2 N, ∑ _j ∈ Finset.range n, (((1 / (n : ℝ)) * ψ n x : ℝ) : ℂ) =
          (ψ n x : ℂ) := by
        intro n hn
        have hn2 : 2 ≤ n := (Finset.mem_Ico.mp hn).1
        have hnpos : (n : ℝ) ≠ 0 := by positivity
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Complex.ofReal_natCast,
          ← Complex.ofReal_mul]
        congr 1
        field_simp
      rw [Finset.sum_congr rfl this, ← Complex.ofReal_sum, hψ_one]
      simp
    rw [h1_eq, ← Finset.sum_sub_distrib]
    have hsub_eq : ∑ n ∈ Finset.Ico 2 N,
        (∑ j ∈ Finset.range n, (((1 / (n : ℝ)) * ψ n x : ℝ) : ℂ) *
          Complex.exp (- (2 * ↑Real.pi * ↑((n * n + j : ℤ)) * ↑y) * Complex.I) -
         ∑ _j ∈ Finset.range n, (((1 / (n : ℝ)) * ψ n x : ℝ) : ℂ)) =
        ∑ n ∈ Finset.Ico 2 N, ∑ j ∈ Finset.range n,
          (((1 / (n : ℝ)) * ψ n x : ℝ) : ℂ) *
            (Complex.exp (- (2 * ↑Real.pi * ↑((n * n + j : ℤ)) * ↑y) * Complex.I) - 1) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsub_eq]
    have hterm_le : ∀ n ∈ Finset.Ico 2 N, ∀ j ∈ Finset.range n,
        ‖(((1 / (n : ℝ)) * ψ n x : ℝ) : ℂ) *
          (Complex.exp (- (2 * ↑Real.pi * ↑((n * n + j : ℤ)) * ↑y) * Complex.I) - 1)‖ ≤
          ((1 / (n : ℝ)) * ψ n x) * (1 / 2) := by
      intro n hn j hj
      have hnN : n < N := (Finset.mem_Ico.mp hn).2
      have hjn : j < n := Finset.mem_range.mp hj
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by positivity) (ψ_nonneg n x))]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) (ψ_nonneg n x))
      have hexp : Complex.exp (- (2 * ↑Real.pi * ↑((n * n + j : ℤ)) * ↑y) * Complex.I) =
          Complex.exp (Complex.I * ↑(-(2 * Real.pi * ↑((n * n + j : ℤ)) * y))) := by
        congr 1; push_cast; ring
      rw [hexp]
      refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_mul]
      have habs_y : |y| ≤ r := abs_le.mpr ⟨hy_lo, hy_hi⟩
      have hnj_le : |((n * n + j : ℤ) : ℝ)| ≤ (N : ℝ) * (N : ℝ) := by
        have hpos : (0 : ℝ) ≤ ((n * n + j : ℤ) : ℝ) := by positivity
        rw [abs_of_nonneg hpos]
        exact_mod_cast (show n * n + j ≤ N * N by nlinarith)
      calc |(2 : ℝ)| * |Real.pi| * |((n * n + j : ℤ) : ℝ)| * |y|
          ≤ 2 * 4 * ((N : ℝ) * (N : ℝ)) * r := by
            have hpi : |Real.pi| ≤ 4 := by
              rw [abs_of_pos Real.pi_pos]; exact Real.pi_lt_four.le
            have h2 : |(2 : ℝ)| = 2 := by norm_num
            rw [h2]
            gcongr
        _ = 8 * ((N : ℝ) * (N : ℝ) * r) := by ring
        _ ≤ 8 * (8 / (N : ℝ)) := mul_le_mul_of_nonneg_left hN_sq_r.le (by norm_num)
        _ ≤ 8 * (8 / 202) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hN_ge)) (by norm_num)
        _ ≤ 1 / 2 := by norm_num
    calc ‖∑ n ∈ Finset.Ico 2 N, ∑ j ∈ Finset.range n,
            (((1 / (n : ℝ)) * ψ n x : ℝ) : ℂ) *
              (Complex.exp (- (2 * ↑Real.pi * ↑((n * n + j : ℤ)) * ↑y) * Complex.I) - 1)‖
        ≤ ∑ n ∈ Finset.Ico 2 N, ‖∑ j ∈ Finset.range n,
            (((1 / (n : ℝ)) * ψ n x : ℝ) : ℂ) *
              (Complex.exp (- (2 * ↑Real.pi * ↑((n * n + j : ℤ)) * ↑y) * Complex.I) - 1)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ico 2 N, ∑ j ∈ Finset.range n,
            ‖(((1 / (n : ℝ)) * ψ n x : ℝ) : ℂ) *
              (Complex.exp (- (2 * ↑Real.pi * ↑((n * n + j : ℤ)) * ↑y) * Complex.I) - 1)‖ :=
          Finset.sum_le_sum fun n _ => norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ico 2 N, ∑ j ∈ Finset.range n, ((1 / (n : ℝ)) * ψ n x) * (1 / 2) :=
          Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun j hj => hterm_le n hn j hj
      _ = (∑ n ∈ Finset.Ico 2 N, ψ n x) * (1 / 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn2 : 2 ≤ n := (Finset.mem_Ico.mp hn).1
          have hnpos : (n : ℝ) ≠ 0 := by positivity
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp
      _ = 1 / 2 := by rw [hψ_one, one_mul]
  have h_int_A : ∫ p in A, ‖zak f p - c‖ = 2 * r * r * ‖c‖ := by
    have hcongr : Set.EqOn (fun p : ℝ × ℝ => ‖zak f p - c‖) (fun _ => ‖c‖) A := by
      intro p hp
      dsimp only
      rw [h_zak_A p hp, zero_sub, norm_neg]
    rw [setIntegral_congr_fun hA_meas hcongr, setIntegral_const, smul_eq_mul, Measure.real_def]
    have hvolA : (volume A).toReal = 2 * r * r := by
      dsimp [A]
      rw [Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul, Real.volume_Icc, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
      ring
    rw [hvolA, mul_comm]
  have h_int_B : (‖1 - c‖ - 1 / 2) * (r * r) ≤ ∫ p in B, ‖zak f p - c‖ := by
    have hvolB : (volume B).toReal = r * r := by
      dsimp [B]
      rw [Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul, Real.volume_Icc, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
      ring
    have hconst_int : IntegrableOn (fun _ : ℝ × ℝ => ‖1 - c‖ - 1 / 2) B :=
      integrableOn_const (hs := by
        dsimp [B]; rw [Measure.volume_eq_prod, Measure.prod_prod]
        exact (ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top).ne)
    have hB_int : IntegrableOn (fun p : ℝ × ℝ => ‖zak f p - c‖) B :=
      h_int_sq.mono_set hB_sub
    have hmono : ∫ p in B, (‖1 - c‖ - 1 / 2) ≤ ∫ p in B, ‖zak f p - c‖ := by
      refine setIntegral_mono_on hconst_int hB_int hB_meas fun p hp => ?_
      have h1 := norm_add_le (1 - zak f p) (zak f p - c)
      rw [sub_add_sub_cancel, norm_sub_rev 1 (zak f p)] at h1
      linarith [h_zak_B p hp]
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvolB, mul_comm] at hmono
    exact hmono
  have h_union : ∫ p in A ∪ B, ‖zak f p - c‖ =
      (∫ p in A, ‖zak f p - c‖) + ∫ p in B, ‖zak f p - c‖ :=
    setIntegral_union hAB_disj hB_meas (h_int_sq.mono_set hA_sub) (h_int_sq.mono_set hB_sub)
  have h_le_sq : ∫ p in A ∪ B, ‖zak f p - c‖ ≤ ∫ p in square (0, 0) r, ‖zak f p - c‖ :=
    setIntegral_mono_set h_int_sq (Eventually.of_forall fun p => norm_nonneg _)
      (Eventually.of_forall (Set.union_subset hA_sub hB_sub))
  have hvol_sq : (volume (square (0, 0) r)).toReal = 4 * r * r := by
    have hsq_eq : square (0, 0) r = Icc (-r) r ×ˢ Icc (-r) r := by
      unfold square S_mo_286015.segment
      norm_num
    rw [hsq_eq, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  have htri : 1 ≤ ‖c‖ + ‖1 - c‖ := by
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := by norm_num
      _ = ‖c + (1 - c)‖ := by ring_nf
      _ ≤ ‖c‖ + ‖1 - c‖ := norm_add_le _ _
  have hc_nonneg : 0 ≤ ‖c‖ := norm_nonneg _
  rw [hvol_sq] at hc
  nlinarith

end OMA.P_mo_286015

theorem OMA.solution : type_of% @OMA.S_mo_286015.main := by
  refine ⟨OMA.P_mo_286015.f, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_286015.f_integrable_and_norm_le.1
  · exact OMA.P_mo_286015.f_memLp_two OMA.P_mo_286015.f_integrable_and_norm_le.1
  · exact OMA.P_mo_286015.norm_f_le_one
  · intro ξ
    rw [Real.fourier_real_eq]
    calc ‖∫ v : ℝ, (Real.fourierChar (-(v * ξ)) : Circle) • OMA.P_mo_286015.f v‖
        ≤ ∫ v : ℝ, ‖(Real.fourierChar (-(v * ξ)) : Circle) • OMA.P_mo_286015.f v‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ = ∫ v : ℝ, ‖OMA.P_mo_286015.f v‖ := by
          simp_rw [Circle.norm_smul]
      _ ≤ 1 := OMA.P_mo_286015.f_integrable_and_norm_le.2
  · exact OMA.P_mo_286015.norm_zak_le_one
  · exact OMA.P_mo_286015.uniformContinuous_vmo
      (OMA.P_mo_286015.continuous_f.uniformContinuous_of_tendsto_cocompact
        OMA.P_mo_286015.tendsto_f_cocompact)
  · have hf_cont : Continuous (𝓕 OMA.P_mo_286015.f) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ OMA.P_mo_286015.f_integrable_and_norm_le.1
    exact OMA.P_mo_286015.uniformContinuous_vmo
      (hf_cont.uniformContinuous_of_tendsto_cocompact
        (Real.zero_at_infty_fourier OMA.P_mo_286015.f))
  · exact OMA.P_mo_286015.not_localVMO_zak
