import OMAStatements.S_mo_103625

namespace OMA.S_mo_103625

private lemma zpow_two_pos (n : ℤ) : (0 : ℝ) < (2 : ℝ) ^ n := by
  positivity

private lemma zpow_two_ge_two {n : ℤ} (hn : 1 ≤ n) : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
  have h : (2 : ℝ) ^ (1 : ℤ) ≤ (2 : ℝ) ^ n := zpow_le_zpow_right₀ (by norm_num) hn
  simpa using h

private lemma zpow_two_le_half {n : ℤ} (hn : n ≤ -1) : (2 : ℝ) ^ n ≤ 1 / 2 := by
  have h : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hn
  simpa [zpow_neg, zpow_one] using h

private lemma wandering_of_fst_ne_zero (p : ℝ × ℝ) (hx : p.1 ≠ 0) :
    ∃ U ∈ nhds p, {n : ℤ | ∃ z ∈ U, z ≠ 0 ∧ F n z ∈ U}.Finite := by
  let r : ℝ := |p.1| / 3
  have hr : 0 < r := by positivity
  let U : Set (ℝ × ℝ) := {z | |z.1 - p.1| < r}
  have hUopen : IsOpen U := isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const
  have hpU : p ∈ U := by
    change |p.1 - p.1| < r
    simpa using hr
  refine ⟨U, hUopen.mem_nhds hpU, Set.Finite.subset (Set.finite_singleton (0 : ℤ)) ?_⟩
  rintro n ⟨z, hzU, _, hFzU⟩
  change |z.1 - p.1| < |p.1| / 3 at hzU
  change |z.1 / (2 : ℝ) ^ n - p.1| < |p.1| / 3 at hFzU
  have hz_lo : 2 * |p.1| / 3 < |z.1| := by
    have h1 := abs_sub_abs_le_abs_sub p.1 z.1
    rw [abs_sub_comm] at h1
    linarith
  have hz_hi : |z.1| < 4 * |p.1| / 3 := by
    have h1 := abs_sub_abs_le_abs_sub z.1 p.1
    linarith
  have hFz_lo : 2 * |p.1| / 3 < |z.1| / (2 : ℝ) ^ n := by
    have h1 := abs_sub_abs_le_abs_sub p.1 (z.1 / (2 : ℝ) ^ n)
    rw [abs_sub_comm, abs_div, abs_of_pos (zpow_two_pos n)] at h1
    linarith
  have hFz_hi : |z.1| / (2 : ℝ) ^ n < 4 * |p.1| / 3 := by
    have h1 := abs_sub_abs_le_abs_sub (z.1 / (2 : ℝ) ^ n) p.1
    rw [abs_div, abs_of_pos (zpow_two_pos n)] at h1
    linarith
  simp only [Set.mem_singleton_iff]
  by_contra hn0
  rcases lt_or_gt_of_ne hn0 with hneg | hpos
  · have hle : (2 : ℝ) ^ n ≤ 1 / 2 := zpow_two_le_half (by omega)
    have h2 : |z.1| < (4 * |p.1| / 3) * (2 : ℝ) ^ n := (div_lt_iff₀ (zpow_two_pos n)).mp hFz_hi
    have h3 : (4 * |p.1| / 3) * (2 : ℝ) ^ n ≤ (4 * |p.1| / 3) * (1 / 2) := by
      have : 0 ≤ 4 * |p.1| / 3 := by positivity
      exact mul_le_mul_of_nonneg_left hle this
    linarith
  · have hge : (2 : ℝ) ≤ (2 : ℝ) ^ n := zpow_two_ge_two (by omega)
    have h2 : (2 * |p.1| / 3) * (2 : ℝ) ^ n < |z.1| := (lt_div_iff₀ (zpow_two_pos n)).mp hFz_lo
    have h3 : (2 * |p.1| / 3) * 2 ≤ (2 * |p.1| / 3) * (2 : ℝ) ^ n := by
      have : 0 ≤ 2 * |p.1| / 3 := by positivity
      exact mul_le_mul_of_nonneg_left hge this
    linarith

private lemma wandering_of_snd_ne_zero (p : ℝ × ℝ) (hy : p.2 ≠ 0) :
    ∃ U ∈ nhds p, {n : ℤ | ∃ z ∈ U, z ≠ 0 ∧ F n z ∈ U}.Finite := by
  let r : ℝ := |p.2| / 3
  have hr : 0 < r := by positivity
  let U : Set (ℝ × ℝ) := {z | |z.2 - p.2| < r}
  have hUopen : IsOpen U := isOpen_lt (continuous_snd.sub continuous_const).abs continuous_const
  have hpU : p ∈ U := by
    change |p.2 - p.2| < r
    simpa using hr
  refine ⟨U, hUopen.mem_nhds hpU, Set.Finite.subset (Set.finite_singleton (0 : ℤ)) ?_⟩
  rintro n ⟨z, hzU, _, hFzU⟩
  change |z.2 - p.2| < |p.2| / 3 at hzU
  change |(2 : ℝ) ^ n * z.2 - p.2| < |p.2| / 3 at hFzU
  have hz_lo : 2 * |p.2| / 3 < |z.2| := by
    have h1 := abs_sub_abs_le_abs_sub p.2 z.2
    rw [abs_sub_comm] at h1
    linarith
  have hz_hi : |z.2| < 4 * |p.2| / 3 := by
    have h1 := abs_sub_abs_le_abs_sub z.2 p.2
    linarith
  have hFz_lo : 2 * |p.2| / 3 < (2 : ℝ) ^ n * |z.2| := by
    have h1 := abs_sub_abs_le_abs_sub p.2 ((2 : ℝ) ^ n * z.2)
    rw [abs_sub_comm, abs_mul, abs_of_pos (zpow_two_pos n)] at h1
    linarith
  have hFz_hi : (2 : ℝ) ^ n * |z.2| < 4 * |p.2| / 3 := by
    have h1 := abs_sub_abs_le_abs_sub ((2 : ℝ) ^ n * z.2) p.2
    rw [abs_mul, abs_of_pos (zpow_two_pos n)] at h1
    linarith
  simp only [Set.mem_singleton_iff]
  by_contra hn0
  rcases lt_or_gt_of_ne hn0 with hneg | hpos
  · have hle : (2 : ℝ) ^ n ≤ 1 / 2 := zpow_two_le_half (by omega)
    have h3 : (2 : ℝ) ^ n * |z.2| ≤ (1 / 2) * (4 * |p.2| / 3) := by
      have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ n := le_of_lt (zpow_two_pos n)
      calc
        (2 : ℝ) ^ n * |z.2| ≤ (2 : ℝ) ^ n * (4 * |p.2| / 3) :=
          mul_le_mul_of_nonneg_left (le_of_lt hz_hi) hnonneg
        _ ≤ (1 / 2) * (4 * |p.2| / 3) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
    linarith
  · have hge : (2 : ℝ) ≤ (2 : ℝ) ^ n := zpow_two_ge_two (by omega)
    have h3 : 2 * (2 * |p.2| / 3) ≤ (2 : ℝ) ^ n * |z.2| := by
      calc
        2 * (2 * |p.2| / 3) ≤ (2 : ℝ) ^ n * (2 * |p.2| / 3) :=
          mul_le_mul_of_nonneg_right hge (by positivity)
        _ ≤ (2 : ℝ) ^ n * |z.2| :=
          mul_le_mul_of_nonneg_left (le_of_lt hz_lo) (le_of_lt (zpow_two_pos n))
    linarith

private lemma nat_lt_two_pow (k : ℕ) : (k : ℝ) < (2 : ℝ) ^ k := by
  exact_mod_cast Nat.lt_two_pow_self

end OMA.S_mo_103625

theorem OMA.solution : type_of% @OMA.S_mo_103625.main := by
  refine ⟨?_, ?_⟩
  · intro p hp
    by_cases hx : p.1 ≠ 0
    · exact OMA.S_mo_103625.wandering_of_fst_ne_zero p hx
    · push Not at hx
      have hy : p.2 ≠ 0 := by
        intro hy0
        apply hp
        exact Prod.ext hx hy0
      exact OMA.S_mo_103625.wandering_of_snd_ne_zero p hy
  · refine ⟨(1, 0), (0, 1), by simp, by simp, ?_⟩
    intro U hU V hV
    rw [Metric.mem_nhds_iff] at hU hV
    rcases hU with ⟨ε₁, hε₁, hballU⟩
    rcases hV with ⟨ε₂, hε₂, hballV⟩
    let ε : ℝ := min ε₁ ε₂
    have hε : 0 < ε := lt_min hε₁ hε₂
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine (Set.Ici_infinite (N : ℤ)).mono ?_
    intro n hn
    have hn' : (N : ℤ) ≤ n := Set.mem_Ici.mp hn
    have hnn : 0 ≤ n := le_trans (Int.natCast_nonneg N) hn'
    lift n to ℕ using hnn with k
    have hkN : N ≤ k := by exact_mod_cast hn'
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hinv_lt : (1 : ℝ) / (2 : ℝ) ^ k < ε := by
      have hk1 : 1 / ε < (2 : ℝ) ^ k := by
        have h1 : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkN
        have h2 : (k : ℝ) < (2 : ℝ) ^ k := OMA.S_mo_103625.nat_lt_two_pow k
        linarith
      rw [div_lt_iff₀ hpow_pos]
      have h2 := (div_lt_iff₀ hε).mp hk1
      linarith
    let z : ℝ × ℝ := (1, 1 / (2 : ℝ) ^ k)
    refine ⟨z, ?_, ?_, ?_⟩
    · apply hballU
      rw [Metric.mem_ball, Prod.dist_eq]
      have hd1 : dist (1 : ℝ) 1 = 0 := dist_self 1
      have hd2 : dist ((1 : ℝ) / (2 : ℝ) ^ k) 0 = 1 / (2 : ℝ) ^ k := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      rw [hd1, hd2, max_eq_right (by positivity)]
      exact lt_of_lt_of_le hinv_lt (min_le_left _ _)
    · intro hz0
      have : (1 : ℝ) = 0 := congrArg Prod.fst hz0
      norm_num at this
    · apply hballV
      rw [Metric.mem_ball, Prod.dist_eq]
      change max (dist ((1 : ℝ) / (2 : ℝ) ^ (k : ℤ)) 0)
        (dist ((2 : ℝ) ^ (k : ℤ) * (1 / (2 : ℝ) ^ k)) 1) < ε₂
      have hmul : (2 : ℝ) ^ (k : ℤ) * (1 / (2 : ℝ) ^ k) = 1 := by
        rw [zpow_natCast]
        field_simp
      rw [hmul, dist_self, zpow_natCast, Real.dist_eq, sub_zero,
        abs_of_pos (by positivity), max_eq_left (by positivity)]
      exact lt_of_lt_of_le hinv_lt (min_le_right _ _)
