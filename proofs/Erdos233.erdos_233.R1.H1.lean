import OMAReductions.R_Erdos233_erdos_233_R1

-- Credit: @Oceanswave
/-! Dyadic-block summation bound for prime-gap second moments (`Erdos233.erdos_233.R1.H1`). -/

open Filter Asymptotics
open scoped Classical

theorem OMA.solution : OMA.R_Erdos233_erdos_233_R1.H1 := by
  intro C hC hblk
  let c0 : ℝ := ((primeGap 0 ^ 2 + primeGap 1 ^ 2 : ℕ) : ℝ)
  have hc0 : 0 ≤ c0 := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let M : ℝ := c0 + 4 * C / (Real.log 2) ^ 2
  refine IsBigO.of_bound M ?_
  filter_upwards [eventually_ge_atTop 4] with N hN
  let m : ℕ := Nat.log 2 N
  have hm2 : 2 ≤ m := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ 2 ≤ N)
  have hcov : Finset.range N ⊆ Finset.range 2 ∪
      (Finset.Icc 1 m).biUnion (fun k => Finset.Ico (2 ^ k) (2 ^ (k + 1))) := by
    intro n hn
    have hnN : n < N := Finset.mem_range.mp hn
    by_cases h2 : n < 2
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr h2)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
      let k := Nat.log 2 n
      have hk1 : 1 ≤ k := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ 1 ≤ n)
      have hkm : k ≤ m := Nat.log_mono_right hnN.le
      exact ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkm⟩,
        Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by omega),
          Nat.lt_pow_succ_log_self (by decide : 1 < 2) n⟩⟩
  have hdisj : ((Finset.Icc 1 m : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun k => Finset.Ico (2 ^ k) (2 ^ (k + 1))) := by
    intro k1 _ k2 _ hne
    refine Finset.disjoint_left.mpr fun n hn1 hn2 => ?_
    have h1 := Finset.mem_Ico.mp hn1
    have h2 := Finset.mem_Ico.mp hn2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ (k1 + 1) ≤ 2 ^ k2 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have : 2 ^ (k2 + 1) ≤ 2 ^ k1 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  have hdisj0 : Disjoint (Finset.range 2)
      ((Finset.Icc 1 m).biUnion (fun k => Finset.Ico (2 ^ k) (2 ^ (k + 1)))) := by
    refine Finset.disjoint_left.mpr fun n hn0 hn1 => ?_
    have h0 : n < 2 := Finset.mem_range.mp hn0
    obtain ⟨k, hk, hnk⟩ := Finset.mem_biUnion.mp hn1
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hlo : 2 ^ k ≤ n := (Finset.mem_Ico.mp hnk).1
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
    omega
  have hnat_sum : ∑ n ∈ Finset.range N, (primeGap n) ^ 2 ≤
      (primeGap 0 ^ 2 + primeGap 1 ^ 2) +
        ∑ k ∈ Finset.Icc 1 m, ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), (primeGap n) ^ 2 := by
    calc ∑ n ∈ Finset.range N, (primeGap n) ^ 2
        ≤ ∑ n ∈ Finset.range 2 ∪
            (Finset.Icc 1 m).biUnion (fun k => Finset.Ico (2 ^ k) (2 ^ (k + 1))), (primeGap n) ^ 2 :=
          Finset.sum_le_sum_of_subset hcov
      _ = (∑ n ∈ Finset.range 2, (primeGap n) ^ 2) +
            ∑ n ∈ (Finset.Icc 1 m).biUnion (fun k => Finset.Ico (2 ^ k) (2 ^ (k + 1))),
              (primeGap n) ^ 2 :=
          Finset.sum_union hdisj0
      _ = (primeGap 0 ^ 2 + primeGap 1 ^ 2) +
            ∑ k ∈ Finset.Icc 1 m, ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), (primeGap n) ^ 2 := by
          rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_biUnion hdisj]
  have hgeom : ∑ k ∈ Finset.Icc 1 m, (2 ^ k : ℝ) ≤ 2 * (2 ^ m : ℝ) := by
    have hsub : Finset.Icc 1 m ⊆ Finset.range (m + 1) := fun k hk =>
      Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega)
    have hle1 : ∑ k ∈ Finset.Icc 1 m, (2 ^ k : ℝ) ≤ ∑ k ∈ Finset.range (m + 1), (2 ^ k : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have hsum2 : ∑ k ∈ Finset.range (m + 1), (2 ^ k : ℝ) = (2 ^ (m + 1) : ℝ) - 1 := by
      induction m with
      | zero => norm_num
      | succ r ih => rw [Finset.sum_range_succ, ih]; ring
    rw [hsum2, pow_succ] at hle1
    linarith
  have hreal_sum : ((∑ n ∈ Finset.range N, (primeGap n) ^ 2 : ℕ) : ℝ) ≤
      c0 + 2 * C * (2 ^ m : ℝ) * (m : ℝ) ^ 2 := by
    have h1 : ((∑ n ∈ Finset.range N, (primeGap n) ^ 2 : ℕ) : ℝ) ≤
        c0 + ∑ k ∈ Finset.Icc 1 m,
          ((∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), (primeGap n) ^ 2 : ℕ) : ℝ) := by
      dsimp only [c0]
      rw [← Nat.cast_sum, ← Nat.cast_add]
      exact_mod_cast hnat_sum
    have h2 : ∑ k ∈ Finset.Icc 1 m,
          ((∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), (primeGap n) ^ 2 : ℕ) : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 m, C * (2 ^ k : ℝ) * (m : ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
      have hksq : (k : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by nlinarith
      calc ((∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), (primeGap n) ^ 2 : ℕ) : ℝ)
          ≤ C * (2 ^ k : ℝ) * (k : ℝ) ^ 2 := hblk k hk1
        _ ≤ C * (2 ^ k : ℝ) * (m : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hksq (by positivity)
    have h3 : ∑ k ∈ Finset.Icc 1 m, C * (2 ^ k : ℝ) * (m : ℝ) ^ 2 =
        C * (m : ℝ) ^ 2 * ∑ k ∈ Finset.Icc 1 m, (2 ^ k : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    have h4 : C * (m : ℝ) ^ 2 * ∑ k ∈ Finset.Icc 1 m, (2 ^ k : ℝ) ≤
        2 * C * (2 ^ m : ℝ) * (m : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hgeom (by positivity : 0 ≤ C * (m : ℝ) ^ 2)
      linarith
    linarith
  have h2m_le : (2 ^ m : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have hmlog : (m : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    have h1 : Real.log ((2 ^ m : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0))
    simpa [Real.log_pow] using h1
  have hlogN_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have h2 : (2 : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
      have hm2R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      nlinarith
    linarith [Real.log_two_gt_d9]
  have hNlog_ge1 : (1 : ℝ) ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    have hNR : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hmsq : (m : ℝ) ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 / (Real.log 2) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hlog2)]
    have hnonneg : 0 ≤ (m : ℝ) * Real.log 2 := by positivity
    have := mul_le_mul hmlog hmlog hnonneg (hnonneg.trans hmlog)
    linarith
  have hterm2 : 2 * C * (2 ^ m : ℝ) * (m : ℝ) ^ 2 ≤
      (4 * C / (Real.log 2) ^ 2) * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
    have h1 : (2 ^ m : ℝ) * (m : ℝ) ^ 2 ≤ (N : ℝ) * ((Real.log (N : ℝ)) ^ 2 / (Real.log 2) ^ 2) :=
      mul_le_mul h2m_le hmsq (sq_nonneg _) (Nat.cast_nonneg N)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * C)
    have h3 : 2 * C * ((N : ℝ) * ((Real.log (N : ℝ)) ^ 2 / (Real.log 2) ^ 2)) =
        (2 * C / (Real.log 2) ^ 2) * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by ring
    have hmul : 2 * C * (2 ^ m : ℝ) * (m : ℝ) ^ 2 =
        2 * C * ((2 ^ m : ℝ) * (m : ℝ) ^ 2) := by ring
    have h4 : (4 * C / (Real.log 2) ^ 2) * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2) =
        2 * ((2 * C / (Real.log 2) ^ 2) * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2)) := by ring
    have hpos : 0 ≤ (2 * C / (Real.log 2) ^ 2) * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by positivity
    linarith
  have hterm1 : c0 ≤ c0 * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by nlinarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  dsimp only [M]
  linarith
