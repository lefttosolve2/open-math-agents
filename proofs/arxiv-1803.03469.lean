import OMAStatements.S_arxiv_1803_03469
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_03469.main := by
  intro N q hmono hbd
  by_cases hN : N ≤ 1
  · have hempty : Finset.Icc 1 (N - 1) = ∅ := by
      ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    simp [hempty]
  · have hN2 : 2 ≤ N := by omega
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N))
    set S : Finset ℕ := (Finset.Icc 1 (N - 1)).filter
      (fun k => 1 / Real.sqrt (N : ℝ) < |q (k + 1) - q k|)
    have htelescope : ∀ m : ℕ, 1 ≤ m →
        ∑ k ∈ Finset.Icc 1 (m - 1), (q (k + 1) - q k) = q m - q 1 := by
      intro m hm
      induction m with
      | zero => omega
      | succ k ih =>
        by_cases hk : k = 0
        · subst hk
          have h0 : Finset.Icc 1 0 = ∅ := by decide
          simp [h0]
        · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
          have hsub : k + 1 - 1 = k := by omega
          have hset : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnotmem : k ∉ Finset.Icc 1 (k - 1) := by simp only [Finset.mem_Icc]; omega
          rw [hsub, hset, Finset.sum_insert hnotmem, ih hk1]
          ring
    have hcard_mul : (S.card : ℝ) * (1 / Real.sqrt (N : ℝ)) ≤ 1 := by
      calc (S.card : ℝ) * (1 / Real.sqrt (N : ℝ))
          = ∑ _k ∈ S, (1 / Real.sqrt (N : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ S, (q (k + 1) - q k) := by
              refine Finset.sum_le_sum fun k hk => ?_
              obtain ⟨hkI, hklt⟩ := Finset.mem_filter.mp hk
              obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hkI
              have hnonneg : 0 ≤ q (k + 1) - q k :=
                sub_nonneg.mpr (hmono k (k + 1) hk1 (Nat.le_succ k) (by omega))
              rw [abs_of_nonneg hnonneg] at hklt
              exact hklt.le
        _ ≤ ∑ k ∈ Finset.Icc 1 (N - 1), (q (k + 1) - q k) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
              intro k hkI _
              obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hkI
              exact sub_nonneg.mpr (hmono k (k + 1) hk1 (Nat.le_succ k) (by omega))
        _ = q N - q 1 := htelescope N (by omega)
        _ ≤ 1 := by
              have h1 := hbd 1 (le_refl 1) (by omega)
              have h2 := hbd N (by omega) (le_refl N)
              linarith
    have hcard_le : (S.card : ℝ) ≤ Real.sqrt (N : ℝ) := by
      have := mul_le_mul_of_nonneg_right hcard_mul hsqrt_pos.le
      rw [mul_assoc, one_div_mul_cancel hsqrt_pos.ne', mul_one, one_mul] at this
      exact this
    exact Nat.le_floor hcard_le
