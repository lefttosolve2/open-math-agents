import OMAReductions.R_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture_R1_H2_R1

/-!
Proof of `OMA.R_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture_R1_H2_R1.H1`:
reduces any zero-sum weight vector to a sorted, unit-`l1`-norm weight vector.
-/

theorem OMA.solution : OMA.R_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture_R1_H2_R1.H1 := by
  intro hH2 n k hk h4k h8k hdvd x hxsum
  set s : ℝ := ∑ v : Fin n, |x v| with hs_def
  have hs_nonneg : 0 ≤ s := Finset.sum_nonneg (fun v _ => abs_nonneg (x v))
  by_cases hs : s = 0
  · have hxzero : ∀ v : Fin n, x v = 0 := by
      have hall : ∀ v ∈ (Finset.univ : Finset (Fin n)), |x v| = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => abs_nonneg (x v))).mp hs
      intro v
      exact abs_eq_zero.mp (hall v (Finset.mem_univ v))
    have hcount : ManickamMiklosSinghiConjecture.nonnegSubsetCount n k x = n.choose k := by
      unfold ManickamMiklosSinghiConjecture.nonnegSubsetCount
      have hfilt :
          ((Finset.univ : Finset (Fin n)).powersetCard k).filter
              (fun S => 0 ≤ ∑ i ∈ S, x i) =
            (Finset.univ : Finset (Fin n)).powersetCard k := by
        refine Finset.filter_true_of_mem (fun S _ => ?_)
        have : ∑ i ∈ S, x i = 0 := Finset.sum_eq_zero (fun i _ => hxzero i)
        linarith
      rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hcount]
    have hn1 : n = (n - 1) + 1 := by omega
    have hk1 : k = (k - 1) + 1 := by omega
    conv_rhs => rw [hn1, hk1, Nat.choose_succ_succ]
    omega
  · have hs_pos : 0 < s := lt_of_le_of_ne hs_nonneg (Ne.symm hs)
    have hinv_pos : 0 < s⁻¹ := inv_pos.mpr hs_pos
    have hinv_nonneg : 0 ≤ s⁻¹ := le_of_lt hinv_pos
    let e : Equiv.Perm (Fin n) := Tuple.sort x
    let y : Fin n → ℝ := fun v => s⁻¹ * x (e v)
    have hy_mono : Monotone y := by
      intro i j hij
      exact mul_le_mul_of_nonneg_left (Tuple.monotone_sort x hij) hinv_nonneg
    have hy_sum : ∑ v : Fin n, y v = 0 := by
      change ∑ v : Fin n, s⁻¹ * x (e v) = 0
      rw [← Finset.mul_sum, Equiv.sum_comp e x, hxsum, mul_zero]
    have hy_abs : ∑ v : Fin n, |y v| = 1 := by
      have habs : ∀ v : Fin n, |y v| = s⁻¹ * |x (e v)| := by
        intro v
        change |s⁻¹ * x (e v)| = s⁻¹ * |x (e v)|
        rw [abs_mul, abs_of_nonneg hinv_nonneg]
      simp_rw [habs]
      rw [← Finset.mul_sum, Equiv.sum_comp e (fun v => |x v|), ← hs_def, inv_mul_cancel₀ hs]
    have hcount :
        ManickamMiklosSinghiConjecture.nonnegSubsetCount n k y =
          ManickamMiklosSinghiConjecture.nonnegSubsetCount n k x := by
      unfold ManickamMiklosSinghiConjecture.nonnegSubsetCount
      refine Finset.card_bij (fun S _ => S.map e.toEmbedding) ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
        refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
        · rw [Finset.card_map, hS.1.2]
        · have hsum : ∑ i ∈ S.map e.toEmbedding, x i = ∑ i ∈ S, x (e i) := by
            rw [Finset.sum_map]
            rfl
          rw [hsum]
          have hSy : 0 ≤ s⁻¹ * ∑ i ∈ S, x (e i) := by
            rw [Finset.mul_sum]
            exact hS.2
          exact nonneg_of_mul_nonneg_right hSy hinv_pos
      · intro S₁ _ S₂ _ hEq
        exact Finset.map_injective e.toEmbedding hEq
      · intro T hT
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
        refine ⟨T.map e.symm.toEmbedding, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
          · rw [Finset.card_map, hT.1.2]
          · have hsum : ∑ i ∈ T.map e.symm.toEmbedding, y i = s⁻¹ * ∑ j ∈ T, x j := by
              rw [Finset.sum_map, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun j _ => ?_)
              change s⁻¹ * x (e (e.symm j)) = s⁻¹ * x j
              rw [Equiv.apply_symm_apply]
            rw [hsum]
            exact mul_nonneg hinv_nonneg hT.2
        · ext j
          simp only [Finset.mem_map, Equiv.toEmbedding_apply]
          constructor
          · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩
            simpa using hb
          · intro hj
            exact ⟨e.symm j, ⟨j, hj, rfl⟩, by simp⟩
    rw [← hcount]
    exact hH2 n k hk h4k h8k hdvd y hy_mono hy_sum hy_abs
