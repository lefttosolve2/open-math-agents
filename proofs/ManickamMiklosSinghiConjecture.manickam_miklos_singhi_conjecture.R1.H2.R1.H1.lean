import OMAReductions.R_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture_R1_H2_R1

open Finset ManickamMiklosSinghiConjecture

theorem OMA.solution :
    OMA.R_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture_R1_H2_R1.H1 := by
  intro hcore n k hk h4k h8k hndvd x hsum
  set S : ℝ := ∑ v : Fin n, |x v|
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun v _ => abs_nonneg _
  by_cases hS0 : S = 0
  · have hx0 : ∀ v : Fin n, x v = 0 := by
      intro v
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (x i))).mp hS0 v (Finset.mem_univ v)
      exact abs_eq_zero.mp this
    have hall : nonnegSubsetCount n k x = n.choose k := by
      unfold nonnegSubsetCount
      have hfilt : ((univ : Finset (Fin n)).powersetCard k).filter (fun T => 0 ≤ ∑ i ∈ T, x i) =
          (univ : Finset (Fin n)).powersetCard k := by
        refine Finset.filter_true_of_mem fun T _ => ?_
        simp [hx0]
      rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hall]
    have hchoose : (n - 1).choose (k - 1) ≤ n.choose k := by
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp [Nat.choose_succ_succ]
    exact hchoose
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    set σ : Equiv.Perm (Fin n) := Tuple.sort x
    set y : Fin n → ℝ := fun i => x (σ i) / S
    have hy_mono : Monotone y := fun i j hij =>
      div_le_div_of_nonneg_right (Tuple.monotone_sort x hij) hS_pos.le
    have hy_sum : ∑ v : Fin n, y v = 0 := by
      simp only [y, ← Finset.sum_div]
      rw [Equiv.sum_comp σ x, hsum, zero_div]
    have hy_l1 : ∑ v : Fin n, |y v| = 1 := by
      have habs : ∀ v : Fin n, |y v| = |x (σ v)| / S := fun v => by
        simp [y, abs_div, abs_of_pos hS_pos]
      simp_rw [habs, ← Finset.sum_div]
      rw [Equiv.sum_comp σ (fun v => |x v|)]
      exact div_self hS_pos.ne'
    have hcount_eq : nonnegSubsetCount n k y = nonnegSubsetCount n k x := by
      unfold nonnegSubsetCount
      refine Finset.card_bij (fun T _ => T.map σ.toEmbedding) ?_ ?_ ?_
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT ⊢
        refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_map, hT.1.2]⟩, ?_⟩
        simp only [Finset.sum_map, Equiv.coe_toEmbedding]
        have hmul : ∑ i ∈ T, x (σ i) = S * ∑ i ∈ T, y i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [y]
          field_simp [hS_pos.ne']
        rw [hmul]
        exact mul_nonneg hS_pos.le hT.2
      · intro T₁ _ T₂ _ heq
        ext i
        have := Finset.ext_iff.mp heq (σ i)
        simpa using this
      · intro U hU
        simp only [Finset.mem_filter, Finset.mem_powersetCard] at hU
        refine ⟨U.map σ.symm.toEmbedding, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_map, hU.1.2]⟩, ?_⟩
          rw [Finset.sum_map]
          have heq : ∑ i ∈ U, y (σ.symm i) = (∑ i ∈ U, x i) / S := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [y]
          dsimp only [Equiv.coe_toEmbedding]
          rw [heq]
          exact div_nonneg hU.2 hS_pos.le
        · ext i
          simp
    rw [← hcount_eq]
    exact hcore n k hk h4k h8k hndvd y hy_mono hy_sum hy_l1
