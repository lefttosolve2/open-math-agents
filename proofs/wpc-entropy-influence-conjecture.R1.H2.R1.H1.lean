import OMAReductions.R_wpc_entropy_influence_conjecture_R1_H2_R1

theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R1_H2_R1.H1 := by
  rintro ⟨K, hK⟩
  refine ⟨(K : ℝ) / Real.log 2, fun n f => ?_⟩
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hfilter_eq :
      ∑ S : Finset (Fin n), OMA.S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
        Real.logb 2 ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card),
          OMA.S_wpc_entropy_influence_conjecture.fourier f T ^ 2) /
          OMA.S_wpc_entropy_influence_conjecture.fourier f S ^ 2) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card < n),
        OMA.S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
          Real.logb 2 ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card),
            OMA.S_wpc_entropy_influence_conjecture.fourier f T ^ 2) /
            OMA.S_wpc_entropy_influence_conjecture.fourier f S ^ 2) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ Finset.univ)
    intro S _ hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le, not_lt] at hS
    have hcard_le : S.card ≤ n := by
      simpa using S.card_le_univ
    have hsingle :
        Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card) = {S} := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rcases hS with hlt1 | hge
      · have hS0 : S.card = 0 := Nat.lt_one_iff.mp hlt1
        have hSempty : S = ∅ := Finset.card_eq_zero.mp hS0
        subst hSempty
        simp [Finset.card_eq_zero]
      · have hSn : S.card = n := le_antisymm hcard_le hge
        have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hSn)
        subst hSuniv
        constructor
        · intro hT
          exact Finset.eq_univ_of_card T (by simpa using hT)
        · intro hT
          subst hT
          rfl
    rw [hsingle, Finset.sum_singleton]
    by_cases h0 : OMA.S_wpc_entropy_influence_conjecture.fourier f S ^ 2 = 0
    · simp [h0]
    · simp [div_self h0]
  rw [hfilter_eq]
  by_cases hn : 2 ≤ n
  · have hrew :
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card < n),
          OMA.S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
            Real.logb 2 ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card),
              OMA.S_wpc_entropy_influence_conjecture.fourier f T ^ 2) /
              OMA.S_wpc_entropy_influence_conjecture.fourier f S ^ 2) =
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card < n),
          OMA.S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
            Real.log ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card),
              OMA.S_wpc_entropy_influence_conjecture.fourier f T ^ 2) /
              OMA.S_wpc_entropy_influence_conjecture.fourier f S ^ 2)) / Real.log 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Real.logb, mul_div_assoc]
    rw [hrew, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hK n hn f) hlog2.le
  · have hempty :
        Finset.univ.filter (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card < n) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro S _ h
      omega
    rw [hempty, Finset.sum_empty]
    have hI : 0 ≤ OMA.S_wpc_entropy_influence_conjecture.totalInfluence f := by
      unfold OMA.S_wpc_entropy_influence_conjecture.totalInfluence
      exact Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg K) hlog2.le) hI
