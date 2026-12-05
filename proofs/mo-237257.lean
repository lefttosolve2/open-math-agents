import OMAStatements.S_mo_237257

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_237257.main := by
  intro Ω _ μ n X c v hX hind hv
  rw [variance_const_mul]
  by_cases hall : ∀ i, X i =ᵐ[μ] 0
  · have hs : (fun ω => ∑ i, X i ω) =ᵐ[μ] 0 := by
      have := ae_all_iff.2 hall
      filter_upwards [this] with ω hω
      simp [hω]
    rw [variance_congr hs, variance_zero]
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp
    · have : v = 0 := by
        rw [← hv ⟨0, hpos⟩, variance_congr (hall ⟨0, hpos⟩), variance_zero]
      simp [this]
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    by_cases hj : ∃ j, j ≠ i
    · obtain ⟨j, hne⟩ := hj
      haveI : IsProbabilityMeasure μ :=
        MemLp.isProbabilityMeasure_of_indepFun (X i) (X j) two_ne_zero ENNReal.ofNat_ne_top
          (hX i) hi (hind i j hne.symm)
      rw [variance_fun_sum hX]
      have key : ∀ a, ∑ b, cov[X a, X b; μ] = v := by
        intro a
        rw [Finset.sum_eq_single a]
        · rw [covariance_self (hX a).aemeasurable, hv]
        · intro b _ hb
          exact (hind a b (Ne.symm hb)).covariance_eq_zero (hX a) (hX b)
        · simp
      simp only [key, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    · push Not at hj
      have hsum : (fun ω => ∑ k, X k ω) = X i := by
        funext ω
        rw [Finset.sum_eq_single i]
        · intro b _ hb; exact absurd (hj b) hb
        · simp
      have hn : n = 1 := by
        have : Fintype.card (Fin n) = 1 := Fintype.card_eq_one_iff.2 ⟨i, hj⟩
        simpa using this
      rw [hsum, hv, hn]
      simp
