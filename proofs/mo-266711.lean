import OMAStatements.S_mo_266711

theorem OMA.solution : type_of% @OMA.S_mo_266711.main := by
  intro α β a c hsum hprod hc
  constructor
  · intro hconj
    rw [Complex.star_def] at hconj
    have hc_eq : c = (Complex.normSq α : ℂ) := by
      rw [← hprod, hconj]
      exact Complex.mul_conj α
    rcases hc with hc0 | hc_norm
    · left
      have hns0 : Complex.normSq α = 0 := by
        have h : (Complex.normSq α : ℂ) = 0 := by
          rw [← hc_eq, hc0]
        exact_mod_cast h
      have hα0 : α = 0 := Complex.normSq_eq_zero.mp hns0
      have ha0 : a = 0 := by
        rw [← hsum, hconj, hα0]
        simp
      exact ⟨hc0, ha0⟩
    · right
      let r : ℝ := Complex.normSq α
      have hc_eq_r : c = (r : ℂ) := by simpa [r] using hc_eq
      have hns_c : Complex.normSq c = r * r := by
        rw [hc_eq_r, Complex.normSq_apply]
        simp [pow_two]
      have hr_sq : r * r = 1 := by
        rw [hns_c] at hc_norm
        exact hc_norm
      have hr_nonneg : 0 ≤ r := by
        simpa [r] using Complex.normSq_nonneg α
      have hr1 : r = 1 := by
        have hsq : r ^ 2 = 1 := by simpa [pow_two] using hr_sq
        rcases sq_eq_one_iff.mp hsq with h | h
        · exact h
        · nlinarith
      have hns_alpha : Complex.normSq α = 1 := by
        simpa [r] using hr1
      have hc1 : c = 1 := by
        rw [hc_eq, hns_alpha]
        norm_num
      have hai : a.im = 0 := by
        rw [← hsum, hconj]
        simp
      have hαre_sq_le : α.re ^ 2 ≤ 1 := by
        have hns := hns_alpha
        rw [Complex.normSq_apply] at hns
        nlinarith [sq_nonneg α.im]
      have hare : a.re = 2 * α.re := by
        rw [← hsum, hconj]
        simp only [Complex.add_re, Complex.conj_re]
        ring
      have haresq : a.re ^ 2 ≤ 4 := by
        rw [hare]
        nlinarith [hαre_sq_le]
      exact ⟨hc1, hai, haresq⟩
  · intro hR
    rcases hR with ⟨hc0, ha0⟩ | ⟨hc1, hai, haresq⟩
    · have hsum0 : α + β = 0 := by
        rw [ha0] at hsum
        exact hsum
      have hβ : β = -α := by
        linear_combination hsum0
      have hprod0 : α * β = 0 := by
        rw [hc0] at hprod
        exact hprod
      have hα0 : α = 0 := by
        rcases mul_eq_zero.mp hprod0 with hα | hβ0
        · exact hα
        · have : -α = 0 := by
            rw [← hβ]
            exact hβ0
          simpa using this
      rw [hβ, hα0]
      simp
    · have hprod1 : α * β = 1 := by
        rw [hc1] at hprod
        exact hprod
      have hsum_re : α.re + β.re = a.re := by
        simpa using congrArg Complex.re hsum
      have hsum_im : α.im + β.im = a.im := by
        simpa using congrArg Complex.im hsum
      have hβim : β.im = -α.im := by
        rw [hai] at hsum_im
        linarith
      have hprod_re : α.re * β.re - α.im * β.im = 1 := by
        have h := congrArg Complex.re hprod1
        simpa [Complex.mul_re] using h
      have hprod_im : α.re * β.im + α.im * β.re = 0 := by
        have h := congrArg Complex.im hprod1
        simpa [Complex.mul_im] using h
      have him_factor : α.im * (β.re - α.re) = 0 := by
        have h := hprod_im
        rw [hβim] at h
        calc
          α.im * (β.re - α.re) = α.re * (-α.im) + α.im * β.re := by ring
          _ = 0 := h
      have hre_eq : β.re = α.re := by
        by_cases hy : α.im = 0
        · have hxu : α.re * β.re = 1 := by
            have h := hprod_re
            rw [hβim, hy] at h
            simpa using h
          have hdiff_sq : (α.re - β.re) ^ 2 = a.re ^ 2 - 4 * (α.re * β.re) := by
            rw [← hsum_re]
            ring
          have hsq_le : (α.re - β.re) ^ 2 ≤ 0 := by
            rw [hdiff_sq, hxu]
            linarith [haresq]
          have hsq_eq : (α.re - β.re) ^ 2 = 0 :=
            le_antisymm hsq_le (sq_nonneg (α.re - β.re))
          have hdiff : α.re - β.re = 0 := sq_eq_zero_iff.mp hsq_eq
          linarith
        · have hfac := him_factor
          rcases mul_eq_zero.mp hfac with hy0 | hdiff
          · exact False.elim (hy hy0)
          · linarith
      apply Complex.ext
      · simpa [Complex.star_def] using hre_eq
      · simpa [Complex.star_def] using hβim
