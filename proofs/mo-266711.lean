import OMAStatements.S_mo_266711

theorem OMA.solution : type_of% @OMA.S_mo_266711.main := by
  intro α β a c hsum hmul hc
  have sumRe := congrArg Complex.re hsum
  have sumIm := congrArg Complex.im hsum
  have mulRe := congrArg Complex.re hmul
  have mulIm := congrArg Complex.im hmul
  simp only [Complex.add_re] at sumRe
  simp only [Complex.add_im] at sumIm
  simp only [Complex.mul_re] at mulRe
  simp only [Complex.mul_im] at mulIm
  have starRe : (star α).re = α.re := rfl
  have starIm : (star α).im = -α.im := rfl
  constructor
  · intro h
    subst β
    simp only [starRe, starIm] at sumRe sumIm mulRe mulIm
    have him : c.im = 0 := by linarith
    have hnonneg : 0 ≤ c.re := by
      nlinarith [sq_nonneg α.re, sq_nonneg α.im]
    rcases hc with hc | hc
    · left
      have hzero : c.re = 0 := by simp [hc]
      have hr : α.re = 0 := by
        have hs : α.re * α.re = 0 := by nlinarith [sq_nonneg α.re, sq_nonneg α.im]
        exact (mul_eq_zero.mp hs).elim id id
      have hi : α.im = 0 := by
        have hs : α.im * α.im = 0 := by nlinarith [sq_nonneg α.re, sq_nonneg α.im]
        exact (mul_eq_zero.mp hs).elim id id
      refine ⟨hc, Complex.ext ?_ ?_⟩ <;> simp <;> linarith
    · right
      rw [Complex.normSq_apply, him] at hc
      have hr : c.re = 1 := by
        have hprod : (c.re - 1) * (c.re + 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp hprod with h | h <;> linarith
      refine ⟨Complex.ext (by simpa using hr) (by simpa using him), by linarith, ?_⟩
      rw [← sumRe]
      nlinarith [sq_nonneg α.im]
  · intro h
    rcases h with ⟨hc, ha⟩ | ⟨hc, ha, hbound⟩
    · rw [hc, mul_eq_zero] at hmul
      rcases hmul with hα | hβ
      · simp_all
      · simp_all
    · rw [hc] at mulRe mulIm
      simp only [Complex.one_re, Complex.one_im] at mulRe mulIm
      have hi : β.im = -α.im := by linarith
      rw [hi] at mulRe mulIm
      rw [← sumRe] at hbound
      have hr : β.re = α.re := by
        rcases mul_eq_zero.mp (show α.im * (β.re - α.re) = 0 by linarith) with hz | hz
        · rw [hz] at mulRe
          have hs : (β.re - α.re) * (β.re - α.re) = 0 := by
            nlinarith [sq_nonneg (β.re - α.re)]
          rcases mul_eq_zero.mp hs with h | h <;> linarith
        · linarith
      exact Complex.ext (by simpa only [starRe] using hr)
        (by simpa only [starIm] using hi)
