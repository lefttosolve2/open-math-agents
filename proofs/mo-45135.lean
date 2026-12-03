import OMAStatements.S_mo_45135

open Polynomial Filter

theorem OMA.solution : type_of% @OMA.S_mo_45135.main := by
  rintro ⟨F,p,hp,hF,hfree⟩
  have hinj : Function.Injective p.eval := by
    intro x y h
    change p.eval x = p.eval y at h
    rw [hF x,hF y] at h
    exact F.symm.injective (add_left_cancel (F.injective h))
  have hmono := p.continuous.strictMono_of_inj hinj
  have hodd : Odd p.natDegree := by
    by_contra hn
    have he : Even p.natDegree := Nat.not_odd_iff_even.mp hn
    let q := p.comp (-X)
    have hd : q.natDegree = p.natDegree := by simp [q,natDegree_comp]
    have hl : q.leadingCoeff = p.leadingCoeff := by
      dsimp only [q]
      rw [leadingCoeff_comp (by simp),leadingCoeff_neg,leadingCoeff_X,he.neg_one_pow,mul_one]
    have hp0 : 0 < p.degree := natDegree_pos_iff_degree_pos.mp (by omega)
    have hq0 : 0 < q.degree := natDegree_pos_iff_degree_pos.mp (by omega)
    have hv (x : ℝ) : q.eval x = p.eval (-x) := by simp [q,eval_comp]
    rcases le_total 0 p.leadingCoeff with h|h
    · have h₁ := (p.tendsto_atTop_of_leadingCoeff_nonneg hp0 h).eventually_gt_atTop (p.eval 0)
      have h₂ := (q.tendsto_atTop_of_leadingCoeff_nonneg hq0 (hl.symm ▸ h)).eventually_gt_atTop (p.eval 0)
      obtain ⟨x,hx,h₁x,h₂x⟩ := ((eventually_gt_atTop (0:ℝ)).and (h₁.and h₂)).exists
      rw [hv] at h₂x
      rcases hmono with hm|hm
      · exact h₂x.not_gt (hm (neg_neg_of_pos hx))
      · exact h₁x.not_gt (hm hx)
    · have h₁ := (p.tendsto_atBot_of_leadingCoeff_nonpos hp0 h).eventually_lt_atBot (p.eval 0)
      have h₂ := (q.tendsto_atBot_of_leadingCoeff_nonpos hq0 (hl.symm ▸ h)).eventually_lt_atBot (p.eval 0)
      obtain ⟨x,hx,h₁x,h₂x⟩ := ((eventually_gt_atTop (0:ℝ)).and (h₁.and h₂)).exists
      rw [hv] at h₂x
      rcases hmono with hm|hm
      · exact h₁x.not_gt (hm hx)
      · exact h₂x.not_gt (hm (neg_neg_of_pos hx))
  let q := p-X
  have hq : Odd q.natDegree := by
    change Odd (p-X).natDegree
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using (show 1 < p.natDegree by omega))]
    exact hodd
  have hnone : ∀ x, ¬q.IsRoot x := by
    intro x h
    exact hfree x (sub_eq_zero.mp (by simpa [q,Polynomial.IsRoot] using h))
  have hleft : ∀ y, q.IsRoot y → y < 0 := fun y hy => (hnone y hy).elim
  have hright : ∀ y, q.IsRoot y → 0 < y := fun y hy => (hnone y hy).elim
  rcases le_total 0 q.leadingCoeff with h|h
  · have h₁ := zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg hleft h
    have h₂ := zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg hright h
    rw [Int.negOnePow_odd _ (by exact_mod_cast hq)] at h₂
    norm_num at h₂
    linarith
  · have h₁ := eval_lt_zero_of_roots_lt_of_leadingCoeff_nonpos hleft h
    have h₂ := negOnePow_mul_eval_lt_zero_of_lt_roots_of_leadingCoeff_nonpos hright h
    rw [Int.negOnePow_odd _ (by exact_mod_cast hq)] at h₂
    norm_num at h₂
    linarith
