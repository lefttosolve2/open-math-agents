import OMAStatements.S_mo_356092

open OMA.S_mo_356092

theorem OMA.solution : type_of% @OMA.S_mo_356092.main := by
  classical
  intro ι s w hw hsumw
  constructor
  · intro f B havg
    unfold momentRatio at havg
    have hbase : ∃ i ∈ s, 0 < w i ∧ f i ≤ B := by
      by_contra h
      have hgt : ∀ j ∈ s, 0 < w j → B < f j := by
        intro j hj hwj
        exact lt_of_not_ge (fun hfj => h ⟨j, hj, hwj, hfj⟩)
      have hex : ∃ i ∈ s, 0 < w i := by
        by_contra h'
        have hzero : ∀ i ∈ s, w i = 0 := by
          intro i hi
          apply le_antisymm
          · exact le_of_not_gt (fun hwi => h' ⟨i, hi, hwi⟩)
          · exact hw i hi
        have hs0 : (∑ i ∈ s, w i) = 0 := Finset.sum_eq_zero hzero
        linarith
      obtain ⟨i, hi, hwi⟩ := hex
      have hle : ∀ j ∈ s, B * w j ≤ w j * f j := by
        intro j hj
        rcases eq_or_lt_of_le (hw j hj) with hj0 | hjpos
        · simp [← hj0]
        · have hfj := hgt j hj hjpos
          calc
            B * w j ≤ f j * w j :=
              mul_le_mul_of_nonneg_right (le_of_lt hfj) (hw j hj)
            _ = w j * f j := mul_comm _ _
      have hstrict : B * w i < w i * f i := by
        calc
          B * w i < f i * w i :=
            mul_lt_mul_of_pos_right (hgt i hi hwi) hwi
          _ = w i * f i := mul_comm _ _
      have hsum : B * (∑ j ∈ s, w j) < ∑ j ∈ s, w j * f j := by
        rw [Finset.mul_sum]
        exact Finset.sum_lt_sum hle ⟨i, hi, hstrict⟩
      have havg' : (∑ j ∈ s, w j * f j) ≤ B * ∑ j ∈ s, w j :=
        (div_le_iff₀ hsumw).mp havg
      linarith
    obtain ⟨i, hi, hwi, hfi⟩ := hbase
    refine ⟨i, hi, hwi, hfi, ?_⟩
    intro hnonneg
    rw [abs_of_nonneg (hnonneg i hi)]
    exact hfi
  · rintro ⟨a, ha, b, hb, hab, hwa, hwb⟩
    intro K hK
    let W : ℝ := ∑ j ∈ s, w j
    let V : ℝ := W - w b
    have hWpos : 0 < W := by
      simpa [W] using hsumw
    have ha' : a ∈ s.erase b := Finset.mem_erase.mpr ⟨hab, ha⟩
    have hEpos : 0 < ∑ j ∈ s.erase b, w j := by
      apply Finset.sum_pos'
      · intro j hj
        exact hw j (Finset.mem_of_mem_erase hj)
      · exact ⟨a, ha', hwa⟩
    have hWEq : (∑ j ∈ s.erase b, w j) + w b = W := by
      simpa [W] using Finset.sum_erase_add s w hb
    have hVpos : 0 < V := by
      dsimp [V]
      linarith
    have hVsum : (∑ j ∈ s.erase b, w j) = V := by
      dsimp [V]
      linarith
    have hwbW : w b ≤ W := by
      have h := hVpos
      dsimp [V] at h
      linarith
    have hVW : V < W := by
      dsimp [V]
      linarith
    have hC : 0 < K + 1 := by linarith
    have hWdivb : 1 ≤ W / w b := by
      apply (le_div_iff₀ hwb).2
      simpa using hwbW
    have hWdivV : 1 < W / V := by
      apply (lt_div_iff₀ hVpos).2
      simpa using hVW
    have hMpos : 0 < (K + 1) * W / V :=
      div_pos (mul_pos hC hWpos) hVpos
    have hKother : K < (K + 1) * W / V := by
      calc
        K < K + 1 := by linarith
        _ < (K + 1) * (W / V) := by
          simpa using mul_lt_mul_of_pos_left hWdivV hC
        _ = (K + 1) * W / V := by ring
    have hbval : 0 ≤ (K + 1) * W / w b :=
      (div_pos (mul_pos hC hWpos) hwb).le
    have hKb : K < (K + 1) * W / w b := by
      have hfactor : K + 1 ≤ (K + 1) * (W / w b) := by
        simpa using mul_le_mul_of_nonneg_left hWdivb hC.le
      calc
        K < K + 1 := by linarith
        _ ≤ (K + 1) * (W / w b) := hfactor
        _ = (K + 1) * W / w b := by ring
    let f : ι → ℝ := fun j =>
      if j = b then -((K + 1) * W / w b) else (K + 1) * W / V
    have hfsum : ∑ j ∈ s, w j * f j = 0 := by
      rw [← Finset.sum_erase_add _ _ hb]
      have hcongr : ∀ j ∈ s.erase b,
          w j * f j = w j * ((K + 1) * W / V) := by
        intro j hj
        have hjb : j ≠ b := Finset.ne_of_mem_erase hj
        simp [f, hjb]
      rw [Finset.sum_congr rfl hcongr]
      simp only [f, if_pos]
      rw [← Finset.sum_mul, hVsum]
      field_simp [hVpos.ne', hwb.ne']
      <;> ring
    have hmoment : momentRatio s w f = 0 := by
      simp [momentRatio, hfsum]
    refine ⟨f, hmoment, ?_⟩
    intro j hj
    by_cases hjb : j = b
    · subst j
      simp only [f, if_pos rfl]
      rw [abs_neg, abs_of_nonneg hbval]
      exact hKb
    · simp only [f, if_neg hjb]
      rw [abs_of_nonneg hMpos.le]
      exact hKother
