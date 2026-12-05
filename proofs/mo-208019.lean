import OMAStatements.S_mo_208019

-- Problem: mo-208019
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_208019.main := by
  intro n
  have hle : ∀ (c : Fin (n + 1) → ℝ) (i : Fin (n + 1)), c i ≤ OMA.S_mo_208019.edge c := by
    intro c i
    unfold OMA.S_mo_208019.edge
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem c (Finset.mem_univ i))
  have hmem : ∀ c : Fin (n + 1) → ℝ, ∃ i, c i = OMA.S_mo_208019.edge c := by
    intro c
    have h := Finset.max'_mem (Finset.univ.image c)
      ⟨c 0, Finset.mem_image_of_mem c (Finset.mem_univ _)⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    exact ⟨i, hi⟩
  have hlow : ∀ (c : Fin (n + 1) → ℝ) (z : ℝ), OMA.S_mo_208019.edge c < z →
      1 / (z - OMA.S_mo_208019.edge c) ≤ OMA.S_mo_208019.cauchy c z := by
    intro c z hz
    obtain ⟨i0, hi0⟩ := hmem c
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), 0 ≤ 1 / (z - c i) := by
      intro i _
      have h1 := hle c i
      have h2 : 0 < z - c i := by linarith
      positivity
    have h3 := Finset.single_le_sum (f := fun i => 1 / (z - c i)) hnn (Finset.mem_univ i0)
    rw [hi0] at h3
    exact h3
  have hupp : ∀ (c : Fin (n + 1) → ℝ) (z : ℝ), OMA.S_mo_208019.edge c < z →
      OMA.S_mo_208019.cauchy c z ≤ ((n : ℝ) + 1) / (z - OMA.S_mo_208019.edge c) := by
    intro c z hz
    have h1 : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))),
        1 / (z - c i) ≤ 1 / (z - OMA.S_mo_208019.edge c) := by
      intro i _
      have h0 := hle c i
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 : ((n + 1 : ℕ) : ℝ) * (1 / (z - OMA.S_mo_208019.edge c)) = ((n : ℝ) + 1) / (z - OMA.S_mo_208019.edge c) := by
      push_cast
      ring
    rw [h3] at h2
    exact h2
  have hanti : ∀ (c : Fin (n + 1) → ℝ) (x y : ℝ), OMA.S_mo_208019.edge c < x → x < y →
      OMA.S_mo_208019.cauchy c y < OMA.S_mo_208019.cauchy c x := by
    intro c x y hx hxy
    unfold OMA.S_mo_208019.cauchy
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro i _
    have h0 := hle c i
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hsep : ∀ (c d : Fin (n + 1) → ℝ), OMA.S_mo_208019.edge d < OMA.S_mo_208019.edge c →
      ∃ z, max (OMA.S_mo_208019.edge c) (OMA.S_mo_208019.edge d) < z ∧ OMA.S_mo_208019.cauchy d z < OMA.S_mo_208019.cauchy c z := by
    intro c d hdc
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hδpos : 0 < (OMA.S_mo_208019.edge c - OMA.S_mo_208019.edge d) / ((n : ℝ) + 1) := div_pos (by linarith) hn
    have hδ : ((n : ℝ) + 1) * ((OMA.S_mo_208019.edge c - OMA.S_mo_208019.edge d) / ((n : ℝ) + 1)) = OMA.S_mo_208019.edge c - OMA.S_mo_208019.edge d := by
      field_simp
    generalize (OMA.S_mo_208019.edge c - OMA.S_mo_208019.edge d) / ((n : ℝ) + 1) = δ at hδpos hδ
    refine ⟨OMA.S_mo_208019.edge c + δ, by rw [max_eq_left hdc.le]; linarith, ?_⟩
    have h1 := hlow c (OMA.S_mo_208019.edge c + δ) (by linarith)
    have h2 := hupp d (OMA.S_mo_208019.edge c + δ) (by linarith)
    have h3 : ((n : ℝ) + 1) / (OMA.S_mo_208019.edge c + δ - OMA.S_mo_208019.edge d) < 1 / (OMA.S_mo_208019.edge c + δ - OMA.S_mo_208019.edge c) := by
      rw [add_sub_cancel_left, div_lt_div_iff₀ (by linarith) hδpos]
      linarith
    linarith
  intro a b
  refine ⟨?_, ?_⟩
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨z, hz, hzlt⟩ := hsep b a hlt
      have h1 := h z (by rw [max_comm]; exact hz)
      linarith
    · obtain ⟨z, hz, hzlt⟩ := hsep a b hgt
      have h1 := h z hz
      linarith
  · intro e he
    have hbounds : ∀ (c : Fin (n + 1) → ℝ) (x : ℝ), OMA.S_mo_208019.IsLevel c e x →
        1 / e ≤ x - OMA.S_mo_208019.edge c ∧ x - OMA.S_mo_208019.edge c ≤ ((n : ℝ) + 1) / e := by
      intro c x hx
      obtain ⟨hx1, hx2⟩ := hx
      have ht : 0 < x - OMA.S_mo_208019.edge c := by linarith
      have h1 := hlow c x hx1
      have h2 := hupp c x hx1
      rw [hx2] at h1 h2
      rw [div_le_iff₀ ht] at h1
      rw [le_div_iff₀ ht] at h2
      constructor
      · rw [div_le_iff₀ he]
        linarith
      · rw [le_div_iff₀ he]
        linarith
    refine ⟨?_, ?_⟩
    · have hx1 : OMA.S_mo_208019.edge a < OMA.S_mo_208019.edge a + 1 / e := by
        have h0 : 0 < 1 / e := by positivity
        linarith
      have hx12 : OMA.S_mo_208019.edge a + 1 / e ≤ OMA.S_mo_208019.edge a + ((n : ℝ) + 1) / e := by
        have h0 : 1 / e ≤ ((n : ℝ) + 1) / e :=
          div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) n]) he.le
        linarith
      have hcont : ContinuousOn (OMA.S_mo_208019.cauchy a)
          (Set.Icc (OMA.S_mo_208019.edge a + 1 / e) (OMA.S_mo_208019.edge a + ((n : ℝ) + 1) / e)) := by
        show ContinuousOn (fun z => ∑ i, 1 / (z - a i)) _
        apply continuousOn_finsetSum
        intro i _
        apply ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_const)
        intro z hz
        have h0 := hle a i
        have h1 := hz.1
        have h2 : 0 < z - a i := by linarith
        exact h2.ne'
      have hf1 : e ≤ OMA.S_mo_208019.cauchy a (OMA.S_mo_208019.edge a + 1 / e) := by
        have h0 := hlow a _ hx1
        rw [add_sub_cancel_left, one_div_one_div] at h0
        exact h0
      have hf2 : OMA.S_mo_208019.cauchy a (OMA.S_mo_208019.edge a + ((n : ℝ) + 1) / e) ≤ e := by
        have h0 := hupp a (OMA.S_mo_208019.edge a + ((n : ℝ) + 1) / e) (lt_of_lt_of_le hx1 hx12)
        rw [add_sub_cancel_left] at h0
        have h4 : ((n : ℝ) + 1) / (((n : ℝ) + 1) / e) = e := by
          have hn : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp
        rw [h4] at h0
        exact h0
      obtain ⟨z, hz, hze⟩ := intermediate_value_Icc' hx12 hcont ⟨hf2, hf1⟩
      have hzl : OMA.S_mo_208019.IsLevel a e z := by
        unfold OMA.S_mo_208019.IsLevel
        exact ⟨lt_of_lt_of_le hx1 hz.1, hze⟩
      refine ⟨z, hzl, ?_⟩
      intro y hy
      obtain ⟨hy1, hy2⟩ := hy
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h0 := hanti a y z hy1 hlt
        rw [hze, hy2] at h0
        exact lt_irrefl _ h0
      · have h0 := hanti a z y (lt_of_lt_of_le hx1 hz.1) hgt
        rw [hze, hy2] at h0
        exact lt_irrefl _ h0
    · intro x y hx hy
      obtain ⟨hx1, hx2⟩ := hbounds a x hx
      obtain ⟨hy1, hy2⟩ := hbounds b y hy
      have h5 : ((n : ℝ) + 1) / e - 1 / e = n / e := by ring
      rw [abs_le]
      constructor <;> linarith
