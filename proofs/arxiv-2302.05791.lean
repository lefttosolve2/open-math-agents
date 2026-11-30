import OMAStatements.S_arxiv_2302_05791

open OMA.S_arxiv_2302_05791

namespace OMA.P_arxiv_2302_05791

theorem solve_eq (m1 m2 m3 m4 m5 θ1 θ2 θ3 θ4 θ5 : ℝ) (h1 : 0 < m1) (h2 : 0 < m2) (h3 : 0 < m3)
    (h4 : 0 < m4) (h5 : 0 < m5) (s1 : m1 + m3 + m5 = 1) (s2 : m2 + m4 = 1) (hv : m2 + m5 < 1)
    (h : LinSys m1 m2 m3 m4 m5 θ1 θ2 θ3 θ4 θ5) :
    θ5 = m5 * (m4 * θ1 - θ4) / (m4 - m5) ∧ θ3 = θ4 + (m3 / m5) * θ5 ∧
      θ2 = θ1 - (m1 / m5) * θ5 := by
  obtain ⟨e1, e2, e3⟩ := h
  have E1 : m1 * (θ4 - θ3) - m3 * (θ2 - θ1) = 0 := by
    have : m1 * (θ4 - θ3) - m3 * (θ2 - θ1) =
        (m1 * m3) * ((1 / m3) * (θ4 - θ3) - (1 / m1) * (θ2 - θ1)) := by
      field_simp
    rw [this, e1, mul_zero]
  have E2 : -m3 * θ5 - m5 * (θ4 - θ3) = 0 := by
    have : -m3 * θ5 - m5 * (θ4 - θ3) =
        (m3 * m5) * (-(1 / m5) * θ5 - (1 / m3) * (θ4 - θ3)) := by
      field_simp
    rw [this, e2, mul_zero]
  have E3 : m4 * (θ3 - θ2) - m2 * (θ5 - θ4) = 0 := by
    have : m4 * (θ3 - θ2) - m2 * (θ5 - θ4) =
        (m2 * m4) * ((1 / m2) * (θ3 - θ2) - (1 / m4) * (θ5 - θ4)) := by
      field_simp
    rw [this, e3, mul_zero]
  have hm1 : m1 = 1 - m3 - m5 := by linarith
  have hm2 : m2 = 1 - m4 := by linarith
  subst hm1 hm2
  have hd : 0 < m4 - m5 := by linarith
  have T : m3 * (θ5 * (m4 - m5) - m5 * (m4 * θ1 - θ4)) = 0 := by
    linear_combination (m3 * m5) * E3 - m4 * (1 - m5) * E2 - m4 * m5 * E1
  have T' : θ5 * (m4 - m5) - m5 * (m4 * θ1 - θ4) = 0 := by
    rcases mul_eq_zero.mp T with h | h
    · linarith
    · exact h
  have r5 : θ5 = m5 * (m4 * θ1 - θ4) / (m4 - m5) := by
    field_simp; linarith
  refine ⟨r5, ?_, ?_⟩
  · field_simp; linarith
  · have U : m3 * (m5 * (θ2 - θ1) + (1 - m3 - m5) * θ5) = 0 := by
      linear_combination (-m5) * E1 - (1 - m3 - m5) * E2
    have U' : m5 * (θ2 - θ1) + (1 - m3 - m5) * θ5 = 0 := by
      rcases mul_eq_zero.mp U with h | h
      · linarith
      · exact h
    field_simp; linarith

theorem sol_ok (m1 m2 m3 m4 m5 θ1 θ4 : ℝ) (h1 : 0 < m1) (h2 : 0 < m2) (h3 : 0 < m3)
    (h4 : 0 < m4) (h5 : 0 < m5) (s1 : m1 + m3 + m5 = 1) (s2 : m2 + m4 = 1) (hv : m2 + m5 < 1) :
    LinSys m1 m2 m3 m4 m5 θ1 (θ1 - (m1 / m5) * (m5 * (m4 * θ1 - θ4) / (m4 - m5)))
      (θ4 + (m3 / m5) * (m5 * (m4 * θ1 - θ4) / (m4 - m5))) θ4
      (m5 * (m4 * θ1 - θ4) / (m4 - m5)) := by
  have hm1 : m1 = 1 - m3 - m5 := by linarith
  have hm2 : m2 = 1 - m4 := by linarith
  subst hm1 hm2
  have hd : m4 - m5 ≠ 0 := by intro h; linarith
  have hm1' : 1 - m3 - m5 ≠ 0 := by intro h; linarith
  have hm2' : 1 - m4 ≠ 0 := by intro h; linarith
  refine ⟨?_, ?_, ?_⟩
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring

theorem ThetaL_eq (m1 m4 m5 : ℝ) (h1 : 0 < m1) (h5 : 0 < m5) :
    ThetaL m1 m4 m5 = {p : ℝ × ℝ | p.1 < 0 ∧ p.2 < 0 ∧
      p.2 < (m4 - (m4 - m5) / m1) * p.1 ∧ m4 * p.1 < p.2} := by
  have hL : m4 - ((1 / m5) * m4 - 1) / (m1 * (1 / m5)) = m4 - (m4 - m5) / m1 := by
    field_simp
  ext ⟨a, b⟩
  simp only [ThetaL, Set.mem_ofPred_eq, hL]
  constructor
  · rintro ⟨ha, hb, hl, hu⟩
    exact ⟨ha, hb, (lt_div_iff_of_neg ha).mp hl, (div_lt_iff_of_neg ha).mp hu⟩
  · rintro ⟨ha, hb, hl, hu⟩
    exact ⟨ha, hb, (lt_div_iff_of_neg ha).mpr hl, (div_lt_iff_of_neg ha).mpr hu⟩

theorem mainT : ∀ m1 m2 m3 m4 m5 : ℝ, 0 < m1 → 0 < m2 → 0 < m3 → 0 < m4 → 0 < m5 →
    m1 + m3 + m5 = 1 → m2 + m4 = 1 → m2 + m5 < 1 →
    (∀ θ1 θ4 : ℝ, ∃! h : ℝ × ℝ × ℝ, LinSys m1 m2 m3 m4 m5 θ1 h.1 h.2.1 θ4 h.2.2) ∧
    (ThetaL m1 m4 m5).Nonempty ∧ IsOpen (ThetaL m1 m4 m5) ∧
    (∀ θ1 θ4 θ2 θ3 θ5 : ℝ, (θ1, θ4) ∈ ThetaL m1 m4 m5 →
      LinSys m1 m2 m3 m4 m5 θ1 θ2 θ3 θ4 θ5 → θ2 < 0 ∧ θ3 < 0 ∧ θ5 < 0) := by
  intro m1 m2 m3 m4 m5 h1 h2 h3 h4 h5 s1 s2 hv
  have hd : 0 < m4 - m5 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ1 θ4
    refine ⟨(θ1 - (m1 / m5) * (m5 * (m4 * θ1 - θ4) / (m4 - m5)),
      θ4 + (m3 / m5) * (m5 * (m4 * θ1 - θ4) / (m4 - m5)), m5 * (m4 * θ1 - θ4) / (m4 - m5)),
      sol_ok m1 m2 m3 m4 m5 θ1 θ4 h1 h2 h3 h4 h5 s1 s2 hv, ?_⟩
    rintro ⟨θ2, θ3, θ5⟩ hs
    obtain ⟨r5, r3, r2⟩ := solve_eq m1 m2 m3 m4 m5 θ1 θ2 θ3 θ4 θ5 h1 h2 h3 h4 h5 s1 s2 hv hs
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, r5⟩
    · rw [r2, r5]
    · rw [r3, r5]
  · rw [ThetaL_eq m1 m4 m5 h1 h5]
    set L := m4 - (m4 - m5) / m1 with hL
    have hLm : L < m4 := by
      have : 0 < (m4 - m5) / m1 := div_pos hd h1
      linarith
    set c := (max L 0 + m4) / 2 with hc
    have hc1 : max L 0 < c := by
      have := max_lt hLm h4
      rw [hc]; linarith
    have hc2 : c < m4 := by
      have := max_lt hLm h4
      rw [hc]; linarith
    have hc0 : 0 < c := lt_of_le_of_lt (le_max_right _ _) hc1
    have hcL : L < c := lt_of_le_of_lt (le_max_left _ _) hc1
    refine ⟨(-1, -c), ?_⟩
    simp only [Set.mem_ofPred_eq]
    refine ⟨by norm_num, by linarith, by linarith, by linarith⟩
  · rw [ThetaL_eq m1 m4 m5 h1 h5]
    have e : {p : ℝ × ℝ | p.1 < 0 ∧ p.2 < 0 ∧ p.2 < (m4 - (m4 - m5) / m1) * p.1 ∧ m4 * p.1 < p.2} =
        {p : ℝ × ℝ | p.1 < 0} ∩ {p : ℝ × ℝ | p.2 < 0} ∩
          {p : ℝ × ℝ | p.2 < (m4 - (m4 - m5) / m1) * p.1} ∩ {p : ℝ × ℝ | m4 * p.1 < p.2} := by
      ext p; simp [and_assoc]
    rw [e]
    refine ((IsOpen.inter (IsOpen.inter ?_ ?_) ?_)).inter ?_
    · exact isOpen_lt continuous_fst continuous_const
    · exact isOpen_lt continuous_snd continuous_const
    · exact isOpen_lt continuous_snd (continuous_const.mul continuous_fst)
    · exact isOpen_lt (continuous_const.mul continuous_fst) continuous_snd
  · intro θ1 θ4 θ2 θ3 θ5 hmem hs
    rw [ThetaL_eq m1 m4 m5 h1 h5] at hmem
    obtain ⟨ha, hb, hl, hu⟩ := hmem
    obtain ⟨r5, r3, r2⟩ := solve_eq m1 m2 m3 m4 m5 θ1 θ2 θ3 θ4 θ5 h1 h2 h3 h4 h5 s1 s2 hv hs
    have n5 : θ5 < 0 := by
      rw [r5]
      apply div_neg_of_neg_of_pos _ hd
      exact mul_neg_of_pos_of_neg h5 (by linarith)
    refine ⟨?_, ?_, n5⟩
    · rw [r2, r5]
      have hl' : m1 * θ4 < (m1 * m4 - (m4 - m5)) * θ1 := by
        have e : (m4 - (m4 - m5) / m1) * θ1 * m1 = (m1 * m4 - (m4 - m5)) * θ1 := by
          field_simp
        nlinarith
      have key : θ1 * (m4 - m5) < m1 * (m4 * θ1 - θ4) := by nlinarith
      have e2 : θ1 - m1 / m5 * (m5 * (m4 * θ1 - θ4) / (m4 - m5)) =
          (θ1 * (m4 - m5) - m1 * (m4 * θ1 - θ4)) / (m4 - m5) := by
        field_simp
      rw [e2]
      exact div_neg_of_neg_of_pos (by linarith) hd
    · rw [r3]
      have : 0 < m3 / m5 := div_pos h3 h5
      nlinarith

end OMA.P_arxiv_2302_05791

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_05791.main := OMA.P_arxiv_2302_05791.mainT
