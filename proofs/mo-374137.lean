import OMAStatements.S_mo_374137

open Module OMA.S_mo_374137

theorem OMA.dep (a b c d : ℂ) : ¬ LinearIndependent ℂ (w a b c d) := by
  intro h
  rw [Fintype.linearIndependent_iff] at h
  have h1 := h ![c, d, -a, -b] (by
    ext i
    fin_cases i <;> simp [w, Fin.sum_univ_four] <;> ring)
  have hc : c = 0 := by simpa using h1 0
  have hd : d = 0 := by simpa using h1 1
  have ha : a = 0 := by simpa using h1 2
  have hb : b = 0 := by simpa using h1 3
  subst hc hd ha hb
  have h2 := h (fun _ => 1) (by
    ext i
    fin_cases i <;> simp [w, Fin.sum_univ_four])
  simpa using h2 0

theorem OMA.li1 (a b c d : ℂ) (hab : ¬ (a = 0 ∧ b = 0)) (hd : d ≠ 0) :
    LinearIndependent ℂ (![![a, b, 0, 0], ![c, 0, d, 0], ![0, c, 0, d]] : Fin 3 → Fin 4 → ℂ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have e0 : g 0 * a + g 1 * c = 0 := by simpa [Fin.sum_univ_three] using congrFun hg 0
  have e1 : g 0 * b + g 2 * c = 0 := by simpa [Fin.sum_univ_three] using congrFun hg 1
  have e2 : g 1 * d = 0 := by simpa [Fin.sum_univ_three] using congrFun hg 2
  have e3 : g 2 * d = 0 := by simpa [Fin.sum_univ_three] using congrFun hg 3
  have g1 : g 1 = 0 := by
    rcases mul_eq_zero.mp e2 with h | h
    · exact h
    · exact absurd h hd
  have g2 : g 2 = 0 := by
    rcases mul_eq_zero.mp e3 with h | h
    · exact h
    · exact absurd h hd
  rw [g1, zero_mul, add_zero] at e0
  rw [g2, zero_mul, add_zero] at e1
  have g0 : g 0 = 0 := by
    by_contra h0
    apply hab
    constructor
    · rcases mul_eq_zero.mp e0 with h | h
      · exact absurd h h0
      · exact h
    · rcases mul_eq_zero.mp e1 with h | h
      · exact absurd h h0
      · exact h
  intro i
  fin_cases i
  · exact g0
  · exact g1
  · exact g2

theorem OMA.li2 (a b c d : ℂ) (hab : ¬ (a = 0 ∧ b = 0)) (hc : c ≠ 0) :
    LinearIndependent ℂ (![![0, 0, a, b], ![c, 0, d, 0], ![0, c, 0, d]] : Fin 3 → Fin 4 → ℂ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have e0 : g 1 * c = 0 := by simpa [Fin.sum_univ_three] using congrFun hg 0
  have e1 : g 2 * c = 0 := by simpa [Fin.sum_univ_three] using congrFun hg 1
  have e2 : g 0 * a + g 1 * d = 0 := by simpa [Fin.sum_univ_three] using congrFun hg 2
  have e3 : g 0 * b + g 2 * d = 0 := by simpa [Fin.sum_univ_three] using congrFun hg 3
  have g1 : g 1 = 0 := by
    rcases mul_eq_zero.mp e0 with h | h
    · exact h
    · exact absurd h hc
  have g2 : g 2 = 0 := by
    rcases mul_eq_zero.mp e1 with h | h
    · exact h
    · exact absurd h hc
  rw [g1, zero_mul, add_zero] at e2
  rw [g2, zero_mul, add_zero] at e3
  have g0 : g 0 = 0 := by
    by_contra h0
    apply hab
    constructor
    · rcases mul_eq_zero.mp e2 with h | h
      · exact absurd h h0
      · exact h
    · rcases mul_eq_zero.mp e3 with h | h
      · exact absurd h h0
      · exact h
  intro i
  fin_cases i
  · exact g0
  · exact g1
  · exact g2

theorem OMA.solution : type_of% @OMA.S_mo_374137.main := by
  intro a b c d
  refine ⟨OMA.dep a b c d, ?_⟩
  intro hab hcd
  have hle : finrank ℂ (Submodule.span ℂ (Set.range (w a b c d))) ≤ 3 := by
    have h4 : finrank ℂ (Submodule.span ℂ (Set.range (w a b c d))) ≤ Fintype.card (Fin 4) :=
      finrank_range_le_card (R := ℂ) (w a b c d)
    have hne : Fintype.card (Fin 4) ≠ finrank ℂ (Submodule.span ℂ (Set.range (w a b c d))) :=
      fun h => OMA.dep a b c d (linearIndependent_iff_card_eq_finrank_span.mpr h)
    rw [Fintype.card_fin] at h4 hne
    omega
  have hge : 3 ≤ finrank ℂ (Submodule.span ℂ (Set.range (w a b c d))) := by
    by_cases hd : d = 0
    · have hc : c ≠ 0 := fun h => hcd ⟨h, hd⟩
      have h3 := finrank_span_eq_card (OMA.li2 a b c d hab hc)
      rw [Fintype.card_fin] at h3
      refine le_trans (le_of_eq h3.symm) (Submodule.finrank_mono (Submodule.span_mono ?_))
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    · have h3 := finrank_span_eq_card (OMA.li1 a b c d hab hd)
      rw [Fintype.card_fin] at h3
      refine le_trans (le_of_eq h3.symm) (Submodule.finrank_mono (Submodule.span_mono ?_))
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  omega
