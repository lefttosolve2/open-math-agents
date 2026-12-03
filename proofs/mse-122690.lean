import OMAStatements.S_mse_122690

open OMA.S_mse_122690 in
theorem OMA.solution : type_of% @OMA.S_mse_122690.main := by
  classical
  intro L M P Q A B a₁ a₀ b₁ b₀ x answer
  have hA : ∀ a u, u.length ≤ P.eval x.length → A a x u = true → (a = true ↔ L x) := by
    intro a u hu h
    cases a
    · have := (a₀ x).2 ⟨u, hu, h⟩
      simpa using this
    · have := (a₁ x).2 ⟨u, hu, h⟩
      simpa using this
  have hB : ∀ b v, v.length ≤ Q.eval x.length → B b x v = true → (b = true ↔ M x) := by
    intro b v hv h
    cases b
    · have := (b₀ x).2 ⟨v, hv, h⟩
      simpa using this
    · have := (b₁ x).2 ⟨v, hv, h⟩
      simpa using this
  have exA : ∃ a u, u.length ≤ P.eval x.length ∧ A a x u = true ∧ (a = true ↔ L x) := by
    by_cases hL : L x
    · obtain ⟨u, hu, h⟩ := (a₁ x).1 hL
      exact ⟨true, u, hu, h, by simp [hL]⟩
    · obtain ⟨u, hu, h⟩ := (a₀ x).1 hL
      exact ⟨false, u, hu, h, by simp [hL]⟩
  have exB : ∃ b v, v.length ≤ Q.eval x.length ∧ B b x v = true ∧ (b = true ↔ M x) := by
    by_cases hM : M x
    · obtain ⟨v, hv, h⟩ := (b₁ x).1 hM
      exact ⟨true, v, hv, h, by simp [hM]⟩
    · obtain ⟨v, hv, h⟩ := (b₀ x).1 hM
      exact ⟨false, v, hv, h, by simp [hM]⟩
  constructor
  · intro hlhs
    obtain ⟨a, u, hu, hAu, ha⟩ := exA
    obtain ⟨b, v, hv, hBv, hb⟩ := exB
    refine ⟨u, v, a, b, hu, hv, ?_, ?_⟩
    · simp only [Polynomial.eval_add, Polynomial.eval_C]
      omega
    · simp only [combine, hAu, hBv, Bool.and_true]
      cases a <;> cases b <;> cases answer <;> simp_all
  · rintro ⟨u, v, a, b, hu, hv, -, hc⟩
    simp only [combine, Bool.and_eq_true] at hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    have ha := hA a u hu h2
    have hb := hB b v hv h3
    cases a <;> cases b <;> cases answer <;> simp_all
