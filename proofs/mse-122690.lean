import OMAStatements.S_mse_122690

open OMA.S_mse_122690

theorem OMA.solution : type_of% @OMA.S_mse_122690.main := by
  classical
  intro L M P Q A B a₁ a₀ b₁ b₀ x answer
  have length_bound (u v : Bits)
      (hu : u.length ≤ P.eval x.length)
      (hv : v.length ≤ Q.eval x.length) :
      u.length + v.length + 2 ≤ (P + Q + Polynomial.C 2).eval x.length := by
    simp only [Polynomial.eval_add, Polynomial.eval_C]
    omega
  constructor
  · intro h
    by_cases hL : L x
    · by_cases hM : M x
      · obtain ⟨u, hu, hAu⟩ := (a₁ x).mp hL
        obtain ⟨v, hv, hBv⟩ := (b₁ x).mp hM
        refine ⟨u, v, true, true, hu, hv, length_bound u v hu hv, ?_⟩
        cases answer <;> simp_all [combine]
      · obtain ⟨u, hu, hAu⟩ := (a₁ x).mp hL
        obtain ⟨v, hv, hBv⟩ := (b₀ x).mp hM
        refine ⟨u, v, true, false, hu, hv, length_bound u v hu hv, ?_⟩
        cases answer <;> simp_all [combine]
    · by_cases hM : M x
      · obtain ⟨u, hu, hAu⟩ := (a₀ x).mp hL
        obtain ⟨v, hv, hBv⟩ := (b₁ x).mp hM
        refine ⟨u, v, false, true, hu, hv, length_bound u v hu hv, ?_⟩
        cases answer <;> simp_all [combine]
      · obtain ⟨u, hu, hAu⟩ := (a₀ x).mp hL
        obtain ⟨v, hv, hBv⟩ := (b₀ x).mp hM
        refine ⟨u, v, false, false, hu, hv, length_bound u v hu hv, ?_⟩
        cases answer <;> simp_all [combine]
  · rintro ⟨u, v, a, b, hu, hv, _hbound, hcert⟩
    simp only [combine, Bool.and_eq_true] at hcert
    obtain ⟨⟨hab, hA⟩, hB⟩ := hcert
    have hLa : L x ↔ a = true := by
      cases a with
      | false =>
          have hnL : ¬ L x := (a₀ x).mpr ⟨u, hu, hA⟩
          simp [hnL]
      | true =>
          have hL : L x := (a₁ x).mpr ⟨u, hu, hA⟩
          simp [hL]
    have hMb : M x ↔ b = true := by
      cases b with
      | false =>
          have hnM : ¬ M x := (b₀ x).mpr ⟨v, hv, hB⟩
          simp [hnM]
      | true =>
          have hM : M x := (b₁ x).mpr ⟨v, hv, hB⟩
          simp [hM]
    cases a <;> cases b <;> cases answer <;> simp_all
