import OMAStatements.S_mo_334607

theorem OMA.solution : type_of% @OMA.S_mo_334607.main := by
  intro F _ _ _ K E Γ _ v _ Ω j c
  rintro ⟨D, _, hD⟩
  have hDX : D (j (c Polynomial.X)) = 1 := by
    have h := hD Polynomial.X 1 one_ne_zero
    simpa only [map_one, div_one, Polynomial.derivative_X, Polynomial.derivative_one, mul_one,
      mul_zero, sub_zero, one_pow] using h
  let q : ℕ := Fintype.card F
  have hq_pos : 0 < q := Fintype.card_pos
  have hq_F : q • (1 : F) = 0 := card_nsmul_eq_zero
  let f : F →+* Ω := j.comp (c.comp Polynomial.C)
  have hq_Ω : q • (1 : Ω) = 0 := by
    rw [← map_one f, ← map_nsmul, hq_F, map_zero]
  have hq_cast : (q : Ω) = 0 := by
    rw [← mul_one (q : Ω), ← nsmul_eq_mul, hq_Ω]
  obtain ⟨α, hα⟩ :=
    IsAlgClosed.exists_pow_nat_eq (algebraMap K E (algebraMap (RatFunc F) K (c Polynomial.X)))
      hq_pos
  let β : Ω := algebraMap E Ω α
  have hβ : β ^ q = j (c Polynomial.X) := by
    dsimp only [β, j]
    rw [← map_pow, hα]
    rfl
  have h0 : D (j (c Polynomial.X)) = 0 := by
    rw [← hβ, D.leibniz_pow β q, nsmul_eq_mul, hq_cast, zero_mul]
  have h10 : (1 : Ω) = 0 := hDX.symm.trans h0
  let _ : Valued E Γ := Valued.mk' v
  have h10E : (1 : E) = 0 :=
    UniformSpace.Completion.coe_injective E (by
      simpa only [UniformSpace.Completion.coe_one, UniformSpace.Completion.coe_zero] using h10)
  exact one_ne_zero h10E
