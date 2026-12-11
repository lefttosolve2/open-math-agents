import OMAStatements.S_oeis_a220781

/-!
Two finite-dimensional instances of the Schanuel Subset Conjecture suffice.
The argument follows Marques and Sondow, arXiv:1212.6931, the remark after
Theorem 2 and the logarithm argument in Section 4. The Hermite–Lindemann
consequence for `log 2` is isolated as a separate input.
-/

namespace OMA.R_oeis_a220781_R1

private noncomputable def a : ℝ := Real.log 2
private noncomputable def b : ℝ := Real.log a

private theorem a_pos : 0 < a := Real.log_pos (by norm_num)
private theorem exp_a : Real.exp a = 2 := Real.exp_log (by norm_num)
private theorem exp_b : Real.exp b = a := Real.exp_log a_pos

private def subsetInstance (n : ℕ) : Prop :=
  ∀ (x y : Fin n → ℝ), LinearIndependent ℚ x →
    Set.range y ⊆ Set.range x ∪ Set.range (Real.exp ∘ x) →
    Set.range x ∪ Set.range (Real.exp ∘ x) ⊆ IntermediateField.adjoin ℚ (Set.range y) →
    AlgebraicIndependent ℚ y

private theorem pair_independent (ha : Transcendental ℚ a) :
    LinearIndependent ℚ (![a, b] : Fin 2 → ℝ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h : (c 0 : ℝ) * a + (c 1 : ℝ) * b = 0 := by
    simpa [Fin.sum_univ_two, Rat.smul_def] using hc
  have hc1 : c 1 = 0 := by
    by_contra hn
    let q : ℚ := -(c 0) / c 1
    have hnR : (c 1 : ℝ) ≠ 0 := by exact_mod_cast hn
    have hq : b = (q : ℝ) * a := by
      dsimp [q]
      push_cast
      field_simp
      linarith only [h]
    have hfrac : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
      exact_mod_cast q.num_div_den.symm
    have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
    have hmul : (q.den : ℝ) * b = (q.num : ℝ) * a := by
      rw [hq, hfrac]
      field_simp
    have hexp := congrArg Real.exp hmul
    rw [Real.exp_nat_mul, exp_b, mul_comm (q.num : ℝ) a, Real.exp_mul, exp_a,
      Real.rpow_intCast] at hexp
    have ht : IsAlgebraic ℚ ((2 : ℝ) ^ q.num) := by
      apply (mem_algebraicClosure_iff (F := ℚ)).mp
      exact zpow_mem ((mem_algebraicClosure_iff (F := ℚ)).mpr
        (show IsAlgebraic ℚ (2 : ℝ) from isAlgebraic_natCast 2)) _
    exact ha ((hexp.symm ▸ ht).of_pow q.pos)
  have hc0 : c 0 = 0 := by
    rw [hc1, Rat.cast_zero, zero_mul, add_zero] at h
    exact_mod_cast (mul_eq_zero.mp h).resolve_right a_pos.ne'
  intro i
  fin_cases i
  · exact hc0
  · exact hc1

private theorem triple_independent (h : AlgebraicIndependent ℚ (![a, b] : Fin 2 → ℝ)) :
    LinearIndependent ℚ (![a, b, a * b] : Fin 3 → ℝ) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let m₀ : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let m₁ : Fin 2 →₀ ℕ := Finsupp.single 1 1
  let P : MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.monomial m₀ (c 0) + MvPolynomial.monomial m₁ (c 1) +
      MvPolynomial.monomial (m₀ + m₁) (c 2)
  have hp : MvPolynomial.aeval (![a, b] : Fin 2 → ℝ) P = 0 := by
    have he : MvPolynomial.aeval (![a, b] : Fin 2 → ℝ) P =
        (c 0 : ℝ) * a + (c 1 : ℝ) * b + (c 2 : ℝ) * (a * b) := by
      dsimp [P]
      rw [← MvPolynomial.C_mul_X_eq_monomial, ← MvPolynomial.C_mul_X_eq_monomial]
      have hmon : MvPolynomial.monomial (m₀ + m₁) (c 2) =
          MvPolynomial.C (c 2) * (MvPolynomial.X 0 * MvPolynomial.X 1) := by
        rw [← mul_assoc, MvPolynomial.C_mul_X_eq_monomial,
          ← one_mul (MvPolynomial.X (R := ℚ) 1), ← map_one MvPolynomial.C,
          MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.monomial_mul, mul_one]
      rw [hmon]
      simp
    rw [he]
    simpa [Fin.sum_univ_three, Rat.smul_def, add_assoc] using hc
  have hz : P = 0 := h (by simpa using hp)
  have h₀₁ : m₀ ≠ m₁ := by
    intro he
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) he
    simp [m₀, m₁] at this
  have h₀₂ : m₀ ≠ m₀ + m₁ := by
    intro he
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) he
    simp [m₀, m₁] at this
  have h₁₂ : m₁ ≠ m₀ + m₁ := by
    intro he
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) he
    simp [m₀, m₁] at this
  intro i
  fin_cases i
  · simpa [P, MvPolynomial.coeff_monomial, h₀₁, h₀₁.symm, h₀₂, h₀₂.symm] using
      congrArg (MvPolynomial.coeff m₀) hz
  · simpa [P, MvPolynomial.coeff_monomial, h₀₁, h₀₁.symm, h₁₂, h₁₂.symm] using
      congrArg (MvPolynomial.coeff m₁) hz
  · simpa [P, MvPolynomial.coeff_monomial, h₀₂, h₀₂.symm, h₁₂, h₁₂.symm] using
      congrArg (MvPolynomial.coeff (m₀ + m₁)) hz

/-- Hermite–Lindemann for the nonzero logarithm of 2. -/
def H1 : Prop := Transcendental ℚ (Real.log 2)

/-- The real two-input case of the Schanuel Subset Conjecture. -/
def H2 : Prop := subsetInstance 2

/-- The real three-input case of the Schanuel Subset Conjecture. -/
def H3 : Prop := subsetInstance 3

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a220781.main := by
  intro h₁ h₂ h₃
  let u : Fin 2 → ℝ := ![a, b]
  have hi : AlgebraicIndependent ℚ u := by
    apply h₂ u u (pair_independent h₁) (fun _ hx => Or.inl hx)
    rintro x (hx | ⟨i, rfl⟩)
    · exact IntermediateField.subset_adjoin ℚ _ hx
    · fin_cases i
      · change Real.exp a ∈ IntermediateField.adjoin ℚ (Set.range u)
        rw [exp_a]
        exact (IntermediateField.adjoin ℚ (Set.range u)).natCast_mem 2
      · change Real.exp b ∈ IntermediateField.adjoin ℚ (Set.range u)
        rw [exp_b]
        exact IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
  let x : Fin 3 → ℝ := ![a, b, a * b]
  let y : Fin 3 → ℝ := ![a, b, Real.exp (a * b)]
  have hy : AlgebraicIndependent ℚ y := by
    apply h₃ x y (triple_independent hi)
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inl ⟨1, rfl⟩
      · exact Or.inr ⟨2, rfl⟩
    · have hmem (i : Fin 3) := IntermediateField.subset_adjoin ℚ (Set.range y)
        (show y i ∈ Set.range y from ⟨i, rfl⟩)
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> fin_cases i
      · exact hmem 0
      · exact hmem 1
      · exact (IntermediateField.adjoin ℚ (Set.range y)).mul_mem (hmem 0) (hmem 1)
      · change Real.exp a ∈ IntermediateField.adjoin ℚ (Set.range y)
        rw [exp_a]
        exact (IntermediateField.adjoin ℚ (Set.range y)).natCast_mem 2
      · change Real.exp b ∈ IntermediateField.adjoin ℚ (Set.range y)
        rw [exp_b]
        exact hmem 0
      · exact hmem 2
  change Transcendental ℚ (a ^ a)
  rw [Real.rpow_def_of_pos a_pos, ← show b = Real.log a from rfl, mul_comm]
  exact hy.transcendental 2

end OMA.R_oeis_a220781_R1
