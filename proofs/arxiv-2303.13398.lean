import OMAStatements.S_arxiv_2303_13398

-- Problem: arxiv-2303.13398
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_13398.main := by
  intro r a b c d φ p q
  have hN : (2 * (r:ℂ) + 1) ≠ 0 := by
    have h0 : ((2 * r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    push_cast at h0
    exact h0
  have key : ∀ (a b c d : ℤ) (φ : ℝ → ℝ → ℂ) (p q : ℝ),
      OMA.S_arxiv_2303_13398.magneticTranslate r c d (OMA.S_arxiv_2303_13398.magneticTranslate r a b φ) p q
        = OMA.S_arxiv_2303_13398.phase r ^ (a * d - b * c) * OMA.S_arxiv_2303_13398.magneticTranslate r (a + c) (b + d) φ p q := by
    intro a b c d φ p q
    simp only [OMA.S_arxiv_2303_13398.magneticTranslate, OMA.S_arxiv_2303_13398.phase]
    rw [← Complex.exp_int_mul]
    have e1 : p + (c:ℝ) / (2 * (r:ℝ) + 1) + (a:ℝ) / (2 * (r:ℝ) + 1)
        = p + ((a + c : ℤ) : ℝ) / (2 * (r:ℝ) + 1) := by
      push_cast
      ring
    have e2 : q + (d:ℝ) / (2 * (r:ℝ) + 1) + (b:ℝ) / (2 * (r:ℝ) + 1)
        = q + ((b + d : ℤ) : ℝ) / (2 * (r:ℝ) + 1) := by
      push_cast
      ring
    rw [e1, e2, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp
    ring
  have lin : ∀ (c d : ℤ) (ψ₁ ψ₂ : ℝ → ℝ → ℂ) (p q : ℝ),
      OMA.S_arxiv_2303_13398.magneticTranslate r c d (fun p q => -(ψ₁ p q + ψ₂ p q)) p q
        = -(OMA.S_arxiv_2303_13398.magneticTranslate r c d ψ₁ p q + OMA.S_arxiv_2303_13398.magneticTranslate r c d ψ₂ p q) := by
    intro c d ψ₁ ψ₂ p q
    simp only [OMA.S_arxiv_2303_13398.magneticTranslate]
    ring
  have hc : OMA.S_arxiv_2303_13398.curve r a b φ = fun p q => -(OMA.S_arxiv_2303_13398.magneticTranslate r a b φ p q
      + OMA.S_arxiv_2303_13398.magneticTranslate r (-a) (-b) φ p q) := rfl
  simp only [OMA.S_arxiv_2303_13398.curve]
  rw [hc, lin, lin, key, key, key, key]
  have x1 : (-a) * d - (-b) * c = b * c - a * d := by ring
  have x2 : a * (-d) - b * (-c) = b * c - a * d := by ring
  have x3 : (-a) * (-d) - (-b) * (-c) = a * d - b * c := by ring
  have y1 : -a + c = -(a - c) := by ring
  have y1' : -b + d = -(b - d) := by ring
  have y2 : a + -c = a - c := by ring
  have y2' : b + -d = b - d := by ring
  have y3 : -a + -c = -(a + c) := by ring
  have y3' : -b + -d = -(b + d) := by ring
  rw [x1, x2, x3, y1, y1', y2, y2', y3, y3']
  ring
