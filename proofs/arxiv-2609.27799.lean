import OMAStatements.S_arxiv_2609_27799

-- Problem: arxiv-2609.27799
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_27799.main := by
  have hk : ∀ a b c d e : ℤ, OMA.S_arxiv_2609_27799.combination a b c d e = 0
      ↔ (-b - c + d + e = 0 ∧ a + b - c - d = 0 ∧ b + 3*c + d = 0) := by
    intro a b c d e
    simp only [OMA.S_arxiv_2609_27799.combination, OMA.S_arxiv_2609_27799.q₁, OMA.S_arxiv_2609_27799.q₂, OMA.S_arxiv_2609_27799.q₃, OMA.S_arxiv_2609_27799.q₄, OMA.S_arxiv_2609_27799.q₅, Prod.smul_mk, Prod.mk_add_mk,
      Prod.mk_eq_zero, smul_eq_mul]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨by linarith, by linarith, by linarith⟩
  refine ⟨fun v => ?_, by decide, by decide, fun a b c d e => ?_⟩
  · obtain ⟨x, y, z⟩ := v
    refine ⟨y - z, z, 0, 0, x + z, ?_⟩
    simp only [OMA.S_arxiv_2609_27799.combination, OMA.S_arxiv_2609_27799.q₁, OMA.S_arxiv_2609_27799.q₂, OMA.S_arxiv_2609_27799.q₃, OMA.S_arxiv_2609_27799.q₄, OMA.S_arxiv_2609_27799.q₅, Prod.smul_mk, Prod.mk_add_mk,
      smul_eq_mul, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩
  · rw [hk]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨(c, d + c), ⟨by show a = 2 * c + 2 * (d + c); linarith,
        by show b = -2 * c - (d + c); linarith, rfl,
        by show d = -c + (d + c); ring, by show e = -2 * (d + c); linarith⟩, ?_⟩
      rintro ⟨s, t⟩ ⟨k1, k2, k3, k4, k5⟩
      have k3' : c = s := k3
      have k4' : d = -s + t := k4
      rw [Prod.mk.injEq]
      exact ⟨k3'.symm, by linarith⟩
    · rintro ⟨⟨s, t⟩, ⟨k1, k2, k3, k4, k5⟩, _⟩
      have k1' : a = 2 * s + 2 * t := k1
      have k2' : b = -2 * s - t := k2
      have k3' : c = s := k3
      have k4' : d = -s + t := k4
      have k5' : e = -2 * t := k5
      refine ⟨by linarith, by linarith, by linarith⟩
