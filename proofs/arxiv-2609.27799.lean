import OMAStatements.S_arxiv_2609_27799

open OMA.S_arxiv_2609_27799 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_27799.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨x, y, z⟩
    refine ⟨y - z, z, 0, 0, x + z, ?_⟩
    simp only [combination, q₁, q₂, q₃, q₄, q₅, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    refine ⟨by ring, by ring, by ring⟩
  · simp [q₁, q₂, q₃, q₄, Prod.ext_iff]
  · simp [q₁, q₂, q₄, q₅, Prod.ext_iff]
  · intro a b c d e
    simp only [combination, q₁, q₂, q₃, q₄, q₅, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨(c, -b - 2 * c), ⟨by omega, by omega, rfl, by omega, by omega⟩, ?_⟩
      rintro ⟨s, t⟩ ⟨k1, k2, k3, k4, k5⟩
      simp only at k1 k2 k3 k4 k5
      ext <;> simp <;> omega
    · rintro ⟨⟨s, t⟩, ⟨k1, k2, k3, k4, k5⟩, -⟩
      simp only at k1 k2 k3 k4 k5
      subst k1 k2 k3 k4 k5
      refine ⟨by ring, by ring, by ring⟩
