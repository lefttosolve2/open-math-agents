import OMAStatements.S_arxiv_2609_27799

namespace OMA.P_arxiv_2609_27799

open OMA.S_arxiv_2609_27799

theorem solution : type_of% @OMA.S_arxiv_2609_27799.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨x, y, z⟩
    refine ⟨y + z, 0, 0, z, x - z, ?_⟩
    ext <;> dsimp only [combination, q₁, q₂, q₃, q₄, q₅, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] <;> ring
  · decide
  · decide
  · intro a b c d e
    constructor
    · intro h
      have h1 : -b - c + d + e = 0 := by
        have := congrArg Prod.fst h
        dsimp only [combination, q₁, q₂, q₃, q₄, q₅, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
          Prod.fst_zero] at this
        linarith
      have h2 : a + b - c - d = 0 := by
        have := congrArg (fun p => p.2.1) h
        dsimp only [combination, q₁, q₂, q₃, q₄, q₅, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
          Prod.snd_zero, Prod.fst_zero] at this
        linarith
      have h3 : b + 3 * c + d = 0 := by
        have := congrArg (fun p => p.2.2) h
        dsimp only [combination, q₁, q₂, q₃, q₄, q₅, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
          Prod.snd_zero] at this
        linarith
      refine ⟨(c, c + d), ⟨by omega, by omega, rfl, by omega, by omega⟩, ?_⟩
      rintro ⟨u, v⟩ ⟨ha, hb, hc, hd, he⟩
      ext <;> dsimp only <;> omega
    · rintro ⟨⟨u, v⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, _⟩
      ext <;> dsimp only [combination, q₁, q₂, q₃, q₄, q₅, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
        Prod.fst_zero, Prod.snd_zero] <;> ring

end OMA.P_arxiv_2609_27799

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_27799.main :=
  OMA.P_arxiv_2609_27799.solution
