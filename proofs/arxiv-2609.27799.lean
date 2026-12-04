import OMAStatements.S_arxiv_2609_27799
import Mathlib

open OMA.S_arxiv_2609_27799

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_27799.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨x, y, z⟩
    refine ⟨y - z, z, 0, 0, x + z, ?_⟩
    simp only [combination, q₁, q₂, q₃, q₄, q₅, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    refine ⟨by ring, by ring, by ring⟩
  · simp only [q₁, q₂, q₃, q₄, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, nsmul_eq_mul]
    norm_num
  · simp only [q₁, q₂, q₄, q₅, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, nsmul_eq_mul]
    norm_num
  · intro a b c d e
    simp only [combination, q₁, q₂, q₃, q₄, q₅, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨(c, c + d), ⟨by omega, by omega, rfl, by omega, by omega⟩, ?_⟩
      rintro ⟨x, y⟩ ⟨_, _, hc, hd, _⟩
      simp only [Prod.mk.injEq]
      constructor <;> omega
    · rintro ⟨⟨x, y⟩, ⟨ha, hb, hc, hd, he⟩, _⟩
      simp only at ha hb hc hd he
      subst ha hb hc hd he
      refine ⟨by ring, by ring, by ring⟩