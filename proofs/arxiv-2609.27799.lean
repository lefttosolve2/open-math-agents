import OMAStatements.S_arxiv_2609_27799
import Mathlib

theorem OMA.aux_comb (a b c d e : ℤ) :
    OMA.S_arxiv_2609_27799.combination a b c d e =
      (-b - c + d + e, a + b - c - d, b + 3 * c + d) := by
  simp only [OMA.S_arxiv_2609_27799.combination, OMA.S_arxiv_2609_27799.q₁,
    OMA.S_arxiv_2609_27799.q₂, OMA.S_arxiv_2609_27799.q₃, OMA.S_arxiv_2609_27799.q₄,
    OMA.S_arxiv_2609_27799.q₅, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_27799.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨v1, v2, v3⟩
    refine ⟨v2 - v3, v3, 0, 0, v1 + v3, ?_⟩
    rw [OMA.aux_comb]
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · decide
  · decide
  · intro a b c d e
    rw [OMA.aux_comb]
    have h0 : (0 : ℤ × ℤ × ℤ) = (0, 0, 0) := rfl
    rw [h0]
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨(c, c + d), ?_, ?_⟩
      · dsimp only
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
      · rintro ⟨s, t⟩ ⟨k1, k2, k3, k4, k5⟩
        dsimp only at k1 k2 k3 k4 k5
        simp only [Prod.mk.injEq]
        constructor <;> omega
    · rintro ⟨⟨s, t⟩, ⟨k1, k2, k3, k4, k5⟩, _⟩
      dsimp only at k1 k2 k3 k4 k5
      refine ⟨?_, ?_, ?_⟩ <;> omega
