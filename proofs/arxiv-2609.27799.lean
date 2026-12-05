import OMAStatements.S_arxiv_2609_27799
import Mathlib

open OMA S_arxiv_2609_27799

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_27799.main := by
  constructor
  · intro v
    rcases v with ⟨x, y, z⟩
    refine ⟨y - z, z, 0, 0, x + z, ?_⟩
    ext <;> simp [combination, q₁, q₂, q₃, q₄, q₅] <;> ring
  constructor
  · ext <;> norm_num [q₁, q₂, q₃, q₄]
  constructor
  · ext <;> norm_num [q₁, q₂, q₄, q₅]
  · intro a b c d e
    constructor
    · intro h
      have hx := congrArg Prod.fst h
      have hy := congrArg (fun p : ℤ × ℤ × ℤ => p.2.1) h
      have hz := congrArg (fun p : ℤ × ℤ × ℤ => p.2.2) h
      simp [combination, q₁, q₂, q₃, q₄, q₅] at hx hy hz
      refine ⟨(c, d + c), ?_, ?_⟩
      · norm_num
        repeat' constructor <;> ring_nf at hx hy hz ⊢ <;> omega
      · intro w hw
        rcases w with ⟨r, t⟩
        rcases hw with ⟨ha, hb, hc, hd, he⟩
        apply Prod.ext
        · omega
        · omega
    · rintro ⟨⟨r, t⟩, ⟨ha, hb, hc, hd, he⟩, hu⟩
      ext <;> simp [combination, q₁, q₂, q₃, q₄, q₅] <;> omega
