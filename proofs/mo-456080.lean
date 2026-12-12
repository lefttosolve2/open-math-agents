import OMAStatements.S_mo_456080
import Mathlib

open OMA.S_mo_456080 in
theorem OMA.solution : type_of% @OMA.S_mo_456080.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro ⟨a, b, c⟩
    simp [diff, cZero]
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩ ⟨g, h, i⟩
    ext <;> simp [cup] <;> ring
  · rintro ⟨a, b, c⟩
    simp [cup, cOne]
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩
    ext <;> simp [diff, cup, cAdd, cSgn] <;> ring
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩
    ext <;> simp [diff, cup, cup1, cAdd, cSub, cSgn] <;> ring
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩ ⟨g, h, i⟩
    ext <;> simp [cup, cup1, cAdd] <;> ring
  · intro h
    have := h e0 e01 0 1 (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl, rfl⟩)
    simp [cup, e0, e01, cSmul, koszulSign] at this
  · simp [cup, e0, e01]
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩ dx dy hx hy
    rcases hx with ⟨rfl, hx⟩ | ⟨rfl, hx0, hx1⟩ <;> rcases hy with ⟨rfl, hy⟩ | ⟨rfl, hy0, hy1⟩ <;>
      (try simp only at *) <;> subst_vars <;>
      ext <;> simp [symCup, cSmul, cAdd, cup, koszulSign] <;> ring
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩
    ext <;> simp [diff, symCup, cup, cAdd, cSmul, cSgn] <;> ring
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩
    ext <;> simp [diff, symCup, cup, cup1, cAdd, cSub, cSmul, cSgn] <;> ring
  · simp only [symCup, cup, cAdd, cSmul, e0, e01, ne_eq, Prod.mk.injEq]
    norm_num
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩ ⟨g, h, i⟩
    ext <;> simp [diff, symCup, cup, m3, cAdd, cSub, cSmul, cSgn] <;> ring
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩ ⟨g, h, i⟩ dx dy dz hx hy hz
    rcases hx with ⟨rfl, hx⟩ | ⟨rfl, hx0, hx1⟩ <;> rcases hy with ⟨rfl, hy⟩ | ⟨rfl, hy0, hy1⟩ <;>
      rcases hz with ⟨rfl, hz⟩ | ⟨rfl, hz0, hz1⟩ <;>
      (try simp only at *) <;> subst_vars <;>
      constructor <;> ext <;> simp [m3, cSmul, cAdd, cZero, koszulSign] <;> ring
  · intro q; simp [diff, sdrI, cZero]
  · simp [sdrI, cOne]
  · intro q₁ q₂
    constructor <;> ext <;> simp [sdrI, symCup, cup, cAdd, cSmul] <;> ring
  · rintro ⟨a, b, c⟩; simp [sdrP, diff]
  · intro q; simp only [sdrP, sdrI]; ring
  · rintro ⟨a, b, c⟩
    ext <;> simp [diff, sdrH, sdrI, sdrP, cAdd, cSub] <;> ring
