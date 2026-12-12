import OMAStatements.S_mo_456080
import Mathlib.Tactic.NormNum

open OMA.S_mo_456080

theorem OMA.solution : type_of% @OMA.S_mo_456080.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x
    simp [diff, cZero]
  · intro x y z
    simp [cup, mul_assoc]
    ring
  · rintro ⟨a, b, c⟩
    simp [cup, cOne]
  · intro x y
    simp [diff, cup, cAdd, cSgn]
    ring
  · intro x y
    simp [cSub, cup, cAdd, diff, cup1, cSgn] <;>
      (repeat' apply And.intro) <;> ring
  · intro x y z
    simp [cup1, cup, cAdd]
    ring
  · intro h
    have he := h e0 e01 0 1 (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl, rfl⟩)
    norm_num [cup, e0, e01, cSmul, koszulSign] at he
  · norm_num [cup, e0, e01]
  · intro x y dx dy hx hy
    rcases hx with ⟨rfl, hx⟩ | ⟨rfl, hx, hx'⟩ <;>
      rcases hy with ⟨rfl, hy⟩ | ⟨rfl, hy, hy'⟩ <;>
      norm_num [symCup, cSmul, cAdd, cup, koszulSign, *] <;>
      (repeat' apply And.intro) <;> ring
  · intro x y
    simp [symCup, cSmul, cAdd, cup, diff, cSgn]
    ring
  · intro x y
    simp [symCup, cSmul, cAdd, cup, diff, cSgn, cup1, cSub] <;>
      (repeat' apply And.intro) <;> ring
  · norm_num [symCup, cSmul, cAdd, cup, e0, e01]
  · intro x y z
    simp [m3, symCup, cSmul, cAdd, cup, diff, cSgn, cSub] <;>
      (repeat' apply And.intro) <;> ring
  · intro x y z dx dy dz hx hy hz
    rcases hx with ⟨rfl, hx⟩ | ⟨rfl, hx, hx'⟩ <;>
      rcases hy with ⟨rfl, hy⟩ | ⟨rfl, hy, hy'⟩ <;>
      rcases hz with ⟨rfl, hz⟩ | ⟨rfl, hz, hz'⟩ <;>
      norm_num [m3, cSmul, cAdd, cZero, koszulSign, *] <;>
      (repeat' apply And.intro) <;> ring
  · intro q
    simp [diff, sdrI, cZero]
  · rfl
  · intro p q
    simp [sdrI, cup, symCup, cSmul, cAdd]
    ring
  · intro x
    simp [sdrP, diff]
  · intro q
    unfold sdrP sdrI
    ring
  · intro x
    simp [sdrH, sdrI, sdrP, diff, cAdd, cSub] <;>
      (repeat' apply And.intro) <;> ring
