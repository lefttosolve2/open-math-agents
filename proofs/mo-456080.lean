import OMAStatements.S_mo_456080
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_456080 in
theorem OMA.solution : type_of% @OMA.S_mo_456080.main := by
  simp only [cZero, cOne, e0, e01, cAdd, cSub, cSmul, cSgn, diff, cup, cup1, symCup, m3,
    sdrI, sdrP, sdrH, IsCInftyBinary, IsHomog, koszulSign]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x; ext <;> simp
  · intro x y z; ext <;> simp <;> ring
  · intro x; constructor <;> ext <;> simp
  · intro x y; ext <;> simp <;> ring
  · intro x y; ext <;> simp <;> ring
  · intro x y z; ext <;> simp <;> ring
  · intro h
    have := h (1, 0, 0) (0, 0, 1) 0 1 (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl, rfl⟩)
    simp [Prod.ext_iff] at this
  · simp [Prod.ext_iff]
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ dx dy (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
      ext <;> simp <;> ring
  · intro x y; ext <;> simp <;> ring
  · intro x y; ext <;> simp <;> ring
  · simp [Prod.ext_iff]
  · intro x y z; ext <;> simp <;> ring
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ ⟨a'', b'', c''⟩ dx dy dz (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
      constructor <;> ext <;> simp <;> ring
  · intro q; ext <;> simp
  · trivial
  · intro x y; constructor <;> ext <;> simp <;> ring
  · intro x; simp
  · intro q; ring
  · intro x; ext <;> simp <;> ring
