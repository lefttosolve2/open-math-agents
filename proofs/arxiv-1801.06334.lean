import OMAStatements.S_arxiv_1801_06334
import Mathlib

open scoped LieAlgebra

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_06334.main := by
  intro K V _ _ _ p h
  let b : V → V → V := fun x y => p x y - p y x
  letI : Bracket V V := ⟨b⟩
  letI : LieRing V := {
    add_lie := by
      intro x y z
      change b (x + y) z = b x z + b y z
      dsimp [b]
      simp only [map_add]
      abel_nf
      norm_num [b, this, h] at *
      grind
    lie_add := by
      intro x y z
      change b x (y + z) = b x y + b x z
      dsimp [b]
      simp only [map_add]
      abel_nf
      norm_num [b, this] at *
    lie_self := by
      intro x
      change b x x = 0
      dsimp [b]
      abel
    leibniz_lie := by
      intro x y z
      change b x (b y z) = b (b x y) z + b y (b x z)
      dsimp [b]
      have h1 := h x y z
      have h2 := h y x z
      have h3 := h x z y
      have h4 := h y z x
      have h5 := h z x y
      have h6 := h z y x
      simp only [map_sub]
      dsimp [b, this] at *
      grind
  }
  letI : LieAlgebra K V := {
    lie_smul := by
      intro a x y
      change b x (a • y) = a • b x y
      dsimp [b]
      rw [map_smul, map_smul, smul_sub]
      simp
  }
  refine ⟨inferInstance, inferInstance, rfl, ?_, ?_⟩
  · intro x y
    change b x y = _
    rfl
  · intro a x
    rfl
