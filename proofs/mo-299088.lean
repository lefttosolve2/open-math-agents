import OMAStatements.S_mo_299088
import Mathlib

open scoped commutatorElement

 theorem OMA.solution : type_of% @OMA.S_mo_299088.main := by
  classical
  intro G _
  constructor
  · intro h a b c d
    let s : Finset G := {a, b, c, d}
    let H : Subgroup G := Subgroup.closure (s : Set G)
    have hs : s.card ≤ 4 := by
      dsimp [s]
      have h₁ := Finset.card_insert_le a ({b,c,d} : Finset G)
      have h₂ := Finset.card_insert_le b ({c,d} : Finset G)
      have h₃ := Finset.card_insert_le c ({d} : Finset G)
      simp only [Finset.card_singleton] at h₃
      omega
    have hmem (x : G) (hx : x ∈ s) : x ∈ H := by
      exact Subgroup.subset_closure hx
    have hh : OMA.S_mo_299088.metabelian H := by
      apply h H
      exact ⟨s, hs, rfl⟩
    have he := hh ⟨a, hmem a (by simp [s])⟩ ⟨b, hmem b (by simp [s])⟩
      ⟨c, hmem c (by simp [s])⟩ ⟨d, hmem d (by simp [s])⟩
    exact congrArg Subtype.val he
  · intro h H hgen
    intro a b c d
    apply Subtype.ext
    exact h a.val b.val c.val d.val
