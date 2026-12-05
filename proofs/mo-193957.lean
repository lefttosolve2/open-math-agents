import OMAStatements.S_mo_193957
import Mathlib

open Equiv

theorem OMA.solution : type_of% @OMA.S_mo_193957.main := by
  intro g hg htop
  have hinv : g⁻¹ = g := by
    apply inv_eq_of_mul_eq_one_left
    simpa [mul_assoc] using hg
  have hmem : ∀ x, x ∈ Subgroup.closure ({g} : Set (Equiv.Perm (Fin 3))) → x = 1 ∨ x = g := by
    intro x hx
    refine Subgroup.closure_induction (p := fun z _ => z = 1 ∨ z = g) ?_ ?_ ?_ ?_ hx
    · intro z hz
      simp only [Set.mem_singleton_iff] at hz
      exact Or.inr hz
    · exact Or.inl rfl
    · intro x y hx hy ihx ihy
      rcases ihx with rfl | rfl <;> rcases ihy with rfl | rfl
      · exact Or.inl (one_mul 1)
      · exact Or.inr (one_mul _)
      · exact Or.inr (mul_one _)
      · exact Or.inl hg
    · intro x hx ih
      rcases ih with rfl | rfl
      · exact Or.inl inv_one
      · exact Or.inr hinv
  let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let b : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have ha : a ∈ Subgroup.closure ({g} : Set (Equiv.Perm (Fin 3))) := by
    rw [htop]
    trivial
  have hb : b ∈ Subgroup.closure ({g} : Set (Equiv.Perm (Fin 3))) := by
    rw [htop]
    trivial
  rcases hmem a ha with h1 | h1
  · have : a ≠ 1 := by simp [a]
    exact this h1
  rcases hmem b hb with h2 | h2
  · have : b ≠ 1 := by simp [b]
    exact this h2
  have hab : a = b := h1.trans h2.symm
  have : a ≠ b := by trivial
  exact this hab
