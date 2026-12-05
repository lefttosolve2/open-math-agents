import OMAStatements.S_mo_401944
import Mathlib

open OMA

 theorem OMA.solution : type_of% @OMA.S_mo_401944.main := by
  let f : ℝ →+ ℝ × ℝ :=
    { toFun := fun x => (x, 0)
      map_zero' := by simp
      map_add' := by intro x y; simp }
  let g : ℝ →+ ℝ × ℝ :=
    { toFun := fun x => (x, x)
      map_zero' := by simp
      map_add' := by intro x y; simp }
  refine ⟨f, g, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [f]; fun_prop
  · dsimp [g]; fun_prop
  · intro x; rfl
  · intro x; rfl
  · intro p
    by_cases hp : p = ⊥
    · exact Or.inl hp
    · right
      obtain ⟨y, hy, hy0⟩ : ∃ y, y ∈ p ∧ y ≠ 0 := by
        by_contra hn
        apply hp
        apply (Submodule.eq_bot_iff p).2
        intro z hz
        by_contra hz0
        exact hn ⟨z, hz, hz0⟩
      apply top_unique
      intro z hz
      have hi : (z / y) • y ∈ p := p.smul_mem (z / y) hy
      have he : (z / y) • y = z := by
        dsimp
        field_simp
      rw [← he]
      exact hi
  · intro x v
    constructor <;> simp [f, g]
  · intro h
    have hz : (1, 0) ∈ Set.range f := by
      refine ⟨1, ?_⟩
      rfl
    have hz' : (1, 0) ∈ Set.range g := h ▸ hz
    rcases hz' with ⟨x, hx⟩
    have hx1 : x = 1 := by simpa [g] using congrArg Prod.fst hx
    have heq : (1 : ℝ) = 0 := by simpa [g, hx1] using congrArg Prod.snd hx
    norm_num at heq
