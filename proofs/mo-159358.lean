import OMAStatements.S_mo_159358
import Mathlib
open OMA.S_mo_159358
theorem OMA.solution : type_of% @OMA.S_mo_159358.main := by
  intro G _ _ n
  refine ⟨?_, ?_⟩
  · ext x
    change total G n x = 0 ↔ x = 0
    exact ⟨fun h => congrArg Prod.fst h, fun h => h ▸ map_zero _⟩
  let p : H G n × Rest G n →+ Rest G n := AddMonoidHom.snd _ _ - (restrict G n).comp (AddMonoidHom.fst _ _)
  have hp (x : H G n × Rest G n) : p x = x.2 - restrict G n x.1 := rfl
  have hk : p.ker = (total G n).range := by
    ext x
    change p x = 0 ↔ ∃ a, total G n a = x
    rw [hp, sub_eq_zero]
    constructor
    · intro h
      exact ⟨x.1, Prod.ext rfl h.symm⟩
    · rintro ⟨a, rfl⟩
      rfl
  have hs : Function.Surjective p := by
    intro y
    exact ⟨(0,y), by rw [hp]; simp⟩
  rw [← hk]
  exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective p hs⟩
