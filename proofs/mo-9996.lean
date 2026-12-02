import OMAStatements.S_mo_9996
import Mathlib

theorem OMA.mo9996_key {S : Type} [DecidableEq S] (a b c d : S)
    (H : (Pi.single a 1 + Pi.single b 1 : S → ZMod 3) = Pi.single c 1 + Pi.single d 1) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have h1 := congrFun H a
  have h2 := congrFun H b
  have h3 := congrFun H c
  have h4 := congrFun H d
  simp only [Pi.add_apply, Pi.single_apply] at h1 h2 h3 h4
  by_cases hac : a = c <;> by_cases had : a = d <;> by_cases hbc : b = c <;>
    by_cases hbd : b = d <;> by_cases hab : a = b <;> by_cases hcd : c = d <;>
    simp_all
  all_goals revert h1; decide

theorem OMA.solution : type_of% @OMA.S_mo_9996.main := by
  intro S _ _ _ f
  constructor
  · rintro ⟨G, _, _, g, h, hf⟩ x y
    rw [hf, hf, add_comm]
  · intro hs
    classical
    let g : S → (S → ZMod 3) := fun x => Pi.single x 1
    let h : (S → ZMod 3) → S := fun v =>
      if hv : ∃ p : S × S, g p.1 + g p.2 = v then f (Classical.choose hv).1 (Classical.choose hv).2
      else f (Classical.arbitrary S) (Classical.arbitrary S)
    refine ⟨S → ZMod 3, inferInstance, inferInstance, g, h, ?_⟩
    intro x y
    have hv : ∃ p : S × S, g p.1 + g p.2 = g x + g y := ⟨(x, y), rfl⟩
    simp only [h, dif_pos hv]
    have hc := Classical.choose_spec hv
    rcases OMA.mo9996_key _ _ _ _ hc with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]
    · rw [e1, e2, hs]
