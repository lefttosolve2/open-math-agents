import OMAStatements.S_mo_9996
import Mathlib

open OMA.S_mo_9996

theorem OMA.solution : type_of% @OMA.S_mo_9996.main := by
  intro S _ _ _ f
  constructor
  · rintro ⟨G, _, _, g, h, hf⟩ x y
    rw [hf, hf, add_comm]
  · intro hc
    classical
    let g : S → (S → ZMod 3) := fun x => Pi.single x 1
    have key : ∀ x y a b : S, g x + g y = g a + g b → (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
      intro x y a b hxy
      have ex := congrFun hxy x
      have ey := congrFun hxy y
      have ea := congrFun hxy a
      have eb := congrFun hxy b
      simp only [g, Pi.add_apply, Pi.single_apply] at ex ey ea eb
      by_cases h1 : x = a <;> by_cases h2 : x = b <;> by_cases h3 : y = a <;> by_cases h4 : y = b <;>
        by_cases h5 : x = y <;> by_cases h6 : a = b <;>
        simp_all [show (b = y) ↔ (y = b) from eq_comm, show (b = x) ↔ (x = b) from eq_comm,
          show (a = y) ↔ (y = a) from eq_comm, show (a = x) ↔ (x = a) from eq_comm, show (y = x) ↔ (x = y) from eq_comm] <;> (try revert ex) <;> (try revert ey) <;> (try revert ea) <;> (try revert eb) <;> decide
    let H : (S → ZMod 3) → S := fun z =>
      if hz : ∃ p : S × S, g p.1 + g p.2 = z then f (Classical.choose hz).1 (Classical.choose hz).2
      else Classical.arbitrary S
    refine ⟨S → ZMod 3, inferInstance, inferInstance, g, H, fun x y => ?_⟩
    have hz : ∃ p : S × S, g p.1 + g p.2 = g x + g y := ⟨(x, y), rfl⟩
    simp only [H, dif_pos hz]
    rcases key _ _ _ _ (Classical.choose_spec hz) with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]
    · rw [e1, e2, hc]
