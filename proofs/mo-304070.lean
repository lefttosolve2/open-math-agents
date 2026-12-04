import OMAStatements.S_mo_304070
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_304070.main := by
  intro K _
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    unfold OMA.S_mo_304070.pairing
    ring
  · intro u v w
    have e0 : ∀ a b c d : K, (![a, b, c, d] : Fin 4 → K) 0 = a := fun _ _ _ _ => rfl
    have e1 : ∀ a b c d : K, (![a, b, c, d] : Fin 4 → K) 1 = b := fun _ _ _ _ => rfl
    have e2 : ∀ a b c d : K, (![a, b, c, d] : Fin 4 → K) 2 = c := fun _ _ _ _ => rfl
    have e3 : ∀ a b c d : K, (![a, b, c, d] : Fin 4 → K) 3 = d := fun _ _ _ _ => rfl
    unfold OMA.S_mo_304070.pairing OMA.S_mo_304070.mul
    rw [e0, e1, e2, e3, e0, e1, e2, e3]
    ring
  · intro u h
    have e0 : ∀ a b c d : K, (![a, b, c, d] : Fin 4 → K) 0 = a := fun _ _ _ _ => rfl
    have e1 : ∀ a b c d : K, (![a, b, c, d] : Fin 4 → K) 1 = b := fun _ _ _ _ => rfl
    have e2 : ∀ a b c d : K, (![a, b, c, d] : Fin 4 → K) 2 = c := fun _ _ _ _ => rfl
    have e3 : ∀ a b c d : K, (![a, b, c, d] : Fin 4 → K) 3 = d := fun _ _ _ _ => rfl
    have h0 := h ![0, 0, 0, 1]
    have h3 := h ![1, 0, 0, 0]
    have h1 := h ![0, 0, 1, 0]
    have h2 := h ![0, 1, 0, 0]
    unfold OMA.S_mo_304070.pairing at h0 h1 h2 h3
    rw [e0, e1, e2, e3] at h0 h1 h2 h3
    have u0 : u 0 = 0 := by simpa using h0
    have u1 : u 1 = 0 := by simpa using h1
    have u2 : u 2 = 0 := by simpa using h2
    have u3 : u 3 = 0 := by simpa using h3
    funext i
    fin_cases i
    · exact u0
    · exact u1
    · exact u2
    · exact u3
