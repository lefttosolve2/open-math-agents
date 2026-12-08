import OMAStatements.S_mo_421018
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_421018.main := by
  intro 𝕜 E _ _ _ H1 H2 h21 A B A2 hB hA2 hsym hsurj v ⟨vs, hv⟩
  obtain ⟨y, hy⟩ := hsurj vs
  have key : ∀ u : H2, inner 𝕜 (v - (B y : E)) (A2 u) = 0 := by
    intro u
    have e1 : inner 𝕜 v (A2 u) = inner 𝕜 (B y : E) (A2 u) := by
      calc inner 𝕜 v (A2 u) = inner 𝕜 vs (A ⟨u, h21 u.property⟩) := hv u
        _ = inner 𝕜 (A (B y)) ((B u : H1) : E) := by rw [← hy, hA2 y, hB u]
        _ = inner 𝕜 ((B y : H1) : E) (A (B u)) := hsym (B y) (B u)
        _ = inner 𝕜 (B y : E) (A2 u) := by rw [hA2 u]
    rw [inner_sub_left, e1, sub_self]
  obtain ⟨u, hu⟩ := hsurj (v - (B y : E))
  have h0 := key u
  rw [hu] at h0
  have h1 := inner_self_eq_zero.1 h0
  rw [sub_eq_zero.1 h1]
  exact (B y).2
