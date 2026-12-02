import OMAStatements.S_mo_134198
import Mathlib

open OMA.S_mo_134198

theorem OMA.solution : type_of% @OMA.S_mo_134198.main := by
  intro V G v w h
  constructor
  · constructor
    · intro a
      exact ⟨s(v,w), ⟨a, by simp⟩, ⟨a, by simp⟩⟩
    · rintro ⟨e, ⟨he, hv⟩, _, hw⟩
      induction e using Sym2.inductionOn with
      | _ x y =>
        simp only [Sym2.mem_iff] at hv hw
        change G.Adj x y at he
        rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> first | contradiction | exact he | exact he.symm
  · intro hf
    constructor
    · intro a
      exact ⟨v, ⟨Or.inl rfl, Or.inr a.symm⟩, w, ⟨Or.inr a, Or.inl rfl⟩, h⟩
    · rintro ⟨x, hx, y, hy, hn⟩
      by_contra na
      have aux (t : V) (ht : t ∈ closedNbr G v ∩ closedNbr G w) : G.Adj v t ∧ G.Adj w t := by
        rcases ht with ⟨htv, htw⟩
        change t = v ∨ G.Adj v t at htv
        change t = w ∨ G.Adj w t at htw
        rcases htv with rfl | av <;> rcases htw with rfl | aw
        · exact False.elim (h rfl)
        · exact False.elim (na aw.symm)
        · exact False.elim (na av)
        · exact ⟨av, aw⟩
      exact hf ⟨v, x, w, y, h, hn, (aux x hx).1, (aux x hx).2.symm, (aux y hy).2, (aux y hy).1.symm⟩
