import OMAStatements.S_mo_44807
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_44807.main) := by
  intro c
  obtain ⟨p, hp, hz⟩ := (c {0} ⟨_, Polynomial.X_ne_zero, Polynomial.not_isUnit_X, by ext; simp⟩).1 (by simp)
  have he := Polynomial.eq_of_infinite_eval_eq p (.C (p.eval 1)) ((Set.finite_singleton 0).infinite_compl.mono fun x (hx : x ≠ 0) => by simpa using hp (Units.mk0 x hx) 1 1)
  have h0 : (0 : ℂ) ∈ ({0} : Set ℂ) := rfl
  have h1 : (1 : ℂ) ∉ ({0} : Set ℂ) := by simp
  rw [hz, he] at h0 h1
  simp at h0 h1
  exact h1 h0
