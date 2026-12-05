import OMAStatements.S_mo_309702
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_309702.main) := by
  intro h
  obtain ⟨p, hp, b, hb⟩ :=
    h (fun _ a c => if a = false ∧ c = false then 1 else 0) (by decide +kernel)
  have h0 := hp (fun _ => false)
  simp only [OMA.S_mo_309702.d2, OMA.S_mo_309702.split, Fin.sum_univ_three] at h0
  have h1 : p 0 false false + p 1 false false + p 2 false false = 0 := by
    have h3 : Polynomial.X * (p 0 false false + p 1 false false + p 2 false false) = 0 := by
      rw [← h0]
      ring
    exact (mul_eq_zero.mp h3).resolve_left Polynomial.X_ne_zero
  have h2 := congrArg (Polynomial.eval 0) h1
  simp only [Polynomial.eval_add, Polynomial.eval_zero] at h2
  have e0 : Polynomial.eval 0 (p 0 false false) = 1 := by
    have h4 := hb 0 false false
    simp [OMA.S_mo_309702.d1, OMA.S_mo_309702.split] at h4
    first | exact h4 | exact h4.symm
  have e1 : Polynomial.eval 0 (p 1 false false) = 1 := by
    have h4 := hb 1 false false
    simp [OMA.S_mo_309702.d1, OMA.S_mo_309702.split] at h4
    first | exact h4 | exact h4.symm
  have e2 : Polynomial.eval 0 (p 2 false false) = 1 := by
    have h4 := hb 2 false false
    simp [OMA.S_mo_309702.d1, OMA.S_mo_309702.split] at h4
    first | exact h4 | exact h4.symm
  rw [e0, e1, e2] at h2
  exact absurd h2 (by decide)
