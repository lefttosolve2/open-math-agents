-- Upstream: statements/mo-253171.lean (declaration OMA.S_mo_253171.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_253171
import Mathlib

open OMA.S_mo_253171

theorem OMA.solution : type_of% @OMA.S_mo_253171.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro s t y1 y2
    simp only [onFlag, triv1]
    ring
  · rintro s t ⟨y0, y1, y2⟩
    simp only [onFlag]
    constructor
    · intro h
      simp only [triv1, Prod.mk.injEq, Pt3.mk.injEq, and_true, true_and]
      linarith
    · intro h
      simp only [triv1, Prod.mk.injEq, Pt3.mk.injEq] at h
      obtain ⟨-, h0, -, -⟩ := h
      rw [h0]; ring
  · intro u v x1 x2
    simp only [onFlag, triv2]
    ring
  · rintro u v ⟨x0, x1, x2⟩
    simp only [onFlag]
    constructor
    · intro h
      simp only [triv2, Prod.mk.injEq, Pt3.mk.injEq, and_true, true_and]
      linarith
    · intro h
      simp only [triv2, Prod.mk.injEq, Pt3.mk.injEq] at h
      obtain ⟨⟨h0, -, -⟩, -⟩ := h
      rw [h0]; ring
  · simp [cup3, classA, classB]
  · intro p q h1 h2
    simp only [cup3, classA, classB] at h1 h2
    constructor <;> linarith
  · intro u
    constructor <;> simp only [cup3, classA, classB] <;> ring
  · intro u
    obtain ⟨p, q⟩ := u
    have e1 : cup3 ⟨p, q⟩ ⟨p, q⟩ classA = q * (2 * p + q) := by
      simp only [cup3, classA]; ring
    have e2 : cup3 ⟨p, q⟩ ⟨p, q⟩ classB = p * (p + 2 * q) := by
      simp only [cup3, classB]; ring
    rw [e1, e2]
    constructor
    · rintro ⟨h1, h2⟩
      rcases mul_eq_zero.1 h1 with hq | hq
      · subst hq
        simp at h2
        exact ⟨h2, rfl⟩
      · have hq' : q = -2 * p := by linarith
        subst hq'
        have : p * p = 0 := by nlinarith
        have hp : p = 0 := mul_self_eq_zero.1 this
        subst hp
        simp
    · rintro ⟨rfl, rfl⟩
      simp
