import OMAStatements.S_mo_340012
import Mathlib

-- Problem: mo-340012
-- Upstream: https://mathoverflow.net/questions/340012
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux340012
open OMA.S_mo_340012

theorem part4 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (s a0 a1 b0 b1 : K) (hs : s ≠ 0)
    (q : K × K × K × K) : OnW s a0 a1 b0 b1 q ↔ OnEE s a0 a1 b0 b1 (fromW s q) := by
  obtain ⟨u0, u1, v0, v1⟩ := q
  simp only [OnW, OnEE, fromW]
  constructor
  · rintro ⟨e1, e2⟩
    constructor
    · linear_combination e1 + s * e2
    · linear_combination e1 - s * e2
  · rintro ⟨f0, f1⟩
    constructor
    · apply mul_left_cancel₀ h2
      linear_combination f0 + f1
    · apply mul_left_cancel₀ (mul_ne_zero h2 hs)
      linear_combination f0 - f1

theorem inv1 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (s : K) (hs : s ≠ 0)
    (p : K × K × K × K) : fromW s (toW s p) = p := by
  obtain ⟨x0, y0, x1, y1⟩ := p
  simp only [fromW, toW, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

end OMA.Aux340012

open OMA.Aux340012 OMA.S_mo_340012 in
theorem OMA.solution : type_of% @OMA.S_mo_340012.main := by
  intro K _ h2 s a0 a1 b0 b1 hs
  refine ⟨inv1 h2 s hs, ?_, ?_, part4 h2 s a0 a1 b0 b1 hs, ?_, ?_⟩
  · rintro ⟨u0, u1, v0, v1⟩
    simp only [fromW, toW, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring
  · intro p
    rw [part4 h2 s a0 a1 b0 b1 hs, inv1 h2 s hs]
  · intro x0 y0 x1 y1
    simp only [toW, Prod.mk.injEq]
    refine ⟨trivial, trivial, ?_, ?_⟩ <;> field_simp <;> ring
  · intro x0 y0 x1 y1
    simp only [toW, Prod.mk.injEq]
    refine ⟨trivial, trivial, ?_, ?_⟩ <;> field_simp <;> ring
