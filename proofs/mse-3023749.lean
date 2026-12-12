import OMAStatements.S_mse_3023749
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3023749.main := by
  intro hs
  obtain ⟨p, hp⟩ := hs (0, 1)
  simp only [Prod.mk.injEq] at hp
  obtain ⟨h1, h2⟩ := hp
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h1
  have h2' : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ)}) (p - 1) = 0 := by
    rw [map_sub, h2, map_one, sub_self]
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h2'
  obtain ⟨q, hq⟩ := h1
  obtain ⟨r, hr⟩ := h2'
  have e1 := congrArg (Polynomial.eval 0) hq
  have e2 := congrArg (Polynomial.eval 0) hr
  simp at e1 e2
  omega
