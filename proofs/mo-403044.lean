import OMAStatements.S_mo_403044
import Mathlib

/-!
The plane `a + b + c = 0` is parametrised by its first two coordinates. If the cyclic shift
`(c, a, b)` were `l • (a, b, c)`, then `c = l a`, `a = l b`, `b = l c`, so `a (l ^ 3 - 1) = 0`.
Either `a = 0`, which forces `c = 0` and `b = 0`, or `l ^ 3 = 1`, so `l = 1` over the reals,
and then `a = b = c` with sum zero gives the zero vector again.
-/

theorem OMA.solution : type_of% @OMA.S_mo_403044.main := by
  intro V
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, c⟩ hv
    have hv' : a + b + c = 0 := hv
    have hc : c = -a - b := by linarith
    refine ⟨(a, b), ?_, ?_⟩
    · show (a, b, c) = (a, b, -a - b)
      rw [hc]
    · rintro ⟨a', b'⟩ h
      have h' : (a, b, c) = (a', b', -a' - b') := h
      simp only [Prod.mk.injEq] at h'
      obtain ⟨h1, h2, -⟩ := h'
      rw [h1, h2]
  · rintro ⟨a, b, c⟩ hv hne l h
    have hv' : a + b + c = 0 := hv
    have h' : (c, a, b) = (l * a, l * b, l * c) := h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨h1, h2, h3⟩ := h'
    apply hne
    have ha : a * (l ^ 3 - 1) = 0 := by
      linear_combination (-1) * h2 - l * h3 - l ^ 2 * h1
    have key : a = 0 ∧ b = 0 ∧ c = 0 := by
      rcases mul_eq_zero.mp ha with h0 | h0
      · have hc : c = 0 := by rw [h1, h0, mul_zero]
        have hb : b = 0 := by rw [h3, hc, mul_zero]
        exact ⟨h0, hb, hc⟩
      · have h4 : (l - 1) * (l ^ 2 + l + 1) = 0 := by linear_combination h0
        have hl : l = 1 := by
          rcases mul_eq_zero.mp h4 with h5 | h5
          · linarith
          · nlinarith [sq_nonneg (2 * l + 1)]
        rw [hl, one_mul] at h1 h2 h3
        have h6 : a = 0 := by linarith
        exact ⟨h6, by linarith, by linarith⟩
    obtain ⟨e1, e2, e3⟩ := key
    rw [e1, e2, e3]
    rfl
