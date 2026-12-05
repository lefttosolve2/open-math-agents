import OMAStatements.S_mo_415014
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_415014.main := by
  refine ⟨fun a b u v => a*v - b*u, Polynomial.X, Polynomial.X, fun _ _ _ _ => rfl,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b t
    simp only [Polynomial.eval_X]
    constructor
    · intro h
      linear_combination -h
    · intro h
      linear_combination -h
  · intro a b s
    simp only [Polynomial.eval_X]
    constructor
    · intro h
      linear_combination h
    · intro h
      linear_combination h
  · intro a b
    show a * b - b * a = 0
    ring
  · intro a b u v hab huv h0
    have h0' : a * v - b * u = 0 := h0
    by_cases ha : a = 0
    · subst ha
      have hb : b ≠ 0 := by
        rcases hab with h | h
        · exact absurd rfl h
        · exact h
      have hu : u = 0 := by
        have hbu : b * u = 0 := by linear_combination -h0'
        rcases mul_eq_zero.1 hbu with h | h
        · exact absurd h hb
        · exact h
      have hv : v ≠ 0 := by
        rcases huv with h | h
        · exact absurd hu h
        · exact h
      refine ⟨v / b, div_ne_zero hv hb, ?_, ?_⟩
      · rw [hu]; ring
      · exact (div_mul_cancel₀ v hb).symm
    · have hu : u ≠ 0 := by
        intro hu
        subst hu
        have hav : a * v = 0 := by linear_combination h0'
        rcases mul_eq_zero.1 hav with h | h
        · exact ha h
        · rcases huv with h' | h'
          · exact h' rfl
          · exact h' h
      refine ⟨u / a, div_ne_zero hu ha, ?_, ?_⟩
      · exact (div_mul_cancel₀ u ha).symm
      · field_simp
        linear_combination h0'
  · intro R x t p hp
    apply le_antisymm
    · rw [Ideal.span_le]
      intro y hy
      rcases hy with rfl | hy
      · exact Ideal.subset_span (Set.mem_singleton _)
      · rw [Set.mem_singleton_iff] at hy
        rw [hy]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    · exact Ideal.span_mono (by simp)
  · intro u v
    show (0 : ℂ) * v - 0 * u = 0
    ring
