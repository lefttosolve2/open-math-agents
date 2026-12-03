import OMAStatements.S_arxiv_1908_08481
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_1908_08481.main := by
  intro S _ rev s π ω _involution _noFixed hs _hπ _hω _noSelf hnoReverse _rows _stationary
    _symmetricMass hbalance hunbiased a b hab
  induction hab with
  | rel x y hxy =>
    by_cases hxy' : x = y
    · rw [hxy']
    · have hw : 0 < ω x (rev y) := by
        rcases hxy with h | h
        · exact h
        · rw [hunbiased]; exact h
      have hb := hbalance x y hxy'
      rw [← hunbiased x y] at hb
      have hsx := (hs (rev x)).1
      have hsy := (hs (rev y)).1
      have h2 : π x * s (rev y) = π y * s (rev x) := by
        have : ω x (rev y) * (π x * s (rev y)) = ω x (rev y) * (π y * s (rev x)) := by
          linarith [hb]
        exact mul_left_cancel₀ hw.ne' this
      rw [div_eq_div_iff hsx.ne' hsy.ne']
      linarith
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
