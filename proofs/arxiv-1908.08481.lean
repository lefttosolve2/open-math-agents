import OMAStatements.S_arxiv_1908_08481
import Mathlib

/-!
Induction on the generated equivalence. For a generating pair `x ≠ y`, unbiasedness gives
`ω x (rev y) = ω y (rev x) > 0`, and dividing the balance equation by this number gives
`π x * s (rev y) = π y * s (rev x)`, which is the claim because the `s` values are positive.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_08481.main := by
  intro S _ rev s π ω _ _ hs _ _ _ _ _ _ _ hbalance hunbiased a b hab
  unfold OMA.S_arxiv_1908_08481.sameClass at hab
  induction hab with
  | rel x y h =>
    by_cases hxy : x = y
    · rw [hxy]
    · have hω : 0 < ω x (rev y) := by
        rcases h with h | h
        · exact h
        · rw [hunbiased x y]
          exact h
      have hb := hbalance x y hxy
      rw [← hunbiased x y] at hb
      have hsx : 0 < s (rev x) := (hs (rev x)).1
      have hsy : 0 < s (rev y) := (hs (rev y)).1
      rw [div_eq_div_iff hsx.ne' hsy.ne']
      have h3 : ω x (rev y) * (π x * s (rev y) - π y * s (rev x)) = 0 := by
        linear_combination hb
      rcases mul_eq_zero.mp h3 with h0 | h0
      · exact absurd h0 hω.ne'
      · linarith
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
