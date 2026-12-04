import OMAStatements.S_arxiv_2611_14110
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_14110.main := by
  intro k V V' _ _ _ _ _ ε ε' hnd hnd'
  refine ⟨?_, ?_⟩
  · intro a b v h
    have h0 : v - a * b = 0 := by
      apply hnd
      intro c
      rw [sub_mul, map_sub, h c, sub_self]
    exact sub_eq_zero.mp h0
  · intro Φ hpair htriple
    have hmul : ∀ a b, Φ (a * b) = Φ a * Φ b := by
      intro a b
      have h0 : Φ (a * b) - Φ a * Φ b = 0 := by
        apply hnd'
        intro c'
        obtain ⟨c, rfl⟩ := Φ.surjective c'
        rw [sub_mul, map_sub, hpair (a * b) c, htriple a b c, sub_self]
      exact sub_eq_zero.mp h0
    refine ⟨hmul, ?_⟩
    have h1 : ∀ w : V', Φ 1 * w = w := by
      intro w
      obtain ⟨b, rfl⟩ := Φ.surjective w
      rw [← hmul, one_mul]
    have h2 := h1 1
    rwa [mul_one] at h2
