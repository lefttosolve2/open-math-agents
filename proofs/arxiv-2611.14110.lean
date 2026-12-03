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
  · intro Φ h2 h3
    have hmul : ∀ a b, Φ (a * b) = Φ a * Φ b := by
      intro a b
      have h0 : Φ (a * b) - Φ a * Φ b = 0 := by
        apply hnd'
        intro c'
        obtain ⟨c, rfl⟩ := Φ.surjective c'
        rw [sub_mul, map_sub, h2 (a * b) c, h3 a b c, sub_self]
      exact sub_eq_zero.mp h0
    refine ⟨hmul, ?_⟩
    obtain ⟨u, hu⟩ := Φ.surjective 1
    have hu1 : u = 1 := by
      have h1 : Φ (u * 1) = Φ 1 := by
        rw [hmul, hu, one_mul]
      have h4 := Φ.injective h1
      rwa [mul_one] at h4
    rw [hu1] at hu
    exact hu
