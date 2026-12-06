import OMAStatements.S_arxiv_2611_14110
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_14110.main := by
  intro k V V' _ _ _ _ _ ε ε' hε hε'
  constructor
  · intro a b v hv
    have hdiff : v - a * b = 0 := by
      apply hε
      intro c
      rw [sub_mul, map_sub, hv c, sub_self]
    exact sub_eq_zero.mp hdiff
  · intro Φ h2 h3
    have hmul : ∀ a b : V, Φ (a * b) = Φ a * Φ b := by
      intro a b
      have hdiff : Φ (a * b) - Φ a * Φ b = 0 := by
        apply hε'
        intro d
        let c := Φ.symm d
        have hd : Φ c = d := Φ.apply_symm_apply d
        rw [← hd, sub_mul, map_sub, h2 (a * b) c, h3 a b c, sub_self]
      exact sub_eq_zero.mp hdiff
    refine ⟨hmul, ?_⟩
    have h1 : Φ 1 * (1 : V') = 1 := by
      let c := Φ.symm (1 : V')
      have hc : Φ c = 1 := Φ.apply_symm_apply 1
      calc Φ 1 * (1 : V') = Φ 1 * Φ c := by rw [hc]
        _ = Φ (1 * c) := (hmul 1 c).symm
        _ = Φ c := by rw [one_mul]
        _ = 1 := hc
    simpa only [mul_one] using h1
