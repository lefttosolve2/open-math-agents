import OMAStatements.S_arxiv_2611_14110

/-!
# Proof of arxiv-2611.14110

Proves Proposition `mir:prop-trace-reconstruction` of arXiv:2611.14110:
- Uniqueness of multiplication: `ε ((v - a * b) * c) = 0` for all `c` implies `v = a * b`
  by nondegeneracy of `ε`.
- Preservation of multiplication and unit: evaluating `ε'` against `Φ c'` on
  `Φ (a * b) - Φ a * Φ b` yields `0` for all `Φ c'`, hence all of `V'`, giving
  `Φ (a * b) = Φ a * Φ b`; applying this to `1 * Φ⁻¹ 1` gives `Φ 1 = 1`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_14110.main := by
  intro k V V' _ _ _ _ _ ε ε' hnd hnd'
  refine ⟨?_, ?_⟩
  · intro a b v hvc
    have hzero : ∀ c : V, ε ((v - a * b) * c) = 0 := by
      intro c
      rw [sub_mul, map_sub, hvc c, sub_self]
    exact sub_eq_zero.mp (hnd (v - a * b) hzero)
  · intro Φ h2 h3
    have hmul : ∀ a b : V, Φ (a * b) = Φ a * Φ b := by
      intro a b
      have hzero : ∀ c' : V', ε' ((Φ (a * b) - Φ a * Φ b) * c') = 0 := by
        intro c'
        obtain ⟨c, rfl⟩ := Φ.surjective c'
        rw [sub_mul, map_sub, h2 (a * b) c, h3 a b c, sub_self]
      exact sub_eq_zero.mp (hnd' (Φ (a * b) - Φ a * Φ b) hzero)
    refine ⟨hmul, ?_⟩
    have h1 : Φ (1 * Φ.symm 1) = Φ 1 * Φ (Φ.symm 1) := hmul 1 (Φ.symm 1)
    simpa only [one_mul, LinearEquiv.apply_symm_apply, mul_one] using h1.symm
