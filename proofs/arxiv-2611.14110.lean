import OMAStatements.S_arxiv_2611_14110

namespace OMA.P_arxiv_2611_14110

open OMA.S_arxiv_2611_14110

theorem solution : ∀ (k V V' : Type) [Field k] [CommRing V] [Algebra k V] [CommRing V']
    [Algebra k V'] (ε : V →ₗ[k] k) (ε' : V' →ₗ[k] k),
    (∀ v : V, (∀ c, ε (v * c) = 0) → v = 0) → (∀ v : V', (∀ c, ε' (v * c) = 0) → v = 0) →
    (∀ a b v : V, (∀ c, ε (v * c) = ε (a * b * c)) → v = a * b) ∧
    ∀ Φ : V ≃ₗ[k] V', (∀ a b, ε' (Φ a * Φ b) = ε (a * b)) →
      (∀ a b c, ε' (Φ a * Φ b * Φ c) = ε (a * b * c)) →
      (∀ a b, Φ (a * b) = Φ a * Φ b) ∧ Φ 1 = 1 := by
  intro k V V' _ _ _ _ _ ε ε' hε hε'
  refine ⟨?_, ?_⟩
  · intro a b v h
    have h0 : v - a * b = 0 := hε (v - a * b) fun c => by
      rw [sub_mul, map_sub, h c, sub_self]
    exact sub_eq_zero.mp h0
  · intro Φ hT2 hT3
    have hmul : ∀ a b : V, Φ (a * b) = Φ a * Φ b := by
      intro a b
      have h0 : Φ (a * b) - Φ a * Φ b = 0 := hε' (Φ (a * b) - Φ a * Φ b) fun c' => by
        have hc : Φ (Φ.symm c') = c' := Φ.apply_symm_apply c'
        rw [← hc, sub_mul, map_sub, hT2 (a * b) (Φ.symm c'), hT3 a b (Φ.symm c'), sub_self]
      exact sub_eq_zero.mp h0
    refine ⟨hmul, ?_⟩
    have h1 : Φ 1 * (1 : V') = 1 := by
      have hc := Φ.apply_symm_apply (1 : V')
      calc Φ 1 * (1 : V') = Φ 1 * Φ (Φ.symm 1) := by rw [hc]
        _ = Φ (1 * Φ.symm 1) := (hmul 1 (Φ.symm 1)).symm
        _ = Φ (Φ.symm 1) := by rw [one_mul]
        _ = 1 := hc
    rwa [mul_one] at h1

end OMA.P_arxiv_2611_14110

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_14110.main := OMA.P_arxiv_2611_14110.solution
