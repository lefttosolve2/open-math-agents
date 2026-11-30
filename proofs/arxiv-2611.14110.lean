import OMAStatements.S_arxiv_2611_14110
import Mathlib

-- As in the paper: T₂(v - ab, c) = 0 for all c forces v = ab. For Φ,
-- T₂'(Φ(ab) - Φa Φb, Φc) = T₂(ab, c) - T₃(a, b, c) = 0, and Φ is surjective, so
-- Φ(ab) = Φa Φb by nondegeneracy; then Φ1 · x = x for every x, so Φ1 = 1.

namespace OMA.Proof_arxiv_2611_14110

theorem main_proof : ∀ (k V V' : Type) [Field k] [CommRing V] [Algebra k V] [CommRing V']
    [Algebra k V'] (ε : V →ₗ[k] k) (ε' : V' →ₗ[k] k),
    (∀ v : V, (∀ c, ε (v * c) = 0) → v = 0) → (∀ v : V', (∀ c, ε' (v * c) = 0) → v = 0) →
    (∀ a b v : V, (∀ c, ε (v * c) = ε (a * b * c)) → v = a * b) ∧
    ∀ Φ : V ≃ₗ[k] V', (∀ a b, ε' (Φ a * Φ b) = ε (a * b)) →
      (∀ a b c, ε' (Φ a * Φ b * Φ c) = ε (a * b * c)) →
      (∀ a b, Φ (a * b) = Φ a * Φ b) ∧ Φ 1 = 1 := by
  intro k V V' _ _ _ _ _ ε ε' hnd hnd'
  refine ⟨fun a b v hv => ?_, fun Φ h2 h3 => ?_⟩
  · have := hnd (v - a * b) (fun c => by rw [sub_mul, map_sub, hv c, sub_self])
    exact sub_eq_zero.1 this
  · have hmul : ∀ a b, Φ (a * b) = Φ a * Φ b := by
      intro a b
      have := hnd' (Φ (a * b) - Φ a * Φ b) (fun c' => by
        obtain ⟨c, rfl⟩ := Φ.surjective c'
        rw [sub_mul, map_sub, h2, h3, sub_self])
      exact sub_eq_zero.1 this
    refine ⟨hmul, ?_⟩
    have h := hmul 1 (Φ.symm 1)
    rw [one_mul, LinearEquiv.apply_symm_apply, mul_one] at h
    exact h.symm

end OMA.Proof_arxiv_2611_14110

open OMA.Proof_arxiv_2611_14110 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_14110.main := main_proof
