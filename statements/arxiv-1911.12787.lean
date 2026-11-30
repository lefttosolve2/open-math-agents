import Mathlib

/-!
# Reverse arrows vanish in stable nested instanton representations

Giulio Bonelli, Nadir Fasola, and Alessandro Tanzini,
*Flags of sheaves, quivers and symmetric polynomials*, Corollary 1.2.
https://arxiv.org/abs/1911.12787

Use the equivalent stability conditions S1 and S2 of Proposition 1.1
in the specified stability chamber. For such a representation of the
nested ADHM quiver every reverse arrow G is zero.
-/

namespace OMA.S_arxiv_1911_12787

abbrev Space (n : ℕ) := Fin n → ℂ

structure NestedADHM {N : ℕ} (r : ℕ) (n : Fin (N + 1) → ℕ) where
  B : (j : Fin (N + 1)) → Fin 2 → Module.End ℂ (Space (n j))
  framing : Space r →ₗ[ℂ] Space (n 0)
  coframing : Space (n 0) →ₗ[ℂ] Space r
  F : (i : Fin N) → Space (n i.succ) →ₗ[ℂ] Space (n i.castSucc)
  G : (i : Fin N) → Space (n i.castSucc) →ₗ[ℂ] Space (n i.succ)
  baseRelation : B 0 0 * B 0 1 - B 0 1 * B 0 0 + framing.comp coframing = 0
  commute : ∀ i : Fin N, B i.succ 0 * B i.succ 1 = B i.succ 1 * B i.succ 0
  forwardCommute : ∀ i j, (B i.castSucc j).comp (F i) = (F i).comp (B i.succ j)
  backwardCommute : ∀ i j, (G i).comp (B i.castSucc j) = (B i.succ j).comp (G i)
  zeroComposition : ∀ i, (F i).comp (G i) = 0
  framingRelations : ∀ h : 0 < N,
    coframing.comp (F ⟨0, h⟩) = 0 ∧ (G ⟨0, h⟩).comp framing = 0

def Stable {N r : ℕ} {n : Fin (N + 1) → ℕ} (X : NestedADHM r n) : Prop :=
  (∀ i, Function.Injective (X.F i)) ∧
    ∀ S : Submodule ℂ (Space (n 0)), LinearMap.range X.framing ≤ S →
      (∀ j v, v ∈ S → X.B 0 j v ∈ S) → S = ⊤

theorem main : ∀ {N r : ℕ} {n : Fin (N + 1) → ℕ}, 0 < r → (∀ i, 0 < n i) →
    ∀ X : NestedADHM r n, Stable X → ∀ i, X.G i = 0 := by
  sorry

end OMA.S_arxiv_1911_12787
