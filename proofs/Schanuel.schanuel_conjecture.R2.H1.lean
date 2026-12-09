import OMAReductions.R_Schanuel_schanuel_conjecture_R2

-- Proof of Schanuel.schanuel_conjecture.R2.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Schanuel.schanuel_conjecture.R2.H1`

Proves:
1. Base case `n = 0`: `0 ≤ Algebra.trdeg ℚ _`.
2. Any `ℚ`-linearly independent `z : Fin n → ℂ` is injective and vanishes nowhere (`∀ i, z i ≠ 0`).
3. `AlgebraicIndependent ℚ f → (n : Cardinal) ≤ Algebra.trdeg ℚ (adjoin ℚ ...)` via
   `AlgebraicIndependent.cardinalMk_le_trdeg`.
-/

namespace OMA.P_Schanuel_schanuel_conjecture_R2_H1

open scoped Real Complex
open IntermediateField

lemma base_zero (z : Fin 0 → ℂ) :
    (0 : Cardinal) ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (cexp ∘ z))) :=
  zero_le

lemma linIndep_inj_ne_zero (n : ℕ) (z : Fin n → ℂ) (h : LinearIndependent ℚ z) :
    Function.Injective z ∧ ∀ i, z i ≠ 0 :=
  ⟨h.injective, fun i => h.ne_zero i⟩

lemma algIndep_le_trdeg (n : ℕ) (z : Fin n → ℂ)
    (f : Fin n → adjoin ℚ (Set.range z ∪ Set.range (cexp ∘ z)))
    (hf : AlgebraicIndependent ℚ f) :
    (n : Cardinal) ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (cexp ∘ z))) := by
  have hle := hf.cardinalMk_le_trdeg
  simpa [Cardinal.mk_fin] using hle

end OMA.P_Schanuel_schanuel_conjecture_R2_H1

theorem OMA.solution : OMA.R_Schanuel_schanuel_conjecture_R2.H1 :=
  ⟨OMA.P_Schanuel_schanuel_conjecture_R2_H1.base_zero,
   OMA.P_Schanuel_schanuel_conjecture_R2_H1.linIndep_inj_ne_zero,
   OMA.P_Schanuel_schanuel_conjecture_R2_H1.algIndep_le_trdeg⟩
