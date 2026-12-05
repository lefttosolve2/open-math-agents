import OMAStatements.S_mo_418417
import Mathlib

open OMA.S_mo_418417

private lemma sign_reindex (p σ : P) :
    Equiv.Perm.sign (p⁻¹ * σ) = Equiv.Perm.sign p * Equiv.Perm.sign σ := by
  rw [map_mul, Equiv.Perm.sign_inv]

private lemma sign_reindex' (p σ : P) :
    Equiv.Perm.sign (σ * p) = Equiv.Perm.sign p * Equiv.Perm.sign σ := by
  rw [map_mul, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_418417.main := by
  constructor
  · intro A _ M p
    constructor
    · unfold detLike
      conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft p⁻¹) _]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      rw [show (Equiv.mulLeft p⁻¹) σ = p⁻¹ * σ from rfl, sign_reindex, mul_smul]
      congr 2
      apply Finset.sum_congr rfl
      intro ρ _
      simp [word, Equiv.Perm.mul_apply]
    · unfold detLike
      conv_lhs => rw [← Equiv.sum_comp (Equiv.mulRight p) _]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      rw [show (Equiv.mulRight p) σ = σ * p from rfl, sign_reindex', mul_smul]
      congr 2
      rw [← Equiv.sum_comp (Equiv.mulLeft p) (word M σ)]
      apply Finset.sum_congr rfl
      intro ρ _
      rfl
  · intro R _ M
    rw [Matrix.det_apply, Finset.smul_sum]
    unfold detLike
    apply Finset.sum_congr rfl
    intro σ _
    have h (ρ : P) : word M σ ρ = 2 • ∏ i : Fin 3, M (σ i) i := by
      have hprod := Equiv.prod_comp ρ (fun i => M (σ i) i)
      rw [Fin.prod_univ_three] at hprod
      rw [← hprod, two_nsmul]
      simp [word, mul_assoc]
    simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    change Equiv.Perm.sign σ • (6 • (2 • ∏ i : Fin 3, M (σ i) i)) =
      12 • (Equiv.Perm.sign σ • ∏ i : Fin 3, M (σ i) i)
    rw [smul_smul, show 6 * 2 = (12 : ℕ) by decide, smul_comm]
