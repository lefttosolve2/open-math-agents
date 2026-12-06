import OMAStatements.S_mo_154939
import Mathlib

/-!
# Proof of mo-154939

1. For odd `k`, a `(2k)`-cycle has sign `(-1)^(2k - 1) = -1` (via `Equiv.Perm.sign_of_cycleType`),
   so `sign (c₁ * c₂) = 1`, whereas a product of `k` disjoint transpositions has sign
   `(-1)^k = -1`, ruling out `c₁ * c₂ = σ`.
2. For `k = 2`, `c₂` is uniquely determined by `c₁` via `c₂ = c₁⁻¹ * swap 0 1 * swap 2 3`,
   reducing the `S₄ × S₄` filter cardinality to a `24`-element `Finset.univ` filter on
   `Equiv.Perm (Fin 4)` checked in the kernel by `decide`.
-/

open OMA.S_mo_154939

private lemma sign_of_cycleType_eq {n : ℕ} (g : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign g = (-1) ^ (g.cycleType.sum + g.cycleType.card) := by
  exact Equiv.Perm.sign_of_cycleType g

theorem OMA.solution : type_of% @OMA.S_mo_154939.main := by
  constructor
  · intro k hk σ c₁ c₂ hσ hc1 hc2 heq
    have hs1 : Equiv.Perm.sign c₁ = -1 := by
      rw [sign_of_cycleType_eq, hc1]
      simp only [Multiset.sum_singleton, Multiset.card_singleton]
      exact Odd.neg_one_pow ⟨k, rfl⟩
    have hs2 : Equiv.Perm.sign c₂ = -1 := by
      rw [sign_of_cycleType_eq, hc2]
      simp only [Multiset.sum_singleton, Multiset.card_singleton]
      exact Odd.neg_one_pow ⟨k, rfl⟩
    have hsσ : Equiv.Perm.sign σ = -1 := by
      rw [sign_of_cycleType_eq, hσ]
      simp only [Multiset.sum_replicate, smul_eq_mul, Multiset.card_replicate]
      have hodd : Odd (k * 2 + k) := by
        obtain ⟨m, rfl⟩ := hk
        exact ⟨3 * m + 1, by ring⟩
      exact hodd.neg_one_pow
    have hmul : Equiv.Perm.sign (c₁ * c₂) = Equiv.Perm.sign σ := congrArg Equiv.Perm.sign heq
    rw [map_mul, hs1, hs2, hsσ] at hmul
    norm_num at hmul
  · let σ0 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    let T4 : Finset (Equiv.Perm (Fin 4)) :=
      Finset.univ.filter fun c1 => c1.cycleType = {4} ∧ (c1⁻¹ * σ0).cycleType = {4}
    have hT4 : T4.card = 2 := by decide
    rw [← hT4]
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [T4, Finset.mem_filter, Finset.mem_univ, true_and]
      have hp2 : p.2 = p.1⁻¹ * σ0 := by
        rw [show σ0 = p.1 * p.2 from hp.2.2.symm, ← mul_assoc, inv_mul_cancel, one_mul]
      rw [← hp2]
      exact ⟨hp.1, hp.2.1⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      refine Prod.ext heq ?_
      have h1 : p₁.2 = p₁.1⁻¹ * σ0 := by
        rw [show σ0 = p₁.1 * p₁.2 from hp₁.2.2.symm, ← mul_assoc, inv_mul_cancel, one_mul]
      have h2 : p₂.2 = p₂.1⁻¹ * σ0 := by
        rw [show σ0 = p₂.1 * p₂.2 from hp₂.2.2.symm, ← mul_assoc, inv_mul_cancel, one_mul]
      rw [h1, h2, heq]
    · intro c1 hc1
      simp only [T4, Finset.mem_filter, Finset.mem_univ, true_and] at hc1
      refine ⟨(c1, c1⁻¹ * σ0), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hc1.1, hc1.2, by rw [← mul_assoc, mul_inv_cancel, one_mul]⟩
