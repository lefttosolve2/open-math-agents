import OMAStatements.S_mo_161089
import Mathlib

/-! Written out, `Balance a p` says `p₀(p₁ + p₂) = 0`, `p₁(p₀ + p₂) = a p₀` and `p₂(p₀ + p₁) = 0`.
With `p ≥ 0` the first equation gives `p₀ = 0` or `p₁ = p₂ = 0`; in the second case the second
equation gives `a p₀ = 0`, so `p₀ = 0` as well. With `p₀ = 0` the third equation is `p₁ p₂ = 0`.
Conversely these values satisfy all three equations. -/

open OMA.S_mo_161089 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_161089.main := by
  intro a ha p hp
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have e : Balance a p ↔ (p 0 * (p 1 + p 2) = 0 ∧ p 1 * (p 0 + p 2) = a * p 0 ∧
      p 2 * (p 0 + p 1) = 0) := by
    simp only [Balance, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, vecMul, dotProduct,
      Fin.sum_univ_three, A, B, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_two,
      empty_val', cons_val_fin_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, head_cons,
      head_fin_const, vecHead, vecTail, Function.comp, mul_zero, mul_one, add_zero, zero_add]
    constructor
    · rintro ⟨e0, e1, e2⟩; refine ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨e0, e1, e2⟩; refine ⟨by linarith, by linarith, by linarith⟩
  rw [e]
  constructor
  · rintro ⟨e0, e1, e2⟩
    rcases mul_eq_zero.1 e0 with hz | hz
    · refine ⟨hz, ?_⟩
      rw [hz, zero_add] at e2
      rcases mul_eq_zero.1 e2 with h | h
      · exact Or.inr h
      · exact Or.inl h
    · have hp1 : p 1 = 0 := by linarith
      have hp2 : p 2 = 0 := by linarith
      rw [hp1, zero_mul] at e1
      have : p 0 = 0 := by
        rcases mul_eq_zero.1 e1.symm with h | h
        · linarith
        · exact h
      exact ⟨this, Or.inl hp1⟩
  · rintro ⟨hz, h | h⟩
    · rw [hz, h]; ring_nf; simp
    · rw [hz, h]; ring_nf; simp
