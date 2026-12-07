import OMAStatements.S_mse_3396165
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3396165.main := by
  intro G _ _ H hne hmul
  have hpow : ∀ a ∈ H, ∀ n : ℕ, a ^ (n + 1) ∈ H := by
    intro a ha n
    induction n with
    | zero => simpa using ha
    | succ m ih =>
      rw [pow_succ]
      exact hmul _ ih _ ha
  have hinv : ∀ a ∈ H, a⁻¹ ∈ H := by
    intro a ha
    have hk := orderOf_pos a
    have h1 : a ^ (2 * orderOf a - 2 + 1) = a⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← pow_succ, show 2 * orderOf a - 2 + 1 + 1 = orderOf a * 2 by omega,
        pow_mul, pow_orderOf_eq_one, one_pow]
    rw [← h1]
    exact hpow a ha _
  obtain ⟨a, ha⟩ := hne
  have h1 : (1 : G) ∈ H := by simpa using hmul a ha a⁻¹ (hinv a ha)
  exact ⟨{ carrier := H
           mul_mem' := fun {x y} hx hy => hmul x hx y hy
           one_mem' := h1
           inv_mem' := fun {x} hx => hinv x hx }, rfl⟩
