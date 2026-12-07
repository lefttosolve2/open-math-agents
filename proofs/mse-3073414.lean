import OMAStatements.S_mse_3073414
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3073414.main := by
  intro G _ a b hodd h
  obtain ⟨m, hm⟩ := hodd
  have h1 : a * b⁻¹ * a⁻¹ = b := by
    have e : a * b⁻¹ * a⁻¹ = (a * b * a⁻¹)⁻¹ := by group
    rw [e, h, inv_inv]
  have h2 : a ^ 2 * b * (a ^ 2)⁻¹ = b := by
    calc a ^ 2 * b * (a ^ 2)⁻¹ = a * (a * b * a⁻¹) * a⁻¹ := by rw [pow_two]; group
      _ = b := by rw [h]; exact h1
  have hk : ∀ k : ℕ, a ^ (2 * k) * b * (a ^ (2 * k))⁻¹ = b := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc a ^ (2 * (k + 1)) * b * (a ^ (2 * (k + 1)))⁻¹
          = a ^ (2 * k) * (a ^ 2 * b * (a ^ 2)⁻¹) * (a ^ (2 * k))⁻¹ := by group
        _ = b := by rw [h2, ih]
  have ha : a ^ (2 * m + 1) = 1 := by
    rw [← hm]
    exact pow_orderOf_eq_one a
  have hb : b = b⁻¹ := by
    calc b = a ^ (2 * m + 1) * b * (a ^ (2 * m + 1))⁻¹ := by rw [ha]; group
      _ = a * (a ^ (2 * m) * b * (a ^ (2 * m))⁻¹) * a⁻¹ := by group
      _ = b⁻¹ := by rw [hk m, h]
  rw [pow_two]
  calc b * b = b * b⁻¹ := by rw [← hb]
    _ = 1 := mul_inv_cancel b
