import OMAStatements.S_mse_3005725
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3005725.main := by
  rintro ⟨f, hm, h2, hmul⟩
  have f4 : f 4 = 9 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, hmul 2 2 (by norm_num) (by norm_num), h2]
  have f8 : f 8 = 27 := by
    rw [show (8 : ℕ) = 2 * 4 from rfl, hmul 2 4 (by norm_num) (by norm_num), h2, f4]
  have f9 : f 9 = f 3 * f 3 := by
    rw [show (9 : ℕ) = 3 * 3 from rfl, hmul 3 3 (by norm_num) (by norm_num)]
  have f16 : f 16 = 81 := by
    rw [show (16 : ℕ) = 4 * 4 from rfl, hmul 4 4 (by norm_num) (by norm_num), f4]
  have f256 : f 256 = 6561 := by
    rw [show (256 : ℕ) = 16 * 16 from rfl, hmul 16 16 (by norm_num) (by norm_num), f16]
  have f81 : f 81 = f 9 * f 9 := by
    rw [show (81 : ℕ) = 9 * 9 from rfl, hmul 9 9 (by norm_num) (by norm_num)]
  have f243 : f 243 = f 3 * f 81 := by
    rw [show (243 : ℕ) = 3 * 81 from rfl, hmul 3 81 (by norm_num) (by norm_num)]
  have l1 : f 8 < f 9 :=
    hm (by norm_num : (8 : ℕ) ∈ Set.Ici 1) (by norm_num : (9 : ℕ) ∈ Set.Ici 1) (by norm_num)
  have l2 : f 243 < f 256 :=
    hm (by norm_num : (243 : ℕ) ∈ Set.Ici 1) (by norm_num : (256 : ℕ) ∈ Set.Ici 1) (by norm_num)
  rw [f8, f9] at l1
  rw [f243, f81, f9, f256] at l2
  have h6 : 6 ≤ f 3 := by
    by_contra hc
    push_neg at hc
    have : f 3 * f 3 ≤ 5 * 5 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have h36 : 6 * 6 ≤ f 3 * f 3 := Nat.mul_le_mul h6 h6
  have hbig : 6 * (6 * 6 * (6 * 6)) ≤ f 3 * (f 3 * f 3 * (f 3 * f 3)) :=
    Nat.mul_le_mul h6 (Nat.mul_le_mul h36 h36)
  exact absurd (lt_of_le_of_lt hbig l2) (by norm_num)
