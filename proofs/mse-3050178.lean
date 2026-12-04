import OMAStatements.S_mse_3050178
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3050178.main := by
  have grow : ∀ n : ℕ, ∃ x y z : ℤ, x ^ 3 + 3 * y ^ 3 + 9 * z ^ 3 - 9 * x * y * z = 1 ∧ (n : ℤ) + 1 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z := by
    intro n
    induction n with
    | zero => exact ⟨1, 0, 0, by norm_num, by norm_num, le_refl _, le_refl _⟩
    | succ n ih =>
      obtain ⟨x, y, z, h, hx, hy, hz⟩ := ih
      have hn : (0 : ℤ) ≤ n := Nat.cast_nonneg n
      refine ⟨4 * x + 6 * y + 9 * z, 3 * x + 4 * y + 6 * z, 2 * x + 3 * y + 4 * z, ?_, ?_, ?_, ?_⟩
      · linear_combination h
      · push_cast
        linarith
      · linarith
      · linarith
  apply Set.Infinite.of_image (fun v : ℤ × ℤ × ℤ => v.1)
  apply Set.infinite_of_not_bddAbove
  rintro ⟨M, hM⟩
  obtain ⟨x, y, z, h, hx, -, -⟩ := grow M.toNat
  have hmem : x ∈ (fun v : ℤ × ℤ × ℤ => v.1) '' {v : ℤ × ℤ × ℤ | v.1 ^ 3 + 3 * v.2.1 ^ 3 + 9 * v.2.2 ^ 3 - 9 * v.1 * v.2.1 * v.2.2 = 1} := ⟨(x, y, z), h, rfl⟩
  have h1 := hM hmem
  have h2 := Int.self_le_toNat M
  omega
