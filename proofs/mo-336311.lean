import OMAStatements.S_mo_336311
import Mathlib

/-!
Take P = X^2 - 5, constant in the parameter. Every specialization is X^2 - 5, irreducible over Q
since 5 is not a rational square, and P itself is irreducible because it is monic with an
irreducible specialization. For a root alpha (alpha^2 = 5) and a nonzero integer a, the element
beta = (1 + alpha)/2 lies in Q(a alpha), is a root of X^2 - X - 1, but every element of
Z[a alpha] has the form m + n alpha with integers m, n, and (1 + alpha)/2 = m + n alpha would give
(1 - 2m)^2 = 5 (2n - 1)^2, impossible modulo 8.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_336311.main := by
  have hq : Irreducible (X ^ 2 - C (5 : ℚ)) := by
    apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
    intro b hb
    have h5 : IsSquare ((5 : ℕ) : ℚ) := ⟨b, by push_cast; linear_combination -hb⟩
    rw [Rat.isSquare_natCast_iff] at h5
    exact (by norm_num : Nat.Prime 5).not_isSquare h5
  have hp : ∀ x : ℚ, (X ^ 2 - C (C (5 : ℚ)) : (ℚ[X])[X]).map (evalRingHom x) = X ^ 2 - C 5 := by
    intro x
    simp
  refine ⟨X ^ 2 - C (C 5), monic_X_pow_sub_C _ two_ne_zero, natDegree_X_pow_sub_C, ?_,
    ⟨X ^ 2 - C (C 5), by simp; exact (map_ofNat C 5).symm⟩, ?_⟩
  · exact Monic.irreducible_of_irreducible_map (evalRingHom 0) _
      (monic_X_pow_sub_C _ two_ne_zero) (by rw [hp 0]; exact hq)
  · intro x
    dsimp only
    rw [hp x]
    refine ⟨hq, ?_⟩
    intro α hroot a ha
    have hα : α ^ 2 = 5 := by
      simp at hroot
      linear_combination hroot
    have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
    have hgen : (a : ℂ) * α ∈ IntermediateField.adjoin ℚ ({(a : ℂ) * α} : Set ℂ) :=
      IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
    refine ⟨(1 + α) / 2, ?_, ?_, ?_⟩
    · have e : (1 + α) / 2 = algebraMap ℚ ℂ (1 / 2) +
          algebraMap ℚ ℂ (1 / (2 * a)) * ((a : ℂ) * α) := by
        simp only [map_div₀, map_one, map_mul, map_ofNat, map_intCast]
        linear_combination (-(α / 2)) * mul_inv_cancel₀ ha'
      rw [e]
      exact add_mem (IntermediateField.algebraMap_mem _ _)
        (mul_mem (IntermediateField.algebraMap_mem _ _) hgen)
    · refine ⟨X ^ 2 - (X + C 1), monic_X_pow_sub ?_, ?_⟩
      · rw [degree_X_add_C]
        norm_num
      · simp only [eval₂_sub, eval₂_X_pow, eval₂_add, eval₂_X, eval₂_one, map_one]
        linear_combination (1 / 4) * hα
    · intro hmem
      have hS : ∀ y ∈ Algebra.adjoin ℤ ({(a : ℂ) * α} : Set ℂ), ∃ m n : ℤ, y = m + n * α := by
        intro y hy
        induction hy using Algebra.adjoin_induction with
        | mem y hy =>
          rw [Set.mem_singleton_iff] at hy
          exact ⟨0, a, by rw [hy]; simp⟩
        | algebraMap r => exact ⟨r, 0, by simp⟩
        | add y z _ _ h1 h2 =>
          obtain ⟨m, n, rfl⟩ := h1
          obtain ⟨m', n', rfl⟩ := h2
          exact ⟨m + m', n + n', by push_cast; ring⟩
        | mul y z _ _ h1 h2 =>
          obtain ⟨m, n, rfl⟩ := h1
          obtain ⟨m', n', rfl⟩ := h2
          exact ⟨m * m' + 5 * n * n', m * n' + n * m', by
            push_cast
            linear_combination ((n : ℂ) * (n' : ℂ)) * hα⟩
      obtain ⟨m, n, e⟩ := hS _ hmem
      have hC : (1 - 2 * (m : ℂ)) ^ 2 = 5 * (2 * (n : ℂ) - 1) ^ 2 := by
        linear_combination (1 - 2 * (m : ℂ) + (2 * (n : ℂ) - 1) * α) * 2 * e +
          (2 * (n : ℂ) - 1) ^ 2 * hα
      have hZ : (1 - 2 * m) ^ 2 = 5 * (2 * n - 1) ^ 2 := by exact_mod_cast hC
      have hz : ∀ u v : ZMod 8, (1 - 2 * u) ^ 2 ≠ 5 * (2 * v - 1) ^ 2 := by decide
      apply hz m n
      have := congrArg (Int.cast : ℤ → ZMod 8) hZ
      push_cast at this
      exact this
