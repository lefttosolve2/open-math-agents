import OMAStatements.S_mse_1991269
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1991269.main := by
  intro n hn
  have key : ∀ m : ℕ, ¬ Irrational (Real.sqrt m) → IsSquare m := by
    intro m hm
    by_contra h
    exact hm (irrational_sqrt_natCast_iff.mpr h)
  rintro ⟨q, hq⟩
  have hsq : (q : ℝ) ^ 2 = n + Real.sqrt n := by
    rw [hq, Real.sq_sqrt (by positivity)]
  have h1 : IsSquare n := key n (fun hirr => hirr (Set.mem_range.mpr ⟨q ^ 2 - n, by push_cast; linarith⟩))
  obtain ⟨k, hk⟩ := h1
  have hk' : Real.sqrt n = k := by
    rw [hk]
    push_cast
    exact Real.sqrt_mul_self (Nat.cast_nonneg k)
  have h2 : IsSquare (k * k + k) := key (k * k + k) (fun hirr => hirr (Set.mem_range.mpr ⟨q, by
    rw [hq, hk', hk]
    exact congrArg Real.sqrt (Nat.cast_add (k * k) k).symm⟩))
  obtain ⟨j, hj⟩ := h2
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      simp at hk
      omega
    · exact h
  have lo : k < j := by
    by_contra hc
    push_neg at hc
    have := Nat.mul_le_mul hc hc
    linarith
  have hi : j < k + 1 := by
    by_contra hc
    push_neg at hc
    have := Nat.mul_le_mul hc hc
    nlinarith
  omega
