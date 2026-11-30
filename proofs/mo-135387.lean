import OMAStatements.S_mo_135387
import Mathlib

namespace OMA.B135387

theorem pow_form (k : ℕ) (hk : 0 < k) :
    ∃ a b c d : ℕ, 5 ≤ a ∧ 1 ≤ d ∧
      (!![5, 2; 2, 1] : Matrix (Fin 2) (Fin 2) ℂ) ^ k = !![(a : ℂ), b; c, d] := by
  induction k with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      exact ⟨5, 2, 2, 1, le_refl _, le_refl _, by
        rw [pow_one]; ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    · obtain ⟨a, b, c, d, ha, hd, he⟩ := ih h
      refine ⟨5 * a + 2 * b, 2 * a + b, 5 * c + 2 * d, 2 * c + d, by omega, by omega, ?_⟩
      rw [pow_succ, he]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end OMA.B135387

theorem OMA.solution : type_of% @OMA.S_mo_135387.main := by
  intro U V hU hV
  have hUV : U * V = !![5, 2; 2, 1] := by
    subst hU hV
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  refine ⟨hUV, ?_⟩
  intro k hk hnil
  rw [hUV] at hnil
  obtain ⟨a, b, c, d, ha, hd, he⟩ := OMA.B135387.pow_form k hk
  rw [he] at hnil
  have h1 := Matrix.isNilpotent_trace_of_isNilpotent hnil
  have h2 := h1.eq_zero
  rw [Matrix.trace_fin_two] at h2
  simp at h2
  have h3 : ((a : ℂ) - 1) + ((d : ℂ) - 1) = 0 := by
    have := h2
    linear_combination this
  have h4 : ((a + d : ℕ) : ℂ) = 2 := by push_cast; linear_combination h3
  have h5 : a + d = 2 := by exact_mod_cast h4
  omega
