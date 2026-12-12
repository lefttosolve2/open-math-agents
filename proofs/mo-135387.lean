import OMAStatements.S_mo_135387
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_135387.main := by
  intro U V hU hV
  subst hU hV
  have hM : (!![1, 2; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 2, 1] = !![5, 2; 2, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]; norm_num
  refine ⟨hM, ?_⟩
  intro k hk hn
  rw [hM] at hn
  have key : ∀ k : ℕ, 0 < k → ∃ p q s r : ℕ,
      (!![5, 2; 2, 1] : Matrix (Fin 2) (Fin 2) ℂ) ^ k = !![(p : ℂ), q; s, r] ∧ 5 ≤ p := by
    intro k hk
    induction k with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · refine ⟨5, 2, 2, 1, ?_, le_rfl⟩
        rw [zero_add, pow_one]
        simp
      · obtain ⟨p, q, s, r, h, hp⟩ := ih hn
        refine ⟨5 * p + 2 * q, 2 * p + q, 5 * s + 2 * r, 2 * s + r, ?_, by omega⟩
        rw [pow_succ, h]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> ring
  obtain ⟨p, q, s, r, h, hp⟩ := key k hk
  have ht := Matrix.isNilpotent_trace_of_isNilpotent hn
  rw [h] at ht
  have h0 := ht.eq_zero
  rw [Matrix.trace_sub, Matrix.trace_one, Matrix.trace_fin_two] at h0
  simp at h0
  have h2 : ((p + r : ℕ) : ℂ) = ((2 : ℕ) : ℂ) := by push_cast; linear_combination h0
  have h3 := Nat.cast_injective h2
  omega
