import OMAStatements.S_mo_266525
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_266525.main := by
  have hrec : ∀ n : ℕ, 1 ≤ n → 4 * ((n : ℝ) + 1) ^ 2 * OMA.S_mo_266525.a (n + 1) =
      4 * (n : ℝ) ^ 2 * OMA.S_mo_266525.a n + OMA.S_mo_266525.a (n + 1) := by
    intro n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have h1 : Real.Gamma ((n:ℝ) + 1) = n * Real.Gamma n := Real.Gamma_add_one hn'.ne'
    have h2 : Real.Gamma ((n:ℝ) + 1 + 1/2) = ((n:ℝ)+1/2) * Real.Gamma ((n:ℝ)+1/2) := by
      rw [show (n:ℝ) + 1 + 1/2 = ((n:ℝ)+1/2) + 1 by ring]; exact Real.Gamma_add_one (by positivity)
    have hpos : 0 < Real.Gamma ((n:ℝ)+1/2) := Real.Gamma_pos_of_pos (by positivity)
    have hpos2 : 0 < Real.Gamma (n:ℝ) := Real.Gamma_pos_of_pos hn'
    simp only [OMA.S_mo_266525.a, Nat.cast_add, Nat.cast_one, h1, h2]
    field_simp
    ring
  have a1 : OMA.S_mo_266525.a 1 = 8 / (3 * Real.pi) := by
    simp only [OMA.S_mo_266525.a, Nat.cast_one, Real.Gamma_one]
    have h : Real.Gamma (1 + 1/2) = 1/2 * Real.sqrt Real.pi := by
      rw [show (1:ℝ) + 1/2 = 1/2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
    rw [h]
    have hs : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have hs0 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [div_pow, mul_pow, hs]
    field_simp
    ring
  refine ⟨hrec, ?_⟩
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hpi : 0 < Real.pi := Real.pi_pos
      simp only [zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, a1]
      field_simp
      ring
    · rw [Finset.sum_Icc_succ_top (by omega), ih hk]
      have := hrec k hk
      push_cast
      linarith
