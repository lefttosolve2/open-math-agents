import OMAStatements.S_oeis_a081921
import Mathlib

namespace A081921

open OMA.S_oeis_a081921 PowerSeries

lemma coeff_E (n : ℕ) : coeff n E = (3 : ℚ) ^ n / (n.factorial : ℚ) := by
  have h : E = rescale (3 : ℚ) (exp ℚ) := by
    unfold E
    rw [rescale_eq_subst, smul_eq_C_mul]
  rw [h, coeff_rescale, coeff_exp]
  simp [div_eq_mul_inv]

lemma coeff_B (n : ℕ) :
    coeff n B = if 2 ∣ n then (Nat.centralBinom (n / 2) : ℚ) / (4 : ℚ) ^ (n / 2) else 0 := by
  unfold B
  rw [coeff_subst_X_pow (by norm_num)]
  simp [Y]

lemma dE : (derivative ℚ) E = C 3 * E := by
  ext n
  rw [coeff_derivative, coeff_C_mul, coeff_E, coeff_E, Nat.factorial_succ]
  have h : (n.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma hB : (1 - X ^ 2) * (derivative ℚ) B = X * B := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_derivative]
  rcases n with _ | _ | m
  · norm_num [coeff_B]
  · have c1 : Nat.centralBinom 1 = 2 := by decide
    norm_num [coeff_B, c1]
  · rw [if_pos (by omega), coeff_derivative, coeff_succ_X_mul]
    have e2 : m + 1 + 1 - 2 = m := by omega
    rw [e2, coeff_B, coeff_B]
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [if_neg (by omega), if_neg (by omega)]
      simp
    · rw [if_pos (by omega), if_pos (by omega)]
      have d1 : (2 * k + 1 + 1 + 1 + 1) / 2 = k + 2 := by omega
      have d2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      rw [d1, d2]
      have hc := Nat.succ_mul_centralBinom_succ (k + 1)
      have hc' : ((k : ℚ) + 2) * (Nat.centralBinom (k + 2) : ℚ)
          = 2 * (2 * ((k : ℚ) + 1) + 1) * (Nat.centralBinom (k + 1) : ℚ) := by
        exact_mod_cast hc
      have hc2 : (Nat.centralBinom (k + 2) : ℚ)
          = 2 * (2 * ((k : ℚ) + 1) + 1) * (Nat.centralBinom (k + 1) : ℚ) / ((k : ℚ) + 2) := by
        rw [eq_div_iff (by positivity)]
        linarith
      have hp : (4 : ℚ) ^ (k + 2) = 4 * 4 ^ (k + 1) := by ring
      rw [hc2, hp]
      push_cast
      field_simp
      ring

lemma hg : (1 - X ^ 2) * (derivative ℚ) egf = (C 3 - C 3 * X ^ 2 + X) * egf := by
  unfold egf
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, dE]
  linear_combination E * hB

end A081921

open OMA.S_oeis_a081921 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a081921.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have h := congrArg (coeff (m + 2)) A081921.hg
  simp only [sub_mul, add_mul, one_mul, mul_assoc, map_sub, map_add,
    coeff_X_pow_mul, coeff_derivative, coeff_C_mul, coeff_succ_X_mul] at h
  simp only [a, Nat.reduceSubDiff, Nat.factorial_succ]
  push_cast at h ⊢
  linear_combination ((m.factorial : ℚ) * ((m : ℚ) + 1) * ((m : ℚ) + 2)) * h
