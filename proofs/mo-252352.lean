import OMAStatements.S_mo_252352
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_252352.main) := by
  intro h
  let p : ℝ[X] := X ^ 2 - 1
  have hp_deg : p.natDegree = 2 * 1 := by
    have h1 : (X ^ 2 - (1 : ℝ[X])).natDegree = 2 := by
      rw [show (1 : ℝ[X]) = C 1 from rfl, natDegree_sub_eq_left_of_natDegree_lt]
      · exact natDegree_X_pow 2
      · simp
    simpa [p] using h1
  have hp_even : p.comp (-X) = p := by
    simp [p, sub_comp, pow_comp]
  have hp_roots : p.roots.card = p.natDegree := by
    have hfac : p = (X - C (1 : ℝ)) * (X - C (-1 : ℝ)) := by
      simp only [p, map_one, map_neg]
      ring
    have hne : p ≠ 0 := by
      intro h0
      have := congrArg Polynomial.natDegree h0
      rw [hp_deg, natDegree_zero] at this
      omega
    rw [hp_deg, hfac, roots_mul (by rwa [← hfac]), Multiset.card_add,
      roots_X_sub_C, roots_X_sub_C]
    simp
  obtain ⟨q, hq_deg, _, hq_eq⟩ := h 1 p Nat.one_pos hp_deg hp_even hp_roots
  have hq_form : q = C (q.coeff 1) * X + C (q.coeff 0) := by
    ext k
    simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C]
    match k with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      have hgt : q.natDegree < k + 2 := by omega
      simp [coeff_eq_zero_of_natDegree_lt hgt]
  have hq_neg : q.comp (-X) = -C (q.coeff 1) * X + C (q.coeff 0) := by
    conv_lhs => rw [hq_form]
    simp [add_comp, mul_comp]
  have hprod : q * q.comp (-X) = -C ((q.coeff 1) ^ 2) * X ^ 2 + C ((q.coeff 0) ^ 2) := by
    calc q * q.comp (-X)
        = (C (q.coeff 1) * X + C (q.coeff 0)) * (-C (q.coeff 1) * X + C (q.coeff 0)) := by
            rw [hq_neg]; congr 1
      _ = -C ((q.coeff 1) ^ 2) * X ^ 2 + C ((q.coeff 0) ^ 2) := by
            simp only [map_pow]; ring
  rw [hprod] at hq_eq
  have hc2 := congrArg (fun f : ℝ[X] => f.coeff 2) hq_eq
  simp only [p, coeff_sub, coeff_X_pow, coeff_one, coeff_add, neg_mul, coeff_neg,
    coeff_C_mul_X_pow, coeff_C] at hc2
  norm_num at hc2
  nlinarith [sq_nonneg (q.coeff 1)]
