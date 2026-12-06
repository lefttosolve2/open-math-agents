import OMAStatements.S_mo_252352

open Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_252352.main) := by
  intro h
  set p : ℝ[X] := X ^ 2 - 1
  have hp_deg : p.natDegree = 2 := by
    change (X ^ 2 - C (1 : ℝ)).natDegree = 2
    exact natDegree_X_pow_sub_C
  have hp_even : p.comp (-X) = p := by simp [p]
  have hp_fac : p = (X - C (1 : ℝ)) * (X - C (-1 : ℝ)) := by
    simp only [p, map_neg, map_one]; ring
  have hp_ne : p ≠ 0 := by
    intro h0; rw [h0] at hp_deg; simp at hp_deg
  have hp_roots : p.roots.card = p.natDegree := by
    rw [hp_deg, hp_fac, roots_mul (hp_fac ▸ hp_ne), roots_X_sub_C, roots_X_sub_C]
    simp
  obtain ⟨q, hq_deg, -, hp_eq⟩ := h 1 p (by omega) (by simpa using hp_deg) hp_even hp_roots
  have hq : q = C (q.coeff 1) * X + C (q.coeff 0) :=
    eq_X_add_C_of_natDegree_le_one hq_deg.le
  have hcomp : q.comp (-X) = -(C (q.coeff 1) * X) + C (q.coeff 0) := by
    conv_lhs => rw [hq]
    simp [mul_neg]
  have hprod : q * q.comp (-X) = C (-(q.coeff 1) ^ 2) * X ^ 2 + C ((q.coeff 0) ^ 2) := by
    rw [hcomp]
    conv_lhs => arg 1; rw [hq]
    simp only [map_neg, map_pow]
    ring
  have hc := congrArg (fun f : ℝ[X] => f.coeff 2) (hp_eq.trans hprod)
  simp only [p, coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_C, coeff_one] at hc
  norm_num at hc
  nlinarith [sq_nonneg (q.coeff 1)]
