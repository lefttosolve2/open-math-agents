import OMAStatements.S_oeis_a032132
import Mathlib

open OMA.S_oeis_a032132 PowerSeries

/-- The coefficient of `x^k`, taken coefficientwise in `y`. -/
noncomputable def OMA.a032132_ψ (k : ℕ) (F : PowerSeries (Polynomial ℚ)) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (coeff n F).coeff k

theorem OMA.a032132_add (k : ℕ) (F G : PowerSeries (Polynomial ℚ)) :
    OMA.a032132_ψ k (F + G) = OMA.a032132_ψ k F + OMA.a032132_ψ k G := by
  ext n
  simp [OMA.a032132_ψ]

theorem OMA.a032132_sub (k : ℕ) (F G : PowerSeries (Polynomial ℚ)) :
    OMA.a032132_ψ k (F - G) = OMA.a032132_ψ k F - OMA.a032132_ψ k G := by
  ext n
  simp [OMA.a032132_ψ]

theorem OMA.a032132_mul (k : ℕ) (F G : PowerSeries (Polynomial ℚ)) :
    OMA.a032132_ψ k (F * G) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, OMA.a032132_ψ p.1 F * OMA.a032132_ψ p.2 G := by
  ext n
  simp only [OMA.a032132_ψ, coeff_mk, coeff_mul, map_sum, Polynomial.finset_sum_coeff,
    Polynomial.coeff_mul]
  exact Finset.sum_comm

theorem OMA.a032132_mul0 (F G : PowerSeries (Polynomial ℚ)) :
    OMA.a032132_ψ 0 (F * G) = OMA.a032132_ψ 0 F * OMA.a032132_ψ 0 G := by
  rw [OMA.a032132_mul]
  simp

theorem OMA.a032132_mul1 (F G : PowerSeries (Polynomial ℚ)) :
    OMA.a032132_ψ 1 (F * G) =
      OMA.a032132_ψ 0 F * OMA.a032132_ψ 1 G + OMA.a032132_ψ 1 F * OMA.a032132_ψ 0 G := by
  rw [OMA.a032132_mul]
  rw [show Finset.HasAntidiagonal.antidiagonal 1 = {(0, 1), (1, 0)} from by decide]
  rw [Finset.sum_pair (by decide)]

theorem OMA.a032132_mul2 (F G : PowerSeries (Polynomial ℚ)) :
    OMA.a032132_ψ 2 (F * G) = OMA.a032132_ψ 0 F * OMA.a032132_ψ 2 G +
      OMA.a032132_ψ 1 F * OMA.a032132_ψ 1 G + OMA.a032132_ψ 2 F * OMA.a032132_ψ 0 G := by
  rw [OMA.a032132_mul]
  rw [show Finset.HasAntidiagonal.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} from by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  ring

theorem OMA.a032132_one0 : OMA.a032132_ψ 0 (1 : PowerSeries (Polynomial ℚ)) = 1 := by
  ext n
  simp [OMA.a032132_ψ, coeff_one]
  split_ifs <;> simp

theorem OMA.a032132_one (k : ℕ) (hk : k ≠ 0) :
    OMA.a032132_ψ k (1 : PowerSeries (Polynomial ℚ)) = 0 := by
  ext n
  simp [OMA.a032132_ψ, coeff_one]
  split_ifs <;> simp [Polynomial.coeff_one, hk]

theorem OMA.a032132_X0 : OMA.a032132_ψ 0 (X : PowerSeries (Polynomial ℚ)) = X := by
  ext n
  simp [OMA.a032132_ψ, coeff_X]
  split_ifs <;> simp

theorem OMA.a032132_X (k : ℕ) (hk : k ≠ 0) :
    OMA.a032132_ψ k (X : PowerSeries (Polynomial ℚ)) = 0 := by
  ext n
  simp [OMA.a032132_ψ, coeff_X]
  split_ifs <;> simp [Polynomial.coeff_one, hk]

theorem OMA.a032132_CX0 (F : PowerSeries (Polynomial ℚ)) :
    OMA.a032132_ψ 0 (C Polynomial.X * F) = 0 := by
  ext n
  simp [OMA.a032132_ψ, coeff_C_mul]

theorem OMA.a032132_CX (k : ℕ) (F : PowerSeries (Polynomial ℚ)) :
    OMA.a032132_ψ (k + 1) (C Polynomial.X * F) = OMA.a032132_ψ k F := by
  ext n
  simp [OMA.a032132_ψ, coeff_C_mul, Polynomial.coeff_X_mul]

theorem OMA.a032132_D0 (B : PowerSeries (Polynomial ℚ)) :
    OMA.a032132_ψ 0 (doubled B) =
      PowerSeries.mk fun n => if Even n then coeff (n / 2) (OMA.a032132_ψ 0 B) else 0 := by
  ext n
  simp only [OMA.a032132_ψ, doubled, coeff_mk]
  split_ifs
  · rw [Polynomial.coeff_expand (by norm_num)]
    simp
  · simp

theorem OMA.a032132_D1 (B : PowerSeries (Polynomial ℚ)) : OMA.a032132_ψ 1 (doubled B) = 0 := by
  ext n
  simp only [OMA.a032132_ψ, doubled, coeff_mk, map_zero]
  split_ifs
  · rw [Polynomial.coeff_expand (by norm_num)]
    simp
  · simp

theorem OMA.a032132_cc (k : ℕ) (F : PowerSeries (Polynomial ℚ)) :
    constantCoeff (OMA.a032132_ψ k F) = (constantCoeff F).coeff k := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply]
  simp [OMA.a032132_ψ]

theorem OMA.a032132_two (k : ℕ) (F : PowerSeries (Polynomial ℚ)) :
    OMA.a032132_ψ k (F + F) = OMA.a032132_ψ k F + OMA.a032132_ψ k F := OMA.a032132_add k F F

theorem OMA.a032132_CX1 (F : PowerSeries (Polynomial ℚ)) :
    OMA.a032132_ψ 1 (C Polynomial.X * F) = OMA.a032132_ψ 0 F := OMA.a032132_CX 0 F

theorem OMA.a032132_CX2 (F : PowerSeries (Polynomial ℚ)) :
    OMA.a032132_ψ 2 (C Polynomial.X * F) = OMA.a032132_ψ 1 F := OMA.a032132_CX 1 F

theorem OMA.a032132_ne (F : PowerSeries ℚ) (h : constantCoeff F ≠ 0) : F ≠ 0 := by
  rintro rfl
  simp at h

theorem OMA.a032132_ev (k : ℕ) : (2 * k) ^ 2 / 4 = k ^ 2 := by
  rw [show (2 * k) ^ 2 = 4 * k ^ 2 by ring]
  exact Nat.mul_div_cancel_left _ (by norm_num)

theorem OMA.a032132_od (k : ℕ) : (2 * k + 1) ^ 2 / 4 = k ^ 2 + k := by
  rw [show (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 by ring, Nat.mul_add_div (by norm_num)]
  norm_num

/-- `f n = ⌊n²/4⌋ - 1` (truncated), as a rational number. -/
noncomputable def OMA.a032132_f (n : ℕ) : ℚ := ((n ^ 2 / 4 - 1 : ℕ) : ℚ)

theorem OMA.a032132_fg (k : ℕ) (hk : 2 ≤ k) :
    OMA.a032132_f k = ((k ^ 2 / 4 : ℕ) : ℚ) - 1 := by
  unfold OMA.a032132_f
  have h : 1 ≤ k ^ 2 / 4 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    nlinarith
  push_cast [Nat.cast_sub h]
  ring

theorem OMA.a032132_rec (n : ℕ) (hn : 6 ≤ n) :
    OMA.a032132_f n - 2 * OMA.a032132_f (n - 1) + 2 * OMA.a032132_f (n - 3) -
      OMA.a032132_f (n - 4) = 0 := by
  rw [OMA.a032132_fg n (by omega), OMA.a032132_fg (n - 1) (by omega), OMA.a032132_fg (n - 3) (by omega),
    OMA.a032132_fg (n - 4) (by omega)]
  obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m + 6 ∨ n = 2 * m + 7 := ⟨(n - 6) / 2, by omega⟩
  · rw [show 2 * m + 6 = 2 * (m + 3) from by ring, show 2 * (m + 3) - 1 = 2 * (m + 2) + 1 from by omega,
      show 2 * (m + 3) - 3 = 2 * (m + 1) + 1 from by omega, show 2 * (m + 3) - 4 = 2 * (m + 1) from by omega,
      OMA.a032132_ev, OMA.a032132_od, OMA.a032132_od, OMA.a032132_ev]
    push_cast
    ring
  · rw [show 2 * m + 7 = 2 * (m + 3) + 1 from by ring, show 2 * (m + 3) + 1 - 1 = 2 * (m + 3) from by omega,
      show 2 * (m + 3) + 1 - 3 = 2 * (m + 2) from by omega,
      show 2 * (m + 3) + 1 - 4 = 2 * (m + 1) + 1 from by omega,
      OMA.a032132_od, OMA.a032132_ev, OMA.a032132_ev, OMA.a032132_od]
    push_cast
    ring

theorem OMA.a032132_series :
    PowerSeries.mk OMA.a032132_f * (1 - 2 * X + 2 * X ^ 3 - X ^ 4) =
      (X ^ 3 + X ^ 4 - X ^ 5 : PowerSeries ℚ) := by
  have e : PowerSeries.mk OMA.a032132_f * (1 - 2 * X + 2 * X ^ 3 - X ^ 4) =
      PowerSeries.mk OMA.a032132_f - C (2 : ℚ) * (PowerSeries.mk OMA.a032132_f * X ^ 1) +
        C (2 : ℚ) * (PowerSeries.mk OMA.a032132_f * X ^ 3) - PowerSeries.mk OMA.a032132_f * X ^ 4 := by
    simp only [map_ofNat]
    ring
  rw [e]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, coeff_mk]
  by_cases hn : 6 ≤ n
  · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega)]
    linarith [OMA.a032132_rec n hn]
  · interval_cases n <;> norm_num [OMA.a032132_f]

theorem OMA.a032132_C0 : OMA.a032132_ψ 0 (C Polynomial.X : PowerSeries (Polynomial ℚ)) = 0 := by
  ext n
  simp only [OMA.a032132_ψ, coeff_mk, coeff_C, map_zero]
  split_ifs <;> simp

theorem OMA.a032132_C1 : OMA.a032132_ψ 1 (C Polynomial.X : PowerSeries (Polynomial ℚ)) = 1 := by
  ext n
  simp only [OMA.a032132_ψ, coeff_mk, coeff_C, coeff_one]
  split_ifs <;> simp

theorem OMA.a032132_C2 : OMA.a032132_ψ 2 (C Polynomial.X : PowerSeries (Polynomial ℚ)) = 0 := by
  ext n
  simp only [OMA.a032132_ψ, coeff_mk, coeff_C, map_zero]
  split_ifs <;> simp [Polynomial.coeff_X]

theorem OMA.solution : type_of% @OMA.S_oeis_a032132.main := by
  intro B ⟨h0, hE⟩ n _
  simp only [pow_two, two_mul] at hE
  have e0 := congrArg (OMA.a032132_ψ 0) hE
  have e1 := congrArg (OMA.a032132_ψ 1) hE
  have e2 := congrArg (OMA.a032132_ψ 2) hE
  simp only [OMA.a032132_mul0, OMA.a032132_mul1, OMA.a032132_mul2, OMA.a032132_add, OMA.a032132_sub,
    OMA.a032132_one0, OMA.a032132_one 1 (by norm_num), OMA.a032132_one 2 (by norm_num),
    OMA.a032132_X0, OMA.a032132_X 1 (by norm_num), OMA.a032132_X 2 (by norm_num),
    OMA.a032132_C0, OMA.a032132_C1, OMA.a032132_C2, OMA.a032132_D1] at e0 e1 e2
  have hb0c : constantCoeff (OMA.a032132_ψ 0 B) = 0 := by rw [OMA.a032132_cc, h0]; simp
  have hd0c : constantCoeff (OMA.a032132_ψ 0 (doubled B)) = 0 := by
    rw [OMA.a032132_D0, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, if_pos (by decide),
      coeff_zero_eq_constantCoeff_apply, hb0c]
  have hb0 : OMA.a032132_ψ 0 B = X := by
    have n1 : (1 : PowerSeries ℚ) - OMA.a032132_ψ 0 B ≠ 0 :=
      OMA.a032132_ne _ (by simp [hb0c])
    have n2 : (1 : PowerSeries ℚ) - OMA.a032132_ψ 0 (doubled B) ≠ 0 :=
      OMA.a032132_ne _ (by simp [hd0c])
    have n3 : (2 : PowerSeries ℚ) ≠ 0 := OMA.a032132_ne _ (by rw [map_ofNat]; norm_num)
    have h : (2 : PowerSeries ℚ) * (OMA.a032132_ψ 0 B - X) * (1 - OMA.a032132_ψ 0 B) *
        (1 - OMA.a032132_ψ 0 (doubled B)) = 0 := by linear_combination e0
    rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact absurd h n3
        · exact sub_eq_zero.mp h
      · exact absurd h n1
    · exact absurd h n2
  have hd0 : OMA.a032132_ψ 0 (doubled B) = X ^ 2 := by
    rw [OMA.a032132_D0, hb0]
    ext m
    rw [coeff_mk, coeff_X_pow]
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [if_pos ⟨k, rfl⟩, show (k + k) / 2 = k by omega, coeff_X]
      by_cases hk : k = 1
      · subst hk; simp
      · rw [if_neg hk, if_neg (by omega)]
    · rw [if_neg (by rw [Nat.not_even_iff_odd]; exact ⟨k, rfl⟩), if_neg (by omega)]
  rw [hb0, hd0] at e1 e2
  have n4 : (1 : PowerSeries ℚ) - X ^ 2 ≠ 0 := OMA.a032132_ne _ (by simp)
  have n3 : (2 : PowerSeries ℚ) ≠ 0 := OMA.a032132_ne _ (by rw [map_ofNat]; norm_num)
  have hw : OMA.a032132_ψ 1 B * (1 - X) = X ^ 2 := by
    have h : (1 - X ^ 2) * ((2 : PowerSeries ℚ) * (OMA.a032132_ψ 1 B * (1 - X) - X ^ 2)) = 0 := by
      linear_combination e1
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h n4
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h n3
      · exact sub_eq_zero.mp h
  have hb2 : OMA.a032132_ψ 2 B * (1 - 2 * X + 2 * X ^ 3 - X ^ 4) = X ^ 3 + X ^ 4 - X ^ 5 := by
    have h : (2 : PowerSeries ℚ) * (OMA.a032132_ψ 2 B * (1 - 2 * X + 2 * X ^ 3 - X ^ 4) -
        (X ^ 3 + X ^ 4 - X ^ 5)) = 0 := by
      linear_combination (1 - X) * e2 + 2 * ((OMA.a032132_ψ 1 B * (1 - X) + X ^ 2) * (1 + X) +
        X * (1 - X ^ 2) - X ^ 3) * hw
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h n3
    · exact sub_eq_zero.mp h
  have hP : (1 - 2 * X + 2 * X ^ 3 - X ^ 4 : PowerSeries ℚ) ≠ 0 := OMA.a032132_ne _ (by simp)
  have hq : OMA.a032132_ψ 2 B = PowerSeries.mk OMA.a032132_f :=
    mul_right_cancel₀ hP (hb2.trans OMA.a032132_series.symm)
  have := congrArg (coeff n) hq
  simp only [OMA.a032132_ψ, coeff_mk] at this
  exact this
