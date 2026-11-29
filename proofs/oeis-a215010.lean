import OMAStatements.S_oeis_a215010
import Mathlib

namespace OMA.Proof_oeis_a215010

open OMA.S_oeis_a215010

private def sigma12 : Equiv.Perm (Fin 12) where
  toFun := ![0, 6, 5, 11, 1, 7, 3, 9, 2, 8, 4, 10]
  invFun := ![0, 4, 8, 6, 10, 2, 1, 5, 9, 7, 11, 3]
  left_inv := by decide
  right_inv := by decide

private def s12 : Fin 12 → ℕ :=
  ![1, 7, 6, 12, 2, 8, 4, 10, 3, 9, 5, 11]

private lemma s12_eq (k : Fin 12) : s12 k = 1 + (sigma12 k : ℕ) := by
  fin_cases k <;> rfl

private lemma closes12 : ClosesEquiangular 12 s12 := by
  unfold ClosesEquiangular
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 12)
  have hterm : ∀ k : Fin 12,
      Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) : ℂ) / (12 : ℕ)) = ζ ^ (k : ℕ) := by
    intro k
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  have h6 : ζ ^ 6 = -1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    have harg : (6 : ℕ) * (2 * Real.pi * Complex.I / 12) = Real.pi * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_pi_mul_I]
  have h12 : ζ ^ 12 = 1 := by
    calc ζ ^ 12 = (ζ ^ 6) ^ 2 := by ring
      _ = (-1 : ℂ) ^ 2 := by rw [h6]
      _ = 1 := by norm_num
  have h4_ne : ζ ^ 4 ≠ 1 := by
    intro hEq
    dsimp [ζ] at hEq
    rw [← Complex.exp_nat_mul] at hEq
    have harg : (4 : ℕ) * (2 * Real.pi * Complex.I / 12) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg] at hEq
    have him := congrArg Complex.im hEq
    rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
    have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_three]
    rw [hsin] at him
    have hpos : 0 < Real.sqrt 3 / 2 := by positivity
    linarith
  have htri : 1 + ζ ^ 4 + ζ ^ 8 = 0 := by
    have hfac : (ζ ^ 4 - 1) * (1 + ζ ^ 4 + ζ ^ 8) = 0 := by
      calc (ζ ^ 4 - 1) * (1 + ζ ^ 4 + ζ ^ 8) = ζ ^ 12 - 1 := by ring
        _ = 1 - 1 := by rw [h12]
        _ = 0 := sub_self 1
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr h4_ne)
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_zero]
  simp only [s12, Fin.val_zero, Fin.val_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, add_zero, Nat.cast_ofNat, Nat.cast_one]
  norm_num only
  have h7 : ζ ^ 7 = -ζ := by rw [show ζ ^ 7 = ζ ^ 6 * ζ by ring, h6]; ring
  have h8 : ζ ^ 8 = -ζ ^ 2 := by rw [show ζ ^ 8 = ζ ^ 6 * ζ ^ 2 by ring, h6]; ring
  have h9 : ζ ^ 9 = -ζ ^ 3 := by rw [show ζ ^ 9 = ζ ^ 6 * ζ ^ 3 by ring, h6]; ring
  have h10 : ζ ^ 10 = -ζ ^ 4 := by rw [show ζ ^ 10 = ζ ^ 6 * ζ ^ 4 by ring, h6]; ring
  have h11 : ζ ^ 11 = -ζ ^ 5 := by rw [show ζ ^ 11 = ζ ^ 6 * ζ ^ 5 by ring, h6]; ring
  calc (1 : ℂ) * ζ ^ 0 + ((7 : ℂ) * ζ ^ 1 + ((6 : ℂ) * ζ ^ 2 +
        ((12 : ℂ) * ζ ^ 3 + ((2 : ℂ) * ζ ^ 4 + ((8 : ℂ) * ζ ^ 5 +
        ((4 : ℂ) * ζ ^ 6 + ((10 : ℂ) * ζ ^ 7 + ((3 : ℂ) * ζ ^ 8 +
        ((9 : ℂ) * ζ ^ 9 + ((5 : ℂ) * ζ ^ 10 + (11 : ℂ) * ζ ^ 11))))))))))
      = -3 * (1 + ζ ^ 4 + ζ ^ 8) - 3 * ζ * (1 + ζ ^ 4 + ζ ^ 8) := by
          have h2 : ζ ^ 2 = -(ζ ^ 8) := by rw [h8]; ring
          have h9' : ζ * ζ ^ 8 = -ζ ^ 3 := by rw [show ζ * ζ ^ 8 = ζ ^ 9 by ring, h9]
          rw [h6, h7, h9, h10, h11, h2]
          ring_nf
          rw [show ζ ^ 9 = -ζ ^ 3 by exact h9]
          ring
    _ = 0 := by rw [htri]; ring

lemma main_disproof : ¬ (∀ (n : ℕ) (s : Fin n → ℕ), 3 ≤ n → (∀ k, 0 < s k) →
    ClosesEquiangular n s → IsArithProgPerm n s → n = 6) := by
  intro h
  have hpos : ∀ k : Fin 12, 0 < s12 k := fun k => by rw [s12_eq]; omega
  have hap : IsArithProgPerm 12 s12 :=
    ⟨1, 1, by omega, by omega, sigma12, fun k => by rw [s12_eq]; simp⟩
  have h12 : (12 : ℕ) = 6 := h 12 s12 (by omega) hpos closes12 hap
  omega

end OMA.Proof_oeis_a215010

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a215010.main) :=
  OMA.Proof_oeis_a215010.main_disproof
