import OMAStatements.S_mo_454369

open Complex Real

namespace OMA.S_mo_454369

lemma q_eq : Real.exp (-Real.pi * Real.sqrt 1) = Real.exp (-Real.pi) := by simp

lemma rpow_exp (x : ℝ) : Real.exp (-Real.pi) ^ x = Real.exp (-Real.pi * x) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]

lemma term4 (n : ℤ) :
    (((-1 : ℝ) ^ n * Real.exp (-Real.pi) ^ ((n : ℝ) ^ 2) : ℝ) : ℂ)
      = jacobiTheta₂_term n (1 / 2) I := by
  rw [rpow_exp]
  unfold jacobiTheta₂_term
  have h1 : cexp (2 * π * I * n * (1 / 2) + π * I * n ^ 2 * I)
      = cexp (n * (π * I)) * cexp (-π * n ^ 2) := by
    rw [← Complex.exp_add]; congr 1; linear_combination (π * n ^ 2) * I_sq
  rw [h1, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  push_cast
  ring_nf

lemma term2 (n : ℤ) :
    ((Real.exp (-Real.pi) ^ (((n : ℝ) + 1 / 2) ^ 2) : ℝ) : ℂ)
      = cexp (-π / 4) * jacobiTheta₂_term n (I / 2) I := by
  rw [rpow_exp]
  unfold jacobiTheta₂_term
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  linear_combination (-(π * n + π * n ^ 2)) * I_sq

lemma fe : jacobiTheta₂ (1 / 2) I = cexp (-π / 4) * jacobiTheta₂ (I / 2) I := by
  rw [jacobiTheta₂_functional_equation]
  have h1 : -I * I = 1 := by rw [neg_mul, I_mul_I, neg_neg]
  have h2 : (1 / 2 : ℂ) / I = -(I / 2) := by field_simp; rw [I_sq]; ring
  have h3 : (-1 : ℂ) / I = I := by field_simp; rw [I_sq]
  have h4 : -π * I * (1 / 2 : ℂ) ^ 2 / I = -π / 4 := by field_simp; ring
  rw [h1, h2, h3, h4, jacobiTheta₂_neg_left]
  simp

lemma theta4_eq : ((theta4 (Real.exp (-Real.pi)) : ℝ) : ℂ) = jacobiTheta₂ (1 / 2) I := by
  unfold theta4
  rw [Complex.ofReal_tsum, jacobiTheta₂]
  exact tsum_congr term4

lemma theta2_eq : ((theta2 (Real.exp (-Real.pi)) : ℝ) : ℂ)
    = cexp (-π / 4) * jacobiTheta₂ (I / 2) I := by
  unfold theta2
  rw [Complex.ofReal_tsum, jacobiTheta₂, ← tsum_mul_left]
  exact tsum_congr term2

lemma theta2_pos : 0 < theta2 (Real.exp (-Real.pi)) := by
  have hs : Summable (fun n : ℤ => Real.exp (-Real.pi) ^ (((n : ℝ) + 1 / 2) ^ 2)) := by
    rw [← Complex.summable_ofReal]
    have := ((summable_jacobiTheta₂_term_iff (I / 2) I).2 (by simp)).mul_left (cexp (-π / 4))
    exact this.congr (fun n => (term2 n).symm)
  unfold theta2
  exact hs.tsum_pos (fun n => (Real.rpow_pos_of_pos (Real.exp_pos _) _).le) 0
    (Real.rpow_pos_of_pos (Real.exp_pos _) _)

end OMA.S_mo_454369

open OMA.S_mo_454369 in
theorem OMA.solution : type_of% @OMA.S_mo_454369.main := by
  rw [q_eq]
  have h : theta4 (Real.exp (-Real.pi)) = theta2 (Real.exp (-Real.pi)) := by
    apply Complex.ofReal_injective
    rw [theta4_eq, theta2_eq, fe]
  rw [h, div_self theta2_pos.ne', sub_self]
