import OMAStatements.S_mo_287928

namespace OMA.Mo287928Proof

open OMA.S_mo_287928

lemma weighted_error (a b c μ ν : ℝ) (w : Fin 3 → ℝ) (hw : (∑ i, w i ^ 2) = 1) :
    errorSq ![a,b,c] μ ν w =
      w 0 ^ 2 * ((a - ν) ^ 2 + (b - μ) ^ 2 + (c - μ) ^ 2) +
      w 1 ^ 2 * ((a - μ) ^ 2 + (b - ν) ^ 2 + (c - μ) ^ 2) +
      w 2 ^ 2 * ((a - μ) ^ 2 + (b - μ) ^ 2 + (c - ν) ^ 2) := by
  rw [Fin.sum_univ_three] at hw
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  norm_num [errorSq, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply,
    Matrix.diagonal_apply, Matrix.vecMulVec_apply, smul_eq_mul, Matrix.cons_val_two,
    h02, h02.symm, h12, h12.symm]
  linear_combination
    ((ν - μ) ^ 2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) -
      ((a - μ) ^ 2 + (b - μ) ^ 2 + (c - μ) ^ 2)) * hw

lemma closest_pair (a b c : ℝ)
    (hac : (a - b) ^ 2 ≤ (a - c) ^ 2) (hbc : (a - b) ^ 2 ≤ (b - c) ^ 2) :
    errorSq ![a,b,c] ((a + b) / 2) c ![0,0,1] = (a - b) ^ 2 / 2 ∧
      ∀ (μ ν : ℝ) (w : Fin 3 → ℝ), (∑ i, w i ^ 2) = 1 →
        (a - b) ^ 2 / 2 ≤ errorSq ![a,b,c] μ ν w := by
  constructor
  · have hw : (∑ i, (![0,0,1] : Fin 3 → ℝ) i ^ 2) = 1 := by
      norm_num [Fin.sum_univ_three, Matrix.cons_val_two]
    rw [weighted_error a b c ((a + b) / 2) c ![0,0,1] hw]
    norm_num [Matrix.cons_val_two]
    ring
  · intro μ ν w hw
    have ha : (a - b) ^ 2 / 2 ≤ (a - ν) ^ 2 + (b - μ) ^ 2 + (c - μ) ^ 2 := by
      nlinarith only [hbc, sq_nonneg (b + c - 2 * μ), sq_nonneg (a - ν)]
    have hb : (a - b) ^ 2 / 2 ≤ (a - μ) ^ 2 + (b - ν) ^ 2 + (c - μ) ^ 2 := by
      nlinarith only [hac, sq_nonneg (a + c - 2 * μ), sq_nonneg (b - ν)]
    have hc : (a - b) ^ 2 / 2 ≤ (a - μ) ^ 2 + (b - μ) ^ 2 + (c - ν) ^ 2 := by
      nlinarith only [sq_nonneg (a + b - 2 * μ), sq_nonneg (c - ν)]
    rw [weighted_error a b c μ ν w hw]
    rw [Fin.sum_univ_three] at hw
    calc
      (a - b) ^ 2 / 2 = (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) * ((a - b) ^ 2 / 2) := by
        rw [hw, one_mul]
      _ = w 0 ^ 2 * ((a - b) ^ 2 / 2) + w 1 ^ 2 * ((a - b) ^ 2 / 2) +
          w 2 ^ 2 * ((a - b) ^ 2 / 2) := by ring
      _ ≤ _ := add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left ha (sq_nonneg (w 0)))
          (mul_le_mul_of_nonneg_left hb (sq_nonneg (w 1))))
        (mul_le_mul_of_nonneg_left hc (sq_nonneg (w 2)))

end OMA.Mo287928Proof

theorem OMA.solution : type_of% @OMA.S_mo_287928.main := by
  intro A hA σ
  exact OMA.Mo287928Proof.closest_pair
    (hA.eigenvalues (σ 0)) (hA.eigenvalues (σ 1)) (hA.eigenvalues (σ 2))
