import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3

/-! A nonzero polynomial restricted to an affine line has at most as many
distinct roots as its total degree. -/

open scoped Classical
open MvPolynomial EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3.H2 := by
  intro d F hF p v t₀ ht R
  let l : Fin 2 → Polynomial ℝ := fun i => Polynomial.C (p i) + Polynomial.C (v i) * Polynomial.X
  let P : Polynomial ℝ := F.eval₂ Polynomial.C l
  have hl (i : Fin 2) : (l i).natDegree ≤ 1 := by
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le (by simp)
    exact Polynomial.natDegree_mul_le.trans (by simp)
  have hdeg : P.natDegree ≤ F.totalDegree := by
    dsimp [P]
    rw [eval₂_eq]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro m hm
    calc
      _ ≤ (Polynomial.C (F.coeff m)).natDegree +
          (∏ i ∈ m.support, l i ^ m i).natDegree := Polynomial.natDegree_mul_le
      _ ≤ ∑ i ∈ m.support, m i := by
        simp only [Polynomial.natDegree_C, zero_add]
        apply (Polynomial.natDegree_prod_le _ _).trans
        apply Finset.sum_le_sum
        intro i hi
        exact (Polynomial.natDegree_pow_le).trans (by nlinarith [hl i])
      _ ≤ F.totalDegree := le_totalDegree hm
  have heval (t : ℝ) : P.eval t = eval (fun i => p i + t * v i) F := by
    change (Polynomial.evalRingHom t) (F.eval₂ Polynomial.C l) = _
    rw [hom_eval₂ F Polynomial.C (Polynomial.evalRingHom t) l]
    congr 1
    · ext a; simp
    · funext i
      change Polynomial.eval t (l i) = p i + t * v i
      simp only [l, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      ring
  have hP : P ≠ 0 := by
    intro h
    apply ht
    rw [← heval t₀, h]
    simp
  calc
    _ ≤ P.natDegree := by
      by_contra h
      have heq := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P
        (R.filter (fun t => eval (fun i => p i + t * v i) F = 0))
        (by intro t ht; rw [heval]; exact (Finset.mem_filter.mp ht).2)
        (by omega : P.natDegree < (R.filter (fun t => eval (fun i => p i + t * v i) F = 0)).card)
      exact hP heq
    _ ≤ d := hdeg.trans hF
