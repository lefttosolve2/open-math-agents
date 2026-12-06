import OMAReductions.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R1_H3_R1

open scoped BigOperators InnerProductSpace
open Matrix

namespace QuarticMoment

-- Off-diagonal coordinates and an orthonormal basis of the trace-zero diagonal.
noncomputable def liftVec (v : Fin 7 → ℝ) : Fin 27 → ℝ :=
  ![Real.sqrt 2 * (v 0 * v 1),
    Real.sqrt 2 * (v 0 * v 2),
    Real.sqrt 2 * (v 0 * v 3),
    Real.sqrt 2 * (v 0 * v 4),
    Real.sqrt 2 * (v 0 * v 5),
    Real.sqrt 2 * (v 0 * v 6),
    Real.sqrt 2 * (v 1 * v 2),
    Real.sqrt 2 * (v 1 * v 3),
    Real.sqrt 2 * (v 1 * v 4),
    Real.sqrt 2 * (v 1 * v 5),
    Real.sqrt 2 * (v 1 * v 6),
    Real.sqrt 2 * (v 2 * v 3),
    Real.sqrt 2 * (v 2 * v 4),
    Real.sqrt 2 * (v 2 * v 5),
    Real.sqrt 2 * (v 2 * v 6),
    Real.sqrt 2 * (v 3 * v 4),
    Real.sqrt 2 * (v 3 * v 5),
    Real.sqrt 2 * (v 3 * v 6),
    Real.sqrt 2 * (v 4 * v 5),
    Real.sqrt 2 * (v 4 * v 6),
    Real.sqrt 2 * (v 5 * v 6),
    Real.sqrt (1 / 2) * (v 0 ^ 2 - 1 * v 1 ^ 2),
    Real.sqrt (1 / 6) * (v 0 ^ 2 + v 1 ^ 2 - 2 * v 2 ^ 2),
    Real.sqrt (1 / 12) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 - 3 * v 3 ^ 2),
    Real.sqrt (1 / 20) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 - 4 * v 4 ^ 2),
    Real.sqrt (1 / 30) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 - 5 * v 5 ^ 2),
    Real.sqrt (1 / 42) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2 - 6 * v 6 ^ 2)]

lemma scaled (c u v : ℝ) (hc : 0 ≤ c) :
    (Real.sqrt c * u) * (Real.sqrt c * v) = c * (u * v) := by
  rw [mul_mul_mul_comm, Real.mul_self_sqrt hc]

lemma dot_seven (u v : Fin 7 → ℝ) : dotProduct u v =
    u 0 * v 0 + (u 1 * v 1 + (u 2 * v 2 + (u 3 * v 3 +
      (u 4 * v 4 + (u 5 * v 5 + (u 6 * v 6 + 0)))))) := by
  simp only [dotProduct, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  rfl

set_option maxHeartbeats 2000000 in
lemma lift_dot (u v : Fin 7 → ℝ) :
    dotProduct (liftVec u) (liftVec v) =
    dotProduct u v ^ 2 - dotProduct u u * dotProduct v v / 7 := by
  simp (disch := norm_num) only [liftVec, Matrix.cons_dotProduct_cons,
    Matrix.dotProduct_of_isEmpty, scaled]
  simp only [dot_seven]
  ring

lemma gram_sum {m : ℕ} {A : Type} [Fintype A] (v : Fin m → A → ℝ) :
    (∑ i, ∑ j, dotProduct (v i) (v j)) = ∑ a, (∑ i, v i a) ^ 2 := by
  calc
    _ = ∑ i, ∑ a, ∑ j, v i a * v j a := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ j, v i a * v j a := Finset.sum_comm
    _ = _ := by simp only [← Finset.mul_sum, ← Finset.sum_mul, sq]

lemma lift_sq_dot {n : ℕ} (u v : Fin n → ℝ) :
    dotProduct u v ^ 2 = dotProduct
      (fun p : Fin n × Fin n => u p.1 * u p.2)
      (fun p : Fin n × Fin n => v p.1 * v p.2) := by
  simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring


lemma gram_bound {m : ℕ} (v : Fin m → Fin 27 → ℝ)
    (hv : ∀ i, dotProduct (v i) (v i) = 6 / 7) :
    (m : ℝ) ^ 2 * (4 / 147) ≤ ∑ i, ∑ j, dotProduct (v i) (v j) ^ 2 := by
  let s (a b : Fin 27) := ∑ i, v i a * v i b
  have ht : (∑ a, s a a) = (m : ℝ) * (6 / 7) := by
    unfold s
    rw [Finset.sum_comm]
    change (∑ i, dotProduct (v i) (v i)) = _
    simp [hv]
  have hc := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => s a a)
  rw [ht] at hc
  norm_num at hc
  have hd : (∑ a, s a a ^ 2) ≤ ∑ a, ∑ b, s a b ^ 2 := by
    apply Finset.sum_le_sum
    intro a _
    exact Finset.single_le_sum (fun b _ => sq_nonneg (s a b)) (Finset.mem_univ a)
  have he : (∑ i, ∑ j, dotProduct (v i) (v j) ^ 2) = ∑ a, ∑ b, s a b ^ 2 := by
    simp_rw [lift_sq_dot]
    rw [gram_sum, Fintype.sum_prod_type]
  rw [he]
  nlinarith

lemma coord_dot (u v : EuclideanSpace ℝ (Fin 7)) :
    dotProduct (WithLp.ofLp u) (WithLp.ofLp v) = ⟪u, v⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

end QuarticMoment

open QuarticMoment

theorem OMA.solution : OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R1_H3_R1.H1 := by
  intro m x hx
  let y (i : Fin m) := liftVec (WithLp.ofLp (x i))
  have hself (i : Fin m) : ⟪x i, x i⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hx]
    norm_num
  have hy (i j : Fin m) : dotProduct (y i) (y j) = ⟪x i, x j⟫_ℝ ^ 2 - 1 / 7 := by
    simp only [y, lift_dot, coord_dot, hself, one_mul]
  have hlin : 0 ≤ ∑ i, ∑ j, dotProduct (y i) (y j) := by
    rw [gram_sum]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq := gram_bound y (fun i => by rw [hy, hself]; norm_num)
  change (m : ℝ) ^ 2 / 84 ≤ ∑ i, ∑ j, ⟪x i, x j⟫_ℝ ^ 2 * (⟪x i, x j⟫_ℝ ^ 2 - 1 / 4)
  have hp (i j : Fin m) : ⟪x i, x j⟫_ℝ ^ 2 * (⟪x i, x j⟫_ℝ ^ 2 - 1 / 4) =
      dotProduct (y i) (y j) ^ 2 + dotProduct (y i) (y j) / 28 - 3 / 196 := by
    rw [hy]
    ring
  simp_rw [hp]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith
