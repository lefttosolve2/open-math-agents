import OMAStatements.S_mo_387310

open MeasureTheory OMA.S_mo_387310
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_387310.main := by
  intro d s c _ _ u x g μ K hlin hsq
  let a (i : Fin d) (y : EuclideanSpace ℝ (Fin d)) := (g x i - g y i) * K y
  let b (i : Fin d) (y : EuclideanSpace ℝ (Fin d)) := (g x i - g y i)^2 * K y
  have hp (i) (y) :
      ((g x i)^2 - (g y i)^2) * K y = 2 * g x i * a i y - b i y := by
    dsimp [a, b]
    ring
  have he (y) :
      ((∑ i, (g x i)^2) - ∑ i, (g y i)^2) * K y =
        ∑ i, (2 * g x i * a i y - b i y) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => hp i y
  have hi (i) : Integrable (fun y => 2 * g x i * a i y - b i y) μ :=
    ((hlin i).const_mul _).sub (hsq i)
  change -(∫ y, ((∑ i, (g x i)^2) - ∑ i, (g y i)^2) * K y ∂μ) / 2 =
    -(∑ i, g x i * (∫ y, a i y ∂μ)) +
    (∫ y, (∑ i, (g x i - g y i)^2) * K y ∂μ) / 2
  simp_rw [he, Finset.sum_mul (s := Finset.univ)]
  rw [integral_finsetSum _ (fun i _ => hi i),
      integral_finsetSum _ (fun i _ => hsq i)]
  have hi' (i) :
      (∫ y, (2 * g x i * a i y - b i y) ∂μ) =
        2 * g x i * (∫ y, a i y ∂μ) - (∫ y, b i y ∂μ) := by
    rw [integral_sub ((hlin i).const_mul _) (hsq i), integral_const_mul]
  simp_rw [hi', mul_assoc]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring
