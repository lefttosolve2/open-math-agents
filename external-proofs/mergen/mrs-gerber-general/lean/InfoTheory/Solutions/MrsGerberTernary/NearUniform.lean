import InfoTheory.Solutions.MrsGerberTernary.Foundation
import InfoTheory.Solutions.MrsGerberTernary.Convolution
import InfoTheory.Solutions.MrsGerberTernary.Quadratic
import InfoTheory.Solutions.MrsGerberTernary.Collision

open scoped BigOperators

namespace InfoTheory.Solutions.MrsGerberGeneral

private theorem sum_phi (P : ProbDist (Fin 3)) :
    ∑ i, phi (3 * P.pmf i) = 3 * deficit P := by
  unfold phi deficit
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum, P.sum_one]
  norm_num

private theorem sqDev_le_deficit (P : ProbDist (Fin 3)) :
    sqDev P ≤ 18 * deficit P := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    phi_global_lower (x := 3 * P.pmf i) (mul_nonneg (by norm_num) (P.nonneg i))
      (by linarith [Bridge.pmf_le_one P i] : 3 * P.pmf i ≤ 3)
  rw [← Finset.sum_div, ← sqDev, sum_phi] at h
  linarith

private theorem near_of_small_deficit (P : ProbDist (Fin 3))
    (hP : deficit P ≤ Real.log 2 / 3000000) :
    ∀ i, |3 * P.pmf i - 1| ≤ 3 / 1000 := by
  intro i
  apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
  rw [sq_abs]
  have hsingle : (3 * P.pmf i - 1) ^ 2 ≤ sqDev P :=
    Finset.single_le_sum (f := fun j => (3 * P.pmf j - 1) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  linarith [sqDev_le_deficit P, logTwoLtOne]

private theorem deficit_near_bounds (P : ProbDist (Fin 3))
    (hP : ∀ i, |3 * P.pmf i - 1| ≤ 3 / 1000) :
    sqDev P ≤ (6 * (1003 / 1000)) * deficit P ∧
      (6 * (997 / 1000)) * deficit P ≤ sqDev P := by
  have hl := Finset.sum_le_sum (s := Finset.univ) fun i _ => (phi_near_bounds (hP i)).1
  have hu := Finset.sum_le_sum (s := Finset.univ) fun i _ => (phi_near_bounds (hP i)).2
  rw [← Finset.sum_div, ← sqDev, sum_phi] at hl hu
  have hl' := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2 * (1003 / 1000))).mp hl
  have hu' := (le_div_iff₀ (by norm_num : (0 : ℝ) < 2 * (997 / 1000))).mp hu
  constructor <;> linarith

/-- For inputs in the specified entropy range the bound holds uniformly over
all noise laws with at least the specified noise entropy. -/
theorem near_entropy_bound (P Q : ProbDist (Fin 3))
    (hP : maxEntropy - weight / 3 ≤ shannonEntropy P)
    (hQ : noiseEntropy ≤ shannonEntropy Q) :
    maxEntropy - contraction * (weight / 3) ≤ shannonEntropy (conv P Q) := by
  have hp : deficit P ≤ Real.log 2 / 3000000 := by
    rw [deficit_eq]
    unfold weight at hP
    linarith [mul_le_mul_of_nonneg_right
      (show maxEntropy - shannonEntropy P ≤ 1 / 3000000 by linarith) logTwoPos.le]
  have hq : deficit Q ≤ Real.log 2 / 3 := by
    rw [deficit_eq]
    unfold noiseEntropy at hQ
    linarith [mul_le_mul_of_nonneg_right
      (show maxEntropy - shannonEntropy Q ≤ 1 / 3 by linarith) logTwoPos.le]
  rw [deficit, Fin.sum_univ_three] at hq
  have hcollision := collision_of_entropy (Q.pmf 0) (Q.pmf 1) (Q.pmf 2)
    (Q.nonneg 0) (Q.nonneg 1) (Q.nonneg 2) (pmf_sum_three Q) hq
  have hnear := near_of_small_deficit P hp
  have ha := (deficit_near_bounds P hnear).1
  have hb := (deficit_near_bounds (conv P Q) (conv_near P Q hnear)).2
  have hsq := sqDev_conv_le P Q hcollision
  have hdef : deficit (conv P Q) ≤ contraction * deficit P := by
    unfold contraction
    linarith
  have hfinal : deficit (conv P Q) ≤ contraction * (weight / 3) * Real.log 2 := by
    refine hdef.trans ?_
    unfold weight
    have hm := mul_le_mul_of_nonneg_left hp (show 0 ≤ contraction by norm_num [contraction])
    linarith
  rw [deficit_eq] at hfinal
  linarith [le_of_mul_le_mul_right hfinal logTwoPos]

end InfoTheory.Solutions.MrsGerberGeneral
