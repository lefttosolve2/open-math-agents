import InfoTheory.Core.Entropy
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace InfoTheory.Solutions.MrsGerberGeneral

theorem pmf_sum_three (P : ProbDist (Fin 3)) : P.pmf 0 + P.pmf 1 + P.pmf 2 = 1 := by
  simpa only [Fin.sum_univ_three] using P.sum_one

/-- Cyclic convolution on the ternary alphabet, as a pushforward of the product law. -/
noncomputable def conv (P Q : ProbDist (Fin 3)) : ProbDist (Fin 3) :=
  (P.prod Q).map (fun xy =>
    (⟨(xy.1.1 + xy.2.1) % 3, Nat.mod_lt _ (by decide : 0 < 3)⟩ : Fin 3))

theorem conv_pmf_zero (P Q : ProbDist (Fin 3)) :
    (conv P Q).pmf 0 = P.pmf 0 * Q.pmf 0 + P.pmf 1 * Q.pmf 2 + P.pmf 2 * Q.pmf 1 := by
  simp only [conv, ProbDist.map, ProbDist.prod, Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_three, Fin.ext_iff]

theorem conv_pmf_one (P Q : ProbDist (Fin 3)) :
    (conv P Q).pmf 1 = P.pmf 0 * Q.pmf 1 + P.pmf 1 * Q.pmf 0 + P.pmf 2 * Q.pmf 2 := by
  simp only [conv, ProbDist.map, ProbDist.prod, Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_three, Fin.ext_iff]

theorem conv_pmf_two (P Q : ProbDist (Fin 3)) :
    (conv P Q).pmf 2 = P.pmf 0 * Q.pmf 2 + P.pmf 1 * Q.pmf 1 + P.pmf 2 * Q.pmf 0 := by
  simp only [conv, ProbDist.map, ProbDist.prod, Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_three, Fin.ext_iff]

@[simp] theorem conv_uniform_left (Q : ProbDist (Fin 3)) :
    conv (ProbDist.uniform : ProbDist (Fin 3)) Q = ProbDist.uniform := by
  have hp : (conv (ProbDist.uniform : ProbDist (Fin 3)) Q).pmf =
      (ProbDist.uniform : ProbDist (Fin 3)).pmf := by
    funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
    rcases hi with rfl | rfl | rfl <;>
      norm_num [conv_pmf_zero, conv_pmf_one, conv_pmf_two, ProbDist.uniform] <;>
      linarith [pmf_sum_three Q]
  generalize hu : (ProbDist.uniform : ProbDist (Fin 3)) = U at hp ⊢
  generalize hc : conv U Q = C at hp ⊢
  cases C
  cases U
  congr

/-- Squared Euclidean deviation of the three masses scaled by the uniform mass. -/
noncomputable def sqDev (P : ProbDist (Fin 3)) : ℝ :=
  ∑ i, (3 * P.pmf i - 1) ^ 2

theorem sqDev_nonneg (P : ProbDist (Fin 3)) : 0 ≤ sqDev P :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- Centered convolution scales squared norm by the squared magnitude of the
nontrivial Fourier eigenvalue, which is a function of collision probability. -/
theorem sqDev_conv (P Q : ProbDist (Fin 3)) :
    sqDev (conv P Q) =
      ((3 * (Q.pmf 0 ^ 2 + Q.pmf 1 ^ 2 + Q.pmf 2 ^ 2) - 1) / 2) * sqDev P := by
  have hP : P.pmf 2 = 1 - P.pmf 0 - P.pmf 1 := by linarith [pmf_sum_three P]
  have hQ : Q.pmf 2 = 1 - Q.pmf 0 - Q.pmf 1 := by linarith [pmf_sum_three Q]
  simp only [sqDev, Fin.sum_univ_three, conv_pmf_zero, conv_pmf_one, conv_pmf_two, hP, hQ]
  ring

theorem sqDev_conv_le (P Q : ProbDist (Fin 3))
    (hQ : Q.pmf 0 ^ 2 + Q.pmf 1 ^ 2 + Q.pmf 2 ^ 2 ≤ 1 / 2) :
    sqDev (conv P Q) ≤ (1 / 4) * sqDev P := by
  rw [sqDev_conv]
  exact mul_le_mul_of_nonneg_right (by linarith) (sqDev_nonneg P)

private theorem near_mix {a b c x y z : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c = 1)
    (hx : |3 * x - 1| ≤ 3 / 1000)
    (hy : |3 * y - 1| ≤ 3 / 1000)
    (hz : |3 * z - 1| ≤ 3 / 1000) :
    |3 * (x * a + y * b + z * c) - 1| ≤ 3 / 1000 := by
  rw [show 3 * (x * a + y * b + z * c) - 1 =
    (3 * x - 1) * a + (3 * y - 1) * b + (3 * z - 1) * c by linear_combination hs]
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
  obtain ⟨hy₁, hy₂⟩ := abs_le.mp hy
  obtain ⟨hz₁, hz₂⟩ := abs_le.mp hz
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_right hx₁ ha, mul_le_mul_of_nonneg_right hy₁ hb,
      mul_le_mul_of_nonneg_right hz₁ hc]
  · linarith [mul_le_mul_of_nonneg_right hx₂ ha, mul_le_mul_of_nonneg_right hy₂ hb,
      mul_le_mul_of_nonneg_right hz₂ hc]

theorem conv_near (P Q : ProbDist (Fin 3)) (hP : ∀ i, |3 * P.pmf i - 1| ≤ 3 / 1000) :
    ∀ i, |3 * (conv P Q).pmf i - 1| ≤ 3 / 1000 := by
  intro i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  rcases hi with rfl | rfl | rfl
  · rw [conv_pmf_zero]
    exact near_mix (Q.nonneg 0) (Q.nonneg 2) (Q.nonneg 1)
      (by linarith [pmf_sum_three Q]) (hP 0) (hP 1) (hP 2)
  · rw [conv_pmf_one]
    exact near_mix (Q.nonneg 1) (Q.nonneg 0) (Q.nonneg 2)
      (by linarith [pmf_sum_three Q]) (hP 0) (hP 1) (hP 2)
  · rw [conv_pmf_two]
    exact near_mix (Q.nonneg 2) (Q.nonneg 1) (Q.nonneg 0)
      (by linarith [pmf_sum_three Q]) (hP 0) (hP 1) (hP 2)

end InfoTheory.Solutions.MrsGerberGeneral
