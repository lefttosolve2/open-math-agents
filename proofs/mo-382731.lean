import OMAStatements.S_mo_382731
import Mathlib

namespace W208

abbrev E3 := EuclideanSpace ℝ (Fin 3)

lemma ang (P Q R : E3) (a b c : ℝ) (h : inner ℝ (P - Q) (R - Q) = a)
    (h1 : inner ℝ (P - Q) (P - Q) = b) (h2 : inner ℝ (R - Q) (R - Q) = c) :
    EuclideanGeometry.angle P Q R = Real.arccos (a / (Real.sqrt b * Real.sqrt c)) := by
  unfold EuclideanGeometry.angle InnerProductGeometry.angle
  rw [vsub_eq_sub, vsub_eq_sub, h, ← h1, ← h2, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]

noncomputable def pA : E3 := !₂[0, 0, 0]
noncomputable def pB : E3 := !₂[1, 1, 0]
noncomputable def pC : E3 := !₂[1, 0, 2]
noncomputable def pD : E3 := !₂[0, 1, 2]

lemma ip (x y : E3) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

end W208

open W208 EuclideanGeometry in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_382731.main) := by
  intro h
  have hind : AffineIndependent ℝ ![pA, pB, pC, pD] := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw hz
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw (0 : E3),
      Finset.weightedVSubOfPoint_apply] at hz
    simp only [Fin.sum_univ_four, vsub_eq_sub, sub_zero] at hz hw
    have e0 := congrArg (fun v : E3 => v 0) hz
    have e1 := congrArg (fun v : E3 => v 1) hz
    have e2 := congrArg (fun v : E3 => v 2) hz
    simp [pA, pB, pC, pD] at e0 e1 e2
    intro i
    fin_cases i <;> simp <;> linarith
  have t : ∠ pC pA pD + ∠ pA pD pC + ∠ pD pC pA = Real.pi := by
    apply EuclideanGeometry.angle_add_angle_add_angle_eq_pi
    intro e
    have := congrArg (fun v : E3 => v 0) e
    simp [pA, pC, pD] at this
  have s25 : Real.sqrt 5 * Real.sqrt 2 = Real.sqrt 2 * Real.sqrt 5 := mul_comm _ _
  have a1 : ∠ pB pA pC = Real.arccos (1 / (Real.sqrt 2 * Real.sqrt 5)) := by
    apply ang <;> rw [ip] <;> simp [pA, pB, pC, pD] <;> norm_num
  have a2 : ∠ pC pA pD = Real.arccos (4 / (Real.sqrt 5 * Real.sqrt 5)) := by
    apply ang <;> rw [ip] <;> simp [pA, pB, pC, pD] <;> norm_num
  have a3 : ∠ pD pA pB = Real.arccos (1 / (Real.sqrt 5 * Real.sqrt 2)) := by
    apply ang <;> rw [ip] <;> simp [pA, pB, pC, pD] <;> norm_num
  have b1 : ∠ pA pB pC = Real.arccos (1 / (Real.sqrt 2 * Real.sqrt 5)) := by
    apply ang <;> rw [ip] <;> simp [pA, pB, pC, pD] <;> norm_num
  have b2 : ∠ pC pB pD = Real.arccos (4 / (Real.sqrt 5 * Real.sqrt 5)) := by
    apply ang <;> rw [ip] <;> simp [pA, pB, pC, pD] <;> norm_num
  have b3 : ∠ pD pB pA = Real.arccos (1 / (Real.sqrt 5 * Real.sqrt 2)) := by
    apply ang <;> rw [ip] <;> simp [pA, pB, pC, pD] <;> norm_num
  have c1 : ∠ pA pC pB = Real.arccos (4 / (Real.sqrt 5 * Real.sqrt 5)) := by
    apply ang <;> rw [ip] <;> simp [pA, pB, pC, pD] <;> norm_num
  have c2 : ∠ pB pC pD = Real.arccos (1 / (Real.sqrt 5 * Real.sqrt 2)) := by
    apply ang <;> rw [ip] <;> simp [pA, pB, pC, pD] <;> norm_num
  have c3 : ∠ pD pC pA = Real.arccos (1 / (Real.sqrt 2 * Real.sqrt 5)) := by
    apply ang <;> rw [ip] <;> simp [pA, pB, pC, pD] <;> norm_num
  have d1 : ∠ pA pD pB = Real.arccos (4 / (Real.sqrt 5 * Real.sqrt 5)) := by
    apply ang <;> rw [ip] <;> simp [pA, pB, pC, pD] <;> norm_num
  have d2 : ∠ pB pD pC = Real.arccos (1 / (Real.sqrt 5 * Real.sqrt 2)) := by
    apply ang <;> rw [ip] <;> simp [pA, pB, pC, pD] <;> norm_num
  have d3 : ∠ pC pD pA = Real.arccos (1 / (Real.sqrt 2 * Real.sqrt 5)) := by
    apply ang <;> rw [ip] <;> simp [pA, pB, pC, pD] <;> norm_num
  have d3' : ∠ pA pD pC = Real.arccos (1 / (Real.sqrt 2 * Real.sqrt 5)) := by
    rw [EuclideanGeometry.angle_comm]; exact d3
  rw [a2, d3', c3] at t
  have r := h pA pB pC pD hind (by rw [a1, a2, a3, s25]; linarith)
    (by rw [b1, b2, b3, s25]; linarith) (by rw [c1, c2, c3, s25]; linarith)
    (by rw [d1, d2, d3, s25]; linarith)
  have hd := r.1
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq] at hd
  simp [Fin.sum_univ_three, pA, pB, pC, Real.dist_eq] at hd
  norm_num at hd
