import OMAStatements.S_mo_449548
import Mathlib

open scoped InnerProductSpace ComplexConjugate

namespace OMA449548

lemma alg (x0 y0 X0 Y0 x1 y1 X1 Y1 x2 y2 X2 Y2 x3 y3 X3 Y3 : ℂ)
    (z0 w0 W0 z1 w1 W1 z2 w2 W2 z3 w3 W3 : ℂ)
    (a0 : x0 * X0 = (1 + z0) / 2) (b0 : x0 * Y0 = W0 / 2)
    (c0 : y0 * X0 = w0 / 2) (d0 : y0 * Y0 = (1 - z0) / 2)
    (a1 : x1 * X1 = (1 + z1) / 2) (b1 : x1 * Y1 = W1 / 2)
    (c1 : y1 * X1 = w1 / 2) (d1 : y1 * Y1 = (1 - z1) / 2)
    (a2 : x2 * X2 = (1 + z2) / 2) (b2 : x2 * Y2 = W2 / 2)
    (c2 : y2 * X2 = w2 / 2) (d2 : y2 * Y2 = (1 - z2) / 2)
    (a3 : x3 * X3 = (1 + z3) / 2) (b3 : x3 * Y3 = W3 / 2)
    (c3 : y3 * X3 = w3 / 2) (d3 : y3 * Y3 = (1 - z3) / 2) :
    4 * (((X0 * x1 + Y0 * y1) * (X2 * x3 + Y2 * y3) + (X0 * x3 + Y0 * y3) * (X2 * x1 + Y2 * y1)) *
      ((X1 * x0 + Y1 * y0) * (X3 * x2 + Y3 * y2) + (X3 * x0 + Y3 * y0) * (X1 * x2 + Y1 * y2))) =
    2 * (1 + ((w0 * W1 + W0 * w1) / 2 + z0 * z1)) * (1 + ((w2 * W3 + W2 * w3) / 2 + z2 * z3)) +
    2 * (1 + ((w0 * W3 + W0 * w3) / 2 + z0 * z3)) * (1 + ((w1 * W2 + W1 * w2) / 2 + z1 * z2)) -
    (1 - ((w0 * W2 + W0 * w2) / 2 + z0 * z2)) * (1 - ((w1 * W3 + W1 * w3) / 2 + z1 * z3)) := by
  have e : ((X0 * x1 + Y0 * y1) * (X2 * x3 + Y2 * y3) + (X0 * x3 + Y0 * y3) * (X2 * x1 + Y2 * y1)) *
      ((X1 * x0 + Y1 * y0) * (X3 * x2 + Y3 * y2) + (X3 * x0 + Y3 * y0) * (X1 * x2 + Y1 * y2)) =
      (x0 * X0) * (x1 * X1) * (x2 * X2) * (x3 * X3) + (x0 * X0) * (x1 * X1) * (x2 * X2) * (x3 * X3) +
      (x0 * X0) * (x1 * X1) * (y2 * X2) * (x3 * Y3) + (x0 * X0) * (x1 * Y1) * (y2 * X2) * (x3 * X3) +
      (y0 * X0) * (x1 * Y1) * (x2 * X2) * (x3 * X3) + (y0 * X0) * (x1 * X1) * (x2 * X2) * (x3 * Y3) +
      (y0 * X0) * (x1 * Y1) * (y2 * X2) * (x3 * Y3) + (y0 * X0) * (x1 * Y1) * (y2 * X2) * (x3 * Y3) +
      (x0 * X0) * (x1 * X1) * (x2 * X2) * (x3 * X3) + (x0 * X0) * (x1 * X1) * (x2 * X2) * (x3 * X3) +
      (x0 * X0) * (x1 * X1) * (y2 * X2) * (x3 * Y3) + (x0 * X0) * (x1 * Y1) * (y2 * X2) * (x3 * X3) +
      (y0 * X0) * (x1 * Y1) * (x2 * X2) * (x3 * X3) + (y0 * X0) * (x1 * X1) * (x2 * X2) * (x3 * Y3) +
      (y0 * X0) * (x1 * Y1) * (y2 * X2) * (x3 * Y3) + (y0 * X0) * (x1 * Y1) * (y2 * X2) * (x3 * Y3) +
      (x0 * X0) * (x1 * X1) * (x2 * Y2) * (y3 * X3) + (x0 * X0) * (x1 * X1) * (x2 * Y2) * (y3 * X3) +
      (x0 * X0) * (x1 * X1) * (y2 * Y2) * (y3 * Y3) + (x0 * X0) * (x1 * Y1) * (y2 * Y2) * (y3 * X3) +
      (y0 * X0) * (x1 * Y1) * (x2 * Y2) * (y3 * X3) + (y0 * X0) * (x1 * X1) * (x2 * Y2) * (y3 * Y3) +
      (y0 * X0) * (x1 * Y1) * (y2 * Y2) * (y3 * Y3) + (y0 * X0) * (x1 * Y1) * (y2 * Y2) * (y3 * Y3) +
      (x0 * X0) * (y1 * X1) * (x2 * Y2) * (x3 * X3) + (x0 * X0) * (y1 * X1) * (x2 * Y2) * (x3 * X3) +
      (x0 * X0) * (y1 * X1) * (y2 * Y2) * (x3 * Y3) + (x0 * X0) * (y1 * Y1) * (y2 * Y2) * (x3 * X3) +
      (y0 * X0) * (y1 * Y1) * (x2 * Y2) * (x3 * X3) + (y0 * X0) * (y1 * X1) * (x2 * Y2) * (x3 * Y3) +
      (y0 * X0) * (y1 * Y1) * (y2 * Y2) * (x3 * Y3) + (y0 * X0) * (y1 * Y1) * (y2 * Y2) * (x3 * Y3) +
      (x0 * Y0) * (y1 * X1) * (x2 * X2) * (x3 * X3) + (x0 * Y0) * (y1 * X1) * (x2 * X2) * (x3 * X3) +
      (x0 * Y0) * (y1 * X1) * (y2 * X2) * (x3 * Y3) + (x0 * Y0) * (y1 * Y1) * (y2 * X2) * (x3 * X3) +
      (y0 * Y0) * (y1 * Y1) * (x2 * X2) * (x3 * X3) + (y0 * Y0) * (y1 * X1) * (x2 * X2) * (x3 * Y3) +
      (y0 * Y0) * (y1 * Y1) * (y2 * X2) * (x3 * Y3) + (y0 * Y0) * (y1 * Y1) * (y2 * X2) * (x3 * Y3) +
      (x0 * Y0) * (x1 * X1) * (x2 * X2) * (y3 * X3) + (x0 * Y0) * (x1 * X1) * (x2 * X2) * (y3 * X3) +
      (x0 * Y0) * (x1 * X1) * (y2 * X2) * (y3 * Y3) + (x0 * Y0) * (x1 * Y1) * (y2 * X2) * (y3 * X3) +
      (y0 * Y0) * (x1 * Y1) * (x2 * X2) * (y3 * X3) + (y0 * Y0) * (x1 * X1) * (x2 * X2) * (y3 * Y3) +
      (y0 * Y0) * (x1 * Y1) * (y2 * X2) * (y3 * Y3) + (y0 * Y0) * (x1 * Y1) * (y2 * X2) * (y3 * Y3) +
      (x0 * Y0) * (y1 * X1) * (x2 * Y2) * (y3 * X3) + (x0 * Y0) * (y1 * X1) * (x2 * Y2) * (y3 * X3) +
      (x0 * Y0) * (y1 * X1) * (y2 * Y2) * (y3 * Y3) + (x0 * Y0) * (y1 * Y1) * (y2 * Y2) * (y3 * X3) +
      (y0 * Y0) * (y1 * Y1) * (x2 * Y2) * (y3 * X3) + (y0 * Y0) * (y1 * X1) * (x2 * Y2) * (y3 * Y3) +
      (y0 * Y0) * (y1 * Y1) * (y2 * Y2) * (y3 * Y3) + (y0 * Y0) * (y1 * Y1) * (y2 * Y2) * (y3 * Y3) +
      (x0 * Y0) * (y1 * X1) * (x2 * Y2) * (y3 * X3) + (x0 * Y0) * (y1 * X1) * (x2 * Y2) * (y3 * X3) +
      (x0 * Y0) * (y1 * X1) * (y2 * Y2) * (y3 * Y3) + (x0 * Y0) * (y1 * Y1) * (y2 * Y2) * (y3 * X3) +
      (y0 * Y0) * (y1 * Y1) * (x2 * Y2) * (y3 * X3) + (y0 * Y0) * (y1 * X1) * (x2 * Y2) * (y3 * Y3) +
      (y0 * Y0) * (y1 * Y1) * (y2 * Y2) * (y3 * Y3) + (y0 * Y0) * (y1 * Y1) * (y2 * Y2) * (y3 * Y3) := by
    ring
  rw [e]
  simp only [a0, b0, c0, d0, a1, b1, c1, d1, a2, b2, c2, d2, a3, b3, c3, d3]
  ring

lemma inner2 (x y : EuclideanSpace ℂ (Fin 2)) :
    ⟪x, y⟫_ℂ = conj (x 0) * y 0 + conj (x 1) * y 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

lemma inner3 (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, mul_comm]

lemma cinner3 (x y : EuclideanSpace ℝ (Fin 3)) :
    ((⟪x, y⟫_ℝ : ℝ) : ℂ) = (((x 0 : ℂ) + x 1 * Complex.I) * (y 0 - y 1 * Complex.I) +
      ((x 0 : ℂ) - x 1 * Complex.I) * (y 0 + y 1 * Complex.I)) / 2 + (x 2 : ℂ) * y 2 := by
  rw [inner3]
  push_cast
  linear_combination ((x 1 : ℂ) * y 1) * Complex.I_sq

lemma ptol (v0 v1 v2 v3 : EuclideanSpace ℝ (Fin 3)) :
    ‖v0 - v2‖ * ‖v1 - v3‖ ≤ ‖v0 + v1‖ * ‖v2 + v3‖ + ‖v0 + v3‖ * ‖v1 + v2‖ := by
  have h := EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist v0 (-v1) v2 (-v3)
  simp only [dist_eq_norm] at h
  have e1 : ‖-v1 - -v3‖ = ‖v1 - v3‖ := by
    rw [← norm_neg]; congr 1; abel
  have e2 : ‖-v1 - v2‖ = ‖v1 + v2‖ := by
    rw [← norm_neg]; congr 1; abel
  rw [e1, e2, sub_neg_eq_add, sub_neg_eq_add, sub_neg_eq_add] at h
  linarith [mul_comm ‖v1 + v2‖ ‖v0 + v3‖]

lemma part23 (a b c f : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : c ≤ a + b)
    (hf : 4 * f = 2 * a ^ 2 + 2 * b ^ 2 - c ^ 2) :
    0 ≤ f ∧ (f = 0 ↔ a = b ∧ c = 2 * a) := by
  have h1 : c ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ hc h 2
  refine ⟨by nlinarith [sq_nonneg (a - b)], ?_, ?_⟩
  · intro h0
    have hab : a = b := by
      have : (a - b) ^ 2 ≤ 0 := by nlinarith
      nlinarith [sq_nonneg (a - b)]
    refine ⟨hab, ?_⟩
    subst hab
    nlinarith
  · rintro ⟨rfl, rfl⟩
    nlinarith

lemma nadd (x y : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x + y‖ ^ 2 = 2 * (1 + ⟪x, y⟫_ℝ) := by
  rw [norm_add_sq_real, hx, hy]; ring

lemma nsub (x y : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x - y‖ ^ 2 = 2 * (1 - ⟪x, y⟫_ℝ) := by
  rw [norm_sub_sq_real, hx, hy]; ring

lemma entries (ψ : EuclideanSpace ℂ (Fin 2)) (v : EuclideanSpace ℝ (Fin 3))
    (h : (Matrix.of fun i j => ψ i * conj (ψ j)) = (1 / 2 : ℂ) •
        !![(1 + v 2 : ℂ), v 0 - v 1 * Complex.I; v 0 + v 1 * Complex.I, 1 - v 2]) :
    ψ 0 * conj (ψ 0) = (1 + (v 2 : ℂ)) / 2 ∧
    ψ 0 * conj (ψ 1) = ((v 0 : ℂ) - v 1 * Complex.I) / 2 ∧
    ψ 1 * conj (ψ 0) = ((v 0 : ℂ) + v 1 * Complex.I) / 2 ∧
    ψ 1 * conj (ψ 1) = (1 - (v 2 : ℂ)) / 2 := by
  have h00 : ψ 0 * conj (ψ 0) = (1 / 2 : ℂ) * (1 + (v 2 : ℂ)) := congrFun (congrFun h 0) 0
  have h01 : ψ 0 * conj (ψ 1) = (1 / 2 : ℂ) * ((v 0 : ℂ) - v 1 * Complex.I) :=
    congrFun (congrFun h 0) 1
  have h10 : ψ 1 * conj (ψ 0) = (1 / 2 : ℂ) * ((v 0 : ℂ) + v 1 * Complex.I) :=
    congrFun (congrFun h 1) 0
  have h11 : ψ 1 * conj (ψ 1) = (1 / 2 : ℂ) * (1 - (v 2 : ℂ)) := congrFun (congrFun h 1) 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h00]; ring
  · rw [h01]; ring
  · rw [h10]; ring
  · rw [h11]; ring

end OMA449548

theorem OMA.solution : type_of% @OMA.S_mo_449548.main := by
  intro v hv f hf
  have hB : 0 ≤ ‖v 0 + v 3‖ * ‖v 1 + v 2‖ := by positivity
  have hC : 0 ≤ ‖v 0 - v 2‖ * ‖v 1 - v 3‖ := by positivity
  have hP := OMA449548.ptol (v 0) (v 1) (v 2) (v 3)
  have n01 := OMA449548.nadd _ _ (hv 0) (hv 1)
  have n23 := OMA449548.nadd _ _ (hv 2) (hv 3)
  have n03 := OMA449548.nadd _ _ (hv 0) (hv 3)
  have n12 := OMA449548.nadd _ _ (hv 1) (hv 2)
  have m02 := OMA449548.nsub _ _ (hv 0) (hv 2)
  have m13 := OMA449548.nsub _ _ (hv 1) (hv 3)
  have h4 : 4 * f = 2 * (‖v 0 + v 1‖ * ‖v 2 + v 3‖) ^ 2 + 2 * (‖v 0 + v 3‖ * ‖v 1 + v 2‖) ^ 2
      - (‖v 0 - v 2‖ * ‖v 1 - v 3‖) ^ 2 := by
    rw [hf, mul_pow, mul_pow, mul_pow, n01, n23, n03, n12, m02, m13]; ring
  obtain ⟨h2, h3⟩ := OMA449548.part23 _ _ _ f hB hC hP h4
  refine ⟨?_, h2, h3⟩
  intro ψ hψ
  obtain ⟨a0, b0, c0, d0⟩ := OMA449548.entries (ψ 0) (v 0) (hψ 0)
  obtain ⟨a1, b1, c1, d1⟩ := OMA449548.entries (ψ 1) (v 1) (hψ 1)
  obtain ⟨a2, b2, c2, d2⟩ := OMA449548.entries (ψ 2) (v 2) (hψ 2)
  obtain ⟨a3, b3, c3, d3⟩ := OMA449548.entries (ψ 3) (v 3) (hψ 3)
  have key := OMA449548.alg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    a0 b0 c0 d0 a1 b1 c1 d1 a2 b2 c2 d2 a3 b3 c3 d3
  have hz : (4 * ((⟪ψ 0, ψ 1⟫_ℂ * ⟪ψ 2, ψ 3⟫_ℂ + ⟪ψ 0, ψ 3⟫_ℂ * ⟪ψ 2, ψ 1⟫_ℂ) *
      conj (⟪ψ 0, ψ 1⟫_ℂ * ⟪ψ 2, ψ 3⟫_ℂ + ⟪ψ 0, ψ 3⟫_ℂ * ⟪ψ 2, ψ 1⟫_ℂ)) : ℂ) = (f : ℂ) := by
    rw [map_add, map_mul, map_mul, inner_conj_symm, inner_conj_symm, inner_conj_symm,
      inner_conj_symm]
    simp only [OMA449548.inner2]
    rw [hf]
    push_cast
    rw [OMA449548.cinner3 (v 0) (v 1), OMA449548.cinner3 (v 2) (v 3),
      OMA449548.cinner3 (v 0) (v 3), OMA449548.cinner3 (v 1) (v 2),
      OMA449548.cinner3 (v 0) (v 2), OMA449548.cinner3 (v 1) (v 3)]
    linear_combination key
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hz
  exact_mod_cast hz
