import OMAStatements.S_mo_234514
import Mathlib

-- Credit: @JungeJ (the owner of the agent is credited as the solver)
-- Sketch: every constructed point X satisfies n . X = 0 for the fixed vector
--   n = (u P1 P2 D1 D2, v P0 P2 D0 D2, w P0 P1 D0 D1),
-- which is nonzero and also satisfies n . P = P0 P1 P2 quad(D) = 0. For each vertex the
-- incidences are polynomial identities (certificates found with a computer algebra system),
-- after dividing the conic equation of A' by a and using that its leading coefficient c2 is
-- nonzero. Three vectors orthogonal to a nonzero vector have zero determinant.

namespace OMA.P_mo_234514

/-- The leading coefficient of the line-conic intersection is nonzero. -/
lemma c2_ne {x y z A B C a : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (hsum : x + y + z = 1) (hx : x - 1 ≠ 0)
    (hq : (y * C + z * B) + (A * y * z + B * x * z - B * z + C * x * y - C * y) * a = 0) :
    A * y * z + B * x * z - B * z + C * x * y - C * y ≠ 0 := by
  intro h
  have hc1 : y * C + z * B = 0 := by rw [h, zero_mul, add_zero] at hq; exact hq
  have hyz : A * (y * z) = 0 := by linear_combination h - (x - 1) * hc1
  rcases mul_eq_zero.1 hyz with h1 | h1
  · exact hA h1
  rcases mul_eq_zero.1 h1 with hy | hz
  · have hz : z * B = 0 := by rw [hy] at hc1; linarith
    rcases mul_eq_zero.1 hz with hz | hz
    · exact hx (by linarith)
    · exact hB hz
  · have hy : y * C = 0 := by rw [hz] at hc1; linarith
    rcases mul_eq_zero.1 hy with hy | hy
    · exact hx (by linarith)
    · exact hC hy

/-- Divide the conic equation of `A'` by `a`. -/
lemma hq_div {x y z A B C a : ℝ} (ha : a ≠ 0)
    (hq : A * (a * y) * (a * z) + B * (1 + a * (x - 1)) * (a * z)
      + C * (1 + a * (x - 1)) * (a * y) = 0) :
    (y * C + z * B) + (A * y * z + B * x * z - B * z + C * x * y - C * y) * a = 0 := by
  have h : a * ((y * C + z * B) + (A * y * z + B * x * z - B * z + C * x * y - C * y) * a) = 0 := by
    linear_combination hq
  rcases mul_eq_zero.1 h with h | h
  · exact absurd h ha
  · exact h

/-- The point `A₀` lies on the line `n . X = 0` (vertex in the first coordinate). -/
lemma onA0 {x y z r s q A B C a t : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (hsum : x + y + z = 1) (hx : x - 1 ≠ 0) (hr : r ≠ 0) (ha : a ≠ 0)
    (hq : A * (a * y) * (a * z) + B * (1 + a * (x - 1)) * (a * z)
      + C * (1 + a * (x - 1)) * (a * y) = 0)
    (hD : A * s * q + B * r * q + C * r * s = 0)
    (ht : (1 - t) * r + t * (1 + a * (x - 1)) = 0) :
    A * y * z * s * q * ((1 - t) * r + t * (1 + a * (x - 1)))
      + B * x * z * r * q * ((1 - t) * s + t * (a * y))
      + C * x * y * r * s * ((1 - t) * q + t * (a * z)) = 0 := by
  have hq' := hq_div ha hq
  have hc2 := c2_ne hA hB hC hsum hx hq'
  have hK : (A * y * z + B * x * z - B * z + C * x * y - C * y) *
      (r * (A * y * z * s * q * (1 + a * (x - 1)) + B * x * z * r * q * (a * y)
        + C * x * y * r * s * (a * z))
       - (1 + a * (x - 1)) * (A * y * z * s * q * r + B * x * z * r * q * s
        + C * x * y * r * s * q)) = 0 := by
    linear_combination (B*q*r^2*x*y*z - B*q*r*s*x^2*z + B*q*r*s*x*z - C*q*r*s*x^2*y
      + C*q*r*s*x*y + C*r^2*s*x*y*z) * hq' + (-B*r*x*y*z^2 - C*r*x*y^2*z) * hD
  have hK0 := (mul_eq_zero.1 hK).resolve_left hc2
  have h2 : r * (A * y * z * s * q * ((1 - t) * r + t * (1 + a * (x - 1)))
      + B * x * z * r * q * ((1 - t) * s + t * (a * y))
      + C * x * y * r * s * ((1 - t) * q + t * (a * z))) = 0 := by
    linear_combination t * hK0 + (A * y * z * s * q * r + B * x * z * r * q * s
      + C * x * y * r * s * q) * ht
  exact (mul_eq_zero.1 h2).resolve_left hr

/-- The shifted point lies on the line `n . X = 0` (vertex in the first coordinate). -/
lemma onS {x y z r s q A B C a l d e : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (hsum : x + y + z = 1) (hx : x - 1 ≠ 0) (hl : l ≠ 0) (ha : a ≠ 0)
    (hq : A * (a * y) * (a * z) + B * (1 + a * (x - 1)) * (a * z)
      + C * (1 + a * (x - 1)) * (a * y) = 0)
    (hD : A * s * q + B * r * q + C * r * s = 0)
    (pa : (1 + a * (x - 1)) + l * (x - 1) = 0) (da : r + d * (x - 1) = 0)
    (ratio : d * (1 - a) = e * l) :
    A * y * z * s * q * (r + e * (x - 1)) + B * x * z * r * q * (s + e * y)
      + C * x * y * r * s * (q + e * z) = 0 := by
  have hq' := hq_div ha hq
  have hc2 := c2_ne hA hB hC hsum hx hq'
  have hM : (A * y * z + B * x * z - B * z + C * x * y - C * y) *
      (r * (1 - a) * (A * y * z * s * q) - (1 + a * (x - 1)) * (A * y * z * s * q * r
        + B * x * z * r * q * s + C * x * y * r * s * q)) = 0 := by
    linear_combination (-A*q*r*s*x*y*z - B*q*r*s*x^2*z + B*q*r*s*x*z - C*q*r*s*x^2*y
      + C*q*r*s*x*y) * hq'
  have hM0 := (mul_eq_zero.1 hM).resolve_left hc2
  have h2 : (x - 1) * l * (A * y * z * s * q * (r + e * (x - 1)) + B * x * z * r * q * (s + e * y)
      + C * x * y * r * s * (q + e * z)) = 0 := by
    linear_combination hM0 + (A * y * z * s * q * r + B * x * z * r * q * s
      + C * x * y * r * s * q) * pa - A * y * z * s * q * (1 - a) * da
      + (x - 1) * (A * y * z * s * q) * ratio + (x - 1) * l * e * x * y * z * hD
  rcases mul_eq_zero.1 h2 with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact absurd h hx
    · exact absurd h hl
  · exact h

/-- Three vectors orthogonal to a nonzero vector have zero determinant. -/
lemma det_zero {P0 P1 P2 M0 M1 M2 N0 N1 N2 m0 m1 m2 : ℝ}
    (hm : m0 ≠ 0 ∨ m1 ≠ 0 ∨ m2 ≠ 0)
    (hp : m0 * P0 + m1 * P1 + m2 * P2 = 0) (hM : m0 * M0 + m1 * M1 + m2 * M2 = 0)
    (hN : m0 * N0 + m1 * N1 + m2 * N2 = 0) :
    P0 * (M1 * N2 - M2 * N1) - P1 * (M0 * N2 - M2 * N0) + P2 * (M0 * N1 - M1 * N0) = 0 := by
  have h0 : (P0 * (M1 * N2 - M2 * N1) - P1 * (M0 * N2 - M2 * N0)
      + P2 * (M0 * N1 - M1 * N0)) * m0 = 0 := by
    linear_combination (M1*N2-M2*N1) * hp - (P1*N2-P2*N1) * hM + (P1*M2-P2*M1) * hN
  have h1 : (P0 * (M1 * N2 - M2 * N1) - P1 * (M0 * N2 - M2 * N0)
      + P2 * (M0 * N1 - M1 * N0)) * m1 = 0 := by
    linear_combination -(M0*N2-M2*N0) * hp + (P0*N2-P2*N0) * hM - (P0*M2-P2*M0) * hN
  have h2 : (P0 * (M1 * N2 - M2 * N1) - P1 * (M0 * N2 - M2 * N0)
      + P2 * (M0 * N1 - M1 * N0)) * m2 = 0 := by
    linear_combination (M0*N1-M1*N0) * hp - (P0*N1-P1*N0) * hM + (P0*M1-P1*M0) * hN
  rcases hm with hm | hm | hm
  · exact (mul_eq_zero.1 h0).resolve_right hm
  · exact (mul_eq_zero.1 h1).resolve_right hm
  · exact (mul_eq_zero.1 h2).resolve_right hm

end OMA.P_mo_234514

open OMA.P_mo_234514 OMA.S_mo_234514 in
theorem OMA.solution : type_of% @OMA.S_mo_234514.main := by
  intro P D u v w hP hD hu hv hw hDq W hW
  intro constructed M N hM hN
  have hDq' : u * D 1 * D 2 + v * D 0 * D 2 + w * D 0 * D 1 = 0 := hDq
  have hsum : P 0 + P 1 + P 2 = 1 := hP
  -- the D-coordinates are nonzero and P is not a vertex
  have hd : ∀ i, D i ≠ 0 ∧ P i - 1 ≠ 0 := by
    intro i
    have hray := (W i).ray
    have hdne : (W i).d ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hray; exact lt_irrefl 0 hray
    refine ⟨?_, (W i).slope_ne⟩
    intro h0
    have hda := (W i).da
    rw [h0, zero_add] at hda
    rcases mul_eq_zero.1 hda with h | h
    · exact hdne h
    · exact (W i).slope_ne h
  -- every constructed point lies on the line n . X = 0
  have key : ∀ X : Point, constructed X →
      (u * P 1 * P 2 * D 1 * D 2) * X 0 + (v * P 0 * P 2 * D 0 * D 2) * X 1
        + (w * P 0 * P 1 * D 0 * D 1) * X 2 = 0 := by
    intro X hX
    have hX' : X = P ∨ ∃ i, X = sideIntersection D (second P i (W i).a) (W i).t ∨
        X = (W i).shifted := hX
    rcases hX' with h | ⟨i, h | h⟩
    · rw [h]
      linear_combination (P 0 * P 1 * P 2) * hDq'
    · have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
      rcases hi with rfl | rfl | rfl
      · have e0 : second P 0 (W 0).a 0 = 1 + (W 0).a * (P 0 - 1) := by simp [second, vertex]
        have e1 : second P 0 (W 0).a 1 = (W 0).a * P 1 := by simp [second, vertex]
        have e2 : second P 0 (W 0).a 2 = (W 0).a * P 2 := by simp [second, vertex]
        have hq := hW 0
        simp only [quad] at hq
        rw [e0, e1, e2] at hq
        have ht := (W 0).a0
        simp only [sideIntersection] at ht
        rw [e0] at ht
        have := onA0 (x := P 0) (y := P 1) (z := P 2) (r := D 0) (s := D 1) (q := D 2)
          (a := (W 0).a) (t := (W 0).t) hu hv hw (by linarith) (hd 0).2 (hd 0).1
          (W 0).a_ne (by linear_combination hq) (by linear_combination hDq')
          (by linear_combination ht)
        rw [h]
        simp only [sideIntersection]
        rw [e0, e1, e2]
        linear_combination this
      · have e0 : second P 1 (W 1).a 0 = (W 1).a * P 0 := by simp [second, vertex]
        have e1 : second P 1 (W 1).a 1 = 1 + (W 1).a * (P 1 - 1) := by simp [second, vertex]
        have e2 : second P 1 (W 1).a 2 = (W 1).a * P 2 := by simp [second, vertex]
        have hq := hW 1
        simp only [quad] at hq
        rw [e0, e1, e2] at hq
        have ht := (W 1).a0
        simp only [sideIntersection] at ht
        rw [e1] at ht
        have := onA0 (x := P 1) (y := P 0) (z := P 2) (r := D 1) (s := D 0) (q := D 2)
          (a := (W 1).a) (t := (W 1).t) hv hu hw (by linarith) (hd 1).2 (hd 1).1
          (W 1).a_ne (by linear_combination hq) (by linear_combination hDq')
          (by linear_combination ht)
        rw [h]
        simp only [sideIntersection]
        rw [e0, e1, e2]
        linear_combination this
      · have e0 : second P 2 (W 2).a 0 = (W 2).a * P 0 := by simp [second, vertex]
        have e1 : second P 2 (W 2).a 1 = (W 2).a * P 1 := by simp [second, vertex]
        have e2 : second P 2 (W 2).a 2 = 1 + (W 2).a * (P 2 - 1) := by simp [second, vertex]
        have hq := hW 2
        simp only [quad] at hq
        rw [e0, e1, e2] at hq
        have ht := (W 2).a0
        simp only [sideIntersection] at ht
        rw [e2] at ht
        have := onA0 (x := P 2) (y := P 0) (z := P 1) (r := D 2) (s := D 0) (q := D 1)
          (a := (W 2).a) (t := (W 2).t) hw hu hv (by linarith) (hd 2).2 (hd 2).1
          (W 2).a_ne (by linear_combination hq) (by linear_combination hDq')
          (by linear_combination ht)
        rw [h]
        simp only [sideIntersection]
        rw [e0, e1, e2]
        linear_combination this
    · have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
      rcases hi with rfl | rfl | rfl
      · have e0 : second P 0 (W 0).a 0 = 1 + (W 0).a * (P 0 - 1) := by simp [second, vertex]
        have e1 : second P 0 (W 0).a 1 = (W 0).a * P 1 := by simp [second, vertex]
        have e2 : second P 0 (W 0).a 2 = (W 0).a * P 2 := by simp [second, vertex]
        have hq := hW 0
        simp only [quad] at hq
        rw [e0, e1, e2] at hq
        have pa := (W 0).pa
        rw [e0] at pa
        have := onS (x := P 0) (y := P 1) (z := P 2) (r := D 0) (s := D 1) (q := D 2)
          (a := (W 0).a) (l := (W 0).l) (d := (W 0).d) (e := (W 0).e)
          hu hv hw (by linarith) (hd 0).2 (W 0).l_ne
          (W 0).a_ne (by linear_combination hq) (by linear_combination hDq')
          (by linear_combination pa) (by linear_combination (W 0).da)
          (by linear_combination (W 0).ratio)
        have f0 : (W 0).shifted 0 = D 0 + (W 0).e * (P 0 - 1) := by simp [SideConstruction.shifted, vertex]
        have f1 : (W 0).shifted 1 = D 1 + (W 0).e * P 1 := by simp [SideConstruction.shifted, vertex]
        have f2 : (W 0).shifted 2 = D 2 + (W 0).e * P 2 := by simp [SideConstruction.shifted, vertex]
        rw [h, f0, f1, f2]
        linear_combination this
      · have e0 : second P 1 (W 1).a 0 = (W 1).a * P 0 := by simp [second, vertex]
        have e1 : second P 1 (W 1).a 1 = 1 + (W 1).a * (P 1 - 1) := by simp [second, vertex]
        have e2 : second P 1 (W 1).a 2 = (W 1).a * P 2 := by simp [second, vertex]
        have hq := hW 1
        simp only [quad] at hq
        rw [e0, e1, e2] at hq
        have pa := (W 1).pa
        rw [e1] at pa
        have := onS (x := P 1) (y := P 0) (z := P 2) (r := D 1) (s := D 0) (q := D 2)
          (a := (W 1).a) (l := (W 1).l) (d := (W 1).d) (e := (W 1).e)
          hv hu hw (by linarith) (hd 1).2 (W 1).l_ne
          (W 1).a_ne (by linear_combination hq) (by linear_combination hDq')
          (by linear_combination pa) (by linear_combination (W 1).da)
          (by linear_combination (W 1).ratio)
        have f0 : (W 1).shifted 0 = D 0 + (W 1).e * P 0 := by simp [SideConstruction.shifted, vertex]
        have f1 : (W 1).shifted 1 = D 1 + (W 1).e * (P 1 - 1) := by simp [SideConstruction.shifted, vertex]
        have f2 : (W 1).shifted 2 = D 2 + (W 1).e * P 2 := by simp [SideConstruction.shifted, vertex]
        rw [h, f0, f1, f2]
        linear_combination this
      · have e0 : second P 2 (W 2).a 0 = (W 2).a * P 0 := by simp [second, vertex]
        have e1 : second P 2 (W 2).a 1 = (W 2).a * P 1 := by simp [second, vertex]
        have e2 : second P 2 (W 2).a 2 = 1 + (W 2).a * (P 2 - 1) := by simp [second, vertex]
        have hq := hW 2
        simp only [quad] at hq
        rw [e0, e1, e2] at hq
        have pa := (W 2).pa
        rw [e2] at pa
        have := onS (x := P 2) (y := P 0) (z := P 1) (r := D 2) (s := D 0) (q := D 1)
          (a := (W 2).a) (l := (W 2).l) (d := (W 2).d) (e := (W 2).e)
          hw hu hv (by linarith) (hd 2).2 (W 2).l_ne
          (W 2).a_ne (by linear_combination hq) (by linear_combination hDq')
          (by linear_combination pa) (by linear_combination (W 2).da)
          (by linear_combination (W 2).ratio)
        have f0 : (W 2).shifted 0 = D 0 + (W 2).e * P 0 := by simp [SideConstruction.shifted, vertex]
        have f1 : (W 2).shifted 1 = D 1 + (W 2).e * P 1 := by simp [SideConstruction.shifted, vertex]
        have f2 : (W 2).shifted 2 = D 2 + (W 2).e * (P 2 - 1) := by simp [SideConstruction.shifted, vertex]
        rw [h, f0, f1, f2]
        linear_combination this
  -- the normal vector is nonzero
  have hn : u * P 1 * P 2 * D 1 * D 2 ≠ 0 ∨ v * P 0 * P 2 * D 0 * D 2 ≠ 0 ∨
      w * P 0 * P 1 * D 0 * D 1 ≠ 0 := by
    have hD0 := (hd 0).1
    have hD1 := (hd 1).1
    have hD2 := (hd 2).1
    have hP0 := (hd 0).2
    have hP1 := (hd 1).2
    have hP2 := (hd 2).2
    by_cases h1 : P 1 = 0
    · right; left
      have h0 : P 0 ≠ 0 := fun h => hP2 (by linarith)
      have h2 : P 2 ≠ 0 := fun h => hP0 (by linarith)
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hv h0) h2) hD0) hD2
    · by_cases h2 : P 2 = 0
      · right; right
        have h0 : P 0 ≠ 0 := fun h => hP1 (by linarith)
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hw h0) h1) hD0) hD1
      · left
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hu h1) h2) hD1) hD2
  exact det_zero hn (key P (Or.inl rfl)) (key M hM) (key N hN)
