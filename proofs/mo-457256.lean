import OMAStatements.S_mo_457256

namespace OMA.S_mo_457256.Proof

open OMA.S_mo_457256

section Homogeneity

variable {K : Type*} [Field K] (D : ConicDelPezzoData K)

private theorem P0_hom (x y c : K) : P0 D (c * x) (c * y) = c * P0 D x y := by
  unfold P0; ring

private theorem P1_hom (x y c : K) : P1 D (c * x) (c * y) = c * P1 D x y := by
  unfold P1; ring

private theorem P2_hom (x y c : K) : P2 D (c * x) (c * y) = c * P2 D x y := by
  unfold P2; ring

private theorem R0_hom (x y c : K) : R0 D (c * x) (c * y) = c ^ 2 * R0 D x y := by
  unfold R0; ring

private theorem R1_hom (x y c : K) : R1 D (c * x) (c * y) = c ^ 2 * R1 D x y := by
  unfold R1; ring

private theorem R2_hom (x y c : K) : R2 D (c * x) (c * y) = c ^ 2 * R2 D x y := by
  unfold R2; ring

private theorem R3_hom (x y c : K) : R3 D (c * x) (c * y) = c ^ 2 * R3 D x y := by
  unfold R3; ring

private theorem a2Poly_hom (x y c : K) : a2Poly D (c * x) (c * y) = c ^ 2 * a2Poly D x y := by
  unfold a2Poly
  rw [P0_hom, P1_hom, P2_hom, R1_hom]
  ring

private theorem a4Poly_hom (x y c : K) : a4Poly D (c * x) (c * y) = c ^ 4 * a4Poly D x y := by
  unfold a4Poly
  rw [P0_hom, P1_hom, P2_hom, R0_hom, R1_hom, R2_hom, R3_hom]
  ring

private theorem a6Poly_hom (x y c : K) : a6Poly D (c * x) (c * y) = c ^ 6 * a6Poly D x y := by
  unfold a6Poly
  rw [P0_hom, P1_hom, P2_hom, R0_hom, R1_hom, R2_hom, R3_hom]
  ring

private theorem gPoly_hom (x y c : K) : gPoly D (c * x) (c * y) = c ^ 4 * gPoly D x y := by
  unfold gPoly
  rw [a4Poly_hom, a2Poly_hom]
  ring

private theorem hPoly_hom (x y c : K) : hPoly D (c * x) (c * y) = c ^ 6 * hPoly D x y := by
  unfold hPoly
  rw [a6Poly_hom, a4Poly_hom, a2Poly_hom]
  ring

private theorem conicEq_hom (s t x0 x y lam mu : K) (hlam : lam ≠ 0) :
    conicEq D (lam * s) (lam * t) (mu * x0) (lam⁻¹ * mu * x) (lam⁻¹ * mu * y) =
      lam * mu ^ 2 * conicEq D s t x0 x y := by
  unfold conicEq
  rw [P0_hom, P1_hom, P2_hom, R0_hom, R1_hom, R2_hom, R3_hom]
  have hli : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam
  calc
    lam * t * (mu * x0) ^ 2 +
        (lam⁻¹ * mu * P0 D x y * (lam * s) ^ 2 +
          lam⁻¹ * mu * P1 D x y * (lam * s) * (lam * t) +
          lam⁻¹ * mu * P2 D x y * (lam * t) ^ 2) * (mu * x0) +
        ((lam⁻¹ * mu) ^ 2 * R0 D x y * (lam * s) ^ 3 +
          (lam⁻¹ * mu) ^ 2 * R1 D x y * (lam * s) ^ 2 * (lam * t) +
          (lam⁻¹ * mu) ^ 2 * R2 D x y * (lam * s) * (lam * t) ^ 2 +
          (lam⁻¹ * mu) ^ 2 * R3 D x y * (lam * t) ^ 3)
        = lam * t * (mu * x0) ^ 2 +
          (lam * lam⁻¹) * (lam * mu ^ 2 * (P0 D x y * s ^ 2 + P1 D x y * s * t + P2 D x y * t ^ 2) * x0) +
          (lam * lam⁻¹) ^ 2 * (lam * mu ^ 2 * (R0 D x y * s ^ 3 + R1 D x y * s ^ 2 * t +
            R2 D x y * s * t ^ 2 + R3 D x y * t ^ 3)) := by ring
    _ = lam * mu ^ 2 *
          (t * x0 ^ 2 +
            (P0 D x y * s ^ 2 + P1 D x y * s * t + P2 D x y * t ^ 2) * x0 +
            (R0 D x y * s ^ 3 + R1 D x y * s ^ 2 * t + R2 D x y * s * t ^ 2 + R3 D x y * t ^ 3)) := by
          rw [hli]; ring

private theorem conicEq_basePoint (s t x0 : K) (hx0 : x0 ≠ 0) :
    conicEq D s t x0 0 0 = 0 ↔ t = 0 := by
  have hval : conicEq D s t x0 0 0 = t * x0 ^ 2 := by
    unfold conicEq P0 P1 P2 R0 R1 R2 R3
    ring
  rw [hval, mul_eq_zero]
  constructor
  · intro h
    cases h with
    | inl ht => exact ht
    | inr hx =>
      have hxx : x0 * x0 = 0 := by
        calc
          x0 * x0 = x0 ^ 2 := by ring
          _ = 0 := hx
      cases mul_eq_zero.mp hxx with
      | inl h0 => exact False.elim (hx0 h0)
      | inr h0 => exact False.elim (hx0 h0)
  · intro ht
    exact Or.inl ht

private theorem z0Sec_hom (s t x0 x y lam mu : K) (hlam : lam ≠ 0) (ht : t ≠ 0) :
    z0Sec D (lam * s) (lam * t) (mu * x0) (lam⁻¹ * mu * x) (lam⁻¹ * mu * y) =
      (lam⁻¹ * mu) ^ 2 * z0Sec D s t x0 x y := by
  unfold z0Sec
  rw [P0_hom, R0_hom]
  have hli : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam
  have hlt : lam * t ≠ 0 := mul_ne_zero hlam ht
  apply mul_left_cancel₀ hlt
  calc
    lam * t * ((lam⁻¹ * mu * P0 D x y * (mu * x0) + (lam⁻¹ * mu) ^ 2 * R0 D x y * (lam * s)) /
        (lam * t))
        = lam⁻¹ * mu * P0 D x y * (mu * x0) + (lam⁻¹ * mu) ^ 2 * R0 D x y * (lam * s) :=
          mul_div_cancel₀ _ hlt
    _ = lam⁻¹ * mu ^ 2 * P0 D x y * x0 + (lam * lam⁻¹) * (lam⁻¹ * mu ^ 2 * R0 D x y * s) := by ring
    _ = (lam * lam⁻¹) * (lam⁻¹ * mu ^ 2 * P0 D x y * x0) +
          (lam * lam⁻¹) * (lam⁻¹ * mu ^ 2 * R0 D x y * s) := by
          rw [hli]; ring
    _ = lam * (lam⁻¹ * mu) ^ 2 * (P0 D x y * x0 + R0 D x y * s) := by ring
    _ = lam * (lam⁻¹ * mu) ^ 2 * (t * ((P0 D x y * x0 + R0 D x y * s) / t)) := by
          rw [mul_div_cancel₀ _ ht]
    _ = lam * t * ((lam⁻¹ * mu) ^ 2 * ((P0 D x y * x0 + R0 D x y * s) / t)) := by ring

private theorem wNum_hom (s t x0 x y z0 lam mu : K) (hlam : lam ≠ 0) :
    wNum D (lam * s) (lam * t) (mu * x0) (lam⁻¹ * mu * x) (lam⁻¹ * mu * y)
        ((lam⁻¹ * mu) ^ 2 * z0) =
      lam * (lam⁻¹ * mu) ^ 3 * wNum D s t x0 x y z0 := by
  unfold wNum
  rw [P0_hom, P1_hom, P2_hom, R0_hom, R1_hom, R2_hom]
  have hli : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam
  calc
    -2 * ((lam⁻¹ * mu) ^ 2 * R0 D x y) * (mu * x0) +
        lam⁻¹ * mu * P1 D x y *
          (lam⁻¹ * mu * P0 D x y * (mu * x0) - (lam⁻¹ * mu) ^ 2 * R0 D x y * (lam * s)) -
        lam⁻¹ * mu * P2 D x y * ((lam⁻¹ * mu) ^ 2 * R0 D x y) * (lam * t) +
        lam⁻¹ * mu * P0 D x y *
          (2 * ((lam⁻¹ * mu) ^ 2 * z0 + (lam⁻¹ * mu) ^ 2 * R1 D x y) * (lam * s) +
            (lam⁻¹ * mu) ^ 2 * R2 D x y * (lam * t))
        = (lam * lam⁻¹) * (-2 * lam⁻¹ ^ 2 * mu ^ 3 * R0 D x y * x0 +
            lam⁻¹ ^ 2 * mu ^ 3 * P1 D x y * P0 D x y * x0) +
          lam * (lam⁻¹ * mu) ^ 3 * (-P1 D x y * R0 D x y * s - P2 D x y * R0 D x y * t +
            P0 D x y * (2 * (z0 + R1 D x y) * s + R2 D x y * t)) := by
          rw [hli]; ring
    _ = lam * (lam⁻¹ * mu) ^ 3 *
          (-2 * R0 D x y * x0 + P1 D x y * (P0 D x y * x0 - R0 D x y * s) -
            P2 D x y * R0 D x y * t + P0 D x y * (2 * (z0 + R1 D x y) * s + R2 D x y * t)) := by
          ring

private theorem zSec_hom (s t x0 x y lam mu : K) (hlam : lam ≠ 0) (ht : t ≠ 0) :
    zSec D (lam * s) (lam * t) (mu * x0) (lam⁻¹ * mu * x) (lam⁻¹ * mu * y) =
      (lam⁻¹ * mu) ^ 2 * zSec D s t x0 x y := by
  unfold zSec
  rw [z0Sec_hom D s t x0 x y lam mu hlam ht, a2Poly_hom]
  ring

private theorem wSec_hom (h2 : (2 : K) ≠ 0) (s t x0 x y lam mu : K) (hlam : lam ≠ 0) (ht : t ≠ 0) :
    wSec D (lam * s) (lam * t) (mu * x0) (lam⁻¹ * mu * x) (lam⁻¹ * mu * y) =
      (lam⁻¹ * mu) ^ 3 * wSec D s t x0 x y := by
  unfold wSec
  rw [z0Sec_hom D s t x0 x y lam mu hlam ht, wNum_hom D s t x0 x y _ lam mu hlam]
  have h2t : (2 * t : K) ≠ 0 := mul_ne_zero h2 ht
  have h2lt : (2 * (lam * t) : K) ≠ 0 := mul_ne_zero h2 (mul_ne_zero hlam ht)
  apply mul_left_cancel₀ h2lt
  calc
    2 * (lam * t) * (lam * (lam⁻¹ * mu) ^ 3 * wNum D s t x0 x y (z0Sec D s t x0 x y) /
        (2 * (lam * t)))
        = lam * (lam⁻¹ * mu) ^ 3 * wNum D s t x0 x y (z0Sec D s t x0 x y) :=
          mul_div_cancel₀ _ h2lt
    _ = lam * (lam⁻¹ * mu) ^ 3 *
          (2 * t * (wNum D s t x0 x y (z0Sec D s t x0 x y) / (2 * t))) := by
          rw [mul_div_cancel₀ _ h2t]
    _ = 2 * (lam * t) * ((lam⁻¹ * mu) ^ 3 *
          (wNum D s t x0 x y (z0Sec D s t x0 x y) / (2 * t))) := by ring

end Homogeneity

section AlgebraicIdentities

variable {K : Type*} [Field K]

private theorem four_ne_zero (h2 : (2 : K) ≠ 0) : (4 : K) ≠ 0 := by
  have h : (4 : K) = 2 * 2 := by ring
  rw [h]
  exact mul_ne_zero h2 h2

private theorem twentyseven_ne_zero (h3 : (3 : K) ≠ 0) : (27 : K) ≠ 0 := by
  have h : (27 : K) = 3 * 3 * 3 := by ring
  rw [h]
  exact mul_ne_zero (mul_ne_zero h3 h3) h3

private theorem tschirnhaus_id (h3 : (3 : K) ≠ 0) (z0 a2 a4 a6 : K) :
    (-z0 + a2 / 3) ^ 3 + (a4 - a2 ^ 2 / 3) * (-z0 + a2 / 3) +
        (a6 - a2 * a4 / 3 + 2 * a2 ^ 3 / 27) =
      -z0 ^ 3 + a2 * z0 ^ 2 - a4 * z0 + a6 := by
  have h27 : (27 : K) ≠ 0 := twentyseven_ne_zero h3
  have h3inv : (3 : K) * (3 : K)⁻¹ = 1 := mul_inv_cancel₀ h3
  have h27inv : (27 : K) * (27 : K)⁻¹ = 1 := mul_inv_cancel₀ h27
  apply mul_left_cancel₀ h27
  calc
    27 * ((-z0 + a2 / 3) ^ 3 + (a4 - a2 ^ 2 / 3) * (-z0 + a2 / 3) +
        (a6 - a2 * a4 / 3 + 2 * a2 ^ 3 / 27))
        = 27 * (-z0 + a2 * (3 : K)⁻¹) ^ 3 +
          27 * (a4 - a2 ^ 2 * (3 : K)⁻¹) * (-z0 + a2 * (3 : K)⁻¹) +
          27 * (a6 - a2 * a4 * (3 : K)⁻¹) +
          (27 * (27 : K)⁻¹) * (2 * a2 ^ 3) := by
          simp only [div_eq_mul_inv]; ring
    _ = -27 * z0 ^ 3 + 27 * (3 * (3 : K)⁻¹) * a2 * z0 ^ 2 -
          9 * (3 * (3 : K)⁻¹) ^ 2 * a2 ^ 2 * z0 + (3 * (3 : K)⁻¹) ^ 3 * a2 ^ 3 +
          (-27 * a4 * z0 + 9 * (3 * (3 : K)⁻¹) * a2 * a4 +
            9 * (3 * (3 : K)⁻¹) * a2 ^ 2 * z0 - 3 * (3 * (3 : K)⁻¹) ^ 2 * a2 ^ 3) +
          (27 * a6 - 9 * (3 * (3 : K)⁻¹) * a2 * a4) +
          (27 * (27 : K)⁻¹) * (2 * a2 ^ 3) := by ring
    _ = 27 * (-z0 ^ 3 + a2 * z0 ^ 2 - a4 * z0 + a6) := by
          rw [h3inv, h27inv]; ring

private theorem weierstrass_poly_id (p0 p1 p2 r0 r1 r2 r3 s t x0 : K) :
    let Z := p0 * x0 + r0 * s
    let tW := -2 * r0 * x0 * t + p1 * (p0 * x0 - r0 * s) * t - p2 * r0 * t ^ 2 +
      p0 * (2 * Z * s + 2 * r1 * s * t + r2 * t ^ 2)
    let a2_4 := p1 ^ 2 - 4 * p0 * p2 - 4 * r1
    let a4_2 := 2 * p0 ^ 2 * r3 - p0 * p1 * r2 + 2 * p0 * p2 * r1 - p1 * p2 * r0 + 2 * r0 * r2
    let a6_4 := p0 ^ 2 * r2 ^ 2 - 4 * p0 ^ 2 * r1 * r3 + 4 * p0 * p1 * r0 * r3 -
      2 * p0 * p2 * r0 * r2 + p2 ^ 2 * r0 ^ 2 - 4 * r0 ^ 2 * r3
    let c := t * x0 ^ 2 + (p0 * s ^ 2 + p1 * s * t + p2 * t ^ 2) * x0 +
      (r0 * s ^ 3 + r1 * s ^ 2 * t + r2 * s * t ^ 2 + r3 * t ^ 3)
    tW ^ 2 - t * (-4 * Z ^ 3 + a2_4 * t * Z ^ 2 - 2 * a4_2 * t ^ 2 * Z + a6_4 * t ^ 3) =
      4 * (p0 ^ 3 * x0 + p0 ^ 2 * r0 * s + p0 ^ 2 * r1 * t - p0 * p1 * r0 * t + r0 ^ 2 * t) * c := by
  dsimp only
  ring

private theorem weierstrass_eq (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (D : ConicDelPezzoData K)
    (s t x0 x y : K) (ht : t ≠ 0) (hc : conicEq D s t x0 x y = 0) :
    wSec D s t x0 x y ^ 2 =
      zSec D s t x0 x y ^ 3 + gPoly D x y * zSec D s t x0 x y + hPoly D x y := by
  unfold zSec gPoly hPoly
  rw [tschirnhaus_id h3]
  unfold wSec
  set p0 := P0 D x y
  set p1 := P1 D x y
  set p2 := P2 D x y
  set r0 := R0 D x y
  set r1 := R1 D x y
  set r2 := R2 D x y
  set r3 := R3 D x y
  set z0 := z0Sec D s t x0 x y
  have hz : z0 * t = p0 * x0 + r0 * s := by
    change (p0 * x0 + r0 * s) / t * t = p0 * x0 + r0 * s
    exact div_mul_cancel₀ _ ht
  have htW : t * wNum D s t x0 x y z0 =
      -2 * r0 * x0 * t + p1 * (p0 * x0 - r0 * s) * t - p2 * r0 * t ^ 2 +
        p0 * (2 * (p0 * x0 + r0 * s) * s + 2 * r1 * s * t + r2 * t ^ 2) := by
    change t * (-2 * r0 * x0 + p1 * (p0 * x0 - r0 * s) - p2 * r0 * t +
      p0 * (2 * (z0 + r1) * s + r2 * t)) = _
    calc
      t * (-2 * r0 * x0 + p1 * (p0 * x0 - r0 * s) - p2 * r0 * t +
            p0 * (2 * (z0 + r1) * s + r2 * t))
          = -2 * r0 * x0 * t + p1 * (p0 * x0 - r0 * s) * t - p2 * r0 * t ^ 2 +
            p0 * (2 * (z0 * t) * s + 2 * r1 * s * t + r2 * t ^ 2) := by ring
      _ = _ := by rw [hz]
  have hid := weierstrass_poly_id p0 p1 p2 r0 r1 r2 r3 s t x0
  dsimp only at hid
  have hc' : t * x0 ^ 2 + (p0 * s ^ 2 + p1 * s * t + p2 * t ^ 2) * x0 +
      (r0 * s ^ 3 + r1 * s ^ 2 * t + r2 * s * t ^ 2 + r3 * t ^ 3) = 0 := hc
  rw [hc', mul_zero, ← htW] at hid
  have h4 : (4 : K) ≠ 0 := four_ne_zero h2
  have ht4 : (4 * t ^ 4 : K) ≠ 0 := mul_ne_zero h4 (pow_ne_zero 4 ht)
  have h2t : (2 * t : K) ≠ 0 := mul_ne_zero h2 ht
  have h2inv : (2 : K) * (2 : K)⁻¹ = 1 := mul_inv_cancel₀ h2
  have h4inv : (4 : K) * (4 : K)⁻¹ = 1 := mul_inv_cancel₀ h4
  change (wNum D s t x0 x y z0 / (2 * t)) ^ 2 =
    -z0 ^ 3 +
      ((p1 ^ 2 - 4 * p0 * p2 - 4 * r1) / 4) * z0 ^ 2 -
      ((2 * p0 ^ 2 * r3 - p0 * p1 * r2 + 2 * p0 * p2 * r1 - p1 * p2 * r0 + 2 * r0 * r2) / 2) * z0 +
      (p0 ^ 2 * r2 ^ 2 - 4 * p0 ^ 2 * r1 * r3 + 4 * p0 * p1 * r0 * r3 -
        2 * p0 * p2 * r0 * r2 + p2 ^ 2 * r0 ^ 2 - 4 * r0 ^ 2 * r3) / 4
  have hnum : (t * wNum D s t x0 x y z0) ^ 2 -
      t * (-4 * (z0 * t) ^ 3 +
        (p1 ^ 2 - 4 * p0 * p2 - 4 * r1) * t * (z0 * t) ^ 2 -
        2 * (2 * p0 ^ 2 * r3 - p0 * p1 * r2 + 2 * p0 * p2 * r1 - p1 * p2 * r0 + 2 * r0 * r2) *
          t ^ 2 * (z0 * t) +
        (p0 ^ 2 * r2 ^ 2 - 4 * p0 ^ 2 * r1 * r3 + 4 * p0 * p1 * r0 * r3 -
          2 * p0 * p2 * r0 * r2 + p2 ^ 2 * r0 ^ 2 - 4 * r0 ^ 2 * r3) * t ^ 3) = 0 := by
    rw [hz]; exact hid
  have hwsq : 4 * t ^ 4 * (wNum D s t x0 x y z0 / (2 * t)) ^ 2 =
      (t * wNum D s t x0 x y z0) ^ 2 := by
    calc
      4 * t ^ 4 * (wNum D s t x0 x y z0 / (2 * t)) ^ 2
          = t ^ 2 * (2 * t * (wNum D s t x0 x y z0 / (2 * t))) ^ 2 := by ring
      _ = t ^ 2 * (wNum D s t x0 x y z0) ^ 2 := by rw [mul_div_cancel₀ _ h2t]
      _ = (t * wNum D s t x0 x y z0) ^ 2 := by ring
  apply eq_of_sub_eq_zero
  apply mul_left_cancel₀ ht4
  rw [mul_zero]
  calc
    4 * t ^ 4 * ((wNum D s t x0 x y z0 / (2 * t)) ^ 2 -
      (-z0 ^ 3 +
        ((p1 ^ 2 - 4 * p0 * p2 - 4 * r1) / 4) * z0 ^ 2 -
        ((2 * p0 ^ 2 * r3 - p0 * p1 * r2 + 2 * p0 * p2 * r1 - p1 * p2 * r0 + 2 * r0 * r2) / 2) *
          z0 +
        (p0 ^ 2 * r2 ^ 2 - 4 * p0 ^ 2 * r1 * r3 + 4 * p0 * p1 * r0 * r3 -
          2 * p0 * p2 * r0 * r2 + p2 ^ 2 * r0 ^ 2 - 4 * r0 ^ 2 * r3) / 4))
        = 4 * t ^ 4 * (wNum D s t x0 x y z0 / (2 * t)) ^ 2 -
          t * (-4 * (z0 * t) ^ 3 +
            (4 * (4 : K)⁻¹) * ((p1 ^ 2 - 4 * p0 * p2 - 4 * r1) * t * (z0 * t) ^ 2) -
            (2 * (2 : K)⁻¹) * (2 * (2 * p0 ^ 2 * r3 - p0 * p1 * r2 + 2 * p0 * p2 * r1 -
              p1 * p2 * r0 + 2 * r0 * r2) * t ^ 2 * (z0 * t)) +
            (4 * (4 : K)⁻¹) * ((p0 ^ 2 * r2 ^ 2 - 4 * p0 ^ 2 * r1 * r3 + 4 * p0 * p1 * r0 * r3 -
              2 * p0 * p2 * r0 * r2 + p2 ^ 2 * r0 ^ 2 - 4 * r0 ^ 2 * r3) * t ^ 3)) := by
          simp only [div_eq_mul_inv]; ring
    _ = (t * wNum D s t x0 x y z0) ^ 2 -
          t * (-4 * (z0 * t) ^ 3 +
            (p1 ^ 2 - 4 * p0 * p2 - 4 * r1) * t * (z0 * t) ^ 2 -
            2 * (2 * p0 ^ 2 * r3 - p0 * p1 * r2 + 2 * p0 * p2 * r1 - p1 * p2 * r0 + 2 * r0 * r2) *
              t ^ 2 * (z0 * t) +
            (p0 ^ 2 * r2 ^ 2 - 4 * p0 ^ 2 * r1 * r3 + 4 * p0 * p1 * r0 * r3 -
              2 * p0 * p2 * r0 * r2 + p2 ^ 2 * r0 ^ 2 - 4 * r0 ^ 2 * r3) * t ^ 3) := by
          rw [hwsq, h2inv, h4inv]; ring
    _ = 0 := hnum

private theorem inv_conic_poly_id (p0 p1 p2 r0 r1 r2 r3 z0 w0 : K) :
    let α := r0 ^ 2 - p0 * p1 * r0 + p0 ^ 2 * (z0 + r1)
    let β := -2 * r0 * z0 + p0 * p1 * z0 - p0 * p2 * r0 + p0 ^ 2 * r2
    let si := p0 * w0 - β
    let ti := 2 * α
    let x0i := p0 * r0 * r2 + 2 * p0 * r1 * z0 + 2 * p0 * z0 ^ 2 -
      p1 * r0 * z0 - p2 * r0 ^ 2 - r0 * w0
    let a2_4 := p1 ^ 2 - 4 * p0 * p2 - 4 * r1
    let a4_2 := 2 * p0 ^ 2 * r3 - p0 * p1 * r2 + 2 * p0 * p2 * r1 - p1 * p2 * r0 + 2 * r0 * r2
    let a6_4 := p0 ^ 2 * r2 ^ 2 - 4 * p0 ^ 2 * r1 * r3 + 4 * p0 * p1 * r0 * r3 -
      2 * p0 * p2 * r0 * r2 + p2 ^ 2 * r0 ^ 2 - 4 * r0 ^ 2 * r3
    ti * x0i ^ 2 + (p0 * si ^ 2 + p1 * si * ti + p2 * ti ^ 2) * x0i +
        (r0 * si ^ 3 + r1 * si ^ 2 * ti + r2 * si * ti ^ 2 + r3 * ti ^ 3) =
      2 * α ^ 2 * (w0 ^ 2 - (-4 * z0 ^ 3 + a2_4 * z0 ^ 2 - 2 * a4_2 * z0 + a6_4)) := by
  dsimp only
  ring

private theorem inv_z0_poly_id (p0 p1 p2 r0 r1 r2 z0 w0 : K) :
    let α := r0 ^ 2 - p0 * p1 * r0 + p0 ^ 2 * (z0 + r1)
    let β := -2 * r0 * z0 + p0 * p1 * z0 - p0 * p2 * r0 + p0 ^ 2 * r2
    let si := p0 * w0 - β
    let ti := 2 * α
    let x0i := p0 * r0 * r2 + 2 * p0 * r1 * z0 + 2 * p0 * z0 ^ 2 -
      p1 * r0 * z0 - p2 * r0 ^ 2 - r0 * w0
    p0 * x0i + r0 * si = z0 * ti := by
  dsimp only
  ring

private theorem inv_w_poly_id (p0 p1 p2 r0 r1 r2 z0 w0 : K) :
    let α := r0 ^ 2 - p0 * p1 * r0 + p0 ^ 2 * (z0 + r1)
    let β := -2 * r0 * z0 + p0 * p1 * z0 - p0 * p2 * r0 + p0 ^ 2 * r2
    let si := p0 * w0 - β
    let ti := 2 * α
    let x0i := p0 * r0 * r2 + 2 * p0 * r1 * z0 + 2 * p0 * z0 ^ 2 -
      p1 * r0 * z0 - p2 * r0 ^ 2 - r0 * w0
    (-2 * r0 * x0i) + p1 * (p0 * x0i - r0 * si) - p2 * r0 * ti +
        p0 * (2 * (z0 + r1) * si + r2 * ti) =
      ti * w0 := by
  dsimp only
  ring

private theorem inv_map_props (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (D : ConicDelPezzoData K)
    (x y z w : K) (hw : w ^ 2 = z ^ 3 + gPoly D x y * z + hPoly D x y) :
    let p := invMap D x y z w
    conicEq D p.1 p.2.1 p.2.2 x y = 0 ∧
    (p.2.1 ≠ 0 →
      zSec D p.1 p.2.1 p.2.2 x y = z ∧
      wSec D p.1 p.2.1 p.2.2 x y = w) := by
  set p0 := P0 D x y
  set p1 := P1 D x y
  set p2 := P2 D x y
  set r0 := R0 D x y
  set r1 := R1 D x y
  set r2 := R2 D x y
  set r3 := R3 D x y
  set z0 := -z + a2Poly D x y / 3
  set w0 := 2 * w
  have hz_eq : z = -z0 + a2Poly D x y / 3 := by
    change z = -(-z + a2Poly D x y / 3) + a2Poly D x y / 3
    ring
  have hw0 : w0 ^ 2 = -4 * z0 ^ 3 +
      (p1 ^ 2 - 4 * p0 * p2 - 4 * r1) * z0 ^ 2 -
      2 * (2 * p0 ^ 2 * r3 - p0 * p1 * r2 + 2 * p0 * p2 * r1 - p1 * p2 * r0 + 2 * r0 * r2) * z0 +
      (p0 ^ 2 * r2 ^ 2 - 4 * p0 ^ 2 * r1 * r3 + 4 * p0 * p1 * r0 * r3 -
        2 * p0 * p2 * r0 * r2 + p2 ^ 2 * r0 ^ 2 - 4 * r0 ^ 2 * r3) := by
    have h4 : (4 : K) ≠ 0 := four_ne_zero h2
    have h2inv : (2 : K) * (2 : K)⁻¹ = 1 := mul_inv_cancel₀ h2
    have h4inv : (4 : K) * (4 : K)⁻¹ = 1 := mul_inv_cancel₀ h4
    have hw' : w ^ 2 = -z0 ^ 3 + a2Poly D x y * z0 ^ 2 - a4Poly D x y * z0 + a6Poly D x y := by
      rw [hw, hz_eq]
      unfold gPoly hPoly
      exact tschirnhaus_id h3 z0 (a2Poly D x y) (a4Poly D x y) (a6Poly D x y)
    have hmul : w0 ^ 2 = 4 * w ^ 2 := by
      change (2 * w) ^ 2 = 4 * w ^ 2; ring
    rw [hmul, hw']
    change 4 * (-z0 ^ 3 +
      ((p1 ^ 2 - 4 * p0 * p2 - 4 * r1) / 4) * z0 ^ 2 -
      ((2 * p0 ^ 2 * r3 - p0 * p1 * r2 + 2 * p0 * p2 * r1 - p1 * p2 * r0 + 2 * r0 * r2) / 2) * z0 +
      (p0 ^ 2 * r2 ^ 2 - 4 * p0 ^ 2 * r1 * r3 + 4 * p0 * p1 * r0 * r3 -
        2 * p0 * p2 * r0 * r2 + p2 ^ 2 * r0 ^ 2 - 4 * r0 ^ 2 * r3) / 4) = _
    calc
      4 * (-z0 ^ 3 +
          ((p1 ^ 2 - 4 * p0 * p2 - 4 * r1) / 4) * z0 ^ 2 -
          ((2 * p0 ^ 2 * r3 - p0 * p1 * r2 + 2 * p0 * p2 * r1 - p1 * p2 * r0 + 2 * r0 * r2) / 2) *
            z0 +
          (p0 ^ 2 * r2 ^ 2 - 4 * p0 ^ 2 * r1 * r3 + 4 * p0 * p1 * r0 * r3 -
            2 * p0 * p2 * r0 * r2 + p2 ^ 2 * r0 ^ 2 - 4 * r0 ^ 2 * r3) / 4)
          = -4 * z0 ^ 3 +
            (4 * (4 : K)⁻¹) * ((p1 ^ 2 - 4 * p0 * p2 - 4 * r1) * z0 ^ 2) -
            (2 * (2 : K)⁻¹) * (2 * (2 * p0 ^ 2 * r3 - p0 * p1 * r2 + 2 * p0 * p2 * r1 -
              p1 * p2 * r0 + 2 * r0 * r2) * z0) +
            (4 * (4 : K)⁻¹) * (p0 ^ 2 * r2 ^ 2 - 4 * p0 ^ 2 * r1 * r3 + 4 * p0 * p1 * r0 * r3 -
              2 * p0 * p2 * r0 * r2 + p2 ^ 2 * r0 ^ 2 - 4 * r0 ^ 2 * r3) := by
            simp only [div_eq_mul_inv]; ring
      _ = _ := by rw [h2inv, h4inv]; ring
  dsimp only [invMap]
  constructor
  · have hid := inv_conic_poly_id p0 p1 p2 r0 r1 r2 r3 z0 w0
    dsimp only at hid
    have hconic_eq : conicEq D (p0 * w0 - betaCoeff D x y z0) (2 * alphaCoeff D x y z0)
        (p0 * r0 * r2 + 2 * p0 * r1 * z0 + 2 * p0 * z0 ^ 2 -
          p1 * r0 * z0 - p2 * r0 ^ 2 - r0 * w0) x y =
        2 * (r0 ^ 2 - p0 * p1 * r0 + p0 ^ 2 * (z0 + r1)) ^ 2 *
          (w0 ^ 2 - (-4 * z0 ^ 3 + (p1 ^ 2 - 4 * p0 * p2 - 4 * r1) * z0 ^ 2 -
            2 * (2 * p0 ^ 2 * r3 - p0 * p1 * r2 + 2 * p0 * p2 * r1 - p1 * p2 * r0 + 2 * r0 * r2) *
              z0 +
            (p0 ^ 2 * r2 ^ 2 - 4 * p0 ^ 2 * r1 * r3 + 4 * p0 * p1 * r0 * r3 -
              2 * p0 * p2 * r0 * r2 + p2 ^ 2 * r0 ^ 2 - 4 * r0 ^ 2 * r3))) := hid
    change conicEq D (p0 * w0 - betaCoeff D x y z0) (2 * alphaCoeff D x y z0)
        (p0 * r0 * r2 + 2 * p0 * r1 * z0 + 2 * p0 * z0 ^ 2 -
          p1 * r0 * z0 - p2 * r0 ^ 2 - r0 * w0) x y = 0
    rw [hconic_eq, hw0, sub_self, mul_zero]
  · intro hti
    have hz0_inv : z0Sec D (p0 * w0 - betaCoeff D x y z0) (2 * alphaCoeff D x y z0)
        (p0 * r0 * r2 + 2 * p0 * r1 * z0 + 2 * p0 * z0 ^ 2 -
          p1 * r0 * z0 - p2 * r0 ^ 2 - r0 * w0) x y = z0 := by
      unfold z0Sec
      have hnum : p0 * (p0 * r0 * r2 + 2 * p0 * r1 * z0 + 2 * p0 * z0 ^ 2 -
          p1 * r0 * z0 - p2 * r0 ^ 2 - r0 * w0) +
          r0 * (p0 * w0 - betaCoeff D x y z0) = z0 * (2 * alphaCoeff D x y z0) :=
        inv_z0_poly_id p0 p1 p2 r0 r1 r2 z0 w0
      change (p0 * _ + r0 * _) / (2 * alphaCoeff D x y z0) = z0
      rw [hnum, mul_div_cancel_right₀ z0 hti]
    constructor
    · unfold zSec
      rw [hz0_inv, ← hz_eq]
    · unfold wSec
      rw [hz0_inv]
      have hwnum : wNum D (p0 * w0 - betaCoeff D x y z0) (2 * alphaCoeff D x y z0)
          (p0 * r0 * r2 + 2 * p0 * r1 * z0 + 2 * p0 * z0 ^ 2 -
            p1 * r0 * z0 - p2 * r0 ^ 2 - r0 * w0) x y z0 =
          (2 * alphaCoeff D x y z0) * w0 :=
        inv_w_poly_id p0 p1 p2 r0 r1 r2 z0 w0
      rw [hwnum]
      have h2ti : (2 * (2 * alphaCoeff D x y z0) : K) ≠ 0 := mul_ne_zero h2 hti
      apply mul_left_cancel₀ h2ti
      change 2 * (2 * alphaCoeff D x y z0) *
          ((2 * alphaCoeff D x y z0) * (2 * w) / (2 * (2 * alphaCoeff D x y z0))) =
        2 * (2 * alphaCoeff D x y z0) * w
      rw [mul_div_cancel₀ _ h2ti]
      ring

private theorem bertini_z0_poly_id (p0 p1 p2 r0 r1 r2 s t x0 : K) :
    let Z := p0 * x0 + r0 * s
    let tα := t * r0 ^ 2 - t * p0 * p1 * r0 + p0 ^ 2 * (Z + t * r1)
    let tβ := -2 * r0 * Z + p0 * p1 * Z - t * p0 * p2 * r0 + t * p0 ^ 2 * r2
    let tW := -2 * r0 * x0 * t + p1 * (p0 * x0 - r0 * s) * t - p2 * r0 * t ^ 2 +
      p0 * (2 * Z * s + 2 * r1 * s * t + r2 * t ^ 2)
    let ts' := -tα * s - tβ * t
    let tx0' := tα * x0 + r0 * tW
    p0 * tx0' + r0 * ts' = Z * tα := by
  dsimp only
  ring

private theorem bertini_w_poly_id (p0 p1 p2 r0 r1 r2 s t x0 : K) :
    let Z := p0 * x0 + r0 * s
    let tα := t * r0 ^ 2 - t * p0 * p1 * r0 + p0 ^ 2 * (Z + t * r1)
    let tβ := -2 * r0 * Z + p0 * p1 * Z - t * p0 * p2 * r0 + t * p0 ^ 2 * r2
    let tW := -2 * r0 * x0 * t + p1 * (p0 * x0 - r0 * s) * t - p2 * r0 * t ^ 2 +
      p0 * (2 * Z * s + 2 * r1 * s * t + r2 * t ^ 2)
    let ts' := -tα * s - tβ * t
    let tt' := tα * t
    let tx0' := tα * x0 + r0 * tW
    (-2 * r0 * tx0' * t) + p1 * (p0 * tx0' - r0 * ts') * t - p2 * r0 * tt' * t +
        p0 * (2 * Z * ts' + 2 * r1 * ts' * t + r2 * tt' * t) =
      -tα * tW := by
  dsimp only
  ring

private theorem bertini_conic_poly_id (p0 p1 p2 r0 r1 r2 r3 s t x0 : K) :
    let Z := p0 * x0 + r0 * s
    let tα := t * r0 ^ 2 - t * p0 * p1 * r0 + p0 ^ 2 * (Z + t * r1)
    let tβ := -2 * r0 * Z + p0 * p1 * Z - t * p0 * p2 * r0 + t * p0 ^ 2 * r2
    let tW := -2 * r0 * x0 * t + p1 * (p0 * x0 - r0 * s) * t - p2 * r0 * t ^ 2 +
      p0 * (2 * Z * s + 2 * r1 * s * t + r2 * t ^ 2)
    let ts' := -tα * s - tβ * t
    let tt' := tα * t
    let tx0' := tα * x0 + r0 * tW
    let c := t * x0 ^ 2 + (p0 * s ^ 2 + p1 * s * t + p2 * t ^ 2) * x0 +
      (r0 * s ^ 3 + r1 * s ^ 2 * t + r2 * s * t ^ 2 + r3 * t ^ 3)
    tt' * tx0' ^ 2 + (p0 * ts' ^ 2 + p1 * ts' * tt' + p2 * tt' ^ 2) * tx0' +
        (r0 * ts' ^ 3 + r1 * ts' ^ 2 * tt' + r2 * ts' * tt' ^ 2 + r3 * tt' ^ 3) =
      tα ^ 3 * c := by
  dsimp only
  ring

private theorem bertini_props (h2 : (2 : K) ≠ 0) (D : ConicDelPezzoData K)
    (s t x0 x y : K) (ht : t ≠ 0) (hc : conicEq D s t x0 x y = 0) :
    let α := alphaCoeff D x y (z0Sec D s t x0 x y)
    α ≠ 0 →
    let p := bertiniMap D s t x0 x y
    let pp := bertiniMap D p.1 p.2.1 p.2.2 x y
    conicEq D p.1 p.2.1 p.2.2 x y = 0 ∧
    zSec D p.1 p.2.1 p.2.2 x y = zSec D s t x0 x y ∧
    wSec D p.1 p.2.1 p.2.2 x y = -wSec D s t x0 x y ∧
    pp = (α ^ 2 * s, α ^ 2 * t, α ^ 2 * x0) := by
  dsimp only
  intro hα
  set p0 := P0 D x y
  set p1 := P1 D x y
  set p2 := P2 D x y
  set r0 := R0 D x y
  set r1 := R1 D x y
  set r2 := R2 D x y
  set r3 := R3 D x y
  set z0 := z0Sec D s t x0 x y
  set α := alphaCoeff D x y z0
  set β := betaCoeff D x y z0
  set W := wNum D s t x0 x y z0
  set s' := -α * s - β * t
  set t' := α * t
  set x0' := α * x0 + r0 * W
  have hz : z0 * t = p0 * x0 + r0 * s := by
    change (p0 * x0 + r0 * s) / t * t = p0 * x0 + r0 * s
    exact div_mul_cancel₀ _ ht
  have htα : t * α = t * r0 ^ 2 - t * p0 * p1 * r0 + p0 ^ 2 * (p0 * x0 + r0 * s + t * r1) := by
    change t * (r0 ^ 2 - p0 * p1 * r0 + p0 ^ 2 * (z0 + r1)) = _
    calc
      t * (r0 ^ 2 - p0 * p1 * r0 + p0 ^ 2 * (z0 + r1))
          = t * r0 ^ 2 - t * p0 * p1 * r0 + p0 ^ 2 * (z0 * t + t * r1) := by ring
      _ = _ := by rw [hz]
  have htβ : t * β = -2 * r0 * (p0 * x0 + r0 * s) + p0 * p1 * (p0 * x0 + r0 * s) -
      t * p0 * p2 * r0 + t * p0 ^ 2 * r2 := by
    change t * (-2 * r0 * z0 + p0 * p1 * z0 - p0 * p2 * r0 + p0 ^ 2 * r2) = _
    calc
      t * (-2 * r0 * z0 + p0 * p1 * z0 - p0 * p2 * r0 + p0 ^ 2 * r2)
          = -2 * r0 * (z0 * t) + p0 * p1 * (z0 * t) - t * p0 * p2 * r0 + t * p0 ^ 2 * r2 := by ring
      _ = _ := by rw [hz]
  have htW : t * W = -2 * r0 * x0 * t + p1 * (p0 * x0 - r0 * s) * t - p2 * r0 * t ^ 2 +
      p0 * (2 * (p0 * x0 + r0 * s) * s + 2 * r1 * s * t + r2 * t ^ 2) := by
    change t * (-2 * r0 * x0 + p1 * (p0 * x0 - r0 * s) - p2 * r0 * t +
      p0 * (2 * (z0 + r1) * s + r2 * t)) = _
    calc
      t * (-2 * r0 * x0 + p1 * (p0 * x0 - r0 * s) - p2 * r0 * t +
            p0 * (2 * (z0 + r1) * s + r2 * t))
          = -2 * r0 * x0 * t + p1 * (p0 * x0 - r0 * s) * t - p2 * r0 * t ^ 2 +
            p0 * (2 * (z0 * t) * s + 2 * r1 * s * t + r2 * t ^ 2) := by ring
      _ = _ := by rw [hz]
  have hts' : t * s' = -(t * α) * s - (t * β) * t := by
    change t * (-α * s - β * t) = _; ring
  have htt' : t * t' = (t * α) * t := by
    change t * (α * t) = _; ring
  have htx0' : t * x0' = (t * α) * x0 + r0 * (t * W) := by
    change t * (α * x0 + r0 * W) = _; ring
  have hconic' : conicEq D s' t' x0' x y = 0 := by
    have ht3 : t ^ 3 ≠ 0 := pow_ne_zero 3 ht
    apply mul_left_cancel₀ ht3
    rw [mul_zero]
    have hscale : t ^ 3 * conicEq D s' t' x0' x y =
        (t * t') * (t * x0') ^ 2 +
          (p0 * (t * s') ^ 2 + p1 * (t * s') * (t * t') + p2 * (t * t') ^ 2) * (t * x0') +
          (r0 * (t * s') ^ 3 + r1 * (t * s') ^ 2 * (t * t') +
            r2 * (t * s') * (t * t') ^ 2 + r3 * (t * t') ^ 3) := by
      change t ^ 3 * (t' * x0' ^ 2 + (p0 * s' ^ 2 + p1 * s' * t' + p2 * t' ^ 2) * x0' +
        (r0 * s' ^ 3 + r1 * s' ^ 2 * t' + r2 * s' * t' ^ 2 + r3 * t' ^ 3)) = _
      ring
    rw [hscale, hts', htt', htx0', htα, htβ, htW]
    have hid := bertini_conic_poly_id p0 p1 p2 r0 r1 r2 r3 s t x0
    dsimp only at hid
    rw [hid]
    have hc' : t * x0 ^ 2 + (p0 * s ^ 2 + p1 * s * t + p2 * t ^ 2) * x0 +
        (r0 * s ^ 3 + r1 * s ^ 2 * t + r2 * s * t ^ 2 + r3 * t ^ 3) = 0 := hc
    rw [hc', mul_zero]
  have hz0' : z0Sec D s' t' x0' x y = z0 := by
    have ht' : t' ≠ 0 := mul_ne_zero hα ht
    unfold z0Sec
    change (p0 * x0' + r0 * s') / t' = z0
    have hnum : p0 * x0' + r0 * s' = z0 * t' := by
      apply mul_left_cancel₀ ht
      have hl : t * (p0 * x0' + r0 * s') = p0 * (t * x0') + r0 * (t * s') := by ring
      have hr : t * (z0 * t') = (z0 * t) * (t * α) := by
        change t * (z0 * (α * t)) = _; ring
      rw [hl, hr, hz, hts', htx0', htα, htβ, htW]
      exact bertini_z0_poly_id p0 p1 p2 r0 r1 r2 s t x0
    rw [hnum, mul_div_cancel_right₀ z0 ht']
  have hW' : wNum D s' t' x0' x y z0 = -α * W := by
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
    apply mul_left_cancel₀ ht2
    have hl : t ^ 2 * wNum D s' t' x0' x y z0 =
        -2 * r0 * (t * x0') * t + p1 * (p0 * (t * x0') - r0 * (t * s')) * t -
          p2 * r0 * (t * t') * t +
          p0 * (2 * (z0 * t) * (t * s') + 2 * r1 * (t * s') * t + r2 * (t * t') * t) := by
      change t ^ 2 * (-2 * r0 * x0' + p1 * (p0 * x0' - r0 * s') - p2 * r0 * t' +
        p0 * (2 * (z0 + r1) * s' + r2 * t')) = _
      ring
    have hr : t ^ 2 * (-α * W) = -(t * α) * (t * W) := by ring
    rw [hl, hr, hz, hts', htt', htx0', htα, htβ, htW]
    exact bertini_w_poly_id p0 p1 p2 r0 r1 r2 s t x0
  refine ⟨hconic', ?_, ?_, ?_⟩
  · unfold zSec
    change -z0Sec D s' t' x0' x y + a2Poly D x y / 3 = -z0 + a2Poly D x y / 3
    rw [hz0']
  · unfold wSec
    change wNum D s' t' x0' x y (z0Sec D s' t' x0' x y) / (2 * t') = -(W / (2 * t))
    rw [hz0', hW']
    have h2t : (2 * t : K) ≠ 0 := mul_ne_zero h2 ht
    have h2at : (2 * (α * t) : K) ≠ 0 := mul_ne_zero h2 (mul_ne_zero hα ht)
    apply mul_left_cancel₀ h2at
    change 2 * (α * t) * (-α * W / (2 * (α * t))) = 2 * (α * t) * -(W / (2 * t))
    rw [mul_div_cancel₀ _ h2at]
    calc
      -α * W = -α * (2 * t * (W / (2 * t))) := by rw [mul_div_cancel₀ _ h2t]
      _ = 2 * (α * t) * -(W / (2 * t)) := by ring
  · dsimp only [bertiniMap]
    change (-alphaCoeff D x y (z0Sec D s' t' x0' x y) * s' -
        betaCoeff D x y (z0Sec D s' t' x0' x y) * t',
      alphaCoeff D x y (z0Sec D s' t' x0' x y) * t',
      alphaCoeff D x y (z0Sec D s' t' x0' x y) * x0' +
        r0 * wNum D s' t' x0' x y (z0Sec D s' t' x0' x y)) =
      (α ^ 2 * s, α ^ 2 * t, α ^ 2 * x0)
    rw [hz0', hW']
    change (-α * s' - β * t', α * t', α * x0' + r0 * (-α * W)) = _
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change -α * (-α * s - β * t) - β * (α * t) = α ^ 2 * s; ring
    · change α * (α * t) = α ^ 2 * t; ring
    · change α * (α * x0 + r0 * W) + r0 * (-α * W) = α ^ 2 * x0; ring

end AlgebraicIdentities

end OMA.S_mo_457256.Proof

theorem OMA.solution : type_of% @OMA.S_mo_457256.main := by
  intro K _ h2 h3 D
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro s t x0 x y lam mu hlam
    exact OMA.S_mo_457256.Proof.conicEq_hom D s t x0 x y lam mu hlam
  · intro s t x0 hx0
    exact OMA.S_mo_457256.Proof.conicEq_basePoint D s t x0 hx0
  · intro s t x0 x y lam mu hlam ht
    exact ⟨OMA.S_mo_457256.Proof.zSec_hom D s t x0 x y lam mu hlam ht,
           OMA.S_mo_457256.Proof.wSec_hom D h2 s t x0 x y lam mu hlam ht⟩
  · intro x y c
    exact ⟨OMA.S_mo_457256.Proof.gPoly_hom D x y c,
           OMA.S_mo_457256.Proof.hPoly_hom D x y c⟩
  · intro s t x0 x y ht hc
    exact OMA.S_mo_457256.Proof.weierstrass_eq h2 h3 D s t x0 x y ht hc
  · intro x y z w hw
    exact OMA.S_mo_457256.Proof.inv_map_props h2 h3 D x y z w hw
  · intro s t x0 x y ht hc
    exact OMA.S_mo_457256.Proof.bertini_props h2 D s t x0 x y ht hc
