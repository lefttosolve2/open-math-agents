import OMAStatements.S_mo_457256
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_457256

namespace OMA.P_mo_457256

variable {K : Type*} [Field K] (D : ConicDelPezzoData K) (x y : K)

def fiber (s t u v : K) : K :=
  u ^ 2 + (P1 D x y * s + P2 D x y * t) * u +
    (v + R1 D x y) * s ^ 2 + R2 D x y * s * t + R3 D x y * t ^ 2

def cubic (v : K) : K := -v ^ 3 + a2Poly D x y * v ^ 2 - a4Poly D x y * v + a6Poly D x y

theorem shift (h3 : (3 : K) ≠ 0) (v : K) :
    let z := -v + a2Poly D x y / 3
    z ^ 3 + gPoly D x y * z + hPoly D x y = cubic D x y v := by
  have h27 : (27 : K) ≠ 0 := by rw [show (27 : K) = 3 ^ 3 by ring]; exact pow_ne_zero _ h3
  dsimp [gPoly, hPoly, cubic]
  field_simp [h3, h27]
  ring

theorem scale (k : K) :
    P0 D (k*x) (k*y) = k * P0 D x y ∧
    P1 D (k*x) (k*y) = k * P1 D x y ∧
    P2 D (k*x) (k*y) = k * P2 D x y ∧
    R0 D (k*x) (k*y) = k^2 * R0 D x y ∧
    R1 D (k*x) (k*y) = k^2 * R1 D x y ∧
    R2 D (k*x) (k*y) = k^2 * R2 D x y ∧
    R3 D (k*x) (k*y) = k^2 * R3 D x y := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [P0, P1, P2, R0, R1, R2, R3] <;> ring

theorem conic_fiber (s t u v : K) (hv : P0 D x y * u + R0 D x y * s = v * t) :
    conicEq D s t u x y = t * fiber D x y s t u v := by
  unfold conicEq fiber
  linear_combination s^2 * hv

theorem forward (h2 : (2 : K) ≠ 0) (s t u v : K)
    (hv : P0 D x y * u + R0 D x y * s = v * t)
    (hf : fiber D x y s t u v = 0) :
    wNum D s t u x y v ^ 2 = 4 * t ^ 2 * cubic D x y v := by
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 ^ 2 by ring]; exact pow_ne_zero _ h2
  have hi : wNum D s t u x y v ^ 2 - 4 * t ^ 2 * cubic D x y v =
      4 * alphaCoeff D x y v * fiber D x y s t u v +
        ((P1 D x y ^ 2 - 4 * R1 D x y - 4 * v) *
          (P0 D x y * u + R0 D x y * s + v * t) +
          t * (2 * R0 D x y * P1 D x y * P2 D x y - 4 * R0 D x y * R2 D x y -
            4 * R1 D x y * P0 D x y * P2 D x y + 2 * R2 D x y * P0 D x y * P1 D x y -
            4 * P0 D x y * P2 D x y * v)) *
        (P0 D x y * u + R0 D x y * s - v * t) := by
    unfold wNum cubic alphaCoeff fiber a2Poly a4Poly a6Poly
    field_simp [h2, h4]
    ring
  rw [hf, hv, sub_self, mul_zero, mul_zero, add_zero] at hi
  exact sub_eq_zero.mp hi

theorem inverse_ids (h2 : (2 : K) ≠ 0) (v m : K) :
    let s := P0 D x y * m - betaCoeff D x y v
    let t := 2 * alphaCoeff D x y v
    let u := P0 D x y * R0 D x y * R2 D x y + 2 * P0 D x y * R1 D x y * v +
      2 * P0 D x y * v ^ 2 - P1 D x y * R0 D x y * v - P2 D x y * R0 D x y ^ 2 - R0 D x y * m
    (P0 D x y * u + R0 D x y * s = v * t) ∧
      (wNum D s t u x y v = m * t) ∧
      fiber D x y s t u v = alphaCoeff D x y v * (m ^ 2 - 4 * cubic D x y v) := by
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 ^ 2 by ring]; exact pow_ne_zero _ h2
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · unfold alphaCoeff betaCoeff
    ring
  · unfold wNum alphaCoeff betaCoeff
    ring
  · unfold fiber alphaCoeff betaCoeff cubic a2Poly a4Poly a6Poly
    field_simp [h2, h4]
    ring

theorem reflection (s t u v : K) (hv : P0 D x y * u + R0 D x y * s = v * t) :
    let A := alphaCoeff D x y v
    let W := wNum D s t u x y v
    let s' := -A * s - betaCoeff D x y v * t
    let t' := A * t
    let u' := A * u + R0 D x y * W
    (P0 D x y * u' + R0 D x y * s' = v * t') ∧
      (wNum D s' t' u' x y v = -A * W) ∧
      fiber D x y s' t' u' v = A ^ 2 * fiber D x y s t u v := by
  have hs : -alphaCoeff D x y v * s - betaCoeff D x y v * t =
      alphaCoeff D x y v * s - P0 D x y * wNum D s t u x y v := by
    unfold alphaCoeff betaCoeff wNum
    linear_combination (P1 D x y * P0 D x y - 2 * R0 D x y) * hv
  dsimp only
  rw [hs]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination alphaCoeff D x y v * hv
  · unfold wNum alphaCoeff
    ring
  · unfold fiber wNum alphaCoeff
    ring

end OMA.P_mo_457256

open OMA.P_mo_457256

theorem OMA.solution : type_of% @OMA.S_mo_457256.main := by
  intro K _ h2 h3 D
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro s t u x y l m hl
    have hm : m = l * (l⁻¹ * m) := (mul_inv_cancel_left₀ hl m).symm
    generalize l⁻¹ * m = k at hm ⊢
    obtain ⟨p,q,r,a,b,c,d⟩ := scale D x y k
    rw [hm]
    simp only [conicEq, p,q,r,a,b,c,d]
    ring
  · intro s t u hu
    simp [conicEq, P0, P1, P2, R0, R1, R2, R3, hu]
  · intro s t u x y l m hl ht
    have hm : m = l * (l⁻¹ * m) := (mul_inv_cancel_left₀ hl m).symm
    generalize l⁻¹ * m = k at hm ⊢
    obtain ⟨p,q,r,a,b,c,d⟩ := scale D x y k
    rw [hm]
    have hz : z0Sec D (l*s) (l*t) (l*k*u) (k*x) (k*y) = k^2 * z0Sec D s t u x y := by
      simp only [z0Sec, p, a]
      field_simp [hl, ht]
    constructor
    · simp only [zSec, hz, a2Poly, p,q,r,b, div_eq_mul_inv]
      ring
    · simp only [wSec, hz, wNum, p,q,r,a,b,c]
      field_simp [hl, ht, h2]
  · intro x y k
    obtain ⟨p,q,r,a,b,c,d⟩ := scale D x y k
    constructor <;> simp only [gPoly, hPoly, a2Poly, a4Poly, a6Poly, p,q,r,a,b,c,d, div_eq_mul_inv] <;> ring
  · intro s t u x y ht hc
    let v := z0Sec D s t u x y
    have hv : P0 D x y * u + R0 D x y * s = v * t :=
      (div_eq_iff ht).mp (show (P0 D x y * u + R0 D x y * s) / t = v from rfl)
    have hf := (mul_eq_zero.mp ((conic_fiber D x y s t u v hv).symm.trans hc)).resolve_left ht
    change (wNum D s t u x y v / (2*t))^2 = _
    rw [show zSec D s t u x y = -v + a2Poly D x y / 3 by rfl, shift D x y h3 v]
    rw [div_pow, forward D x y h2 s t u v hv hf]
    field_simp [h2, ht] <;> ring
  · intro x y z w hw
    let v := -z + a2Poly D x y / 3
    let p := invMap D x y z w
    change conicEq D p.1 p.2.1 p.2.2 x y = 0 ∧ _
    have hz : -v + a2Poly D x y / 3 = z := by dsimp [v]; ring
    have hC := shift D x y h3 v
    dsimp only at hC
    rw [hz, ← hw] at hC
    obtain ⟨hv, hW, hf⟩ := inverse_ids D x y h2 v (2*w)
    change P0 D x y * p.2.2 + R0 D x y * p.1 = v * p.2.1 at hv
    change wNum D p.1 p.2.1 p.2.2 x y v = (2*w) * p.2.1 at hW
    change fiber D x y p.1 p.2.1 p.2.2 v = _ at hf
    constructor
    · rw [conic_fiber D x y _ _ _ v hv, hf, ← hC]
      ring
    · intro ht
      have hV : z0Sec D p.1 p.2.1 p.2.2 x y = v := (div_eq_iff ht).2 hv
      change zSec D p.1 p.2.1 p.2.2 x y = z ∧ wSec D p.1 p.2.1 p.2.2 x y = w
      refine ⟨by rw [zSec, hV, hz], ?_⟩
      rw [wSec, hV, hW]
      apply (div_eq_iff (mul_ne_zero h2 ht)).2
      ring
  · intro s t u x y ht hc
    let v := z0Sec D s t u x y
    let A := alphaCoeff D x y v
    let W := wNum D s t u x y v
    let p := bertiniMap D s t u x y
    dsimp only
    intro hA
    change A ≠ 0 at hA
    change conicEq D p.1 p.2.1 p.2.2 x y = 0 ∧
      zSec D p.1 p.2.1 p.2.2 x y = _ ∧ wSec D p.1 p.2.1 p.2.2 x y = _ ∧
      bertiniMap D p.1 p.2.1 p.2.2 x y = (A^2*s, A^2*t, A^2*u)
    have hv : P0 D x y * u + R0 D x y * s = v * t :=
      (div_eq_iff ht).mp (show (P0 D x y * u + R0 D x y * s) / t = v from rfl)
    obtain ⟨hv', hW, hf⟩ := reflection D x y s t u v hv
    change P0 D x y * p.2.2 + R0 D x y * p.1 = v * p.2.1 at hv'
    change wNum D p.1 p.2.1 p.2.2 x y v = -A * W at hW
    change fiber D x y p.1 p.2.1 p.2.2 v = A^2 * fiber D x y s t u v at hf
    have hpt : p.2.1 = A*t := rfl
    have hvp : z0Sec D p.1 p.2.1 p.2.2 x y = v := (div_eq_iff (by rw [hpt]; exact mul_ne_zero hA ht)).2 hv'
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [conic_fiber D x y _ _ _ v hv', hf, hpt]
      rw [conic_fiber D x y _ _ _ v hv] at hc
      linear_combination A^3 * hc
    · rw [zSec, hvp] <;> rfl
    · rw [wSec, hvp, hW, hpt]
      change (-A * W) / (2*(A*t)) = -(W / (2*t))
      field_simp [h2, hA, ht] <;> ring
    · rw [bertiniMap, hvp, hW]
      change (-A * (-A * s - betaCoeff D x y v * t) - betaCoeff D x y v * (A*t),
        A*(A*t), A*(A*u + R0 D x y*W) + R0 D x y*(-A*W)) = _
      congr 1 <;> first | ring | congr 1 <;> ring
