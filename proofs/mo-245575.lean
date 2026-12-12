import OMAStatements.S_mo_245575
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_245575

namespace OMA.P_mo_245575

lemma inverse_and_fibers {K : Type*} [Field K] (hc : (2 : K) = 0)
    (s : K) (hs : s ≠ 0) :
    (∀ p : K × K, moPhi s (moPhiInv s p) = p) ∧
    (∀ p : K × K, moPhiInv s (moPhi s p) = p) ∧
    (∀ p : K × K, moSurfaceX (s ^ 2) (moPhi s p) ↔ moSurfaceJ (s ^ 2) p) := by
  have hd : (s ^ 2) ^ 2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hs)
  have hh (z : K) : z + z = 0 := by rw [← two_mul, hc, zero_mul]
  have hleft (p : K × K) : moPhi s (moPhiInv s p) = p := by
    simp only [moPhi, moPhiInv, add_assoc, hh, add_zero, mul_div_cancel_left₀ _ hd]
  have hright (p : K × K) : moPhiInv s (moPhi s p) = p := by
    simp only [moPhi, moPhiInv, add_assoc, hh, add_zero, mul_div_cancel₀ _ hd, Prod.eta]
  have hmap (p : K × K) : moSurfaceX (s ^ 2) p ↔ moSurfaceJ (s ^ 2) (moPhiInv s p) := by
    rcases p with ⟨x, y⟩
    simp only [moSurfaceX, moSurfaceJ, moPhiInv]
    refine sub_eq_zero.symm.trans (Iff.trans ?_ sub_eq_zero)
    have he :
        (((s ^ 2) ^ 2 * (y + ((s ^ 2) ^ 2 + 1 + x ^ 2) * s)) ^ 2 +
          (s ^ 2) ^ 2 * ((s ^ 2) ^ 2 * (y + ((s ^ 2) ^ 2 + 1 + x ^ 2) * s))) -
          (((s ^ 2) ^ 2 * x + s) ^ 3 +
            s ^ 2 * ((s ^ 2) ^ 2 + 1) * ((s ^ 2) ^ 2 * x + s) ^ 2 +
            s ^ 2 * ((s ^ 2) ^ 5 + (s ^ 2) ^ 3 + 1) * ((s ^ 2) ^ 2 * x + s) +
            (s ^ 2) ^ 2 * ((s ^ 2) ^ 5 + (s ^ 2) ^ 3 + (s ^ 2) ^ 2 + 1)) =
        (s ^ 2) ^ 4 * (y ^ 2 + y - s ^ 2 * (((x ^ 2) ^ 2 + x * x ^ 2 * s ^ 2 +
          x ^ 2 * (s ^ 2) ^ 2 + x * (s ^ 2) ^ 3 + (s ^ 2) ^ 4) +
          (x ^ 2 + x * s ^ 2 + (s ^ 2) ^ 2))) := by
      linear_combination (s^18 + s^14*x^2 + s^14 + s^13*y - s^11*x + s^10*x^4 +
        s^10*x^2 + s^9*x^2*y - s^9*x^2 + s^9*y - s^8 - s^7*x -
        2*s^6*x - s^4 - s^3) * hc
    rw [he, mul_eq_zero, or_iff_right (pow_ne_zero _ (pow_ne_zero _ hs))]
  exact ⟨hleft, hright, fun p => by simpa only [hright] using hmap (moPhi s p)⟩

lemma twist_ne {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (a b d : K) (ha : a ≠ 0) (hb : b ≠ 0) (hd : ∀ u : K, u ^ 2 ≠ d) :
    ¬ IsWeierstrassIso a b (a * d ^ 2) (b * d ^ 3) := by
  rintro ⟨u, r, s, w, hu, h⟩
  have shift (x : K) : s * u ^ 2 * x + w = 0 := by
    have e : ((2 : K) * 2 * u ^ 3) * (s * u ^ 2 * x + w) = 0 := by
      linear_combination h x 1 - h x (-1)
    exact (mul_eq_zero.mp e).resolve_left
      (mul_ne_zero (mul_ne_zero h2 h2) (pow_ne_zero _ hu))
  have hp (x : K) :
      (u ^ 2 * x + r) ^ 3 + a * d ^ 2 * (u ^ 2 * x + r) + b * d ^ 3 =
        u ^ 6 * (x ^ 3 + a * x + b) := by
    have e := h x 0
    rw [mul_zero, zero_add, shift x] at e
    linear_combination -e
  have er : ((2 : K) * 3 * u ^ 4) * r = 0 := by
    linear_combination hp 1 + hp (-1) - 2 * hp 0
  have hr : r = 0 := (mul_eq_zero.mp er).resolve_left
    (mul_ne_zero (mul_ne_zero h2 h3) (pow_ne_zero _ hu))
  have eb : b * d ^ 3 = b * u ^ 6 := by
    linear_combination hp 0 - (r^2 + a*d^2) * hr
  have ea : (a * u ^ 2) * d ^ 2 = (a * u ^ 2) * u ^ 4 := by
    linear_combination hp 1 - hp 0 - (3*u^4 + 3*u^2*r) * hr
  have e4 := mul_left_cancel₀ (mul_ne_zero ha (pow_ne_zero _ hu)) ea
  have e6 := mul_left_cancel₀ hb eb
  have hd0 : d ≠ 0 := by simpa using hd 0 |>.symm
  apply hd u
  apply mul_right_cancel₀ (pow_ne_zero 2 hd0)
  calc
    u ^ 2 * d ^ 2 = u ^ 6 := by rw [e4]; ring
    _ = d ^ 3 := e6.symm
    _ = d * d ^ 2 := by ring

end OMA.P_mo_245575

open OMA.P_mo_245575

theorem OMA.solution : type_of% @OMA.S_mo_245575.main := by
  refine ⟨fun K _ hc s hs => inverse_and_fibers hc s hs, ?_, ?_, ?_, ?_⟩
  · intro K _ hc
    constructor
    · intro t x y
      simp only [moSurfaceJ, moSurfaceJReduced]
      have e : (x + t ^ 3 + t) ^ 3 + t * (t ^ 2 + 1) * (x + t ^ 3 + t) ^ 2 +
          t * (t ^ 5 + t ^ 3 + 1) * (x + t ^ 3 + t) +
          t ^ 2 * (t ^ 5 + t ^ 3 + t ^ 2 + 1) =
          x ^ 3 + (t ^ 4 + t ^ 2 + t) * x + (t ^ 9 + t ^ 7) := by
        linear_combination (t^9 + 4*t^7 + 3*t^6*x + 4*t^5 + 5*t^4*x +
          t^4 + 2*t^3*x^2 + t^3 + 2*t^2*x + t^2 + 2*t*x^2) * hc
      rw [e]
    · intro w hw
      have h8 : (w ^ 2 + Polynomial.X ^ 2 * w).natDegree ≤ 8 :=
        Polynomial.natDegree_add_le_of_degree_le
          (Polynomial.natDegree_pow_le_of_le 2 hw)
          ((Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_X_pow_le 2) hw).trans
            (by decide))
      have h9 : ((Polynomial.X ^ 9 + Polynomial.X ^ 7 : Polynomial K)).natDegree = 9 := by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
        simp
      rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by rw [h9]; omega), h9]
  · intro K _ h2 h3 a b d ha hb hd
    exact twist_ne h2 h3 a b d ha hb hd
  · intro L _ a b s hs x y
    simp only [weierstrassCurve]
    have hleft : (s ^ 3 * y) ^ 2 = s ^ 6 * y ^ 2 := by ring
    have hright :
        (s ^ 2 * x) ^ 3 + a * (s ^ 2) ^ 2 * (s ^ 2 * x) + b * (s ^ 2) ^ 3 =
          s ^ 6 * (x ^ 3 + a * x + b) := by ring
    rw [hleft, hright]
    exact ⟨congrArg (s ^ 6 * ·), mul_left_cancel₀ (pow_ne_zero _ hs)⟩
  · intro K _ a b d
    unfold weierstrassDisc
    constructor <;> ring
