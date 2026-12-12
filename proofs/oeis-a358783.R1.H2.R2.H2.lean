import OMAReductions.R_oeis_a358783_R1_H2_R2
import Mathlib

-- Credit: @DoyeonKim3604
-- Source: https://oeis.org/A358783
-- The odd-order half-angle convention needs no choice of arguments.
open OMA.R_oeis_a358783_R1_H2_R2
open scoped ComplexConjugate

namespace PrimeProjection

private theorem rsq {n : ℕ} (hn : 3 ≤ n) {a : ℂ} (ha : a^n = 1) :
    Complex.normSq a = 1 := by
  apply (pow_left_inj₀ (Complex.normSq_nonneg a) zero_le_one (show n ≠ 0 by omega)).mp
  rw [← map_pow, ha, map_one, one_pow]

private theorem dot (w z a b : ℂ)
    (h : (z-a).re*(z-b).re + (z-a).im*(z-b).im=0) :
    (w*z-w*a).re*(w*z-w*b).re + (w*z-w*a).im*(w*z-w*b).im=0 := by
  rw [← mul_sub, ← mul_sub]
  simp only [Complex.mul_re, Complex.mul_im]
  linear_combination (w.re^2+w.im^2) * h

private theorem project (x y p : ℂ) (xx : x ≠ conj x) (py : p ≠ y)
    (hb : (p-y).re*(p-x).re + (p-y).im*(p-x).im=0)
    (hc : (p-y).re*(p-conj x).re + (p-y).im*(p-conj x).im=0) :
    p.re = x.re ∧ p.im = y.im := by
  have nx : x.im ≠ 0 := by
    intro h
    apply xx
    apply Complex.ext <;> simp [h]
  simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im] at hb hc
  have im : p.im = y.im := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (p.im-y.im)*x.im = 0 by linarith only [hb,hc])).resolve_right nx
  have re : p.re ≠ y.re := fun he => py (Complex.ext he im)
  rw [im, sub_self, zero_mul, add_zero] at hb
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left (sub_ne_zero.mpr re)),im⟩

theorem reduceProjection : H2 := by
  intro n hn hn' a b c d e z ha hb hc hd he hab hac hbc had hae hde hza cab cac cde
  obtain ⟨k,hk⟩ := hn
  let w := conj (b*c) ^ (k+1)
  have bc : (b*c)^n=1 := by rw [mul_pow,hb,hc,one_mul]
  have wn : w^n = 1 := by
    unfold w
    rw [← pow_mul, Nat.mul_comm, pow_mul, ← map_pow, bc, map_one, one_pow]
  have nz : w ≠ 0 := by
    intro h
    rw [h,zero_pow (show n ≠ 0 by omega)] at wn
    exact zero_ne_one wn
  have spin (t : ℂ) (h : t^n = 1) : (w*t)^n=1 := by rw [mul_pow, wn, h, one_mul]
  have cn : w*c = conj (w*b) := by
    have ws : w^2 = conj (b*c) := by
      unfold w
      rw [← pow_mul, show (k+1)*2=n+1 by omega, pow_succ, ← map_pow, bc,map_one,one_mul]
    apply mul_left_cancel₀ (mul_ne_zero nz (show b ≠ 0 by
      intro h
      rw [h,zero_pow (show n ≠ 0 by omega)] at hb
      exact zero_ne_one hb))
    rw [show w*b*(w*c) = b*c*w^2 by ring, ws, Complex.mul_conj,
        Complex.mul_conj, rsq hn' bc, rsq hn' (spin b hb)]
  have inj : Function.Injective (fun t : ℂ => w*t) := fun _ _ h => mul_left_cancel₀ nz h
  have hf := dot w z a b cab
  have hg := dot w z a c cac
  rw [cn] at hg
  have wc : w*b ≠ conj (w*b) := by rw [← cn]; exact inj.ne hbc
  obtain ⟨px,py⟩ := project (w*b) (w*a) (w*z) wc (inj.ne hza) hf hg
  refine ⟨w*b,w*a,w*d,w*e,spin b hb,spin a ha,spin d hd,spin e he,wc,
    inj.ne hab,by rw [← cn]; exact inj.ne hac,inj.ne had,inj.ne hae,inj.ne hde,?_⟩
  have hz := dot w z d e cde
  simp only [Complex.sub_re, Complex.sub_im, px, py] at hz
  have hx := rsq hn' (spin b hb)
  have hy := rsq hn' (spin a ha)
  rw [Complex.normSq_apply] at hx hy
  linarith only [hz,hx,hy]

end PrimeProjection

theorem OMA.solution : OMA.R_oeis_a358783_R1_H2_R2.H2 := PrimeProjection.reduceProjection
