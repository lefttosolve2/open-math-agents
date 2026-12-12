import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R1_H3_R1_H3_R2_H2_R1

/-!
# The unit case of the (5,3) equation

Credit: @para1lel. This special case of Catalan's theorem admits a direct argument.
Coprimality makes both factors of `1 - X^5` cubes. Writing `1 - X = t^3` gives
an approximation to three times the second cube root with error strictly between
zero and one.
-/

namespace QuinticCube

private def phi (x : ℤ) := x^4 + x^3 + x^2 + x + 1

private theorem coprime {x : ℤ} (hd : 30 ∣ x) : IsCoprime (1-x) (phi x) := by
  obtain ⟨k,rfl⟩ := hd
  refine ⟨1 + 6*k*((30*k)^3 + 2*(30*k)^2 + 3*(30*k) + 4),6*k,?_⟩
  unfold phi
  ring

private theorem gap (t : ℤ) (ht : 16 ≤ t^2) :
    let a := 3*t^4 - 5*t
    a^3 < 27*phi (1-t^3) ∧ 27*phi (1-t^3) < (a+1)^3 := by
  let a := 3*t^4 - 5*t
  have hd : 27*phi (1-t^3) = a^3 + (45*t^6 - 145*t^3 + 135) := by
    unfold a phi
    ring
  have ht6 : 4096 ≤ t^6 := by
    have h := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 16) ht 3
    rw [← pow_mul] at h
    exact h
  have ha : 2*t^4 ≤ a := by
    unfold a
    nlinarith [sq_nonneg (2*t-5),sq_nonneg (t^2-1)]
  have ha' : 4*t^8 ≤ a^2 := by
    nlinarith [pow_le_pow_left₀ (by positivity) ha 2]
  have ht8 : 16*t^6 ≤ t^8 := by
    nlinarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ t^6 by positivity)]
  change a^3 < _ ∧ _ < (a+1)^3
  rw [hd]
  constructor
  · nlinarith only [sq_nonneg (18*t^3-29)]
  · have ha0 : 0 ≤ a := le_trans (by positivity) ha
    nlinarith only [ha', ht8, ht6, ha0, sq_nonneg (2*t^3+15)]

private theorem impossible (x y : ℤ) (hx : x ≠ 0) (hd : 30 ∣ x) (he : x^5+y^3 = 1) : False := by
  have hp : (1-x)*phi x = y^3 := by unfold phi; linear_combination -he
  obtain ⟨⟨t,ht⟩,⟨u,hu⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd (coprime hd) (by decide) hp
  have ha : 16 ≤ t^2 := by
    by_contra! h
    have ht₁ : -3 ≤ t := by nlinarith
    have ht₂ : t ≤ 3 := by nlinarith
    interval_cases t <;> norm_num at ht <;> omega
  rw [show x = 1-t^3 by omega] at hu
  obtain ⟨hl,hr⟩ := gap t ha
  rw [hu,show 27*u^3 = (3*u)^3 by ring] at hl hr
  have hm := (show Odd 3 by decide).strictMono_pow (R := ℤ)
  have h₁ := hm.lt_iff_lt.mp hl
  have h₂ := hm.lt_iff_lt.mp hr
  omega

end QuinticCube

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H3_R1_H3_R2_H2_R1.H1 := by
  intro x y hx _ hd he
  rcases he with he | he
  · exact QuinticCube.impossible x y hx hd he
  · apply QuinticCube.impossible (-x) (-y) (neg_ne_zero.mpr hx) (dvd_neg.mpr hd)
    linear_combination -he
