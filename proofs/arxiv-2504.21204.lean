import OMAStatements.S_arxiv_2504_21204

open scoped BigOperators
open Finset

namespace OMA.S_arxiv_2504_21204

private lemma root_four : root 4 = Complex.I := by
  unfold root
  push_cast
  rw [show (2 * (Real.pi : ℂ) * Complex.I / 4) = (↑(Real.pi / 2) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_mul_I]
  norm_num

private lemma primitive : IsPrimitiveRoot (root 15) 15 :=
  Complex.isPrimitiveRoot_exp 15 (by decide)

private lemma geom_zero {x : ℂ} (h : x ^ 15 = 1) (hne : x ≠ 1) :
    ∑ j ∈ range 15, x ^ j = 0 := by
  have hh := geom_sum_mul x 15
  rw [h, sub_self] at hh
  exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hne)

private lemma inv_power {x : ℂ} (h : x ^ 15 = 1) {a b : ℕ} (hab : a + b = 15) :
    (x ^ a)⁻¹ = x ^ b := by
  apply inv_eq_of_mul_eq_one_left
  rw [← pow_add, Nat.add_comm, hab, h]

private noncomputable def denominator (x : ℂ) : ℂ := x + x^14 - x^3 - x^12

/-- An integral Bézout certificate for the denominator on the nonidentity
fifteenth roots. Its product with the denominator is 15 on those roots. -/
private noncomputable def inverseNumerator (x : ℂ) : ℂ :=
  -12*x^13 - 7*x^12 - 15*x^11 - 6*x^10 - 10*x^9 - 12*x^8 -
    12*x^7 - 10*x^6 - 6*x^5 - 15*x^4 - 7*x^3 - 12*x^2 - 16

private lemma denominator_ne {x : ℂ} (h : x^15 = 1) (hne : x ≠ 1) :
    denominator x ≠ 0 := by
  have hg := geom_zero h hne
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero] at hg
  have hh : denominator x * inverseNumerator x = 15 := by
    unfold denominator inverseNumerator
    linear_combination
      (-12*x^12 - 7*x^11 - 3*x^10 + x^9 + 5*x^8 - 6*x^7 - 2*x^6 + 2*x^5 +
        6*x^4 - 5*x^3 - x^2 + 15*x + 14)*h - hg
  exact fun hz => by simp [hz] at hh

/-- Polynomial representative of the difference between the two mixed
contributions, with exponents reduced modulo 15. -/
private noncomputable def difference (x : ℂ) : ℂ :=
  -8 * (1 + 2*x^2 + x^4 + x^5 + 2*x^6 + x^7 + x^8 + 2*x^9 + x^10 +
    x^11 + 2*x^13)

private lemma difference_mul {x : ℂ} (h : x^15 = 1) :
    difference x * denominator x = 8*(x^2 + x^13 - (x^8 + x^7)) := by
  unfold difference denominator
  linear_combination
    (-8*x*(x-1)*(x+1)*(2*x^9+x^7+x^6+2*x^5+x^4+x^3+2*x^2+x+1))*h

private lemma factor_denominator {x : ℂ} (h : x^15 = 1) :
    let u := x+x^14
    u * (2-u) * (2+u) = denominator x := by
  dsimp [denominator]
  linear_combination (-3*x - 3*x^14 - x^12*(x^15+1))*h

private noncomputable def fourTerm (u v : ℂ) : ℂ :=
  (v-2)/(2-u) + (v-2)/u + (v-2)/(-2-u) + (v-2)/u

private lemma even_mixed {t : ℕ} (ht : Even t) (j : ℕ) :
    mixedTerm 2 7 t 0 j = fourTerm (pair (root 15) j) (pair (root 15) (t*j)) := by
  have hs (l : ℕ) : (-1 : ℂ) ^ (t*l) = 1 := ht.mul_right l |>.neg_one_pow
  have hi : Complex.I ^ 3 = -Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, Complex.I_sq, pow_one]
    ring
  norm_num [mixedTerm, hs, root_four, pair, fourTerm, Finset.sum_range_succ, Complex.I_sq, hi,
    Complex.inv_I]

private lemma term_difference {j : ℕ} (hj : j ∈ Ico 1 15) :
    mixedTerm 2 7 2 0 j - mixedTerm 2 7 8 0 j = difference (root 15 ^ j) := by
  let x := root 15 ^ j
  have hx : x^15 = 1 := by
    dsimp [x]
    rw [← pow_mul, Nat.mul_comm, pow_mul, primitive.pow_eq_one, one_pow]
  have hne : x ≠ 1 :=
    primitive.pow_ne_one_of_pos_of_lt (by have := (mem_Ico.mp hj).1; omega) (mem_Ico.mp hj).2
  have hu : pair (root 15) j = x + x^14 := by
    change x + x⁻¹ = _
    simpa using congrArg (fun v : ℂ => x + v)
      (inv_power hx (a := 1) (b := 14) (by decide))
  have hv₂ : pair (root 15) (2*j) = x^2+x^13 := by
    rw [Nat.mul_comm, pair, pow_mul]
    change x^2 + (x^2)⁻¹ = _
    rw [inv_power hx (by decide : 2 + 13 = 15)]
  have hv₈ : pair (root 15) (8*j) = x^8+x^7 := by
    rw [Nat.mul_comm, pair, pow_mul]
    change x^8 + (x^8)⁻¹ = _
    rw [inv_power hx (by decide : 8 + 7 = 15)]
  rw [even_mixed (by decide : Even 2), even_mixed (by decide : Even 8), hu, hv₂, hv₈]
  let u := x+x^14
  have hf : u * (2-u) * (2+u) = denominator x := factor_denominator hx
  have := denominator_ne hx hne
  have hprod : u * (2-u) * (2+u) ≠ 0 := hf ▸ this
  have hu0 : u ≠ 0 := by intro hh; simp [hh] at hprod
  have hum : 2-u ≠ 0 := by intro hh; simp [hh] at hprod
  have hup : 2+u ≠ 0 := by intro hh; simp [hh] at hprod
  have hun : -2-u ≠ 0 := by
    intro hh
    apply hup
    linear_combination -hh
  change fourTerm u (x^2+x^13) - fourTerm u (x^8+x^7) = difference x
  apply (mul_right_cancel₀ hprod)
  unfold fourTerm
  have hr : ((x^2+x^13-2)/(2-u) + (x^2+x^13-2)/u + (x^2+x^13-2)/(-2-u) +
      (x^2+x^13-2)/u - ((x^8+x^7-2)/(2-u) + (x^8+x^7-2)/u + (x^8+x^7-2)/(-2-u) +
      (x^8+x^7-2)/u)) * (u*(2-u)*(2+u)) = 8*(x^2+x^13-(x^8+x^7)) := by
    field_simp
    ring
  have hd := difference_mul hx
  rw [← hf] at hd
  exact hr.trans hd.symm

private lemma sum_power (e : ℕ) (he : e ≠ 0) (hlt : e < 15) :
    ∑ j ∈ Ico 1 15, (root 15 ^ j)^e = -1 := by
  have h := geom_zero (x := root 15 ^ e) (by
    rw [← pow_mul, Nat.mul_comm, pow_mul, primitive.pow_eq_one, one_pow])
    (primitive.pow_ne_one_of_pos_of_lt he hlt)
  have hh (j : ℕ) : (root 15 ^ j)^e = (root 15 ^ e)^j := by
    simp only [← pow_mul, Nat.mul_comm j e]
  simp_rw [hh]
  rw [Finset.sum_Ico_eq_sub _ (by decide : (1 : ℕ) ≤ 15), h]
  simp

private lemma sum_difference : ∑ j ∈ Ico 1 15, difference (root 15 ^ j) = 0 := by
  unfold difference
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [sum_power 2 (by decide) (by decide),
    sum_power 4 (by decide) (by decide),
    sum_power 5 (by decide) (by decide),
    sum_power 6 (by decide) (by decide),
    sum_power 7 (by decide) (by decide),
    sum_power 8 (by decide) (by decide),
    sum_power 9 (by decide) (by decide),
    sum_power 10 (by decide) (by decide),
    sum_power 11 (by decide) (by decide),
    sum_power 13 (by decide) (by decide)]
  norm_num

private lemma same_invariant : apsInvariant 2 7 2 0 = apsInvariant 2 7 8 0 := by
  have hm : ∑ j ∈ Ico 1 15, mixedTerm 2 7 2 0 j =
      ∑ j ∈ Ico 1 15, mixedTerm 2 7 8 0 j := by
    apply sub_eq_zero.mp
    rw [← sum_sub_distrib, ← sum_difference]
    exact Finset.sum_congr rfl (fun j hj => term_difference hj)
  unfold apsInvariant
  have sign (t : ℕ) (ht : Even t) (l : ℕ) : (-1 : ℂ) ^ (t * l) = 1 :=
    ht.mul_right l |>.neg_one_pow
  simp only [sign 2 (by decide), sign 8 (by decide), mul_zero, pow_zero, one_mul,
    mul_one, sub_self, zero_div, sum_const_zero, zero_add]
  exact congrArg (fun x : ℂ =>
    (x - (∑ _q ∈ range 15, ∑ l ∈ range 4, 2 / pair (root 8) (2*l+1))) /
      ((2 : ℂ)^3 * (2*7+1))) hm

end OMA.S_arxiv_2504_21204

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2504_21204.main) := by
  intro h
  exact (by decide : (2 : ℕ) ≠ 8) (h 2 7 0 2 8 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    OMA.S_arxiv_2504_21204.same_invariant)
