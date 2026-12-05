import OMAReductions.R_oeis_a002893_R1

-- Credit: @LudovicTuncay
-- Shifted Eisenstein establishes all degrees p+1 for primes p at least five.

open Finset

namespace OMA.SunPrimePlusOne

lemma dvd_choose_middle {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (hkp : k < p) :
    p ∣ (p+1).choose k :=
  hp.dvd_choose hkp (by omega) (by omega)

lemma square_dvd_coeff_middle {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (hkp : k < p) :
    p^2 ∣ ((p+1).choose k)^2 * (2*k).choose k :=
  dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (dvd_choose_middle hp hk hkp) 2) _

lemma four_terms {p : ℕ} (hp : p.Prime) (x : ZMod (p^2)) :
    ∑ k ∈ range (p+2), ((((p+1).choose k)^2 * (2*k).choose k : ℕ) : ZMod (p^2)) * x^k =
    1 + 2 * ((p : ZMod (p^2))+1)^2 * x +
      ((p : ZMod (p^2))+1)^2 * (((2*p).choose p : ℕ) : ZMod (p^2)) * x^p +
      (((2*(p+1)).choose (p+1) : ℕ) : ZMod (p^2)) * x^(p+1) := by
  let T (k : ℕ) : ZMod (p^2) := ((((p+1).choose k)^2 * (2*k).choose k : ℕ) : ZMod (p^2)) * x^k
  have hearly : ∑ k ∈ range 2, T k = ∑ k ∈ range p, T k := by
    refine sum_subset (range_mono hp.two_le) ?_
    intro k hkp hk
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr
      (square_dvd_coeff_middle (k := k) hp (by simp only [mem_range] at hk; omega) (by simpa using hkp))
    exact mul_eq_zero_of_left hz _
  change (∑ k ∈ range (p + 1 + 1), T k) = _
  rw [sum_range_succ, sum_range_succ, ← hearly, sum_range_succ, sum_range_succ]
  simp [T, Nat.choose_succ_self_right]
  ring

end OMA.SunPrimePlusOne


namespace OMA.SunShift

/-- Arithmetic in the square-zero thickening mod p², after the four surviving terms are isolated. -/
lemma four_value {R : Type*} [CommRing R] (P x B B' : R) (p : ℕ)
    (hP : P^2=0) (hx : 2*x = -1) (hB : B=2)
    (hrec : (P+1)*B' = 2*(2*P+1)*B) (hF : P*x^p=P*x) :
    1+2*(P+1)^2*x+(P+1)^2*B*x^p+B'*x^(p+1) = -3*P := by
  subst B
  have hb : B' = 4+4*P := by
    calc
      B' = ((1-P)*(P+1))*B' := by
        rw [show (1-P)*(P+1)=1-P^2 by ring, hP]; ring
      _ = (1-P)*(2*(2*P+1)*2) := by rw [mul_assoc, hrec]
      _ = 4+4*P := by linear_combination -8 * hP
  rw [hb, pow_succ]
  calc
    _ = 1+(P+1)^2*(2*x)+((P+1)^2*2+(2+2*P)*(2*x))*x^p := by ring
    _ = -2*P + 2*(P*x^p) := by rw [hx]; linear_combination (2*x^p-1)*hP
    _ = -3*P := by rw [hF]; linear_combination P*hx
end OMA.SunShift

namespace OMA.SunShift

lemma fermat_lift {p : ℕ} (hp : p.Prime) (t : ℤ) :
    (p : ZMod (p^2))*(t : ZMod (p^2))^p = (p : ZMod (p^2))*t := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hd : (p : ℤ) ∣ t^p-t := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp [ZMod.pow_card]
  have hd' : ((p^2 : ℕ) : ℤ) ∣ (p : ℤ)*(t^p-t) := by
    push_cast
    rw [sq]
    exact mul_dvd_mul_left _ hd
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd'
  push_cast at hz
  linear_combination hz

lemma sun_shift_eval {p : ℕ} (hp : p.Prime) (t : ℤ)
    (ht : 2*(t : ZMod (p^2)) = -1) :
    ∑ k ∈ Finset.range (p+2), ((((p+1).choose k)^2 * (2*k).choose k : ℕ) : ZMod (p^2)) *
      (t : ZMod (p^2))^k = -3*(p : ZMod (p^2)) := by
  rw [OMA.SunPrimePlusOne.four_terms hp]
  apply four_value
  · rw [← Nat.cast_pow, ZMod.natCast_self]
  · exact ht
  · simpa only [pow_one] using OMA.R_oeis_a002893_R1.PrimePower.centralChoose_cast hp 1
  · have he := congrArg (fun z : ℕ => (z : ZMod (p^2))) (Nat.succ_mul_centralBinom_succ p)
    simpa [Nat.centralBinom_eq_two_mul_choose] using he
  · exact fermat_lift hp t
end OMA.SunShift


open Polynomial Finset

namespace OMA.SunShift

private def A (n k : ℕ) := n.choose k ^ 2 * (2 * k).choose k

/-- A translated Eisenstein certificate involving only integer computations. -/
theorem certificate (n p : ℕ) (t : ℤ) (hn : 0 < n) (hp : p.Prime)
    (hl : (A n n : ZMod p) ≠ 0)
    (hc : ∀ i : Fin (n + 1), (A n i : ZMod p) = (A n n : ZMod p) *
      ((-t : ℤ) : ZMod p) ^ (n - i.val) * n.choose i)
    (he : ¬ (p : ℤ)^2 ∣ ∑ i ∈ range (n + 1), (A n i : ℤ) * t^i) :
    Irreducible (OMA.S_oeis_a002893.g n) := by
  let : Fact p.Prime := ⟨hp⟩
  let f : ℤ[X] := ∑ i ∈ range (n + 1), C (A n i : ℤ) * X^i
  have hfc (i : ℕ) : f.coeff i = if i ≤ n then (A n i : ℤ) else 0 := by
    simp [f, finsetSum_coeff, coeff_X_pow]
  have hD : f.natDegree = n := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by simp [hfc,hi.not_ge])
    (by simpa [hfc, A] using (Nat.choose_pos (by omega : n ≤ 2*n)).ne')
  have hL : f.leadingCoeff = A n n := by rw [← coeff_natDegree, hD]; simp [hfc]
  have hP : f.IsPrimitive := by
    apply isPrimitive_iff_isUnit_of_C_dvd.mpr
    intro b hb
    apply isUnit_iff_dvd_one.mpr
    simpa [hfc,A] using (C_dvd_iff_dvd_coeff _ _).mp hb 0
  have hm : f.map (Int.castRingHom ℚ) = OMA.S_oeis_a002893.g n := by
    simp [f, OMA.S_oeis_a002893.g, A, Polynomial.map_sum]
  rw [← hm]
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hP).mp
  apply generalizedEisenstein (K := ZMod p) (q := X - C t) (p := n)
    (by simpa using irreducible_X_sub_C (t : ZMod p)) (monic_X_sub_C _) hP (hD ▸ hn)
  · simpa [hL] using hl
  · ext i
    rw [coeff_map, hfc, hL, coeff_C_mul, Polynomial.map_sub, map_X, map_C,
      sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
    by_cases h : i ≤ n
    · simpa [h, mul_assoc] using hc ⟨i, by omega⟩
    · simp [h, Nat.choose_eq_zero_of_lt (by omega : n < i)]
  · rw [modByMonic_X_sub_C_eq_C_eval, map_C, ne_eq, C_eq_zero, Ideal.Quotient.eq_zero_iff_mem]
    change f.eval t ∉ RingHom.ker (Int.castRingHom (ZMod p)) ^ 2
    rw [ZMod.ker_intCastRingHom, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simpa [f,Polynomial.eval_finsetSum] using he


end OMA.SunShift


namespace OMA.SunShift

lemma shift_exists (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ t : ℤ, 2*(t : ZMod (p^2)) = -1 ∧ 2*(t : ZMod p) = -1 := by
  obtain ⟨k, hk⟩ : Odd (p^2) := (hp.odd_of_ne_two (by omega)).pow
  have hh (d : ℕ) (hd : d ∣ p^2) : 2*(k : ZMod d) = -1 := by
    have hz : ((2*k+1 : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr (hk ▸ hd)
    push_cast at hz
    linear_combination hz
  exact ⟨k, by simpa using hh _ dvd_rfl, by simpa using hh _ (dvd_pow_self p (by decide : 2 ≠ 0))⟩

lemma neg_three_mul_prime_ne_zero (p : ℕ) (hp5 : 5 ≤ p) :
    -3*(p : ZMod (p^2)) ≠ 0 := by
  intro h
  have hz : ((3*p : ℕ) : ZMod (p^2)) = 0 := by push_cast; linear_combination -h
  have hd := (ZMod.natCast_eq_zero_iff ..).mp hz
  rw [pow_two] at hd
  have hl := Nat.le_of_dvd (by decide : 0 < 3) (Nat.dvd_of_mul_dvd_mul_right (by omega : 0 < p) hd)
  omega

end OMA.SunShift

namespace OMA.SunShift
lemma not_square_dvd_eval {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (t : ℤ)
    (ht : 2*(t : ZMod (p^2))=-1) :
    ¬ (p : ℤ)^2 ∣ ∑ i ∈ Finset.range (p+1+1), (A (p+1) i : ℤ)*t^i := by
  intro hd
  have hd' : ((p^2 : ℕ) : ℤ) ∣ ∑ i ∈ Finset.range (p+1+1), (A (p+1) i : ℤ)*t^i := by
    exact_mod_cast hd
  have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd'
  push_cast at hzero
  have hval := sun_shift_eval hp t ht
  apply neg_three_mul_prime_ne_zero p hp5
  rw [← hval]
  simpa only [A, Nat.cast_mul, Nat.cast_pow] using hzero
end OMA.SunShift



open Finset Polynomial
namespace OMA.SunPrimePlusOne

lemma central_choose_prime_cast {R : Type*} [CommRing R] {p : ℕ} [CharP R p]
    (hp : p.Prime) : (((2*p).choose p : ℕ) : R) = 2 := by
  rw [← Nat.sum_range_choose_sq, Nat.cast_sum, sum_range_succ]
  have hs : ∑ k ∈ range p, (((p.choose k)^2 : ℕ) : R) = 1 := by
    rw [sum_eq_single 0]
    · simp
    · intro k hk hk0
      rw [Nat.cast_pow, (CharP.cast_eq_zero_iff R p _).mpr (hp.dvd_choose_self hk0 (mem_range.mp hk))]
      simp
    · simp [hp.pos]
  rw [hs]
  norm_num

lemma central_choose_prime_succ_cast {R : Type*} [CommRing R] {p : ℕ} [CharP R p]
    (hp : p.Prime) : (((2*(p+1)).choose (p+1) : ℕ) : R) = 4 := by
  have he := congrArg (fun n : ℕ => (n : R)) (Nat.succ_mul_centralBinom_succ p)
  norm_num [Nat.centralBinom_eq_two_mul_choose, central_choose_prime_cast (R := R) hp, CharP.cast_eq_zero R p] at he
  exact he

theorem frobenius_shape {R : Type*} [CommRing R] {p : ℕ} [CharP R p]
    (hp : p.Prime) (x : R) :
    ∑ k ∈ range (p+2), ((((p+1).choose k)^2 * (2*k).choose k : ℕ) : R) * x^k = (1+2*x)^(p+1) := by
  let : Fact p.Prime := ⟨hp⟩
  let T (k : ℕ) : R := ((((p+1).choose k)^2 * (2*k).choose k : ℕ) : R) * x^k
  have hearly : ∑ k ∈ range 2, T k = ∑ k ∈ range p, T k := by
    refine sum_subset (range_mono hp.two_le) ?_
    intro k hkp hk
    have hk' : 2 ≤ k := by simp only [mem_range] at hk; omega
    have hkp' := mem_range.mp hkp
    have hd : p ∣ (p+1).choose k := hp.dvd_choose hkp' (by omega) (by omega)
    simp [T, (CharP.cast_eq_zero_iff R p _).mpr hd]
  have htwo : (2 : R)^p = 2 := by
    simpa [one_add_one_eq_two] using add_pow_char (1:R) 1 p
  change (∑ k ∈ range (p + 1 + 1), T k) = _
  rw [sum_range_succ, sum_range_succ, ← hearly, sum_range_succ, sum_range_succ,
    pow_succ (1+2*x), add_pow_char _ _ p, mul_pow, htwo]
  simp [T, Nat.choose_succ_self_right,
    central_choose_prime_cast (R := R) hp, central_choose_prime_succ_cast (R := R) hp, pow_succ x p]
  ring

end OMA.SunPrimePlusOne


open Finset Polynomial
namespace OMA.SunShift

lemma prime_succ_shape_certificate {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (t : ℤ)
    (ht : 2 * (t : ZMod p) = -1) :
    (A (p+1) (p+1) : ZMod p) ≠ 0 ∧
    ∀ i : Fin (p + 1 + 1), (A (p+1) i : ZMod p) = (A (p+1) (p+1) : ZMod p) *
      ((-t : ℤ) : ZMod p) ^ (p+1 - i.val) * (p+1).choose i := by
  let : Fact p.Prime := ⟨hp⟩
  have hlead : (A (p+1) (p+1) : ZMod p) = 4 := by
    simpa [A] using OMA.SunPrimePlusOne.central_choose_prime_succ_cast (R := ZMod p) hp
  constructor
  · rw [hlead]
    change ((4 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  intro i
  have hpoly : ∑ k ∈ range (p+2), C (A (p+1) k : ZMod p) * X^k =
      ((1 : (ZMod p)[X]) + 2*X)^(p+1) := by
    simpa [A] using OMA.SunPrimePlusOne.frobenius_shape hp (X : (ZMod p)[X])
  have hlin : (1 : (ZMod p)[X]) + 2*X = C (2 : ZMod p) * (X + C (- (t : ZMod p))) := by
    have he : (2 : ZMod p) * - (t : ZMod p) = 1 := by rw [mul_neg, ht, neg_neg]
    rw [mul_add, ← C_mul, he, map_one, show C (2 : ZMod p) = (2 : (ZMod p)[X]) by exact map_ofNat _ _]; ring
  have hpow : (2 : ZMod p)^(p+1) = 4 := by
    rw [pow_succ, ZMod.pow_card]; norm_num
  rw [hlin, mul_pow, ← C_pow, hpow] at hpoly
  have h := congrArg (fun q : (ZMod p)[X] => q.coeff i) hpoly
  rw [coeff_C_mul, coeff_X_add_C_pow] at h
  have hil : i.val < p+2 := i.isLt
  simpa [hil, finsetSum_coeff, coeff_X_pow, coeff_X_add_C_pow, hlead, mul_assoc] using h

end OMA.SunShift

namespace OMA.SunShift

theorem irreducible_prime_succ {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    Irreducible (OMA.S_oeis_a002893.g (p+1)) := by
  obtain ⟨t, hsq, hpmod⟩ := shift_exists p hp hp5
  obtain ⟨hl, hc⟩ := prime_succ_shape_certificate hp hp5 t hpmod
  exact certificate (p+1) p t (by omega) hp hl hc (not_square_dvd_eval hp hp5 t hsq)

end OMA.SunShift

namespace OMA.R_oeis_a002893_R1_H2_R1

open OMA.S_oeis_a002893

def H1 : Prop := ∀ n : ℕ, 1 < n → Odd n → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    Irreducible (g n)

def H2 : Prop := ∀ n : ℕ, 1 < n → Even n → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    ¬ (n-1).Prime → Irreducible (g n)

theorem main : H1 → H2 → OMA.R_oeis_a002893_R1.H2 := by
  intro ho he n hn hmix
  rcases Nat.even_or_odd n with h | h
  · by_cases hp : (n-1).Prime
    · have h5 : 5 ≤ n-1 := by
        by_contra! hsmall
        have hbound : n ≤ 5 := by omega
        interval_cases n <;> first | omega | exact hmix 2 1 (by decide) (by decide) | exact (by decide : ¬ Even 3) h | exact (by decide : ¬ Even 5) h | norm_num at hp
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using OMA.SunShift.irreducible_prime_succ hp h5
    · exact he n hn h hmix hp
  · exact ho n hn h hmix

end OMA.R_oeis_a002893_R1_H2_R1
