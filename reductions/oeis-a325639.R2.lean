import OMAStatements.S_oeis_a325639

/-!
# Odd terms of A325639: a finite prime search for each cofactor

If an odd term has a prime factor p of multiplicity one, write it as a*p.
Over the binary polynomial ring the cofactor argument gives a quotient with
zero constant coefficient. For a fixed quotient, a congruence modulo a power
of two determines the next bit of p uniquely. Bounded multiplication carries
then give an explicit upper bound for p, even without testing primality.

* H1 concerns the remaining squareful integers.
* H2 is a finite check for each fixed odd cofactor a. The two upper bounds and
  uniqueness for each quotient are unconditional.

The same argument gives unconditional counting results. In particular,
`odd_terms_density_zero` proves natural density zero, and
`odd_terms_log_bound` bounds the count through N by 152*N/floor(log2 N)
for N at least 65536. For N at least 2^256, the stronger bound is
21*N divided by 2 raised to floor(sqrt(floor(log2 N))/4). These counting theorems do not assume H1 or H2.

Source: https://oeis.org/A325639. The binary coefficient and odd-divisor
lemmas were developed with the team behind reduction R1. This file imports
only the original statement and includes the needed proofs.
-/

namespace OMA.R_oeis_a325639_R2

open Polynomial OMA.S_oeis_a325639 ArithmeticFunction

private theorem bit_coeff (n i : ℕ) :
    (toPoly n).coeff i = if n.testBit i then 1 else 0 := by
  classical
  by_cases hi : i < n.size
  · rw [toPoly, finsetSum_coeff]
    rw [Finset.sum_eq_single i]
    · split <;> simp_all [coeff_X_pow]
    · intro j hj hji
      split <;> simp_all [coeff_X_pow, Ne.symm]
    · simp [hi]
  · have hbit := Nat.testBit_lt_two_pow (i := i) (Nat.size_le.mp (by omega : n.size ≤ i))
    rw [toPoly, finsetSum_coeff, if_neg (by simp [hbit])]
    apply Finset.sum_eq_zero
    intro j hj
    have hji : j ≠ i := by simp only [Finset.mem_range] at hj; omega
    split <;> simp_all [coeff_X_pow, Ne.symm]

private theorem poly_inj : Function.Injective toPoly := by
  intro n m h
  apply Nat.eq_of_testBit_eq
  intro i
  have hc := congrArg (fun p : (ZMod 2)[X] => p.coeff i) h
  rw [bit_coeff, bit_coeff] at hc
  cases hn : n.testBit i <;> cases hm : m.testBit i <;> simp_all

private theorem one_of_ne_zero : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide

private theorem poly_ofPoly (p : (ZMod 2)[X]) : toPoly (ofPoly p) = p := by
  classical
  have he : (ofPoly p).bitIndices = p.support.sort (· ≤ ·) := by
    rw [ofPoly, ← Finset.sort_toFinset (s := p.support) (r := (· ≤ ·))]
    rw [List.sum_toFinset _ (p.support.sort_nodup _), Nat.bitIndices_sum_map_two_pow (p.support.sortedLT_sort)]
    simp
  ext i
  rw [bit_coeff]
  by_cases hi : i ∈ p.support
  · have hb : (ofPoly p).testBit i = true := Nat.mem_bitIndices.mp (by simpa [he] using hi)
    simp [hb]
    have hn := mem_support_iff.mp hi
    exact (one_of_ne_zero _ hn).symm
  · have hb : (ofPoly p).testBit i = false := by
      apply Bool.eq_false_iff.mpr
      intro ht
      have := Nat.mem_bitIndices.mpr ht
      exact hi (by simpa [he] using this)
    simp [hb,notMem_support_iff.mp hi]

private theorem poly_shift (k n : ℕ) : toPoly (2^k * n) = X^k * toPoly n := by
  ext i
  rw [bit_coeff, Nat.testBit_two_pow_mul]
  by_cases hi : k ≤ i
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_comm k j, coeff_X_pow_mul, bit_coeff]
    simp
  · have h : (X^k * toPoly n).coeff i = 0 := by
      rw [mul_comm, coeff_mul_X_pow', if_neg (by omega)]
    simp [hi,h]

private theorem poly_deg {n : ℕ} (hn : n ≠ 0) : (toPoly n).natDegree = n.log2 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [bit_coeff, Nat.testBit_lt_two_pow ((Nat.log2_lt hn).mp hi)]
    simp
  · simp [bit_coeff,Nat.testBit_log2 hn]

private theorem poly_ne {n : ℕ} (hn : n ≠ 0) : toPoly n ≠ 0 := by
  intro h
  have e := congrArg (fun p : (ZMod 2)[X] => p.coeff n.log2) h
  simp [bit_coeff,Nat.testBit_log2 hn] at e

private theorem odd_poly_zero {n : ℕ} (hn : Odd n) : (toPoly n).coeff 0 = 1 := by
  rw [bit_coeff, if_pos]
  apply Nat.mod_two_eq_one_iff_testBit_zero.mp
  exact Nat.odd_iff.mp hn

private theorem odd_dvd {n t k : ℕ} (hn : Odd n) (hm : InSeq n)
    (hs : ArithmeticFunction.sigma 1 n = 2^k * t) : toPoly n ∣ toPoly t := by
  have he := congrArg toPoly hm.2
  change toPoly (ofPoly (EuclideanDomain.gcd (toPoly n) (toPoly (ArithmeticFunction.sigma 1 n)))) = _ at he
  rw [poly_ofPoly] at he
  have hd := EuclideanDomain.gcd_dvd_right (toPoly n) (toPoly (ArithmeticFunction.sigma 1 n))
  rw [he,hs,poly_shift] at hd
  rcases (irreducible_X (R := ZMod 2)).isCoprime_or_dvd (toPoly n) with h | h
  · exact h.symm.pow_right.dvd_of_dvd_mul_left hd
  · have := X_dvd_iff.mp h
    rw [odd_poly_zero hn] at this
    exact False.elim (one_ne_zero this)


theorem binary_congr {x y r : ℕ} :
    x ≡ y [MOD 2^r] ↔ (X : (ZMod 2)[X])^r ∣ toPoly x - toPoly y := by
  rw [X_pow_dvd_iff]
  constructor
  · intro h i hi
    have e := congrArg (fun n : ℕ => n.testBit i) (show x % 2^r = y % 2^r from h)
    simp [Nat.testBit_mod_two_pow,hi] at e
    simp [coeff_sub,bit_coeff,e]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < r
    · have hh := h i hi
      simp only [coeff_sub, sub_eq_zero, bit_coeff] at hh
      simp only [Nat.testBit_mod_two_pow]
      cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp_all
    · simp [Nat.testBit_mod_two_pow,hi]

theorem cofactor_quotient_unique {a b p q : ℕ} {Q : (ZMod 2)[X]} (hb : Odd b)
    (hQ : X ∣ Q) (hp : toPoly (b*(p+1)) = toPoly (a*p)*Q)
    (hq : toPoly (b*(q+1)) = toPoly (a*q)*Q) : p=q := by
  have lift (r : ℕ) : p ≡ q [MOD 2^r] := by
    induction r with
    | zero => simp [Nat.ModEq, Nat.mod_one]
    | succ r ih =>
      have hl := mul_dvd_mul (binary_congr.mp (ih.mul_left a)) hQ
      have hc : b*(p+1) ≡ b*(q+1) [MOD 2^(r+1)] := by
        apply binary_congr.mpr
        rw [hp,hq,←sub_mul,pow_succ]
        exact hl
      exact (hc.cancel_left_of_coprime (hb.coprime_two_left.pow_left _).gcd_eq_one).add_right_cancel' 1
  have hbound : p+q < 2^(p+q) := Nat.lt_two_pow_self
  exact (lift (p+q)).eq_of_lt_of_lt (by omega) (by omega)

theorem bounded_cofactor_code {a b p : ℕ} (ha : Odd a) (hb : Odd b) (hp : p.Prime)
    (ho : Odd p) (hdiv : toPoly (a*p) ∣ toPoly (b*(p+1))) :
    ∃ m < 2^(b.log2+2), (X : (ZMod 2)[X]) ∣ toPoly m ∧
      toPoly (b*(p+1)) = toPoly (a*p)*toPoly m := by
  obtain ⟨Q,hQ⟩ := hdiv
  have ha0 : 0 < a := by obtain ⟨k,h⟩ := ha; omega
  have hb0 : 0 < b := by obtain ⟨k,h⟩ := hb; omega
  have hn : a*p ≠ 0 := Nat.mul_ne_zero ha0.ne' hp.ne_zero
  have hs : b*(p+1) ≠ 0 := Nat.mul_ne_zero hb0.ne' (by omega)
  have hQ0 : Q ≠ 0 := by intro e; simp [e,poly_ne hs] at hQ
  have hdeg : (b*(p+1)).log2 = (a*p).log2 + Q.natDegree := by
    rw [←poly_deg hs,hQ,natDegree_mul (poly_ne hn) hQ0,poly_deg hn]
  have hpb : p ≤ a*p := by simpa using Nat.mul_le_mul_right p ha0
  have hbnd := (Nat.log2_lt hb0.ne').mp (by omega : b.log2 < b.log2+1)
  have hnb := (Nat.log2_lt hn).mp (by omega : (a*p).log2 < (a*p).log2+1)
  have hbig : b * (p+1) < 2^((b.log2+1)+((a*p).log2+1)) := by
    rw [pow_add]
    exact (Nat.mul_lt_mul_of_pos_right hbnd (by omega : 0 < p+1)).trans_le
      (Nat.mul_le_mul_left _ (by omega))
  have hdl := (Nat.log2_lt hs).mpr hbig
  refine ⟨ofPoly Q, ?_, ?_, ?_⟩
  · by_cases hm : ofPoly Q = 0
    · simp [hm]
    · apply (Nat.log2_lt hm).mp
      rw [←poly_deg hm,poly_ofPoly]
      omega
  · rw [poly_ofPoly,X_dvd_iff]
    have hc := congrArg (fun f : (ZMod 2)[X] => f.coeff 0) hQ
    have ev : Even (b*(p+1)) := by
      obtain ⟨j,hj⟩ := ho
      exact ⟨b*(j+1),by rw [hj]; ring⟩
    have hz : (b*(p+1)).testBit 0 = false := by
      apply Bool.eq_false_iff.mpr
      intro ht
      have := Nat.mod_two_eq_one_iff_testBit_zero.mpr ht
      have := Nat.even_iff.mp ev
      omega
    simpa [bit_coeff (b*(p+1)) 0,hz,Polynomial.mul_coeff_zero,odd_poly_zero (ha.mul ho)] using hc.symm
  · simpa [poly_ofPoly] using hQ

theorem finite_prime_multiples (a : ℕ) (ha : Odd a) :
    {p : ℕ | p.Prime ∧ InSeq (a*p)}.Finite := by
  classical
  have ha0 : 0 < a := by obtain ⟨j,hj⟩ := ha; omega
  obtain ⟨v,b,hb,hσ⟩ := Nat.exists_eq_two_pow_mul_odd (sigma_pos 1 a ha0.ne').ne'
  let S : Set ℕ := {p | p.Prime ∧ Odd p ∧ a.Coprime p ∧ InSeq (a*p)}
  have code (p : S) : ∃ m < 2^(b.log2+2), (X : (ZMod 2)[X]) ∣ toPoly m ∧
      toPoly (b*(p.val+1)) = toPoly (a*p.val)*toPoly m := by
    obtain ⟨hp,ho,hcop,hm⟩ := p.property
    have hσp : sigma 1 p.val = p.val+1 := by
      simpa [Finset.sum_range_succ, add_comm] using sigma_one_apply_prime_pow (i := 1) hp
    apply bounded_cofactor_code ha hb hp ho
    apply odd_dvd (k := v) (ha.mul ho) hm
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, hσp, hσ, Nat.mul_assoc]
  choose m hm hX hpoly using code
  have finS : S.Finite := by
    let f (p : S) : Fin (2^(b.log2+2)) := ⟨m p, hm p⟩
    have hf : Function.Injective f := by
      intro p q he
      apply Subtype.ext
      have e : m p = m q := congrArg Fin.val he
      exact cofactor_quotient_unique hb (hX p) (hpoly p) (e ▸ hpoly q)
    exact Finite.of_injective f hf
  apply (finS.union (Set.finite_Iic (max 2 a))).subset
  intro p h
  by_cases hsmall : p ≤ max 2 a
  · exact Or.inr hsmall
  · have hp : Nat.Prime p := h.1
    have hcop : p.Coprime a := hp.coprime_iff_not_dvd.mpr (by
      intro hd
      have := Nat.le_of_dvd ha0 hd
      omega)
    exact Or.inl ⟨hp, hp.odd_of_ne_two (by omega), hcop.symm, h.2⟩


theorem quotient_code_size {a b p m : ℕ} (ha : 0<a) (hb : 0<b) (hp : 0<p)
    (heq : toPoly (b*(p+1)) = toPoly (a*p)*toPoly m) : m*a < 8*b := by
  have hn := Nat.mul_ne_zero ha.ne' hp.ne'
  have hs := Nat.mul_ne_zero hb.ne' (show p+1 ≠ 0 by omega)
  have hm : m ≠ 0 := by
    intro e
    have hz : toPoly 0 = 0 := by simp [toPoly]
    simp [e,hz,poly_ne hs] at heq
  have hdeg : (b*(p+1)).log2 = (a*p).log2 + m.log2 := by
    rw [←poly_deg hs,heq,natDegree_mul (poly_ne hn) (poly_ne hm),poly_deg hn,poly_deg hm]
  let l := 2 ^ ((a*p).log2)
  let r := 2 ^ (m.log2)
  have hprod : l*r ≤ b*(p+1) := by
    dsimp [l,r]
    rw [←pow_add,←hdeg]
    exact (Nat.le_log2 hs).mp le_rfl
  have hal : a*p < 2*l := by
    simpa [l,pow_succ'] using (Nat.log2_lt hn).mp (by omega : (a*p).log2 < (a*p).log2+1)
  have hmr : m < 2*r := by
    simpa [r,pow_succ'] using (Nat.log2_lt hm).mp (by omega : m.log2 < m.log2+1)
  have hh : (m*a)*p < (8*b)*p := by
    calc
      m*a*p = m*(a*p) := by ring
      _ < (2*r)*(2*l) := (Nat.mul_lt_mul_of_pos_right hmr (Nat.mul_pos ha hp)).trans_le (Nat.mul_le_mul_left _ hal.le)
      _ = 4*(l*r) := by ring
      _ ≤ 4*(b*(p+1)) := Nat.mul_le_mul_left _ hprod
      _ ≤ _ := by nlinarith only [Nat.mul_le_mul_left b hp]
  exact Nat.lt_of_mul_lt_mul_right hh

theorem prime_cofactor_count {a : ℕ} (ha : Odd a) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ Odd p ∧ a.Coprime p ∧ InSeq (a*p)) :
    T.card ≤ 8*sigma 1 a / a + 1 := by
  classical
  have ha0 : 0<a := by obtain ⟨j,hj⟩ := ha; omega
  obtain ⟨v,b,hb,hσ⟩ := Nat.exists_eq_two_pow_mul_odd (sigma_pos 1 a ha0.ne').ne'
  have hb0 : 0<b := by obtain ⟨j,hj⟩ := hb; omega
  have hbs : b ≤ sigma 1 a := by
    rw [hσ]
    simpa using Nat.mul_le_mul_right b (Nat.one_le_two_pow (n := v))
  have code (x : T) : ∃ m, m ≤ 8*sigma 1 a / a ∧ (X : (ZMod 2)[X]) ∣ toPoly m ∧
      toPoly (b*(x.val+1)) = toPoly (a*x.val)*toPoly m := by
    obtain ⟨hp,ho,hcop,hm⟩ := hT x.val x.property
    have hσp : sigma 1 x.val = x.val+1 := by
      simpa [Finset.sum_range_succ, add_comm] using sigma_one_apply_prime_pow (i := 1) hp
    have hd : toPoly (a*x.val) ∣ toPoly (b*(x.val+1)) := by
      apply odd_dvd (k := v) (ha.mul ho) hm
      rw [isMultiplicative_sigma.map_mul_of_coprime hcop, hσp, hσ, Nat.mul_assoc]
    obtain ⟨m,_,hX,heq⟩ := bounded_cofactor_code ha hb hp ho hd
    refine ⟨m, (Nat.le_div_iff_mul_le ha0).mpr ?_, hX, heq⟩
    exact (quotient_code_size ha0 hb0 hp.pos heq).le.trans (Nat.mul_le_mul_left 8 hbs)
  choose m hbound hX hpoly using code
  let f (p : T) : Fin (8*sigma 1 a/a+1) := ⟨m p, by have := hbound p; omega⟩
  have inj : Function.Injective f := by
    intro p q he
    apply Subtype.ext
    have e : m p = m q := congrArg Fin.val he
    exact cofactor_quotient_unique hb (hX p) (hpoly p) (e ▸ hpoly q)
  simpa using Fintype.card_le_of_injective f inj


theorem affine_quotient_unique {a b u v w p q : ℕ} {Q : (ZMod 2)[X]} (hb : Odd b)
    (hQ : X ∣ Q)
    (hp : toPoly (b*p+v) = toPoly (a*p+u)*Q + toPoly w)
    (hq : toPoly (b*q+v) = toPoly (a*q+u)*Q + toPoly w) : p=q := by
  have lift (r : ℕ) : p ≡ q [MOD 2^r] := by
    induction r with
    | zero => simp [Nat.ModEq, Nat.mod_one]
    | succ r ih =>
      have hl := mul_dvd_mul (binary_congr.mp ((ih.mul_left a).add_right u)) hQ
      have hc : b*p+v ≡ b*q+v [MOD 2^(r+1)] := by
        apply binary_congr.mpr
        rw [hp,hq,add_sub_add_right_eq_sub,←sub_mul,pow_succ]
        exact hl
      exact (hc.add_right_cancel' v).cancel_left_of_coprime (hb.coprime_two_left.pow_left _).gcd_eq_one
  have hbound : p+q < 2^(p+q) := Nat.lt_two_pow_self
  exact (lift (p+q)).eq_of_lt_of_lt (by omega) (by omega)

theorem toPoly_half (n : ℕ) : toPoly (n / 2) = (toPoly n).divX := by
  ext i
  simp only [coeff_divX,bit_coeff,Nat.testBit_div_two]

theorem polynomial_carry (P Q R : (ZMod 2)[X]) :
    (P*Q+R).divX = P.divX*Q + (C (P.coeff 0)*Q+R).divX := by
  have h : P*Q+R = X*(P.divX*Q)+(C (P.coeff 0)*Q+R) := by
    conv_lhs => rw [← X_mul_divX_add P]
    ring
  rw [h,divX_add]
  congr 1
  ext i
  rw [coeff_divX,coeff_X_mul]

theorem code_bound {Q : (ZMod 2)[X]} {d : ℕ} (h : Q.natDegree ≤ d) :
    ofPoly Q < 2^(d+1) := by
  by_cases e : ofPoly Q = 0
  · simp [e]
  · apply (Nat.log2_lt e).mp
    rw [←poly_deg e,poly_ofPoly]
    omega

theorem affine_half (a c x : ℕ) :
    (a*x+c)/2 = a*(x/2)+(a*(x%2)+c)/2 := by
  have hs : a*x+c = (a*(x%2)+c) + 2*(a*(x/2)) := by
    calc
      a*x+c = a*(x%2+2*(x/2))+c := by rw [Nat.mod_add_div]
      _ = _ := by ring
  rw [hs,Nat.add_mul_div_left _ _ (by decide),Nat.add_comm]

theorem half_carry_bound {a u : ℕ} (x : ℕ) (hu : u ≤ a) : (a*(x%2)+u)/2 ≤ a := by
  have he : x%2 ≤ 1 := by omega
  have hm : a*(x%2) ≤ a := by simpa using Nat.mul_le_mul_left a he
  omega

theorem next_quotient_state {a b u v w x : ℕ} {Q : (ZMod 2)[X]}
    (hu : u ≤ a) (hv : v ≤ b) (hw : (toPoly w).natDegree ≤ Q.natDegree)
    (hp : toPoly (b*x+v) = toPoly (a*x+u)*Q + toPoly w) :
    ∃ u' ≤ a, ∃ v' ≤ b, ∃ w', (toPoly w').natDegree ≤ Q.natDegree ∧
      toPoly (b*(x/2)+v') = toPoly (a*(x/2)+u')*Q + toPoly w' := by
  let R := (C ((toPoly (a*x+u)).coeff 0)*Q+toPoly w).divX
  refine ⟨(a*(x%2)+u)/2,half_carry_bound x hu,(b*(x%2)+v)/2,half_carry_bound x hv,
    ofPoly R, ?_, ?_⟩
  · rw [poly_ofPoly]
    dsimp [R]
    apply le_trans natDegree_divX_le
    exact natDegree_add_le_of_degree_le (natDegree_mul_le.trans (by simp)) hw
  · rw [←affine_half,←affine_half,toPoly_half,toPoly_half,hp,polynomial_carry,poly_ofPoly]


theorem tail_lt {p i j : ℕ} (hp : p ≠ 0) (hij : i < j) (hj : j ≤ p.log2) :
    p/2^j < p/2^i := by
  have hpos : 0 < p/2^i := Nat.div_pos ((Nat.le_log2 hp).mp (by omega)) (by positivity)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (by omega : i+1 ≤ j)
  rw [hk,show i+1+k = i+(k+1) by omega,pow_add,←Nat.div_div_eq_div_mul]
  exact Nat.div_lt_self hpos (lt_of_lt_of_le (by decide : 1 < (2:ℕ)^1)
    (Nat.pow_le_pow_right (n := 2) (by decide) (by omega)))

theorem bound_from_quotient {a b p : ℕ} {Q : (ZMod 2)[X]} (hp : p ≠ 0)
    (hb : Odd b) (hQ : X ∣ Q) (hpoly : toPoly (b*(p+1)) = toPoly (a*p)*Q) :
    p < 2^((a+1)*((b+1)*2^(Q.natDegree+1))) := by
  classical
  have states (i : ℕ) :
      ∃ u ≤ a, ∃ v ≤ b, ∃ w, (toPoly w).natDegree ≤ Q.natDegree ∧
        toPoly (b*(p/2^i)+v) = toPoly (a*(p/2^i)+u)*Q + toPoly w := by
    induction i with
    | zero =>
      refine ⟨0, by omega, b, by omega, 0, ?_, ?_⟩
      · simp [toPoly]
      · have hz : toPoly 0 = 0 := by simp [toPoly]
        simpa [hz, Nat.mul_add] using hpoly
    | succ i ih =>
      obtain ⟨u,hu,v,hv,w,hw,h⟩ := ih
      simpa only [pow_succ, ←Nat.div_div_eq_div_mul] using next_quotient_state hu hv hw h
  choose u hu v hv w hw he using states
  have wbound (i : ℕ) : w i < 2^(Q.natDegree+1) := by
    have e : ofPoly (toPoly (w i)) = w i := poly_inj (poly_ofPoly _)
    simpa only [e] using code_bound (hw i)
  let f (i : Fin (p.log2+1)) : Fin (a+1) × Fin (b+1) × Fin (2^(Q.natDegree+1)) :=
    (⟨u i, by have := hu i; omega⟩, ⟨v i, by have := hv i; omega⟩, ⟨w i,wbound i⟩)
  have inj : Function.Injective f := by
    intro i j eq
    have e₁ : u i = u j := congrArg (fun z => z.1.val) eq
    have e₂ : v i = v j := congrArg (fun z => z.2.1.val) eq
    have e₃ : w i = w j := congrArg (fun z => z.2.2.val) eq
    have htail : p/2^i.val = p/2^j.val := affine_quotient_unique hb hQ (he i)
      (by simpa only [e₁,e₂,e₃] using he j)
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hl | h0 | hg
    · have bad := tail_lt hp hl (by have := j.isLt; omega)
      omega
    · exact h0
    · have bad := tail_lt hp hg (by have := i.isLt; omega)
      omega
  have hc := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_fin,Fintype.card_prod] at hc
  exact (Nat.log2_lt hp).mp (by omega)


end OMA.R_oeis_a325639_R2

open Finset

namespace OMA.R_oeis_a325639_R2.DivisorSum

/-- The normalized divisor sum has a uniform linear bound on its partial sums. -/
theorem sum_sigma_div_le (N : ℕ) :
    (∑ a ∈ Icc 1 N, (ArithmeticFunction.sigma 1 a : ℝ) / a) ≤ 2 * N := by
  have reciprocal (a : ℕ) (ha : 0 < a) :
      (ArithmeticFunction.sigma 1 a : ℝ) / a = ∑ d ∈ a.divisors, (d : ℝ)⁻¹ := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.cast_sum, sum_div,
      ← Nat.sum_div_divisors a (fun d => (d : ℝ) / a)]
    refine sum_congr rfl fun d hd => ?_
    rw [← one_div]
    apply (div_eq_div_iff (by positivity) (by exact_mod_cast
      (Nat.pos_of_mem_divisors hd).ne')).2
    simpa using (show ((a / d : ℕ) : ℝ) * d = a by
      exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd))
  have hsq : (∑ d ∈ Ioc 0 N, ((d : ℝ) ^ 2)⁻¹) ≤ 2 := by
    by_cases hN : 1 ≤ N
    · have hsplit : Ioc 0 N = insert 1 (Ioc 1 N) := by
        ext d
        simp only [mem_Ioc, mem_insert]
        omega
      rw [hsplit, sum_insert (by simp)]
      have h := sum_Ioc_inv_sq_le_sub (α := ℝ) (k := 1) (by decide) hN
      norm_num at h ⊢
      linarith [inv_nonneg.mpr (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    · have : N = 0 := by omega
      simp [this]
  have hdivisors {a : ℕ} (ha : a ∈ Ioc 0 N) :
      a.divisors = (Ioc 0 N).filter (· ∣ a) := by
    ext d
    refine ⟨fun hd => mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hd,
      (Nat.divisor_le hd).trans (mem_Ioc.mp ha).2⟩, Nat.dvd_of_mem_divisors hd⟩,
      fun hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, (mem_Ioc.mp ha).1.ne'⟩⟩
  rw [show Icc 1 N = Ioc 0 N from Icc_succ_left_eq_Ioc _ _]
  calc
    _ = ∑ a ∈ Ioc 0 N, ∑ d ∈ Ioc 0 N, if d ∣ a then (d : ℝ)⁻¹ else 0 := by
      refine sum_congr rfl fun a ha => ?_
      rw [reciprocal a (mem_Ioc.mp ha).1, hdivisors ha, sum_filter]
    _ = ∑ d ∈ Ioc 0 N, ((N / d : ℕ) : ℝ) * (d : ℝ)⁻¹ := by
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]
    _ ≤ (N : ℝ) * ∑ d ∈ Ioc 0 N, ((d : ℝ) ^ 2)⁻¹ := by
      rw [mul_sum]
      refine sum_le_sum fun d _ => ?_
      calc
        _ ≤ (N / (d : ℝ)) * (d : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right Nat.cast_div_le (by positivity)
        _ = _ := by simp [div_eq_mul_inv, pow_two, mul_assoc]
    _ ≤ _ := by
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg N : (0 : ℝ) ≤ N)

end OMA.R_oeis_a325639_R2.DivisorSum

namespace OMA.R_oeis_a325639_R2.Density

open Finset Filter

theorem smooth_density_zero (P : ℕ) :
    Tendsto (fun N : ℕ => ((N.smoothNumbersUpTo (P+1)).card : ℝ) / N)
      atTop (nhds 0) := by
  let C : ℝ := 2 ^ (P+1).primesBelow.card
  apply squeeze_zero (g := fun N : ℕ => C / Real.sqrt (N : ℝ)) (fun _ => by positivity)
  · intro N
    rcases eq_or_ne N 0 with rfl|hn
    · simp
    have hN : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hS := Real.sqrt_pos.mpr hN
    have hb : ((N.smoothNumbersUpTo (P+1)).card : ℝ) ≤ C*(N.sqrt:ℝ) := by
      dsimp [C]
      exact_mod_cast Nat.smoothNumbersUpTo_card_le N (P+1)
    have hs : (N.sqrt:ℝ) ≤ Real.sqrt N := by
      have hsq : (N.sqrt:ℝ)*(N.sqrt:ℝ) ≤ N := by exact_mod_cast Nat.sqrt_le N
      nlinarith [Real.sq_sqrt hN.le, Real.sqrt_nonneg (N:ℝ)]
    have hc : 0 ≤ C := by dsimp [C]; positivity
    apply (div_le_div_iff₀ hN hS).mpr
    calc
      _ ≤ (C * Real.sqrt N) * Real.sqrt N :=
        mul_le_mul_of_nonneg_right (hb.trans (mul_le_mul_of_nonneg_left hs hc)) hS.le
      _ = _ := by rw [mul_assoc, ←sq, Real.sq_sqrt hN.le]
  · exact (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop C

open Classical in
theorem smooth_filter_eq (P N : ℕ) :
    (Icc 1 N).filter (fun n => ∀ q : ℕ, q.Prime → q ∣ n → q ≤ P) = N.smoothNumbersUpTo (P+1) := by
  ext n
  rw [mem_filter,mem_Icc,Nat.mem_smoothNumbersUpTo]
  constructor
  · rintro ⟨⟨_,hn⟩,h⟩
    exact ⟨hn,Nat.mem_smoothNumbers'.mpr fun q hq hqn => Nat.lt_succ_of_le (h q hq hqn)⟩
  · rintro ⟨hn,h⟩
    exact ⟨⟨Nat.pos_of_ne_zero h.1,hn⟩,fun q hq hqn => Nat.le_of_lt_succ (Nat.mem_smoothNumbers'.mp h q hq hqn)⟩

private theorem count_multiples (d N : ℕ) :
    (((Icc 1 N).filter (d ∣ ·)).card) = N / d := by
  rw [← Nat.card_multiples' N d]
  congr 1
  ext i
  simp only [mem_filter,mem_Icc,mem_range]
  omega

private theorem inv_square_sum (P N : ℕ) (hP : 0<P) :
    (∑ p ∈ Ioc P N, (1:ℝ) / (p:ℝ)^2) ≤ 1/(P:ℝ) := by
  by_cases hN : P ≤ N
  · suffices h : (∑ p ∈ Ioc P N, (1:ℝ) / (p:ℝ)^2) ≤ 1/(P:ℝ) - 1/(N:ℝ) by
      have : 0 ≤ 1/(N:ℝ) := by positivity
      linarith
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ N hN ih =>
      rw [sum_Ioc_succ_top hN]
      have h : 0 < (N:ℝ) := by exact_mod_cast (lt_of_lt_of_le hP hN)
      have he : (1:ℝ) / (N+1:ℝ)^2 ≤ 1/(N:ℝ) - 1/(N+1:ℝ) := by
        field_simp
        nlinarith
      push_cast
      linarith
  · simp [Finset.Ioc_eq_empty_of_le (by omega : N ≤ P)]

open Classical in
theorem large_square_count (P N : ℕ) (hP : 0 < P) :
    (((Icc 1 N).filter (fun n => ∃ q : ℕ, P < q ∧ q^2 ∣ n)).card : ℝ) ≤ (N:ℝ) / P := by
  let multiples (q : ℕ) := (Icc 1 N).filter (q^2 ∣ ·)
  have hsub : (Icc 1 N).filter (fun n => ∃ q : ℕ, P<q ∧ q^2 ∣ n) ⊆ (Ioc P N).biUnion multiples := by
    intro n hn
    obtain ⟨hn,q,hq,hd⟩ := mem_filter.mp hn
    have h1 := mem_Icc.mp hn
    have hq2 := Nat.le_of_dvd (by omega : 0<n) hd
    have hqN : q ≤ N := by nlinarith
    exact mem_biUnion.mpr ⟨q,mem_Ioc.mpr ⟨hq,hqN⟩,mem_filter.mpr ⟨hn,hd⟩⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc
    _ ≤ ((∑ q ∈ Ioc P N, (multiples q).card : ℕ):ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ q ∈ Ioc P N, (N:ℝ) / (q:ℝ)^2 := by
      push_cast
      apply Finset.sum_le_sum
      intro q _
      dsimp [multiples]
      rw [count_multiples]
      exact_mod_cast (Nat.cast_div_le (m:=N) (n:=q^2) (α:=ℝ))
    _ = (N:ℝ) * ∑ q ∈ Ioc P N, (1:ℝ) / (q:ℝ)^2 := by simp [mul_sum,div_eq_mul_inv]
    _ ≤ _ := by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (inv_square_sum P N hP) (Nat.cast_nonneg (α:=ℝ) N)

theorem smooth_card_dyadic {P N : ℕ} (hP : 0 < P) (hN : 2^(4*(P+1)) ≤ N) :
    (N.smoothNumbersUpTo (P+1)).card ≤ N / P := by
  have hπ : (P+1).primesBelow.card ≤ P+1 := by
    simpa [Nat.primesBelow] using (Finset.card_filter_le (s := Finset.range (P+1)) Nat.Prime)
  have h1 : P*2^(P+1).primesBelow.card ≤ 2^(2*(P+1)) := calc
    _ ≤ 2^P * 2^(P+1) := Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_right (by decide) hπ)
    _ ≤ _ := by rw [←pow_add]; apply Nat.pow_le_pow_right (by decide); omega
  have h2 : 2^(2*(P+1)) ≤ N.sqrt := by
    apply Nat.le_sqrt.mpr
    rw [←pow_add]
    convert hN using 2
    omega
  apply (Nat.le_div_iff_mul_le hP).mpr
  calc
    _ ≤ (2^(P+1).primesBelow.card*N.sqrt)*P := Nat.mul_le_mul_right _ (Nat.smoothNumbersUpTo_card_le N (P+1))
    _ = (P*2^(P+1).primesBelow.card)*N.sqrt := by ac_rfl
    _ ≤ N.sqrt*N.sqrt := Nat.mul_le_mul_right _ (h1.trans h2)
    _ ≤ N := Nat.sqrt_le N

theorem logarithmic_bound (A : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hall : ∀ P N : ℕ, 0<P →
      A N ≤ ((N.smoothNumbersUpTo (P+1)).card : ℝ) + C*N/P)
    (N : ℕ) (hN : 2^16 ≤ N) :
    A N ≤ 8*(C+1)*N / (N.log2:ℝ) := by
  let P := N.log2/4-1
  have hn0 : N ≠ 0 := by omega
  have hl := (Nat.le_log2 hn0).mpr hN
  have hp : 0<P := by dsimp [P]; omega
  have hd : 2^(4*(P+1)) ≤ N := (Nat.le_log2 hn0).mp (by dsimp [P]; omega)
  have hL : N.log2 ≤ 8*P := by dsimp [P]; omega
  have hpR : 0 < (P:ℝ) := by exact_mod_cast hp
  have hLR : 0 < (N.log2:ℝ) := by exact_mod_cast (show 0<N.log2 by omega)
  have hL8 : (N.log2:ℝ) ≤ 8*P := by exact_mod_cast hL
  have hs : ((N.smoothNumbersUpTo (P+1)).card:ℝ) ≤ (N:ℝ)/P :=
    (show ((N.smoothNumbersUpTo (P+1)).card:ℝ) ≤ ((N/P:ℕ):ℝ) by
       exact_mod_cast smooth_card_dyadic hp hd).trans Nat.cast_div_le
  calc
    _ ≤ (N:ℝ)/P+C*N/P := (hall P N hp).trans (add_le_add_left hs _)
    _ = ((C+1)*N)/P := by ring
    _ ≤ _ := by
      apply (div_le_div_iff₀ hpR hLR).mpr
      have hpos : 0 ≤ (C+1)*(N:ℝ) := by positivity
      nlinarith only [mul_le_mul_of_nonneg_left hL8 hpos]

theorem logarithmic_count_bound (A : ℕ → ℕ)
    (hall : ∀ P N : ℕ, 0<P →
      (A N : ℝ) ≤ ((N.smoothNumbersUpTo (P+1)).card : ℝ) + 18*(N:ℝ)/P)
    (N : ℕ) (hN : 2^16 ≤ N) : A N*N.log2 ≤ 152*N := by
  have hl := (Nat.le_log2 (by omega : N≠0)).mpr hN
  have hpos : 0 < (N.log2:ℝ) := by exact_mod_cast (show 0<N.log2 by omega)
  have hb := logarithmic_bound (fun n => (A n:ℝ)) 18 (by norm_num) hall N hN
  have hm := (le_div_iff₀ hpos).mp hb
  norm_num at hm
  exact_mod_cast hm

end OMA.R_oeis_a325639_R2.Density

namespace OMA.R_oeis_a325639_R2.Density

open Finset Filter

private theorem sum_divisor_counts_eq (N : ℕ) :
    ∑ n ∈ Icc 1 N, n.divisors.card = ∑ d ∈ Icc 1 N, N / d := by
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ d ∈ Icc 1 N, (if d ∣ n then 1 else 0) := by
      apply sum_congr rfl
      intro n hn
      rw [← card_filter]
      congr 1
      ext d
      have hN := mem_Icc.mp hn
      simp only [Nat.mem_divisors, mem_filter,mem_Icc]
      constructor
      · rintro ⟨hd,hn0⟩
        have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
        have hdn := Nat.le_of_dvd hN.1 hd
        exact ⟨⟨hpos,by omega⟩,hd⟩
      · rintro ⟨_,hd⟩
        exact ⟨hd,by omega⟩
    _ = _ := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro d _
      rw [←card_filter,count_multiples]

private theorem divisor_mean (N : ℕ) (hN : 0 < N) :
    ∑ n ∈ Icc 1 N, (n.divisors.card:ℝ) ≤ (N:ℝ)*(N.log2+2:ℝ) := by
  have hlog : Real.log (N:ℝ) ≤ (N.log2:ℝ)+1 := by
    have hh : 0 < (N:ℝ) := by exact_mod_cast hN
    have hlt := (Nat.log2_lt hN.ne').mp (by omega : N.log2 < N.log2+1)
    have hle : (N:ℝ) ≤ 2^(N.log2+1) := by exact_mod_cast hlt.le
    have h1 := Real.log_le_log hh hle
    rw [Real.log_pow] at h1
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    push_cast at h1
    nlinarith [Nat.cast_nonneg (α:=ℝ) N.log2]
  calc
    _ = ((∑ n ∈ Icc 1 N, n.divisors.card : ℕ):ℝ) := by norm_cast
    _ = ((∑ d ∈ Icc 1 N, N/d : ℕ):ℝ) := by rw [sum_divisor_counts_eq]
    _ ≤ ∑ d ∈ Icc 1 N, (N:ℝ)/(d:ℝ) := by
      push_cast
      exact sum_le_sum (fun d _ => Nat.cast_div_le)
    _ = (N:ℝ)*(harmonic N) := by simp [harmonic_eq_sum_Icc,mul_sum, div_eq_mul_inv]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
      linarith [harmonic_le_one_add_log N]

private theorem many_divisors_bound (N B : ℕ) (hN : 0<N) :
    ((((Icc 1 N).filter (fun n => B ≤ n.divisors.card)).card : ℝ)*B) ≤ (N:ℝ)*(N.log2+2:ℝ) := by
  let S := (Icc 1 N).filter (fun n => B ≤ n.divisors.card)
  calc
    _ = ∑ _n ∈ S, (B:ℝ) := by simp [S]
    _ ≤ ∑ n ∈ S, (n.divisors.card:ℝ) := Finset.sum_le_sum (fun n hn => by exact_mod_cast (mem_filter.mp hn).2)
    _ ≤ ∑ n ∈ Icc 1 N, (n.divisors.card:ℝ) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
    _ ≤ _ := divisor_mean N hN

private theorem primeFactors_subsets_count {n : ℕ} (hn : 0 < n) :
    2^n.primeFactors.card ≤ n.divisors.card := by
  rw [Nat.card_divisors hn.ne', ←Finset.prod_const (s:=n.primeFactors)]
  apply Finset.prod_le_prod'
  intro p hp
  obtain ⟨hpp,hdiv,_⟩ := Nat.mem_primeFactors.mp hp
  have := (hpp.dvd_iff_one_le_factorization hn.ne').mp hdiv
  omega

open Classical in
theorem smooth_split (N k : ℕ) :
    N.smoothNumbersUpTo (2^k+1) ⊆
      (Icc 1 (2^(4*k^2+2*k)) ∪
      (Icc 1 N).filter (fun n => ∃ q : ℕ, 2^k < q ∧ q^2 ∣ n)) ∪
      (Icc 1 N).filter (fun n => 2^(4*k) ≤ n.divisors.card) := by
  classical
  intro n hn
  obtain ⟨hnN,hnmem⟩ := Nat.mem_smoothNumbersUpTo.mp hn
  have hnpos : 0<n := Nat.pos_of_ne_zero hnmem.1
  have hnic : n ∈ Icc 1 N := mem_Icc.mpr ⟨hnpos,hnN⟩
  obtain ⟨s,hs,m,he⟩ := Nat.eq_prod_primes_mul_sq_of_mem_smoothNumbers hnmem
  have hsub := Finset.mem_powerset.mp hs
  by_cases hm : 2^k < m
  · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hnic,m,hm,⟨s.prod id,he⟩⟩))
  by_cases hsz : 4*k ≤ s.card
  · apply mem_union_right _ (mem_filter.mpr ⟨hnic,?_⟩)
    have hsdiv : s ⊆ n.primeFactors := by
      intro p hp
      have hpp := (Nat.mem_primesBelow.mp (hsub hp)).2
      have hd : p ∣ s.prod id := Finset.dvd_prod_of_mem id hp
      exact Nat.mem_primeFactors.mpr ⟨hpp,he ▸ dvd_mul_of_dvd_right hd _,hnpos.ne'⟩
    exact (Nat.pow_le_pow_right (by decide) (hsz.trans (card_le_card hsdiv))).trans (primeFactors_subsets_count hnpos)
  · apply mem_union_left _ (mem_union_left _ (mem_Icc.mpr ⟨hnpos,?_⟩))
    have hprod : s.prod id ≤ (2^k)^s.card := by
      rw [←prod_const]
      exact Finset.prod_le_prod' (fun p hp => Nat.le_of_lt_succ (Nat.mem_primesBelow.mp (hsub hp)).1)
    calc
      n = m^2*s.prod id := he
      _ ≤ (2^k)^2 * (2^k)^(4*k) := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2)
        (hprod.trans (Nat.pow_le_pow_right (by positivity) (by omega)))
      _ = _ := by rw [←pow_mul, ←pow_mul, ←pow_add]; congr 1; ring


open Classical in
theorem smooth_stretch_parameter (k N : ℕ) (hn : 0 < N)
    (hsmall : 2^(4*k^2+3*k) ≤ N) (hmen : N.log2+2 ≤ 2^(3*k)) :
    ((N.smoothNumbersUpTo (2^k+1)).card : ℝ) ≤ 3*(N:ℝ)/2^k := by
  classical
  let small := Icc 1 (2^(4*k^2+2*k))
  let largeSq := (Icc 1 N).filter (fun n => ∃ q : ℕ, 2^k < q ∧ q^2 ∣ n)
  let many := (Icc 1 N).filter (fun n => 2^(4*k) ≤ n.divisors.card)
  have c : (N.smoothNumbersUpTo (2^k+1)).card ≤ small.card+largeSq.card+many.card :=
    (card_le_card (smooth_split N k)).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have cs : (small.card:ℝ) ≤ (N:ℝ)/2^k := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hs : small.card*2^k ≤ N := by
      simp only [small,Nat.card_Icc,Nat.add_sub_cancel] 
      rw [←pow_add,show 4*k^2+2*k+k=4*k^2+3*k by omega]
      exact hsmall
    exact_mod_cast hs
  have cq : (largeSq.card:ℝ) ≤ (N:ℝ)/2^k := by
    dsimp [largeSq]
    exact_mod_cast large_square_count (2^k) N (by positivity)
  have cm : (many.card:ℝ) ≤ (N:ℝ)/2^k := by
    have hx := many_divisors_bound N (2^(4*k)) hn
    push_cast at hx
    have he : (N.log2:ℝ)+2 ≤ 2^(3*k) := by exact_mod_cast hmen
    calc
      _ ≤ (N:ℝ)*(N.log2+2)/2^(4*k) := (le_div_iff₀ (by positivity)).mpr hx
      _ ≤ (N:ℝ)*2^(3*k)/2^(4*k) := by gcongr
      _ = _ := by rw [show 4*k=k+3*k by omega,pow_add]; field_simp
  have cr : ((N.smoothNumbersUpTo (2^k+1)).card:ℝ) ≤ small.card+(largeSq.card:ℝ)+many.card := by exact_mod_cast c
  exact (cr.trans (add_le_add (add_le_add cs cq) cm)).trans_eq (by ring)

private theorem quadratic_le_exp (k : ℕ) (hk : 4 ≤ k) :
    16*(k+1)^2+2 ≤ 2^(3*k) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [show 3*(k+1)=3*k+3 by omega,pow_add]
    norm_num
    nlinarith

theorem stretched_count_bound (A : ℕ → ℕ)
    (hall : ∀ P N : ℕ, 0<P →
      (A N : ℝ) ≤ ((N.smoothNumbersUpTo (P+1)).card:ℝ) + 18*(N:ℝ)/P)
    (N : ℕ) (hN : 2^256 ≤ N) : A N*2^(N.log2.sqrt/4) ≤ 21*N := by
  let k := N.log2.sqrt/4
  have hn0 : N ≠ 0 := by
    have : 0 < (2:ℕ)^256 := by positivity
    omega
  have hl : 256 ≤ N.log2 := (Nat.le_log2 hn0).mpr hN
  have h16 : 16 ≤ N.log2.sqrt := Nat.le_sqrt.mpr (by omega)
  have hk : 4 ≤ k := by dsimp [k]; omega
  have h4 : 4*k ≤ N.log2.sqrt := by dsimp [k]; omega
  have h4' : N.log2.sqrt+1 ≤ 4*(k+1) := by dsimp [k]; omega
  have hsmall : 2^(4*k^2+3*k) ≤ N := by
    apply (Nat.le_log2 hn0).mp
    nlinarith only [Nat.sqrt_le N.log2,Nat.mul_le_mul h4 h4,hk]
  have hm : N.log2+2 ≤ 2^(3*k) := by
    apply le_trans _ (quadratic_le_exp k hk)
    have hu := Nat.lt_succ_sqrt' N.log2
    nlinarith only [hu,Nat.mul_le_mul h4' h4']
  have h := smooth_stretch_parameter k N (Nat.pos_of_ne_zero hn0) hsmall hm
  have hh := hall (2^k) N (by positivity)
  push_cast at hh
  have hb : (A N:ℝ) ≤ 21*(N:ℝ)/2^k := by
    exact (hh.trans (add_le_add_left h _)).trans_eq (by ring)
  have hh' := (le_div_iff₀ (by positivity : 0 < (2:ℝ)^k)).mp hb
  exact_mod_cast hh'

end OMA.R_oeis_a325639_R2.Density


namespace OMA.R_oeis_a325639_R2.Density

open Finset OMA.S_oeis_a325639 ArithmeticFunction
open OMA.R_oeis_a325639_R2

open Classical in
theorem count_le (P N : ℕ) (hP : 0<P) :
    ((Icc 1 N).filter (fun n => Odd n ∧ InSeq n)).card ≤
      (N.smoothNumbersUpTo (P+1)).card +
      ((Icc 1 N).filter (fun n => ∃ q : ℕ, P < q ∧ q^2 ∣ n)).card +
      ∑ a ∈ Icc 1 (N/P), (8*sigma 1 a/a + 1) := by
  classical
  let T (a : ℕ) := (Icc 1 N).filter (fun p => Odd a ∧ p.Prime ∧ Odd p ∧
    a.Coprime p ∧ InSeq (a*p))
  let U := (Icc 1 (N/P)).biUnion (fun a => (T a).image (fun p => a*p))
  let B := (Icc 1 N).filter (fun n => ∃ q : ℕ, P < q ∧ q^2 ∣ n)
  have hu : U.card ≤ ∑ a ∈ Icc 1 (N/P), (8*sigma 1 a/a+1) := by
    apply Finset.card_biUnion_le.trans
    apply sum_le_sum
    intro a ha
    apply Finset.card_image_le.trans
    by_cases ho : Odd a
    · exact prime_cofactor_count ho (T a) (fun p h => (mem_filter.mp h).2.2)
    · simp [T,ho]
  have hc : (Icc 1 N).filter (fun n => Odd n ∧ InSeq n) ⊆
      (N.smoothNumbersUpTo (P+1) ∪ B) ∪ U := by
    intro n hn
    obtain ⟨hnI,hnodd,hm⟩ := mem_filter.mp hn
    obtain ⟨hnpos,hnN⟩ := mem_Icc.mp hnI
    by_cases hs : n ∈ N.smoothNumbersUpTo (P+1)
    · exact mem_union_left U (mem_union_left B hs)
    by_cases hB : n ∈ B
    · exact mem_union_left U (mem_union_right _ hB)
    have hex : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ P<p := by
      by_contra! h
      apply hs
      rw [←smooth_filter_eq]
      exact mem_filter.mpr ⟨hnI,fun p hp hd => h p hp hd⟩
    obtain ⟨p,hprime,⟨a,hn⟩,hp⟩ := hex
    have hn' : n=a*p := by rw [hn,Nat.mul_comm]
    have ha : 0<a := Nat.pos_of_ne_zero (fun he => by rw [he, Nat.mul_zero] at hn; omega)
    have hac : a.Coprime p := by
      rw [Nat.coprime_comm, hprime.coprime_iff_not_dvd]
      intro hd
      apply hB
      obtain ⟨j,hj⟩ := hd
      exact mem_filter.mpr ⟨hnI,p,hp,j,by rw [hn,hj]; ring⟩
    have haN : a ≤ N/P := by
      apply (Nat.le_div_iff_mul_le hP).mpr
      exact (Nat.mul_le_mul_left a hp.le).trans (hn' ▸ hnN)
    have hpN : p ≤ N := (Nat.le_of_dvd hnpos ⟨a,hn⟩).trans hnN
    have hao : Odd a := hnodd.of_dvd_nat ⟨p,hn'⟩
    have hpo : Odd p := hnodd.of_dvd_nat ⟨a,hn⟩
    apply mem_union_right
    apply mem_biUnion.mpr
    refine ⟨a,mem_Icc.mpr ⟨ha,haN⟩,mem_image.mpr ⟨p,?_,hn'.symm⟩⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hprime.pos,hpN⟩,hao,hprime,hpo,hac,hn' ▸ hm⟩
  exact (card_le_card hc).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) hu))

open Classical in
theorem quantitative_count (P N : ℕ) (hP : 0<P) :
    (((Icc 1 N).filter (fun n => Odd n ∧ InSeq n)).card : ℝ) ≤
      (N.smoothNumbersUpTo (P+1)).card + 18*(N:ℝ)/P := by
  classical
  let M := N/P
  have hsum : (∑ a ∈ Icc 1 M, ((8*sigma 1 a/a + 1 : ℕ) : ℝ)) ≤ 17*(M:ℝ) := by
    calc
      _ ≤ ∑ a ∈ Icc 1 M, (8*((sigma 1 a : ℝ)/a)+1) := by
        refine sum_le_sum fun a _ => ?_
        push_cast
        have h : ((8*sigma 1 a / a : ℕ) : ℝ) ≤ (8*sigma 1 a : ℕ) / (a : ℝ) := Nat.cast_div_le
        push_cast at h
        rw [mul_div_assoc] at h
        linarith only [h]
      _ = 8*(∑ a ∈ Icc 1 M, (sigma 1 a : ℝ)/a) + M := by
        rw [sum_add_distrib, ←mul_sum]
        simp
      _ ≤ _ := by linarith only [OMA.R_oeis_a325639_R2.DivisorSum.sum_sigma_div_le M]
  have h := count_le P N hP
  have hc : (((Icc 1 N).filter (fun n => Odd n ∧ InSeq n)).card : ℝ) ≤
      (N.smoothNumbersUpTo (P+1)).card +
      (((Icc 1 N).filter (fun n => ∃ q : ℕ, P < q ∧ q^2 ∣ n)).card : ℝ) +
      ∑ a ∈ Icc 1 M, ((8*sigma 1 a/a + 1 : ℕ) : ℝ) := by exact_mod_cast h
  have hM : (M:ℝ) ≤ (N:ℝ)/P := Nat.cast_div_le
  have hb := large_square_count P N hP
  rw [mul_div_assoc]
  linarith only [hc, hb, hsum, hM]

open Classical in
theorem odd_terms_density_zero :
    Filter.Tendsto (fun N : ℕ => (((Icc 1 N).filter (fun n => Odd n ∧ InSeq n)).card : ℝ)/N)
      Filter.atTop (nhds 0) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨P,hP⟩ := exists_nat_gt (36 / ε)
  have hP0 : 0 < (P:ℝ) := lt_trans (by positivity) hP
  have hPs : 18 / (P:ℝ) < ε/2 := by
    apply (div_lt_iff₀ hP0).mpr
    have h := (div_lt_iff₀ hε).mp hP
    nlinarith only [h]
  obtain ⟨N₀,hN₀⟩ := (Metric.tendsto_atTop.mp (smooth_density_zero P)) (ε/2) (by positivity)
  refine ⟨max 1 N₀, ?_⟩
  intro N hN
  have hpos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hs := hN₀ N (by omega)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at hs ⊢
  have he := div_le_div_of_nonneg_right (quantitative_count P N (by exact_mod_cast hP0)) hpos.le
  have hrew : ((N.smoothNumbersUpTo (P+1)).card + 18*(N:ℝ)/P)/(N:ℝ) =
      ((N.smoothNumbersUpTo (P+1)).card : ℝ)/N + 18/(P:ℝ) := by
    field_simp
  rw [hrew] at he
  linarith only [he,hs,hPs]

open Classical in
theorem odd_terms_log_bound (N : ℕ) (hN : 2^16 ≤ N) :
    ((Icc 1 N).filter (fun n => Odd n ∧ InSeq n)).card * N.log2 ≤ 152*N :=
  logarithmic_count_bound _ quantitative_count N hN

open Classical in
theorem odd_terms_stretched_bound (N : ℕ) (hN : 2^256 ≤ N) :
    ((Icc 1 N).filter (fun n => Odd n ∧ InSeq n)).card * 2^(N.log2.sqrt/4) ≤ 21*N :=
  stretched_count_bound _ quantitative_count N hN

end OMA.R_oeis_a325639_R2.Density


namespace OMA.R_oeis_a325639_R2

open Polynomial OMA.S_oeis_a325639 ArithmeticFunction

/-- The squareful case: every prime factor of n occurs at least twice. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → Odd n →
  (∀ p : ℕ, p.Prime → p ∣ n → p^2 ∣ n) →
  ¬ toPoly n ∣ toPoly (sigma 1 n)

/-- The case of a prime factor of multiplicity one. For fixed a, b is the odd
part of its divisor sum. The ranges of the binary quotient m and the prime p
are both finite and depend only on the cofactor and the quotient. For each m
there is at most one candidate p, by cofactor_quotient_unique. -/
def H2 : Prop := ∀ a b v m p : ℕ, Odd a → Odd b → sigma 1 a = 2^v*b →
  m*a < 8*b → X ∣ toPoly m → p.Prime → Odd p → a.Coprime p →
  p < 2^((a+1)*((b+1)*2^((toPoly m).natDegree+1))) →
  toPoly (b*(p+1)) ≠ toPoly (a*p)*toPoly m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a325639.main := by
  intro h1 h2 n hm hn
  rcases Nat.even_or_odd n with he | ho
  · exact he
  exfalso
  by_cases hs : ∀ p : ℕ, p.Prime → p ∣ n → p^2 ∣ n
  · exact h1 n (by have := hm.1; omega) ho hs (odd_dvd (k := 0) ho hm (by simp))
  push_neg at hs
  obtain ⟨p,hp,⟨a,hpa⟩,hn2⟩ := hs
  have hn' : n = a*p := by rw [hpa,Nat.mul_comm]
  have ha : Odd a := ho.of_dvd_nat ⟨p,hn'⟩
  have hpodd : Odd p := ho.of_dvd_nat ⟨a,hpa⟩
  have hcop : a.Coprime p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hd
    obtain ⟨j,hj⟩ := hd
    exact hn2 ⟨j,by rw [hpa,hj]; ring⟩
  have ha0 : 0<a := by obtain ⟨j,hj⟩ := ha; omega
  obtain ⟨v,b,hb,hσ⟩ := Nat.exists_eq_two_pow_mul_odd (sigma_pos 1 a ha0.ne').ne'
  have hb0 : 0<b := by obtain ⟨j,hj⟩ := hb; omega
  have hσp : sigma 1 p = p+1 := by
    simpa [Finset.sum_range_succ, add_comm] using sigma_one_apply_prime_pow (i := 1) hp
  have hd : toPoly (a*p) ∣ toPoly (b*(p+1)) := by
    apply odd_dvd (k := v) (ha.mul hpodd) (hn' ▸ hm)
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, hσp, hσ, Nat.mul_assoc]
  obtain ⟨m,_,hX,heq⟩ := bounded_cofactor_code ha hb hp hpodd hd
  exact h2 a b v m p ha hb hσ (quotient_code_size ha0 hb0 hp.pos heq) hX hp hpodd hcop
    (bound_from_quotient hp.ne_zero hb hX heq) heq

end OMA.R_oeis_a325639_R2
