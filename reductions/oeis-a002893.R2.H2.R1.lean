import OMAReductions.R_oeis_a002893_R2

-- Reduction oeis-a002893.R2.H2.R1 of step oeis-a002893.R2.H2
-- Credit: @brennanmceachran

/-!
# Irreducibility in degrees one below a prime, and a bound for remaining factors

For p at least 5 and n = p - 1, reduction modulo p gives a power of one
linear factor of multiplicity n/2. Both the leading coefficient and the
value at an integral lift of 1/4 have p-adic valuation one. Thus any split
of positive degrees has equal halves. The coefficient at the largest
binary digit of n is twice an odd number, ruling out such a split mod 4.

For other n this last argument still bounds the smaller degree by the sum
of the remaining binary digits. Split these smaller factors according to
whether their leading terms survive mod 4. Both hypotheses only concern
the composite-successor case. Based on the binary and shifted-prime ideas
in the discussion of A002893 and the parity split by @hafidh561.
-/

namespace OMA.R_oeis_a002893_R2_H2_R1

namespace SunBit

open Polynomial Finset

lemma odd_choose_high (n r : ℕ) (h1 : 2^r ≤ n) (h2 : n < 2*2^r) :
    n.choose (2^r) ≡ 1 [MOD 2] := by
  induction r generalizing n with
  | zero =>
    have : n = 1 := by simp only [pow_zero] at h1 h2; omega
    simp [this, Nat.ModEq]
  | succ r ih =>
    rw [pow_succ] at h1 h2 ⊢
    apply (Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := n) (k := 2^r * 2) (p := 2)).trans
    simpa using ih (n/2) (by omega) (by omega)

lemma central_eq (L : ℕ) (hL : 0 < L) :
    Nat.centralBinom L = 2 * (2*L-1).choose L := by
  cases L with
  | zero => omega
  | succ n =>
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul, ← add_assoc,
      Nat.choose_succ_succ' (n + 1 + n) n, Nat.choose_symm_add, ← two_mul]
    rw [Nat.add_sub_cancel, Nat.choose_symm_add]

lemma high_coeff (n L : ℕ) (hL : ∃ r : ℕ, L = 2^r)
    (h1 : L ≤ n) (h2 : n < 2*L) :
    ¬ (4 : ℤ) ∣ ((Nat.choose n L ^ 2 * Nat.centralBinom L : ℕ) : ℤ) := by
  have hp : 0 < L := by omega
  rw [central_eq L hp, mul_left_comm]
  obtain ⟨r, rfl⟩ := hL
  have h := ((odd_choose_high n r h1 h2).pow 2).mul
    (odd_choose_high (2*2^r-1) r (by omega) (by omega))
  simp only [Nat.ModEq, one_pow, mul_one] at h
  omega

lemma prod_coeff (n k : ℕ) (A B : ℤ[X])
    (he : (∑ j ∈ Finset.range (n+1),
      C (((Nat.choose n j ^ 2 * Nat.centralBinom j : ℕ) : ℤ)) * X^j) = A * B) :
    (A * B).coeff k =
      if k ≤ n then ((Nat.choose n k ^ 2 * Nat.centralBinom k : ℕ) : ℤ) else 0 := by
  rw [← he]
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range, Nat.lt_succ_iff]

lemma reduce_two (n : ℕ) (A B : ℤ[X])
    (he : (∑ j ∈ Finset.range (n+1),
      C (((Nat.choose n j ^ 2 * Nat.centralBinom j : ℕ) : ℤ)) * X^j) = A * B) :
    (A.map (Int.castRingHom (ZMod 2))).natDegree = 0 ∧
    (B.map (Int.castRingHom (ZMod 2))).natDegree = 0 := by
  let f := Int.castRingHom (ZMod 2)
  have hm : A.map f * B.map f = 1 := by
    rw [← Polynomial.map_mul]
    ext k
    rw [coeff_map, prod_coeff n k A B he, coeff_one]
    by_cases h : k = 0
    · simp [h, Nat.centralBinom]
    rw [if_neg h]
    split
    · change (((Nat.choose n k ^ 2 * Nat.centralBinom k : ℕ) : ℤ) : ZMod 2) = 0
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr
      exact Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right
        (Nat.two_dvd_centralBinom_of_one_le (by omega : 0 < k)) _)
    · exact map_zero f
  have ha : A.map f ≠ 0 := left_ne_zero_of_mul (show A.map f * B.map f ≠ 0 by rw [hm]; exact one_ne_zero)
  have hb : B.map f ≠ 0 := right_ne_zero_of_mul (show A.map f * B.map f ≠ 0 by rw [hm]; exact one_ne_zero)
  have h := Polynomial.natDegree_mul ha hb
  rw [hm, natDegree_one] at h
  exact Nat.add_eq_zero_iff.mp h.symm

lemma even_coeff (A : ℤ[X]) (i : ℕ) (hi : 0 < i)
    (ha : (A.map (Int.castRingHom (ZMod 2))).natDegree = 0) :
    (2 : ℤ) ∣ A.coeff i := by
  have h := coeff_eq_zero_of_natDegree_lt (p := A.map (Int.castRingHom (ZMod 2))) (n := i)
    (by rw [ha]; exact hi)
  rw [coeff_map] at h
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h

theorem large (n L : ℕ) (hn : 0 < n) (hL : ∃ r : ℕ, L = 2^r)
    (h1 : L ≤ n) (h2 : n < 2*L) (A B : ℤ[X])
    (he : (∑ k ∈ Finset.range (n+1),
      C (((Nat.choose n k ^ 2 * Nat.centralBinom k : ℕ) : ℤ)) * X^k) = A * B) :
    L ≤ A.natDegree ∨ L ≤ B.natDegree := by
  by_contra h
  have hA : A.natDegree < L := by
    have := Nat.pos_of_ne_zero (Nat.ne_of_gt hn)
    omega
  have hB : B.natDegree < L := by omega
  obtain ⟨ha, hb⟩ := reduce_two n A B he
  have hc := prod_coeff n L A B he
  rw [if_pos h1] at hc
  apply high_coeff n L hL h1 h2
  rw [← hc, coeff_mul]
  apply Finset.dvd_sum
  intro ij hij
  obtain ⟨i,j⟩ := ij
  have hsum : i + j = L := by simpa using hij
  change (4 : ℤ) ∣ A.coeff i * B.coeff j
  by_cases hi : i = 0
  · rw [coeff_eq_zero_of_natDegree_lt (show B.natDegree < j by omega), mul_zero]
    exact dvd_zero _
  by_cases hj : j = 0
  · rw [coeff_eq_zero_of_natDegree_lt (show A.natDegree < i by omega), zero_mul]
    exact dvd_zero _
  exact mul_dvd_mul (even_coeff A i (by omega) ha) (even_coeff B j (by omega) hb)

end SunBit

namespace SunMod
open Polynomial Finset

theorem central_prod (p : ℕ) (hp5 : 5 ≤ p) :
    (2*p-1)*Nat.centralBinom (p-1) = p*Nat.choose (2*p-1) (p-1) := by
  have h := Nat.choose_mul_succ_eq (2 * (p-1)) (p-1)
  rw [show 2 * (p-1) + 1 = 2*p-1 by omega,
      show 2*p-1-(p-1) = p by omega] at h
  rw [Nat.centralBinom, mul_comm, h, mul_comm]

theorem cast_choose_step (p n k : ℕ) :
    (Nat.choose n (k+1) : ZMod p) * (k+1) = (Nat.choose n k : ZMod p) * ((n : ZMod p)-k) := by
  by_cases hk : k ≤ n
  · have h := congrArg (Nat.cast : ℕ → ZMod p) (Nat.choose_succ_right_eq n k)
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hk] using h
  · simp [Nat.choose_eq_zero_of_lt (show n < k by omega),
          Nat.choose_eq_zero_of_lt (show n < k+1 by omega)]

theorem cast_succ_ne (p k : ℕ) (hk : k+1 < p) : (k : ZMod p)+1 ≠ 0 := by
  rw [← Nat.cast_add_one, ne_eq, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) hk

theorem choose_minus (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : (n : ZMod p) = -1)
    (k : ℕ) (hk : k < p) :
    (Nat.choose n k : ZMod p) = (-1)^k := by
  let : Fact p.Prime := ⟨hp⟩
  induction k with
  | zero => simp
  | succ k ih =>
    apply mul_right_cancel₀ (cast_succ_ne p k hk)
    rw [cast_choose_step, ih (by omega), hn, pow_succ]
    ring

theorem choose_one (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    (Nat.choose (2*p-1) (p-1) : ZMod p) = 1 := by
  have hn : ((2*p-1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub (by omega)]
    simp
  rw [choose_minus p hp _ hn _ (by omega)]
  have h : Even (p-1) := Nat.Odd.sub_odd (hp.odd_of_ne_two (by omega)) odd_one
  exact h.neg_one_pow

theorem lead (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ¬ (p:ℤ)^2 ∣ (Nat.centralBinom (p-1):ℤ) := by
  let : Fact p.Prime := ⟨hp⟩
  intro h
  have h0 : p^2 ∣ Nat.centralBinom (p-1) := by exact_mod_cast h
  have h1 := dvd_mul_of_dvd_right h0 (2*p-1)
  rw [central_prod p hp5, pow_two] at h1
  have hd := Nat.dvd_of_mul_dvd_mul_left hp.pos h1
  have hz := (ZMod.natCast_eq_zero_iff (Nat.choose (2*p-1) (p-1)) p).mpr hd
  rw [choose_one p hp hp5] at hz
  exact one_ne_zero hz

theorem half_cast (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    2 * ((p / 2 : ℕ) : ZMod p) = -1 := by
  have hv := hp.odd_of_ne_two (by omega)
  obtain ⟨s,hs⟩ := hv
  have h := congrArg (Nat.cast : ℕ → ZMod p) (show 2*(p/2)+1=p by omega)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, ZMod.natCast_self] at h
  exact eq_neg_of_add_eq_zero_left h

theorem half_choose (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (k : ℕ) (hk : k < p) :
    (Nat.centralBinom k : ZMod p) = (Nat.choose (p/2) k : ZMod p)*(-4)^k := by
  let : Fact p.Prime := ⟨hp⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have h := congrArg (Nat.cast : ℕ → ZMod p) (Nat.succ_mul_centralBinom_succ k)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h
    apply mul_left_cancel₀ (cast_succ_ne p k hk)
    rw [h, ih (by omega), pow_succ]
    have hh : (((p/2 : ℕ) : ZMod p)-k)*(-4) = 2*(2*(k : ZMod p)+1) := by
      linear_combination -2 * half_cast p hp hp5
    rw [← hh] 
    linear_combination ((-4 : ZMod p)^k * 4) * cast_choose_step p (p/2) k

theorem reduced (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    (∑ k ∈ Finset.range p, C (((Nat.choose (p-1) k ^ 2 * Nat.centralBinom k : ℕ) : ZMod p)) * X^k) =
      (1 - C (4 : ZMod p) * X)^(p/2) := by
  let : Fact p.Prime := ⟨hp⟩
  have hn : ((p-1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub (by omega)]
    simp
  calc
    _ = ∑ k ∈ range p, (-(C (4 : ZMod p) * X))^k * 1^(p/2-k) * (Nat.choose (p/2) k : (ZMod p)[X]) := by
      refine sum_congr rfl ?_
      intro k hk
      have hkp := mem_range.mp hk
      have hs : (Nat.choose (p-1) k : ZMod p)^2 = 1 := by
        rw [choose_minus p hp _ hn _ hkp, ← pow_mul, mul_comm, pow_mul]
        simp
      rw [Nat.cast_mul, Nat.cast_pow, hs, one_mul, half_choose p hp hp5 k hkp,
          map_mul, map_pow, map_neg, map_natCast, ← neg_mul, mul_pow, one_pow, mul_one]
      ring
    _ = ∑ k ∈ range (p/2+1), (-(C (4 : ZMod p) * X))^k * 1^(p/2-k) * (Nat.choose (p/2) k : (ZMod p)[X]) := by
      symm
      refine sum_subset (range_mono (show p/2+1 ≤ p by omega)) ?_
      intro i hi hi'
      have hle : p/2 < i := by simp only [mem_range] at hi'; omega
      simp [Nat.choose_eq_zero_of_lt hle]
    _ = _ := by rw [sub_eq_add_neg, add_comm 1, add_pow]

end SunMod

namespace SunEval

-- Multiply by the unit j squared to avoid all division in the summand recurrence.
private lemma square_step {R : Type*} [CommRing R] (z j a b : R)
    (hz : z^2 = 0) (hj : IsUnit j) (h : b*j = a*(z-j)) :
    (2*j + 4*z)*b^2 = 2*j*a^2 := by
  apply (hj.pow 2).mul_left_cancel
  calc
    j^2 * ((2*j + 4*z)*b^2) = (2*j+4*z) * (b*j)^2 := by ring
    _ = (2*j+4*z) * (a*(z-j))^2 := by rw [h]
    _ = j^2 * (2*j*a^2) := by linear_combination (4*z-6*j)*a^2*hz

private lemma term_step {R : Type*} [CommRing R] (z j a b c d x y : R)
    (hz : z^2 = 0) (hj : IsUnit j) (h : b*j = a*(z-j))
    (hc : j*d = 2*(2*j-1)*c) (hx : 4*x = 1) :
    (2*j+4*z)*(b^2*d*(y*x)) = (2*j-1)*(a^2*c*y) := by
  calc
    _ = ((2*j+4*z)*b^2)*d*(y*x) := by ring
    _ = (2*j*a^2)*d*(y*x) := by rw [square_step z j a b hz hj h]
    _ = 2*(j*d)*a^2*(y*x) := by ring
    _ = (2*j-1)*(a^2*c*y)*(4*x) := by rw [hc]; ring
    _ = _ := by rw [hx,mul_one]

private lemma prime_square (p : ℕ) : (p : ZMod (p^2))^2 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

private lemma sum_step (p : ℕ) (hp : p.Prime) (x : ZMod (p^2)) (hx : 4*x = 1)
    (k : ℕ) (hk : k+1 < p) :
    (2*((k : ZMod (p^2))+1)+4*(p : ZMod (p^2))) *
        (((p-1).choose (k+1) : ZMod (p^2))^2 * (Nat.centralBinom (k+1) : ZMod (p^2)) * x^(k+1)) =
        (2*(k : ZMod (p^2))+1) * (((p-1).choose k : ZMod (p^2))^2 * (Nat.centralBinom k : ZMod (p^2)) * x^k) := by
  have hj : IsUnit ((k : ZMod (p^2)) + 1) := by
    rw [← Nat.cast_succ, ZMod.isUnit_iff_coprime]
    exact (Nat.coprime_of_lt_prime (Nat.succ_ne_zero k) hk hp).symm.pow_right 2
  have hc := congrArg (Nat.cast : ℕ → ZMod (p^2)) (Nat.succ_mul_centralBinom_succ k)
  have h := congrArg (Nat.cast : ℕ → ZMod (p^2)) (Nat.choose_succ_right_eq (p-1) k)
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
    Nat.cast_sub (show k ≤ p-1 by omega), Nat.cast_sub hp.one_le, Nat.cast_one] at h
  rw [show (p:ZMod (p^2))-1-k=p-(k+1:ZMod (p^2)) by ring] at h
  push_cast at hc
  rw [pow_succ x]
  rw [show (2:ZMod (p^2))*k+1=2*(k+1:ZMod (p^2))-1 by ring] at hc ⊢
  exact term_step _ _ _ _ _ _ _ _ (prime_square p) hj h hc hx

-- The corrected partial sum collapses to its last term and a boundary constant.
private lemma prefix_eval (p : ℕ) (hp : p.Prime) (x : ZMod (p^2)) (hx : 4*x = 1)
    (r : ℕ) (hr : r < p) :
    (1 - 4*(p : ZMod (p^2))) *
      (∑ k ∈ Finset.range (r+1), ((p-1).choose k : ZMod (p^2))^2 * (Nat.centralBinom k : ZMod (p^2)) * x^k) =
      (2*(r : ZMod (p^2))+1) * (((p-1).choose r : ZMod (p^2))^2 * (Nat.centralBinom r : ZMod (p^2)) * x^r)
        - 4*(p : ZMod (p^2)) := by
  induction r with
  | zero => simp [Nat.centralBinom]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih (by omega), Nat.cast_succ]
    linear_combination -(sum_step p hp x hx k hr)

private lemma unit_lift (p a : ℕ) (h : (a : ZMod p) = 1) :
    (p : ZMod (p^2))*a = p := by
  have he : a ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff a 1 p).mp (by simpa using h)
  have he' : p*a ≡ p*1 [MOD p^2] := by rw [pow_two]; exact he.mul_left' p
  simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr he'

private lemma anchor (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (x : ZMod (p^2)) (hx : 4*x = 1)
    (hc : (2*p-1)*Nat.centralBinom (p-1) = p*Nat.choose (2*p-1) (p-1))
    (hu : (Nat.choose (2*p-1) (p-1) : ZMod p) = 1) :
    (2*(p:ZMod (p^2))-1) * (Nat.centralBinom (p-1):ZMod (p^2)) * x^(p-1) = (p : ZMod (p^2)) := by
  have : Fact p.Prime := ⟨hp⟩
  have h4 : (4 : ZMod p) ≠ 0 := by
    have h : (4 : ℕ).Coprime p := (Nat.coprime_of_lt_prime (by decide : (4:ℕ) ≠ 0) (by omega) hp).symm
    exact (show IsUnit (4 : ZMod p) by simpa using (ZMod.isUnit_iff_coprime 4 p).mpr h).ne_zero
  have h4p : (p : ZMod (p^2)) * 4^(p-1) = p := by
    have g := unit_lift p (4^(p-1)) (by simpa using ZMod.pow_card_sub_one_eq_one h4)
    simpa using g
  have ht := congrArg (Nat.cast : ℕ → ZMod (p^2)) hc
  rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ 2*p by omega), Nat.cast_mul, Nat.cast_one,
    Nat.cast_ofNat, Nat.cast_mul] at ht
  rw [ht, unit_lift _ _ hu]
  calc
    _ = ((p : ZMod (p^2)) * 4^(p-1)) * x^(p-1) := by rw [h4p]
    _ = _ := by rw [mul_assoc, ← mul_pow, hx, one_pow, mul_one]

private lemma clear {R : Type*} [CommRing R] (z s : R)
    (hz : z^2 = 0) (h : (1-4*z)*s = z-4*z) : s = -3*z := by
  linear_combination (1+4*z)*h + (16*s-12)*hz

theorem value (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (x : ZMod (p^2)) (hx : 4*x = 1) :
    (∑ k ∈ Finset.range p, (((Nat.choose (p-1) k ^ 2 * Nat.centralBinom k : ℕ) : ZMod (p^2)) * x^k)) =
      -3*(p : ZMod (p^2)) := by
  apply clear _ _ (prime_square p)
  have h := prefix_eval p hp x hx (p-1) (by omega)
  rw [Nat.sub_add_cancel hp.one_le, Nat.choose_self, Nat.cast_one, one_pow, one_mul,
      Nat.cast_sub hp.one_le, Nat.cast_one,
      show 2*((p : ZMod (p^2))-1)+1=2*(p : ZMod (p^2))-1 by ring, ← mul_assoc,
      anchor p hp hp5 x hx (SunMod.central_prod p hp5) (SunMod.choose_one p hp hp5)] at h
  simpa using h

end SunEval

namespace SunSplit
open Polynomial

theorem oneSide {p h : ℕ} [Fact p.Prime] (f A B : ℤ[X])
    (hA : 0 < A.natDegree) (hab : f = A * B)
    (hred : f.map (Int.castRingHom (ZMod p)) = (1 - C (4 : ZMod p) * X)^h)
    (hlead : ¬ (p : ℤ)^2 ∣ f.leadingCoeff)
    (t : ℤ) (ht : 4 * (t : ZMod p) = 1)
    (he : ¬ (p : ℤ) ∣ A.eval t) : B.natDegree = h := by
  let φ := Int.castRingHom (ZMod p)
  let q : (ZMod p)[X] := 1 - C (4 : ZMod p) * X
  have h4 : (4 : ZMod p) ≠ 0 := left_ne_zero_of_mul_eq_one ht
  have hq : q.natDegree = 1 := by
    have hdeg := natDegree_C_mul_X _ h4
    exact (natDegree_sub_eq_right_of_natDegree_lt
      (show (1 : (ZMod p)[X]).natDegree < _ by rw [natDegree_one, hdeg]; decide)).trans hdeg
  have hdq : q.degree = 1 := by
    have hne : q ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < q.natDegree)
    rw [degree_eq_natDegree hne, hq]
    simp
  have hi : Irreducible q := Polynomial.irreducible_of_degree_eq_one hdq
  have hm : A.map φ * B.map φ = q^h := by
    rw [hab, Polynomial.map_mul] at hred
    exact hred
  have he' : (A.map φ).eval (φ t) ≠ 0 := by
    rw [eval_map_apply]
    exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he
  have hcop : IsCoprime q (A.map φ) := by
    apply hi.coprime_iff_not_dvd.mpr
    rintro ⟨g,hg⟩
    apply he'
    rw [hg, eval_mul]
    simp [q, φ, ht]
  have hu : IsUnit (A.map φ) :=
    (hcop.pow_left (m := h)).symm.isUnit_of_dvd ⟨B.map φ, hm.symm⟩
  have hdegA := natDegree_eq_zero_of_isUnit hu
  have ha : (p : ℤ) ∣ A.leadingCoeff := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have hc := coeff_eq_zero_of_natDegree_lt (show (A.map φ).natDegree < A.natDegree by omega)
    rw [coeff_map, coeff_natDegree] at hc
    exact hc
  have hb : φ B.leadingCoeff ≠ 0 := by
    intro hb
    apply hlead
    rw [hab,leadingCoeff_mul, sq]
    exact mul_dvd_mul ha ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb)
  have hdegB : (B.map φ).natDegree = B.natDegree := by
    apply natDegree_eq_of_le_of_coeff_ne_zero natDegree_map_le
    rw [coeff_map,coeff_natDegree]
    exact hb
  have hB : B.map φ ≠ 0 := fun hzero => hb (by
    have hc : (B.map φ).coeff B.natDegree = φ (B.coeff B.natDegree) := by rw [coeff_map]
    rw [hzero,coeff_zero,coeff_natDegree] at hc
    exact hc.symm)
  have hd := congrArg natDegree hm
  rw [natDegree_mul hu.ne_zero hB, hdegA, hdegB, natDegree_pow, hq, mul_one, zero_add] at hd
  exact hd

theorem half {p h : ℕ} [Fact p.Prime] (f A B : ℤ[X])
    (hA : 0 < A.natDegree) (hB : 0 < B.natDegree) (hab : f = A * B)
    (hf : f.natDegree = 2*h)
    (hred : f.map (Int.castRingHom (ZMod p)) = (1 - C (4 : ZMod p) * X)^h)
    (hlead : ¬ (p : ℤ)^2 ∣ f.leadingCoeff)
    (t : ℤ) (ht : 4 * (t : ZMod p) = 1) (he : ¬ (p : ℤ)^2 ∣ f.eval t) :
    A.natDegree = h ∧ B.natDegree = h := by
  rw [hab, natDegree_mul (ne_zero_of_natDegree_gt hA) (ne_zero_of_natDegree_gt hB)] at hf
  by_cases ha : (p : ℤ) ∣ A.eval t
  · have hb : ¬ (p : ℤ) ∣ B.eval t := by
      intro hb
      apply he
      rw [hab,eval_mul,sq]
      exact mul_dvd_mul ha hb
    have := oneSide f B A hB (hab.trans (mul_comm _ _)) hred hlead t ht hb
    omega
  · have := oneSide f A B hA hab hred hlead t ht ha
    omega

end SunSplit



open Polynomial Finset
namespace SunEnd

theorem map_nat_series {S : Type} [CommRing S] (φ : ℤ →+* S) (N : ℕ) (a : ℕ → ℕ) :
    (∑ k ∈ Finset.range N, C (a k : ℤ) * X^k).map φ =
    ∑ k ∈ Finset.range N, C (a k : S) * X^k := by
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, map_natCast]

theorem point (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
    (f : ℤ[X])
    (hf : f = ∑ k ∈ Finset.range p, C (((Nat.choose (p-1) k ^ 2 * Nat.centralBinom k : ℕ) : ℤ)) * X^k) :
    ∃ t : ℤ, 4 * (t : ZMod p) = 1 ∧ ¬ (p : ℤ)^2 ∣ f.eval t := by
  have : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hc : Nat.Coprime 4 (p^2) :=
    (Nat.coprime_of_lt_prime (by decide : (4 : ℕ) ≠ 0) (by omega : 4 < p) hp).symm.pow_right 2
  let u := ZMod.unitOfCoprime 4 hc
  let x : ZMod (p^2) := ↑(u⁻¹)
  have hx : 4 * x = 1 := by
    have h : (u : ZMod (p^2)) = 4 := by simp [u, ZMod.coe_unitOfCoprime]
    rw [← h]
    exact u.mul_inv
  let t : ℤ := x.val
  have ht : (t : ZMod (p^2)) = x := by simp [t]
  refine ⟨t, ?_, ?_⟩
  · let φ := ZMod.castHom (dvd_pow_self p (by decide : (2:ℕ) ≠ 0)) (ZMod p)
    rw [← ht] at hx
    simpa only [map_mul, map_ofNat, map_one, map_intCast] using congrArg φ hx
  · intro bad
    have hb : (↑(eval t f) : ZMod (p^2)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simpa using bad)
    change (Int.castRingHom (ZMod (p^2))) (eval t f) = 0 at hb
    rw [← eval_map_apply,hf, map_nat_series _ p (fun i => Nat.choose (p-1) i ^ 2 * Nat.centralBinom i)] at hb
    simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,
      eval_X] at hb
    simp only [eq_intCast, ht] at hb
    rw [SunEval.value p hp h5 x hx, neg_mul, neg_eq_zero] at hb
    have hd : p^2 ∣ 3*p := (ZMod.natCast_eq_zero_iff ..).mp (by simpa using hb)
    have hge := Nat.le_of_dvd (by omega : 0 < 3*p) hd
    have hlt := Nat.mul_lt_mul_of_pos_right (by omega : 3 < p) hp.pos
    rw [sq] at hge
    omega

theorem series (n : ℕ) (f : ℤ[X])
    (hf : f = ∑ k ∈ Finset.range (n+1), C (((Nat.choose n k ^ 2 * Nat.centralBinom k : ℕ) : ℤ)) * X^k) :
    f.natDegree = n ∧ f.leadingCoeff = Nat.centralBinom n ∧ f.coeff 0 = 1 := by
  have hc : ∀ k, f.coeff k = if k ≤ n then ((Nat.choose n k ^ 2 * Nat.centralBinom k : ℕ) : ℤ) else 0 := by
    intro k
    rw [hf]
    simp only [finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range, Nat.lt_succ_iff]
  have hd : f.natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      simp [hc,not_le.mpr hk]
    · simp [hc, Nat.centralBinom_pos n |>.ne']
  refine ⟨hd,?_,?_⟩
  · rw [← coeff_natDegree,hd]
    simp [hc]
  · simp [hc]

theorem noPrimeSplit (n : ℕ) (hn : 1 < n) (hp : (n+1).Prime) (A B : ℤ[X])
    (ha : 0 < A.natDegree) (hb : 0 < B.natDegree)
    (he : (∑ k ∈ Finset.range (n+1), C (((Nat.choose n k ^ 2 * Nat.centralBinom k : ℕ) : ℤ)) * X^k) = A * B) :
    False := by
  let L := 2^Nat.log 2 n
  have hl : L ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hg : n < 2*L := by
    simpa [L,pow_succ,mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) n
  have hi := SunBit.large n L (by omega) ⟨_,rfl⟩ hl hg A B he
  obtain ⟨hdeg,hlc,_⟩ := series n (A*B) he.symm
  by_cases h5 : 5 ≤ n+1
  · let : Fact (n+1).Prime := ⟨hp⟩
    have hodd := hp.odd_of_ne_two (by omega)
    obtain ⟨q,hq⟩ := hodd
    obtain ⟨t, ht, ht'⟩ := point (n+1) hp h5 (A*B) he.symm
    have hs := SunSplit.half (p := n+1) (h := (n+1)/2) (A*B) A B ha hb rfl
      (by omega) (by
        rw [← he, map_nat_series _ (n+1) (fun i => Nat.choose n i ^ 2 * Nat.centralBinom i)]
        exact SunMod.reduced (n+1) hp h5)
      (by rw [hlc]; exact SunMod.lead (n+1) hp h5) t ht ht'
    omega
  · have hn2 : n = 2 := by
      by_contra h
      have : n+1 = 4 := by omega
      rw [this] at hp
      exact (by decide : ¬ Nat.Prime 4) hp
    rw [natDegree_mul (ne_zero_of_natDegree_gt ha) (ne_zero_of_natDegree_gt hb)] at hdeg
    omega
end SunEnd

open Polynomial Finset

theorem from_no_split (n : ℕ) (hn : 0 < n)
    (hs : ∀ A B : ℤ[X], 0 < A.natDegree → 0 < B.natDegree →
      (∑ k ∈ Finset.range (n+1), C (((Nat.choose n k ^ 2 * Nat.centralBinom k : ℕ) : ℤ)) * X^k) = A * B → False) :
    Irreducible (OMA.S_oeis_a002893.g n) := by
  let f : ℤ[X] := ∑ k ∈ Finset.range (n+1),
    C (((Nat.choose n k ^ 2 * Nat.centralBinom k : ℕ) : ℤ)) * X^k
  obtain ⟨hd, _, hc⟩ := SunEnd.series n f rfl
  have hm : OMA.S_oeis_a002893.g n = f.map (Int.castRingHom ℚ) := by
    simp [f, OMA.S_oeis_a002893.g, Polynomial.map_sum, Nat.centralBinom]
  have hprim : f.IsPrimitive := by
    apply isPrimitive_iff_isUnit_of_C_dvd.mpr
    intro b hb
    apply isUnit_iff_dvd_one.mpr
    simpa [hc] using (C_dvd_iff_dvd_coeff _ _).mp hb 0
  rw [hm]
  apply (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp
  have hz : ∀ A B : ℤ[X], f = A*B → A.natDegree = 0 → IsUnit A := by
    intro A B hab ha
    have hunit : IsUnit (A.coeff 0) := by
      apply isUnit_iff_dvd_one.mpr
      exact ⟨B.coeff 0, by simpa [coeff_mul] using (show 1 = (A*B).coeff 0 by rw [← hab,hc])⟩
    exact (Polynomial.isUnit_iff).mpr ⟨_,hunit,(eq_C_of_natDegree_eq_zero ha).symm⟩
  refine ⟨fun hu => ?_, ?_⟩
  · have := natDegree_eq_zero_of_isUnit hu
    omega
  · intro A B he
    by_cases ha : A.natDegree = 0
    · exact Or.inl (hz A B he ha)
    by_cases hb : B.natDegree = 0
    · exact Or.inr (hz B A (he.trans (mul_comm _ _)) hb)
    exact (hs A B (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) he).elim

theorem prime_predecessor (n : ℕ) (hn : 1 < n) (hp : (n+1).Prime) :
    Irreducible (OMA.S_oeis_a002893.g n) :=
  from_no_split n (by omega) (SunEnd.noPrimeSplit n hn hp)

/-- Exclude small integral factors whose leading coefficients have exactly one factor of two. -/
def H1 : Prop := ∀ n : ℕ, Even n → 1 < n → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
  ¬ (n+1).Prime → ∀ D : ℤ[X], 0 < D.natDegree → D.natDegree ≤ n - 2 ^ Nat.log 2 n →
  2 ∣ D.leadingCoeff → ¬ 4 ∣ D.leadingCoeff →
  ¬ D ∣ ∑ k ∈ Finset.range (n+1), C (((Nat.choose n k ^ 2 * Nat.centralBinom k : ℕ) : ℤ)) * X^k

/-- Exclude small integral factors with leading coefficient divisible by four. -/
def H2 : Prop := ∀ n : ℕ, Even n → 1 < n → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
  ¬ (n+1).Prime → ∀ D : ℤ[X], 0 < D.natDegree → D.natDegree ≤ n - 2 ^ Nat.log 2 n →
  4 ∣ D.leadingCoeff →
  ¬ D ∣ ∑ k ∈ Finset.range (n+1), C (((Nat.choose n k ^ 2 * Nat.centralBinom k : ℕ) : ℤ)) * X^k

theorem main : H1 → H2 → OMA.R_oeis_a002893_R2.H2 := by
  intro h1 h2 n he hn hnpp
  by_cases hp : (n+1).Prime
  · exact prime_predecessor n hn hp
  let L := 2^Nat.log 2 n
  have hl : L ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hg : n < 2*L := by
    simpa [L,pow_succ,mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) n
  let f : ℤ[X] := ∑ k ∈ Finset.range (n+1),
    C (((Nat.choose n k ^ 2 * Nat.centralBinom k : ℕ) : ℤ)) * X^k
  have hs : ∀ D : ℤ[X], 0 < D.natDegree → D.natDegree ≤ n-L →
      (D.map (Int.castRingHom (ZMod 2))).natDegree = 0 → D ∣ f → False := by
    intro D hpos hsmall hmod hdiv
    by_cases h4 : 4 ∣ D.leadingCoeff
    · exact h2 n he hn hnpp hp D hpos hsmall h4 hdiv
    have hd : 2 ∣ D.leadingCoeff := by
      have hc := coeff_eq_zero_of_natDegree_lt
        (show (D.map (Int.castRingHom (ZMod 2))).natDegree < D.natDegree by omega)
      rw [coeff_map, coeff_natDegree] at hc
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd D.leadingCoeff 2).mp hc
    exact h1 n he hn hnpp hp D hpos hsmall hd h4 hdiv
  apply from_no_split n (by omega)
  intro A B ha hb hab
  have hd := (SunEnd.series n (A*B) hab.symm).1
  rw [natDegree_mul (ne_zero_of_natDegree_gt ha) (ne_zero_of_natDegree_gt hb)] at hd
  obtain ⟨hA,hB⟩ := SunBit.reduce_two n A B hab
  rcases SunBit.large n L (by omega) ⟨_,rfl⟩ hl hg A B hab with h | h
  · exact hs B hb (by omega) hB ⟨A,hab.trans (mul_comm _ _)⟩
  · exact hs A ha (by omega) hA ⟨B,hab⟩

end OMA.R_oeis_a002893_R2_H2_R1
