import OMAStatements.S_mo_515053
import Mathlib

-- uses note #754437
-- uses note #751557
/-!
# An exact cofactor search for four signed fifth powers

Credit to @ordinarybob for the pair test and local observations in notes
#754437 and #751557. The registered statement is by @shc261392.

After choosing the two nonzero bases a,b let R = 1 - a^5 - b^5.
Only positive divisors q of |R| need be tested. Set s = R/q. Discard a
cofactor if it contains a prime p outside 5 and 1 mod 5 with exponent
1, 2 or 3. Indeed such a prime forces BOTH unchosen bases to vanish
modulo p, and the cofactor is homogeneous of degree four.

The two square tests in H1 then determine r (nonnegative) and the
absolute difference of the remaining bases. No signed pair enumeration
or guessed height bound is needed for each a,b. H2 is a general
integer reconstruction problem, independent of fifth powers.

The reverse implication to H1 is proved below, to check that the filters
never exclude all orderings of a witness. Existence in H1 remains open.
-/

namespace OMA.R_mo_515053_R1

/-- Open search. For each a,b both the divisor and square tests are finite. -/
def H1 : Prop := ∃ a b s q r : ℤ,
    a*b ≠ 0 ∧ 5 ∣ a ∧ 11 ∣ a*b ∧
    s ≠ 0 ∧ 0 < q ∧ 1 - a^5 - b^5 = s*q ∧
    (a+b+s) % 30 = 1 ∧ s^4 ≤ 16*q ∧
    (∀ p : ℕ, p.Prime → p ≠ 5 → ¬ 5 ∣ p - 1 → (p : ℤ) ∣ q → (p : ℤ)^4 ∣ q) ∧
    0 ≤ r ∧ 5*r^2 = s^4 + 4*q ∧ IsSquare (2*r-s^2) ∧ r ≠ s^2

/-- Reconstruct a pair of integers from its sum and squared norm. -/
def H2 : Prop := ∀ s r : ℤ, IsSquare (2*r-s^2) →
    ∃ x y : ℤ, x+y = s ∧ x^2+y^2 = r


/-- A prime outside 5 and 1 mod 5 can occur in the quartic cofactor
only through a common factor of both bases. -/
theorem forced (x y : ℤ) (p : ℕ) (hp : p.Prime) (hne : p ≠ 5)
    (hbad : ¬ 5 ∣ p - 1)
    (hd : (p : ℤ) ∣ x^4-x^3*y+x^2*y^2-x*y^3+y^4) :
    (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  let : Fact p.Prime := ⟨hp⟩
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hd
  push_cast at h
  let a : ZMod p := x
  let b : ZMod p := y
  change a^4-a^3*b+a^2*b^2-a*b^3+b^4 = 0 at h
  have fifth : a^5 = (-b)^5 := by linear_combination (a+b)*h
  have he : a = -b := by
    by_cases hb : -b = 0
    · rw [hb] at fifth ⊢
      simpa using fifth
    have hpow : (a / -b)^5 = 1 := by
      rw [div_pow, fifth, div_self (pow_ne_zero _ hb)]
    have hn : a / -b ≠ 0 := fun hz => by simp [hz] at hpow
    have hc : Nat.Coprime 5 (p-1) := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr hbad
    have ho := ZMod.orderOf_dvd_card_sub_one hn
    obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime (hc.of_dvd_right ho)
    rw [hpow, one_pow] at hm
    exact (div_eq_one_iff_eq hb).mp hm.symm
  have hp5 : (5 : ZMod p) ≠ 0 := by
    intro z
    have dvd : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using z)
    exact hne ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp dvd)
  have hq : (5 : ZMod p)*b^4 = 0 := by
    rw [he] at h
    linear_combination h
  have hb : b = 0 := by simpa using (mul_eq_zero.mp hq).resolve_left hp5
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨show a = 0 by rw [he, hb, neg_zero], hb⟩

theorem cofactor_sieve (x y : ℤ) (p : ℕ) (hp : p.Prime) (hne : p ≠ 5)
    (hbad : ¬ 5 ∣ p - 1)
    (hd : (p : ℤ) ∣ x^4-x^3*y+x^2*y^2-x*y^3+y^4) :
    (p : ℤ)^4 ∣ x^4-x^3*y+x^2*y^2-x*y^3+y^4 := by
  obtain ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩ := forced x y p hp hne hbad hd
  exact ⟨u^4-u^3*v+u^2*v^2-u*v^3+v^4, by ring⟩

private theorem residue5 (n : ℤ) :
    5 ∣ n ∨ n^5 % 25 = 1 ∨ n^5 % 25 = 7 ∨ n^5 % 25 = 18 ∨ n^5 % 25 = 24 := by
  have he : n ^ 5 % 25 = (n % 25)^5 % 25 :=
    Int.ModEq.pow 5 (show n ≡ n % 25 [ZMOD 25] from (Int.emod_emod n 25).symm)
  rw [he]
  have lo := Int.emod_nonneg n (by decide : (25 : ℤ) ≠ 0)
  have hi := Int.emod_lt_of_pos n (by decide : (0 : ℤ) < 25)
  generalize h : n % 25 = z at lo hi ⊢
  interval_cases z <;> norm_num <;> omega

private theorem residue11 (n : ℤ) :
    11 ∣ n ∨ n^5 % 11 = 1 ∨ n^5 % 11 = 10 := by
  have he : n ^ 5 % 11 = (n % 11)^5 % 11 :=
    Int.ModEq.pow 5 (show n ≡ n % 11 [ZMOD 11] from (Int.emod_emod n 11).symm)
  rw [he]
  have lo := Int.emod_nonneg n (by decide : (11 : ℤ) ≠ 0)
  have hi := Int.emod_lt_of_pos n (by decide : (0 : ℤ) < 11)
  generalize h : n % 11 = z at lo hi ⊢
  interval_cases z <;> norm_num
  omega

set_option maxHeartbeats 1200000 in
theorem sieves (a b x y : ℤ) (e : a^5+b^5+x^5+y^5 = 1) :
    (5 ∣ a ∨ 5 ∣ b ∨ 5 ∣ x ∨ 5 ∣ y) ∧ (11 ∣ a ∨ 11 ∣ b ∨ 11 ∣ x ∨ 11 ∣ y) := by
  constructor
  · have := residue5 a
    have := residue5 b
    have := residue5 x
    have := residue5 y
    omega
  · have := residue11 a
    have := residue11 b
    have := residue11 x
    have := residue11 y
    omega

theorem pair_id (x y : ℤ) :
    5*(x^2+y^2)^2 = (x+y)^4 + 4*(x^4-x^3*y+x^2*y^2-x*y^3+y^4) := by ring

theorem no_unit (a b : ℤ) (hab : a*b ≠ 0) (h : a^5+b^5=1) : False := by
  let q := a^4-a^3*b+a^2*b^2-a*b^3+b^4
  have hm : (a+b)*q=1 := by unfold q; linear_combination h
  have hs : (a+b)^2=1 := by
    rw [sq_eq_one_iff]
    exact Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨q,hm.symm⟩)
  have hu : q=1 ∨ q= -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨a+b,by rw [mul_comm,hm]⟩)
  have ha : 1 ≤ a^2 := by have : a ≠ 0 := left_ne_zero_of_mul hab; nlinarith [sq_pos_of_ne_zero this]
  have hb : 1 ≤ b^2 := by have : b ≠ 0 := right_ne_zero_of_mul hab; nlinarith [sq_pos_of_ne_zero this]
  have he : 5*(a^2+b^2)^2 = (a+b)^4 + 4*q := pair_id a b
  rw [show (a+b)^4 = 1 by rw [show (4:ℕ)=2*2 by decide,pow_mul,hs,one_pow]] at he
  rcases hu with hq | hq <;> nlinarith [sq_nonneg (a^2+b^2-2)]

theorem fifth_mod (x : ℤ) : x^5 % 30 = x % 30 := by
  have he : x^5 % 30 = (x%30)^5 % 30 :=
    Int.ModEq.pow 5 (show x ≡ x % 30 [ZMOD 30] from (Int.emod_emod x 30).symm)
  rw [he]
  have lo := Int.emod_nonneg x (by decide : (30 : ℤ) ≠ 0)
  have hi := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 30)
  interval_cases x % 30 <;> norm_num

private theorem ordered (a b x y : ℤ) (h5 : 5 ∣ a) (h11 : 11 ∣ a*b)
    (h : a^5+b^5+x^5+y^5 = 1) (hn : a*b*x*y ≠ 0) : H1 := by
  have hab : a*b ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hn)
  have hxy : x*y ≠ 0 := mul_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul hn))
    (right_ne_zero_of_mul hn)
  have hs : x+y ≠ 0 := by
    intro e
    have ey : y = -x := by omega
    rw [ey] at h
    apply no_unit a b hab
    linear_combination h
  let q := x^4-x^3*y+x^2*y^2-x*y^3+y^4
  have width : (x+y)^4 ≤ 16*q := by
    have w : 16*q - (x+y)^4 = 10*((x+y)*(x-y))^2 + 5*(x-y)^4 := by unfold q; ring
    exact sub_nonneg.mp (w.symm ▸ (by positivity : 0 ≤ 10*((x+y)*(x-y))^2 + 5*(x-y)^4))
  refine ⟨a,b,x+y,q,x^2+y^2,hab,h5,h11,hs,?_,?_,?_,width,
    cofactor_sieve x y,by positivity,pair_id x y,⟨x-y,by ring⟩,?_⟩
  · have : 0 < (x+y)^4 := by positivity
    omega
  · unfold q
    linear_combination -h
  · have := fifth_mod a
    have := fifth_mod b
    have := fifth_mod x
    have := fifth_mod y
    omega
  · intro e
    apply hxy
    nlinarith

private theorem select11 (a b x y : ℤ) (h5 : 5 ∣ a)
    (h : a^5+b^5+x^5+y^5 = 1) (hn : a*b*x*y ≠ 0) : H1 := by
  rcases (sieves a b x y h).2 with ha | hb | hx | hy
  · exact ordered a b x y h5 (dvd_mul_of_dvd_left ha b) h hn
  · exact ordered a b x y h5 (dvd_mul_of_dvd_right hb a) h hn
  · apply ordered a x b y h5 (dvd_mul_of_dvd_right hx a)
    · linear_combination h
    · simpa only [mul_assoc, mul_comm, mul_left_comm] using hn
  · apply ordered a y b x h5 (dvd_mul_of_dvd_right hy a)
    · linear_combination h
    · simpa only [mul_assoc, mul_comm, mul_left_comm] using hn

/-- Completeness of the filtered search up to permutation. -/
theorem necessary (a b x y : ℤ) (h : a^5+b^5+x^5+y^5 = 1)
    (hp : 1 < |a*b*x*y|) : H1 := by
  have hn : a*b*x*y ≠ 0 := by intro e; simp [e] at hp
  rcases (sieves a b x y h).1 with ha | hb | hx | hy
  · exact select11 a b x y ha h hn
  · apply select11 b a x y hb
    · linear_combination h
    · simpa only [mul_assoc, mul_comm, mul_left_comm] using hn
  · apply select11 x a b y hx
    · linear_combination h
    · simpa only [mul_assoc, mul_comm, mul_left_comm] using hn
  · apply select11 y a b x hy
    · linear_combination h
    · simpa only [mul_assoc, mul_comm, mul_left_comm] using hn


theorem main : H1 → H2 → type_of% @OMA.S_mo_515053.main := by
  rintro ⟨a,b,s,q,r,hab,ha,_,_,_,he,_,_,_,_,hq,hs,hn⟩ decode
  obtain ⟨x,y,hxy,hr⟩ := decode s r hs
  subst s
  subst r
  refine ⟨a,b,x,y,?_,?_⟩
  · have four : 4 * (a^5+b^5+x^5+y^5-1) = 0 := by
      linear_combination -4*he + (x+y)*hq
    omega
  · have hprod : x*y ≠ 0 := by
      intro h0
      apply hn
      nlinarith
    have hne : a*b*x*y ≠ 0 := by
      rw [mul_assoc (a*b) x y]
      exact mul_ne_zero hab hprod
    have hd : 5 ∣ a*b*x*y :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha b) x) y
    rcases le_total 0 (a*b*x*y) with h | h
    · rw [abs_of_nonneg h]
      omega
    · rw [abs_of_nonpos h]
      omega

end OMA.R_mo_515053_R1
