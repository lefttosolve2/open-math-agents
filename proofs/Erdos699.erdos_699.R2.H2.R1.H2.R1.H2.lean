import OMAReductions.R_Erdos699_erdos_699_R2_H2_R1_H2_R1

/-!
Erdős 699, the two-prime row with `D = 2^a`. The arithmetic argument follows
Plasma AI's [cubic residue groups](https://erdosproblems.ai/wiki/research/erdos_699/remaining/details/cubic_residue_groups).
The target is the second case of [Satoshi-Kusumoto's reduction](https://github.com/lefttosolve2/open-math-agents/pull/238396).
[RainRat's separate reduction](https://github.com/lefttosolve2/open-math-agents/pull/239301)
handles the odd-cubic obstruction when three is coprime to the predecessor.

Write `j + y = 2C + 2`. Two allocations of the prime factors of `C` lead to
impossible congruences modulo eight. In the third, write `C = f g` with
`g ∣ j - 1` and `f ∣ j - 2`. Clearing the middle quotient gives
`8f² - 4fg - g² = 3` and forces the odd cofactor of the row to be one.
Two must then be a square modulo `g`, contradicting the supplementary law
for the Jacobi symbol and the same quadratic identity modulo sixteen.
-/

namespace Erdos699TwoPrimeRow

/-- With only two odd prime factors, at least one of the three consecutive factors
is coprime to the modulus and can be dropped. -/
private theorem pair_dvd {C j : ℕ} (hj : 2 ≤ j) (hodd : ¬ 2 ∣ C)
    (hc : C.primeFactors.card = 2) (hd : C ∣ j * (j - 1) * (j - 2)) :
    C ∣ j * (j - 1) ∨ C ∣ j * (j - 2) ∨ C ∣ (j - 1) * (j - 2) := by
  classical
  by_contra! no
  have pick (x m : ℕ) (hxm : C ∣ x * m) (hm : ¬ C ∣ m) :
      ∃ p, p.Prime ∧ p ∣ C ∧ p ∣ x :=
    Nat.Prime.not_coprime_iff_dvd.mp fun h => hm (h.dvd_of_dvd_mul_left hxm)
  obtain ⟨p, hp, hpc, hpx⟩ := pick j _ (by simpa [mul_assoc] using hd) no.2.2
  obtain ⟨q, hq, hqc, hqx⟩ := pick (j - 1) _ (by simpa [mul_comm, mul_left_comm, mul_assoc] using hd) no.2.1
  obtain ⟨r, hr, hrc, hrx⟩ := pick (j - 2) _ (by simpa [mul_comm] using hd) no.1
  have hpq : p ≠ q := by
    rintro rfl
    have hh := Nat.dvd_sub hpx hqx
    rw [show j - (j - 1) = 1 by omega] at hh
    exact hp.not_dvd_one hh
  have hqr : q ≠ r := by
    rintro rfl
    have hh := Nat.dvd_sub hqx hrx
    rw [show j - 1 - (j - 2) = 1 by omega] at hh
    exact hq.not_dvd_one hh
  have hpr : p ≠ r := by
    rintro rfl
    have hh := Nat.dvd_sub hpx hrx
    rw [show j - (j - 2) = 2 by omega] at hh
    have he := (Nat.dvd_prime Nat.prime_two).mp hh
    rcases he with h | h
    · exact hp.ne_one h
    · exact hodd (h ▸ hpc)
  have hc0 : C ≠ 0 := fun h => hodd (h ▸ dvd_zero _)
  have inc : ({p, q, r} : Finset ℕ) ⊆ C.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨hp, hpc, hc0⟩
    · exact Nat.mem_primeFactors.mpr ⟨hq, hqc, hc0⟩
    · exact Nat.mem_primeFactors.mpr ⟨hr, hrc, hc0⟩
  have hcard := Finset.card_le_card inc
  simp [hpq, hpr, hqr, hc] at hcard

private theorem common_product {C K T : ℤ} (hK : K = 2 * C + 1)
    (hc : C ∣ T) (hk : K ∣ T) : C * K ∣ T := by
  have co : IsCoprime C K := ⟨-2, 1, by rw [hK]; ring⟩
  exact co.mul_dvd hc hk


private theorem unique_multiple {b z : ℤ} (hb : 0 < b) (hz : 0 < z)
    (hlt : z < 2 * b) (h : b ∣ z) : z = b := by
  obtain ⟨q, he⟩ := h
  have hq : 0 < q := pos_of_mul_pos_right (he ▸ hz) hb.le
  rw [he, mul_comm 2] at hlt
  have := lt_of_mul_lt_mul_left hlt hb.le
  rw [he, show q = 1 by omega, mul_one]

/-- In the row divisible by sixteen, reduction modulo eight rules out the
first two allocations of the two prime divisors. -/
private theorem remaining_pair {j y C : ℕ} (hj : 4 ≤ j) (hm : j < C)
    (hs : j + y = 2 * C + 2) (h8 : C % 8 = 7)
    (hc : C.primeFactors.card = 2) (hk : 2*C+1 ∣ 3*j*y)
    (hd : C ∣ j*(j-1)*(j-2)) : C ∣ (j-1)*(j-2) := by
  have hj₁ : 1 ≤ j := by omega
  have hj₂ : 2 ≤ j := by omega
  have H : (j : ℤ) + y = 2*(C : ℤ)+2 := by exact_mod_cast hs
  have Hk : (2*(C : ℤ)+1) ∣ 3*(j : ℤ)*y := by exact_mod_cast hk
  have hcp : (0 : ℤ) < C := by omega
  have hp : 0 < (C : ℤ)*(2*C+1) := by positivity
  have hC : (C : ZMod 8) = -1 := by
    apply (ZMod.natCast_eq_natCast_iff C 7 8).mpr at h8
    exact h8
  have hj8 := congrArg (fun x : ℤ => (x : ZMod 8)) H
  push_cast at hj8
  rcases pair_dvd hj₂ (by omega) hc hd with hh | hh | hh
  · exfalso
    have hZ := Int.natCast_dvd_natCast.mpr hh
    push_cast [Nat.cast_sub hj₁] at hZ
    have h₁ : (2*(C : ℤ)+1) ∣ 3*((j : ℤ)*(j-1)) := by
      rw [show 3*((j : ℤ)*(j-1)) = (2*C+1)*(3*(j : ℤ))-3*j*y by
        linear_combination 3*(j : ℤ)*H]
      exact dvd_sub (dvd_mul_right _ _) Hk
    have hL := common_product rfl (dvd_mul_of_dvd_right hZ (3 : ℤ)) h₁
    have leq : (j : ℤ)*(j-1) ≤ (C : ℤ)*C :=
      mul_le_mul (by omega) (by omega) (by omega) (by positivity)
    have e := unique_multiple hp (show 0 < 3*((j : ℤ)*(j-1)) by
      exact mul_pos (by decide) (mul_pos (by omega) (by omega))) (by nlinarith) hL
    have h := congrArg (fun z : ℤ => (z : ZMod 8)) e
    push_cast at h
    rw [hC] at h
    exact (by decide +kernel : ∀ x : ZMod 8, 3*(x*(x-1)) ≠ (-1)*(2*(-1)+1)) _ h
  · exfalso
    have hZ := Int.natCast_dvd_natCast.mpr hh
    push_cast [Nat.cast_sub hj₂] at hZ
    have hcy : (C : ℤ) ∣ (j : ℤ)*y := by
      rw [show (j : ℤ)*y = (C : ℤ)*(2*(j : ℤ)) - (j : ℤ)*(j-2) by
        linear_combination (j : ℤ)*H]
      exact dvd_sub (dvd_mul_right _ _) hZ
    have hL := common_product rfl (dvd_mul_of_dvd_right hcy (3 : ℤ))
      (show 2*(C : ℤ)+1 ∣ 3*((j : ℤ)*y) by rwa [← mul_assoc])
    have hy : (0 : ℤ) < y := by omega
    have hC₇ : (7 : ℤ) ≤ C := by omega
    have leq : (j : ℤ)*y ≤ ((C : ℤ)+1)^2 := by
      nlinarith [sq_nonneg ((j : ℤ)-y), congrArg (fun v : ℤ => v*v) H]
    have small : 3*((j : ℤ)*y) < 2*((C : ℤ)*(2*C+1)) := by
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ C-7 by omega) (show (0 : ℤ) ≤ C by omega)]
    have e := unique_multiple hp (by positivity) small hL
    have h := congrArg (fun z : ℤ => (z : ZMod 8)) e
    push_cast at h
    rw [hC] at hj8 h
    exact (by decide +kernel : ∀ x y : ZMod 8, x+y = 2*(-1)+2 →
      3*(x*y) ≠ (-1)*(2*(-1)+1)) _ _ hj8 h
  · exact hh

/-- The parity step in the residue-group argument. The congruences determine
the product of the two positive multipliers modulo eight. -/
private theorem residue_cases : ∀ f g l r s : ZMod 8,
    f*g = -1 → 3*l*(2*f*g+2-f*l) = (2*f*g+1)*r →
    f*r = g^2*s+3 →
    2*g*r-3*l*(2*g-l) = 0 ∨ (s = 0 ∧ 2*g*r-3*l*(2*g-l) ≠ 1) := by
  decide +kernel

private theorem group_identity {f g l y : ℤ} (hf : 0 < f) (hg : 0 < g)
    (hx : 4 ≤ f*l) (hy : 4 ≤ y) (hn : f*l+y = 2*f*g+2)
    (h8 : (f*g : ℤ) ≡ -1 [ZMOD 8])
    (hfx : (2*f*g+1) ∣ 3*(f*l)*y)
    (hgx : g ∣ f*l-1) (hgy : g ∣ y-1) :
    3*l = 8*f-2*g ∧ 8*f^2-4*f*g-g^2 = 3 := by
  let K := 2*f*g+1
  have hK : K = 2*f*g+1 := rfl
  have hKpos : 0 < K := by dsimp [K]; positivity
  have hfg : IsCoprime f K := ⟨-(2*g), 1, by dsimp [K]; ring⟩
  have hgg : IsCoprime g K := ⟨-(2*f), 1, by dsimp [K]; ring⟩
  have hr : K ∣ 3*l*y := hfg.symm.dvd_of_dvd_mul_left (by
    change (2*f*g+1) ∣ f*(3*l*y)
    convert hfx using 1; ring)
  obtain ⟨r, hr⟩ := hr
  have hg2 : g^2 ∣ (f*l-1)*(y-1) := by
    simpa [pow_two] using mul_dvd_mul hgx hgy
  have hs0 : g^2 ∣ K*(f*r-3) := by
    rw [show K*(f*r-3) = 3*((f*l-1)*(y-1)) by
      linear_combination -f * hr + 3 * hn - 3 * hK]
    exact dvd_mul_of_dvd_right hg2 _
  obtain ⟨s, hs⟩ := hgg.pow_left.dvd_of_dvd_mul_left hs0
  have hpos : 0 < K*(f*r-3) := by
    rw [show K*(f*r-3) = 3*((f*l-1)*(y-1)) by
      linear_combination -f * hr + 3 * hn - 3 * hK]
    exact mul_pos (by decide) (mul_pos (by omega) (by omega))
  have hspos : 0 < s := by
    rw [hs] at hpos
    exact pos_of_mul_pos_right (pos_of_mul_pos_right hpos hKpos.le) (sq_nonneg g)
  let D := 2*g*r-3*l*(2*g-l)
  have hD : f*D = 6*l-r := by
    dsimp [D]
    linear_combination 3*l*hn - hr - r*hK
  have hlpos : 0 < l := pos_of_mul_pos_right (by omega : 0 < f*l) hf.le
  have hsmall : r < 3*l := by
    apply lt_of_mul_lt_mul_left (a := K) _ hKpos.le
    rw [← hr, mul_comm K (3*l)]
    exact mul_lt_mul_of_pos_left (by omega) (by positivity)
  have hDpos : 0 < D := pos_of_mul_pos_right (by omega : 0 < f*D) hf.le
  have hsq : (r-3*(l-g))^2 = (9-D*s)*g^2 := by
    calc
      _ = (9-D*s)*g^2 + (r*(r-6*l)+D*(g^2*s+3)) := by dsimp [D]; ring
      _ = _ := by rw [← hs]; linear_combination r*hD
  have hDs : D*s ≤ 9 := by
    by_contra! h
    have hn' := mul_neg_of_neg_of_pos (by omega : 9-D*s < 0) (sq_pos_of_pos hg)
    rw [← hsq] at hn'
    exact hn'.not_ge (sq_nonneg _)
  have hA : (f : ZMod 8)*g = -1 := by
    exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ 8).mpr h8
  have hR := congrArg (fun v : ℤ => (v : ZMod 8)) hr
  rw [hK, show y = 2*f*g+2-f*l by omega] at hR
  push_cast at hR
  have hS := congrArg (fun v : ℤ => (v : ZMod 8)) hs
  push_cast at hS
  have cases := residue_cases f g l r s hA hR (by linear_combination hS)
  have hd8 : (8 : ℤ) ∣ D := by
    rcases cases with h | ⟨h,hn1⟩
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd D 8).mp
      dsimp [D]; push_cast; exact h
    · have ds := (ZMod.intCast_zmod_eq_zero_iff_dvd s 8).mp h
      have hs8 : 8 ≤ s := Int.le_of_dvd hspos ds
      have hD1 : D = 1 := by
        by_contra hne
        have := mul_le_mul_of_nonneg_right (by omega : 2 ≤ D) hspos.le
        omega
      apply False.elim
      apply hn1
      have e := congrArg (fun v : ℤ => (v : ZMod 8)) hD1
      dsimp [D] at e; push_cast at e; exact e
  have D8 : D = 8 := by
    have := mul_le_mul_of_nonneg_left (by omega : 1 ≤ s) hDpos.le
    omega
  have s1 : s = 1 := by rw [D8] at hDs; omega
  rw [s1] at hs
  rw [D8] at hD
  rw [D8, s1] at hsq
  have hz : (r-3*(l-g))^2 = g^2 := by simpa using hsq
  have hmod : (f : ZMod 8)*r = 4 := by
    have e := congrArg (fun v : ℤ => (v : ZMod 8)) hs
    push_cast at e
    have aux : ∀ a b : ZMod 8, a*b = -1 → b^2 = 1 := by decide +kernel
    rw [aux _ _ hA] at e
    linear_combination e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz with h | h
  · constructor
    · linarith
    · have he : r = 8*f-4*g := by linarith
      rw [he] at hs
      linarith only [hs]
  · exfalso
    have hzero : r = 8*(f-g) := by linarith
    rw [hzero] at hmod
    push_cast at hmod
    rw [show (8 : ZMod 8) = 0 by decide] at hmod
    simp only [zero_mul, mul_zero] at hmod
    exact (by decide : (0 : ZMod 8) ≠ 4) hmod

/-- The two identities force every odd divisor of both the row and its
column to divide three. -/
private theorem cofactor_one {A : ℕ} {f g l : ℤ}
    (ha : ¬ 2 ∣ A) (hb : ¬ 3 ∣ A)
    (hn : (A : ℤ) ∣ 2*f*g+2) (hx : (A : ℤ) ∣ f*l)
    (hlin : 3*l = 8*f-2*g) (hquad : 8*f^2-4*f*g-g^2 = 3) : A = 1 := by
  have h2 : (A : ℤ) ∣ 2*l := by
    rw [show 2*l = l*(2*f*g+2) - (2*g)*(f*l) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hn _) (dvd_mul_of_dvd_right hx _)
  have h4 : (A : ℤ) ∣ 4*(4*f-g) := by
    rw [show 4*(4*f-g) = 3*(2*l) by linear_combination -2*hlin]
    exact dvd_mul_of_dvd_right h2 _
  have h12 : (A : ℤ) ∣ 12 := by
    rw [show (12 : ℤ) = 12*(2*f*g+2) - (g+2*f)*(4*(4*f-g)) by
      linear_combination 4*hquad]
    exact dvd_sub (dvd_mul_of_dvd_right hn _) (dvd_mul_of_dvd_right h4 _)
  have hd : A ∣ 12 := Int.natCast_dvd_natCast.mp h12
  have hA := Nat.le_of_dvd (by decide : 0 < 12) hd
  interval_cases A <;> norm_num at *

private theorem even_exponent {a B : ℕ} (hn : 2^a = 3*B+1) : Even a := by
  rcases Nat.even_or_odd a with h | ⟨k, hk⟩
  · exact h
  · exfalso
    have h := congrArg (fun x : ℕ => (x : ZMod 3)) hn
    push_cast at h
    rw [hk, pow_add, pow_mul] at h
    rw [show (2 : ZMod 3)^2 = 1 by decide, one_pow, show (3 : ZMod 3) = 0 by decide] at h
    simp only [pow_one, one_mul, zero_mul, zero_add] at h
    exact (by decide : (2 : ZMod 3) ≠ 1) h

/-- Once the row is a square power of two, two is a square modulo the
middle residue group. The supplementary law for the Jacobi symbol now
excludes the quadratic identity from the residue-group argument. -/
private theorem jacobi_obstruction {f g a B : ℕ}
    (hn : 2^a = 2*f*g+2) (hB : 2^a = 3*B+1) (h8 : f*g % 8 = 7)
    (hq : 8*(f : ℤ)^2-4*f*g-(g : ℤ)^2 = 3) : False := by
  have ho : Odd g := by
    rcases Nat.even_or_odd g with ⟨k, hk⟩ | hk
    · obtain ⟨t, ht⟩ : 2 ∣ f*g := ⟨f*k, by rw [hk]; ring⟩
      omega
    · exact hk
  obtain ⟨k, hk⟩ := even_exponent hB
  have hs : ((2:ℤ)^k)^2 = 2*(f : ℤ)*g+2 := by
    have hcast : (2:ℤ)^a = 2*(f : ℤ)*g+2 := by exact_mod_cast hn
    rwa [hk, ← two_mul, Nat.mul_comm 2 k, pow_mul] at hcast
  have heq : jacobiSym 2 g = 1 := by
    have he : (2 : ℤ) ≡ ((2:ℤ)^k)^2 [ZMOD (g : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨2*(f : ℤ), by rw [hs]; ring⟩
    have hcop : Nat.Coprime 2 g := Nat.prime_two.coprime_iff_not_dvd.mpr
      (by obtain ⟨v,hv⟩ := ho; omega)
    have hcop' : ((2:ℤ)^k).gcd g = 1 := by
      change ((2:ℤ)^k).natAbs.gcd g = 1
      simpa using hcop.pow_left k
    exact (jacobiSym.mod_left' he).trans (jacobiSym.sq_one' hcop')
  rw [jacobiSym.at_two ho, ZMod.χ₈_nat_eq_if_mod_eight] at heq
  have hg8 : g % 8 = 1 ∨ g % 8 = 7 := by split_ifs at heq <;> simp_all
  have modzero (u : ℤ) (h : 16 ∣ u) : (u : ZMod 16) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  have hfg : (16 : ℤ) ∣ 2*((f : ℤ)*g+1) := by
    have ht : ((f : ℤ)*g) % 8 = 7 := by exact_mod_cast h8
    omega
  have hm := modzero _ hfg
  push_cast at hm
  have hgmod : 2*(g : ZMod 16) = 2 ∨ 2*(g : ZMod 16) = -2 := by
    rcases hg8 with hg8 | hg8
    · have h := modzero (2*(g : ℤ)-2) (by omega)
      push_cast at h
      left; linear_combination h
    · have h := modzero (2*(g : ℤ)+2) (by omega)
      push_cast at h
      right; linear_combination h
  have e := congrArg (fun x : ℤ => (x : ZMod 16)) hq
  push_cast at e
  exact (by decide +kernel : ∀ f g : ZMod 16, 2*(f*g+1) = 0 →
    (2*g = 2 ∨ 2*g = -2) → 8*f^2-4*f*g-g^2 ≠ 3) f g hm hgmod e

private theorem large_exponent {a A B C : ℕ} (ha : 2 ≤ a) (hA : ¬2 ∣ A)
    (hn : 2^a*A = 2*C+2) (hb : 2^a*A = 3*B+1)
    (hs : 4*B < 2^a*2^a) (hc : C.primeFactors.card = 2) : 4 ≤ a := by
  by_contra h
  rcases show a = 2 ∨ a = 3 by omega with h | h <;> subst a <;> norm_num at hn hb hs
  · have : C = 1 := by omega
    simp [this] at hc
  · have : C = 19 := by omega
    subst C
    exact (by decide +kernel : (19 : ℕ).primeFactors.card ≠ 2) hc

private theorem close_row {a A B C t : ℕ}
    (ha : 2 ≤ a) (hA₂ : ¬2 ∣ A) (hA₃ : ¬3 ∣ A)
    (hc : C.primeFactors.card = 2) (hn : 2^a*A=2*C+2) (hB : 2^a*A=3*B+1)
    (hj : 4 ≤ A*t) (hm : A*t < C) (ht : 2*t<2^a)
    (hsize : 4*B<2^a*2^a) (hb : B ∣ t*(2^a-t))
    (hd : C ∣ A*t*(A*t-1)*(A*t-2)) : False := by
  let j := A*t
  let y := A*(2^a-t)
  change 4 ≤ j at hj
  change j < C at hm
  have hadd : t+(2^a-t) = 2^a := by omega
  have hs : j+y = 2*C+2 := by
    dsimp [j,y]
    rw [← Nat.mul_add, hadd, Nat.mul_comm, hn]
  have ha4 := large_exponent ha hA₂ hn hB hsize hc
  have h16 : 16 ∣ 2^a := pow_dvd_pow 2 ha4
  have hn16 : 16 ∣ 2*C+2 := hn ▸ dvd_mul_of_dvd_left h16 A
  have h8 : C%8 = 7 := by omega
  have hk : 2*C+1 ∣ 3*j*y := by
    obtain ⟨v,hv⟩ := hb
    refine ⟨A^2*v, ?_⟩
    rw [show 2*C+1=3*B by omega]
    dsimp [j,y]
    linear_combination 3*A^2*hv
  have hp := remaining_pair hj hm hs h8 hc hk hd
  obtain ⟨g, f, hg1, hf2, he⟩ := exists_dvd_and_dvd_of_dvd_mul hp
  have hfg : C = f*g := by simpa [mul_comm] using he
  have hfp : 0 < f := by
    by_contra! z
    rw [show f=0 by omega, zero_mul] at hfg
    omega
  have hgp : 0 < g := by
    by_contra! z
    rw [show g=0 by omega, mul_zero] at hfg
    omega
  obtain ⟨m,hmul⟩ := hf2
  have J : (j : ℤ) = (f : ℤ)*m+2 := by
    exact_mod_cast (show j = f*m+2 by omega)
  have S : (j : ℤ)+y = 2*(f : ℤ)*g+2 := by
    exact_mod_cast (show j+y = 2*f*g+2 by rw [hs,hfg]; ring)
  let l : ℤ := 2*(g : ℤ)-m
  have X : (y : ℤ) = f*l := by dsimp [l]; linear_combination S - J
  have G : (g : ℤ) ∣ (j : ℤ)-1 := by
    simpa only [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one] using
      (Int.natCast_dvd_natCast.mpr hg1)
  have G' : (g : ℤ) ∣ f*l-1 := by
    rw [← X, show (y : ℤ)-1 = (g : ℤ)*(2*f)-((j : ℤ)-1) by linear_combination S]
    exact dvd_sub (dvd_mul_right _ _) G
  have D : 2*(f : ℤ)*g+1 ∣ 3*(f*l)*j := by
    rw [← X]
    rw [hfg, ← mul_assoc] at hk
    exact_mod_cast (show 2*f*g+1 ∣ 3*y*j by simpa only [mul_right_comm] using hk)
  have R : (f : ℤ)*g ≡ -1 [ZMOD 8] := by
    change ((f : ℤ)*g)%8 = 7
    rw [hfg] at h8
    exact_mod_cast h8
  obtain ⟨hl,hq⟩ := group_identity (by exact_mod_cast hfp) (by exact_mod_cast hgp)
    (by rw [← X]; omega) (by exact_mod_cast hj) (by rw [← X]; omega) R D G' G
  have hAn : (A : ℤ) ∣ 2*(f : ℤ)*g+2 := by
    have e : A ∣ 2*C+2 := hn ▸ dvd_mul_left A _
    rw [hfg, ← mul_assoc] at e
    exact_mod_cast e
  have hAx : (A : ℤ) ∣ f*l := X ▸ Int.natCast_dvd_natCast.mpr (dvd_mul_right A (2^a-t))
  have hA := cofactor_one hA₂ hA₃ hAn hAx hl hq
  rw [hA,mul_one] at hn hB
  apply jacobi_obstruction (f:=f) (g:=g) (a:=a) (B:=B) _ hB _ hq
  · rw [hn,hfg]; ring
  · rwa [← hfg]

end Erdos699TwoPrimeRow

theorem OMA.solution : OMA.R_Erdos699_erdos_699_R2_H2_R1_H2_R1.H2 := by
  intro a A B C t
  dsimp only
  intro ha hA₂ hA₃ _ _ _ _ hc hn hB hj hm _ ht hsize hb hd _
  exact Erdos699TwoPrimeRow.close_row ha hA₂ hA₃ hc hn hB hj hm ht hsize hb hd
