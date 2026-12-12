import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1
import Mathlib

namespace BealLayers

private theorem odd_chord_growth {x z n : ℕ} (hx : 0 < x) (hz : x < z) (hn : 1 < n) :
    n < ∑ i ∈ Finset.range n, z^i * x^(n-1-i) := by
  have hz0 : 0 < z := by omega
  have h := Finset.sum_lt_sum (s := Finset.range n) (f := fun _ => 1)
    (g := fun i => z^i * x^(n-1-i))
    (fun i _ => Nat.mul_pos (Nat.pow_pos hz0) (Nat.pow_pos hx))
    (show ∃ i ∈ Finset.range n, 1 < z^i * x^(n-1-i) from by
      refine ⟨1, Finset.mem_range.mpr hn, ?_⟩
      have hp : 0 < x^(n-1-1) := by positivity
      rw [pow_one]
      nlinarith)
  simpa using h

/-- An odd-power chord of prime-power length has consecutive primitive endpoints. -/
theorem odd_prime_power_chord_consecutive {x z n q k : ℕ}
    (hx : 0 < x) (hz : x < z) (cop : x.Coprime z) (hn : 1 < n)
    (ho : Odd n) (hq : q.Prime) (eqn : z^n - x^n = q^k) : z = x + 1 := by
  let S := ∑ i ∈ Finset.range n, z^i * x^(n-1-i)
  have hS : n < S := odd_chord_growth hx hz hn
  have fac : S * (z-x) = q^k := (geom_sum₂_mul_of_ge hz.le n).trans eqn
  by_contra hgap
  have hdgt : 1 < z-x := by omega
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hq).mp
    (show z-x ∣ q^k from fac ▸ dvd_mul_left _ _)
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hq).mp
    (show S ∣ q^k from fac ▸ dvd_mul_right _ _)
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha; omega
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb; omega
  have hqd : q ∣ z-x := ha ▸ dvd_pow_self _ ha0
  have hqs : q ∣ S := hb ▸ dvd_pow_self _ hb0
  have hqz : ¬q ∣ z := by
    intro hd
    exact (Nat.not_coprime_of_dvd_of_dvd hq.one_lt ((Nat.dvd_sub_iff_right hz.le hd).mp hqd) hd) cop
  have hqx : ¬q ∣ x := by
    intro hd
    exact hqz ((Nat.dvd_sub_iff_left hz.le hd).mp hqd)
  have hzint : (q:ℤ) ∣ (z:ℤ) - x := by
    rw [← Int.natCast_sub hz.le]
    exact_mod_cast hqd
  have hsint : (q:ℤ) ∣ ∑ i ∈ Finset.range n, (z:ℤ)^i * (x:ℤ)^(n-1-i) := by
    dsimp [S] at hqs
    exact_mod_cast hqs
  have hdint := (dvd_geom_sum₂_iff_of_dvd_sub hzint).mp hsint
  have hqn : q ∣ n := by
    have hprod : q ∣ n * x^(n-1) := by exact_mod_cast hdint
    exact (hq.dvd_mul.mp hprod).resolve_right (fun h => hqx (hq.dvd_of_dvd_pow h))
  have hqo : Odd q := hq.odd_of_ne_two (by rintro rfl; exact ho.not_two_dvd_nat hqn)
  let : Fact q.Prime := ⟨hq⟩
  have val := padicValNat.pow_sub_pow hqo hz hqd hqz (by omega : n ≠ 0)
  rw [eqn, ha, padicValNat.prime_pow, padicValNat.prime_pow] at val
  have hbound : q^k ≤ (z-x)*n := by
    rw [val, pow_add, ← ha]
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (by omega) pow_padicValNat_dvd)
  rw [← fac, Nat.mul_comm (z-x), Nat.mul_le_mul_right_iff (by omega : 0 < z-x)] at hbound
  omega

private theorem wide_power_chord {x z n : ℕ} (hx : 0 < x) (hz : x < z) (hn : 1 < n) :
    1 < z^n - x^n := by
  have h := odd_chord_growth hx hz hn
  have hf := geom_sum₂_mul_of_ge hz.le n
  have hd : 0 < z - x := by omega
  nlinarith

/-- Composite odd exponents introduce an intermediate chord wider than one. -/
theorem prime_exponent_of_odd_prime_power_chord {x z n q k : ℕ}
    (hx : 0 < x) (hz : x < z) (cop : x.Coprime z) (hn : 1 < n)
    (ho : Odd n) (hq : q.Prime) (eqn : z^n - x^n = q^k) : n.Prime := by
  by_contra hnp
  obtain ⟨m, ⟨d, hd⟩, hm, hmn⟩ := (Nat.not_prime_iff_exists_dvd_lt hn).mp hnp
  have hd2 : 1 < d := by
    by_contra! he
    interval_cases d <;> simp_all
  have hmo : Odd m := by
    apply Nat.not_even_iff_odd.mp
    intro he
    exact ho.not_two_dvd_nat ((even_iff_two_dvd.mp he).trans ⟨d, hd⟩)
  have he : (z^d)^m - (x^d)^m = q^k := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm d m, ← hd]
    exact eqn
  have hc := odd_prime_power_chord_consecutive (Nat.pow_pos hx)
    (Nat.pow_lt_pow_left hz (by omega : d ≠ 0)) ((cop.pow_left d).pow_right d) hm hmo hq he
  have hg := wide_power_chord hx hz hd2
  omega

/-- The endpoint quotient on a surviving odd chord has order exactly n modulo q. -/
theorem order_dvd_prime_power_chord {x z n q k : ℕ}
    (hx : 0 < x) (hz : x < z) (cop : x.Coprime z) (hn : 1 < n)
    (ho : Odd n) (hq : q.Prime) (eqn : z^n - x^n = q^k) : n ∣ q-1 := by
  have hp := prime_exponent_of_odd_prime_power_chord hx hz cop hn ho hq eqn
  have hc := odd_prime_power_chord_consecutive hx hz cop hn ho hq eqn
  have hk : k ≠ 0 := by
    rintro rfl
    have := wide_power_chord hx hz hn
    simp at eqn
    omega
  let : Fact n.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let u := (z : ZMod q) / x
  have he : x^n + q^k = z^n := by
    have hle := Nat.pow_le_pow_left hz.le n
    omega
  have he' := congrArg (fun t : ℕ => (t : ZMod q)) he
  push_cast at he'
  have same : (x : ZMod q)^n = (z : ZMod q)^n := by simpa [hk] using he'
  have hdiff : (z : ZMod q) = x + 1 := by rw [hc, Nat.cast_add, Nat.cast_one]
  have hunit (v w : ZMod q) (hs : v^n = w^n) (hv : v = 0) : w = 0 := by
    rw [hv, zero_pow hp.ne_zero] at hs
    by_contra h
    exact pow_ne_zero n h hs.symm
  have hx0 : (x : ZMod q) ≠ 0 := by
    intro h
    have h' := hunit _ _ same h
    simp [h,h'] at hdiff
  have hz0 : (z : ZMod q) ≠ 0 := by
    intro h
    exact hx0 (hunit _ _ same.symm h)
  have hpow : u ^ n = 1 := by
    dsimp [u]
    rw [div_pow, ← same, div_self (pow_ne_zero n hx0)]
  have hne : u ≠ 1 := by
    intro h
    have heq := (div_eq_one_iff_eq hx0).mp h
    rw [heq] at hdiff
    simp at hdiff
  have hord := orderOf_eq_prime hpow hne
  exact hord ▸ ZMod.orderOf_dvd_card_sub_one (div_ne_zero hz0 hx0)

private theorem mersenne_not_proper_power {a n k : ℕ} (ha : 1 < a) (hn : 1 < n)
    (hk : 1 < k) : a^k + 1 ≠ 2^n := by
  intro he
  have hfour : 4 ∣ a^k+1 := by rw [he]; exact pow_dvd_pow 2 hn
  have haodd : Odd a := by
    apply Nat.not_even_iff_odd.mp
    intro hea
    have h2 := (even_iff_two_dvd.mp hea).trans (dvd_pow_self a (by omega : k ≠ 0))
    have had : 2 ∣ a^k + 1 := (by decide : 2 ∣ 4).trans hfour
    exact (by decide : ¬ (2 ∣ 1)) ((Nat.dvd_add_right h2).mp had)
  have hkodd : Odd k := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨m,hm⟩
    have heq : a^k = (a^m)^2 := by rw [hm, pow_add, pow_two]
    rw [heq, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod (a^m)] at hfour
    have hh := Nat.mod_lt (a^m) (by decide : 0 < 4)
    interval_cases hu : a^m % 4 <;> norm_num at hfour
  have hdiv : a+1 ∣ 2^n := by
    rw [← he]
    simpa using hkodd.nat_add_dvd_pow_add_pow (x := a) (y := 1)
  obtain ⟨d, _, hd⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
  have haEven : 2 ∣ a+1 := even_iff_two_dvd.mp (haodd.add_odd odd_one)
  have hsub : (2:ℤ) ∣ (a:ℤ) - (-1:ℤ) := by
    rw [sub_neg_eq_add]
    exact_mod_cast haEven
  have hnot : ¬ (2:ℤ) ∣ (a:ℤ) := by exact_mod_cast haodd.not_two_dvd_nat
  have hK : ¬ (2:ℤ) ∣ (k:ℤ) := by exact_mod_cast hkodd.not_two_dvd_nat
  have hv := emultiplicity_pow_sub_pow_of_prime Int.prime_two hsub hnot hK
  have hi : (a:ℤ)^k - (-1:ℤ)^k = (2:ℤ)^n := by
    rw [hkodd.neg_one_pow, sub_neg_eq_add]
    exact_mod_cast he
  have hd' : (a:ℤ) - (-1:ℤ) = (2:ℤ)^d := by
    rw [sub_neg_eq_add]
    exact_mod_cast hd
  rw [hi, hd', emultiplicity_pow_self_of_prime Int.prime_two,
    emultiplicity_pow_self_of_prime Int.prime_two] at hv
  have hh : n = d := by exact_mod_cast hv
  have hbad : a^k = a := by rw [hh, ← hd] at he; omega
  have hlt : a^1 < a^k := Nat.pow_lt_pow_right ha hk
  simp [hbad] at hlt

private theorem large_square_gap_not_prime_power {x q k : ℕ} (hx : 3 < x) (hq : q.Prime) :
    x^2 - 1 ≠ q^k := by
  intro he
  have hadd : x - 1 + 1 = x := by omega
  have hfac : (x-1)*(x+1) = q^k := by
    have hle : 1 ≤ x^2 := by nlinarith
    have hx2 := Nat.sub_add_cancel hle
    nlinarith
  obtain ⟨d, _, hd⟩ := (Nat.dvd_prime_pow hq).mp
    (show x-1 ∣ q^k from hfac ▸ dvd_mul_right _ _)
  obtain ⟨f, _, hf⟩ := (Nat.dvd_prime_pow hq).mp
    (show x+1 ∣ q^k from hfac ▸ dvd_mul_left _ _)
  have hd' : d ≠ 0 := by rintro rfl; simp at hd; omega
  have hf' : f ≠ 0 := by rintro rfl; simp at hf; omega
  have qd : q ∣ x-1 := hd ▸ dvd_pow_self _ hd'
  have qf : q ∣ x+1 := hf ▸ dvd_pow_self _ hf'
  have hs : x+1 = x-1+2 := by omega
  have q2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp <| by
    rw [hs] at qf
    exact (Nat.dvd_add_right qd).mp qf
  subst q
  have hd2 : 2 ≤ d := by by_contra! h; interval_cases d <;> norm_num at hd <;> omega
  have hf2 : 2 ≤ f := by by_contra! h; interval_cases f <;> norm_num at hf <;> omega
  have dx : 4 ∣ x-1 := hd ▸ pow_dvd_pow 2 hd2
  have fx : 4 ∣ x+1 := hf ▸ pow_dvd_pow 2 hf2
  rw [hs] at fx
  exact (by decide : ¬ (4 ∣ 2)) ((Nat.dvd_add_right dx).mp fx)

/-- On the unit-input face, a prime-power other base cannot bridge the gap
between 1 and any perfect power with exponent at least three. -/
theorem unit_input_prime_power_exclusion {q k z n : ℕ} (hq : q.Prime)
    (hk : 2 ≤ k) (hn : 3 ≤ n) : 1 + q^k ≠ z^n := by
  intro he
  have hqpos := Nat.pow_pos (n := k) hq.pos
  have hz : 1 < z := by
    by_contra! he'
    interval_cases z <;> simp_all [show n ≠ 0 by omega]
  rcases Nat.even_or_odd n with hne | hno
  · obtain ⟨m, hm⟩ := hne
    have h2 : 2 ≤ m := by omega
    have hz2 : 3 < z^m := by
      have hi := Nat.pow_le_pow_left (show 2 ≤ z by omega) 2
      have hj := Nat.pow_le_pow_right (by omega : 0 < z) h2
      omega
    apply large_square_gap_not_prime_power (k := k) hz2 hq
    have heq : z^n = (z^m)^2 := by rw [hm, pow_add, pow_two]
    omega
  · have hd : z^n - 1^n = q^k := by simp; omega
    have hz' := odd_prime_power_chord_consecutive (by decide : 0 < 1) hz
      (Nat.coprime_one_left _) (by omega) hno hq hd
    have hz2 : z = 2 := by omega
    exact mersenne_not_proper_power (n := n) hq.one_lt (by omega) hk
      (by simpa [hz2, add_comm] using he)

/-- This version uses the base marks directly, independent of the exponent
signature and of the size of either base. -/
theorem unit_input_prime_power_base {b c j r : ℕ} (hj : 2 ≤ j) (hr : 3 ≤ r)
    (hb : ∃ q d : ℕ, q.Prime ∧ 0 < d ∧ b = q^d) : 1 + b^j ≠ c^r := by
  obtain ⟨q,d,hq,hd,rfl⟩ := hb
  rw [← pow_mul]
  exact unit_input_prime_power_exclusion hq (by nlinarith : 2 ≤ d*j) hr

end BealLayers



namespace BealLayers

private theorem cubic_trace_expansion {R : Type*} [CommRing R] (u v : R) (hs : u+v=1)
    (n : ℕ) : ∃ t : R, 2*(u^(n+3)+v^(n+3)) =
      2 - 2*((n:R)+3)*(u*v) + ((n:R)+3)*(n:R)*(u*v)^2 + t*(u*v)^3 := by
  let P (k:ℕ) := ∃ t : R, 2*(u^(k+3)+v^(k+3)) =
      2 - 2*((k:R)+3)*(u*v) + ((k:R)+3)*(k:R)*(u*v)^2 + t*(u*v)^3
  have hv : v = 1-u := by linear_combination hs
  suffices ∀ k : ℕ, P k ∧ P (k+1) from (this n).1
  intro k
  induction k with
  | zero =>
    constructor <;> use 0 <;> rw [hv] <;> norm_num <;> ring
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    obtain ⟨s,hs₀⟩ := ih.1
    obtain ⟨t,hs₁⟩ := ih.2
    use t-((n:R)+3)*(n:R)-s*(u*v)
    have he : 2*(u^(n+5)+v^(n+5)) =
        2*(u^(n+4)+v^(n+4)) - (u*v)*(2*(u^(n+3)+v^(n+3))) := by
      rw [show n+5=n+4+1 by omega, show n+4=n+3+1 by omega]
      simp only [pow_succ]
      linear_combination (2*u^(n+3)*u + 2*v^(n+3)*v)*hs
    change 2*(u^(n+5)+v^(n+5)) = _
    rw [he, hs₁, hs₀]
    push_cast
    ring

private theorem six_unit_difference {R : Type*} [CommRing R] [IsDomain R] (e : R)
    (h : e^6=1) (hne : e≠1) : e-1 ∣ 6 := by
  have hv : (e-1)*(e^5+e^4+e^3+e^2+e+1)=0 := by linear_combination h
  have hv' := (mul_eq_zero.mp hv).resolve_left (sub_ne_zero.mpr hne)
  exact ⟨-(e^4+2*e^3+3*e^2+4*e+5), by linear_combination hv'⟩

private theorem cubic_trace_obstruction {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (u v : R) (hs : u+v=1) {q p : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (hqu : ¬IsUnit (q:R)) (hqd : (q:R) ∣ u*v) (hp : p.Prime) (hp3 : 3 ≤ p)
    (hD : u*v ≠ 0) (he6 : (u^p+v^p)^6=1) : False := by
  obtain ⟨t,ht⟩ := cubic_trace_expansion u v hs (p-3)
  rw [Nat.sub_add_cancel hp3] at ht
  have hcast : ((p-3 : ℕ):R)+3=(p:R) := by exact_mod_cast Nat.sub_add_cancel hp3
  rw [hcast] at ht
  let D := u*v
  let E := u^p+v^p
  change 2*E = 2-2*(p:R)*D+(p:R)*((p-3:ℕ):R)*D^2+t*D^3 at ht
  have hd12 : ¬(q:R) ∣ 12 := by
    have hq2 : q ≠ 2 := by omega
    have hq3' : q ≠ 3 := by omega
    have h2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
    have h3 := (Nat.coprime_primes hq Nat.prime_three).mpr hq3'
    have hq12 : q.Coprime 12 := (h2.pow_right 2).mul_right h3
    intro h
    exact hqu ((show IsCoprime (q:R) 12 from by exact_mod_cast hq12.cast (R := R)).isUnit_of_dvd h)
  have hE : E=1 := by
    by_contra hn
    have hdiv : D ∣ 2*(E-1) :=
      ⟨-2*(p:R)+(p:R)*((p-3:ℕ):R)*D+t*D^2, by linear_combination ht⟩
    obtain ⟨a,ha⟩ := six_unit_difference E he6 hn
    apply hd12
    exact (hqd.trans hdiv).trans ⟨a, by linear_combination 2*ha⟩
  rw [hE] at ht
  have hh : (2*(p:R)) = (p:R)*((p-3:ℕ):R)*D + t*D^2 := by
    apply mul_left_cancel₀ hD
    linear_combination ht
  have hd₁ : D ∣ 2*(p:R) := ⟨(p:R)*((p-3:ℕ):R)+t*D, by linear_combination hh⟩
  obtain ⟨a,ha⟩ := hd₁
  have hd₂ : D^2 ∣ 4*(p:R) := ⟨a*((p-3:ℕ):R)+2*t,
    by linear_combination 2*hh + ((p-3:ℕ):R)*D*ha⟩
  have hc2 : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr (by omega)
  have hc4 : IsCoprime ((q:R)^2) 4 := by
    exact_mod_cast (((hc2.pow_left 2).pow_right 2).cast (R := R))
  have hdq : (q:R)^2 ∣ (p:R) := hc4.dvd_of_dvd_mul_left ((pow_dvd_pow_of_dvd hqd 2).trans hd₂)
  by_cases heq : q=p
  · subst p
    have hn : (q:R) ≠ 0 := by exact_mod_cast hq.ne_zero
    have hbad : (q:R)^2 ∣ (q:R)^1 := by simpa using hdq
    exact (by decide : ¬(2 ≤ 1)) ((pow_dvd_pow_iff hn hqu).mp hbad)
  · have hcop := ((Nat.coprime_primes hq hp).mpr heq).cast (R:=R)
    exact hqu (hcop.isUnit_of_dvd ((dvd_pow_self _ (by decide : (2:ℕ)≠0)).trans hdq))

private theorem sixth_unit_root {R : Type*} [CommRing R] (h6 : ∀ e : Rˣ, e^6=1)
    {p:ℕ} (hpc : p.Coprime 6) (e:Rˣ) : ∃ t:Rˣ, t^p=e := by
  have hc := Nat.Coprime.of_dvd_right (orderOf_dvd_of_pow_eq_one (h6 e)) hpc
  obtain ⟨m,hm⟩ := exists_pow_eq_self_of_coprime hc
  exact ⟨e^m, by rw [← pow_mul, Nat.mul_comm, pow_mul, hm]⟩

private theorem prime_power_unit_trace {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] [IsBezout R] [IsIntegrallyClosed R] (h6 : ∀ e:Rˣ, e^6=1)
    {p q y : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hq : q.Prime) (hq3 : 3 < q)
    (hy : 0 < y) (hdiv : q ∣ y) (a b:R) (hab : a+b=1) (hf : a*b=(y:R)^p) : False := by
  have hpC := ((Nat.coprime_primes hp Nat.prime_two).mpr (by omega)).mul_right
    ((Nat.coprime_primes hp Nat.prime_three).mpr (by omega))
  have extracted (A B:R) (hs : A+B=1) (h : A*B=(y:R)^p) : ∃ t:R, t^p=A := by
    have hc : IsCoprime A B := ⟨1,1,by simpa using hs⟩
    obtain ⟨t,e,ht⟩ := exists_associated_pow_of_mul_eq_pow' hc h
    obtain ⟨s,hs⟩ := sixth_unit_root h6 hpC e
    exact ⟨t*(s:R), by rw [mul_pow, ←Units.val_pow_eq_pow_val, hs, ht]⟩
  obtain ⟨w,hw⟩ := extracted a b hab hf
  obtain ⟨z,hz⟩ := extracted b a (by rwa [add_comm]) (by rwa [mul_comm])
  have hpodd := hp.odd_of_ne_two (by omega)
  have hsum : w^p+z^p=1 := by rwa [hw,hz]
  have hprod : (w*z)^p=(y:R)^p := by rwa [mul_pow,hw,hz]
  have hwy : Associated (w*z) (y:R) := (Associated.pow_iff hp.ne_zero).mp (.of_eq hprod)
  have hsu : IsUnit (w+z) := isUnit_of_dvd_one <| by
    rw [← hsum]
    exact hpodd.add_dvd_pow_add_pow w z
  let S := hsu.unit
  let g : R := (↑(S⁻¹) : R)
  have hg : IsUnit g := (S⁻¹).isUnit
  have hs : w*g+z*g=1 := by rw [←add_mul, ←hsu.unit_spec]; exact S.mul_inv
  have hnorm : Associated ((w*g)*(z*g)) (y:R) := by
    have h := associated_mul_unit_left (w*z) (g^2) (hg.pow 2)
    rw [show (w*g)*(z*g)=(w*z)*(g^2) by ring]
    exact h.trans hwy
  have hqu : ¬IsUnit (q:R) := by
    intro H
    have he : (q:R)^6=1 := by
      rw [← H.unit_spec, ← Units.val_pow_eq_pow_val, h6]
      rfl
    have hnat : q^6=1 := by exact_mod_cast he
    have hgt := Nat.one_lt_pow (by decide : (6:ℕ) ≠ 0) hq.one_lt
    omega
  have qdv : (q:R) ∣ (w*g)*(z*g) := by
    obtain ⟨l,hl⟩ := hdiv
    exact (show (q:R) ∣ (y:R) from ⟨l,by exact_mod_cast hl⟩).trans hnorm.dvd'
  have hn : (w*g)*(z*g) ≠ 0 := by
    intro he
    have hh := hnorm.dvd
    rw [he,zero_dvd_iff] at hh
    have : y=0 := by exact_mod_cast hh
    omega
  have heq : (w*g)^p + (z*g)^p = g^p := by rw [mul_pow,mul_pow,←add_mul,hsum,one_mul]
  apply cubic_trace_obstruction (w*g) (z*g) hs hq hq3 hqu qdv hp (by omega) hn
  rw [heq]
  change ((↑(S⁻¹) :R)^p)^6=1
  rw [←Units.val_pow_eq_pow_val, ←Units.val_pow_eq_pow_val, h6]
  rfl

open NumberField

private theorem eisenstein_sixth_units {K:Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] {ζ:K} (hζ : IsPrimitiveRoot ζ 3) (e : (𝓞 K)ˣ) :
    e^6=1 := by
  let η := (hζ.toInteger_isPrimitiveRoot.isUnit (by decide)).unit
  have h3 : η^3=1 := by
    apply Units.ext
    exact hζ.toInteger_cube_eq_one
  have h6 : η^6=1 := by rw [show (6:ℕ)=3*2 by decide, pow_mul,h3,one_pow]
  have h2 : (η^2)^6=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,h6,one_pow]
  have he := IsCyclotomicExtension.Rat.Three.Units.mem hζ e
  change e ∈ [1,-1,η,-η,η^2,-(η^2)] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with h|h|h|h|h|h <;> rw [h] <;>
    simp [(by decide : Even 6).neg_pow,h6,h2]

/-- The norm of a consecutive cubic chord cannot be a p-th power for p≥5
prime. Its two factors in the third cyclotomic field have sum one. -/
theorem consecutive_cubic_norm_not_prime_exponent {x y p : ℕ} (hy : 1<y)
    (hp : p.Prime) (hp5 : 5≤p) : 3*x^2+3*x+1 ≠ y^p := by
  intro he
  obtain ⟨q,hq,hqy⟩ := Nat.exists_prime_and_dvd (by omega : y ≠ 1)
  have hqd : q ∣ 3*x^2+3*x+1 := he ▸ hqy.trans (dvd_pow_self _ hp.ne_zero)
  have hq3 : 3<q := by
    by_contra! h3
    have ht := hq.two_le
    interval_cases q
    · have hd : 2 ∣ x*(x+1) := by
        rcases Nat.even_or_odd x with ⟨l,hl⟩ | ⟨l,hl⟩
        · exact dvd_mul_of_dvd_left (show 2∣x from ⟨l,by omega⟩) _
        · exact dvd_mul_of_dvd_right (show 2∣x+1 from ⟨l+1,by omega⟩) _
      have dh : 2 ∣ 3*x^2+3*x := by
        rw [show 3*x^2+3*x=3*(x*(x+1)) by ring]
        exact dvd_mul_of_dvd_right hd 3
      exact (by decide : ¬(2∣1)) ((Nat.dvd_add_right dh).mp hqd)
    · have dh : 3 ∣ 3*x^2+3*x := dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)
      exact (by decide : ¬(3∣1)) ((Nat.dvd_add_right dh).mp hqd)
  let K := CyclotomicField 3 ℚ
  let _ : IsCyclotomicExtension {3} ℚ K := CyclotomicField.isCyclotomicExtension 3 ℚ
  let _ : NumberField K := IsCyclotomicExtension.numberField {3} ℚ K
  let _ : IsPrincipalIdealRing (𝓞 K) := IsCyclotomicExtension.Rat.three_pid K
  let hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  let η := hζ.toInteger
  have hη : η^2+η+1=0 := IsCyclotomicExtension.Rat.Three.eta_sq_add_eta_add_one hζ
  let X : 𝓞 K := x
  let A := -X-(2*X+1)*η
  let B := 1+X+(2*X+1)*η
  apply prime_power_unit_trace (eisenstein_sixth_units hζ) hp hp5 hq hq3 (by omega : 0<y) hqy A B
  · dsimp [A,B]; ring
  · have hcast : 3*X^2+3*X+1=(y:𝓞 K)^p := by dsimp [X]; exact_mod_cast he
    rw [← hcast]
    dsimp [A,B]
    linear_combination -(2*X+1)^2*hη

/-- Consecutive positive cubes never differ by a proper odd power. -/
theorem consecutive_cubes_no_odd_power {x y n:ℕ} (hx : 0<x) (hy : 0<y)
    (hn : 1<n) (ho : Odd n) : x^3+y^n ≠ (x+1)^3 := by
  intro he
  obtain ⟨p,hp,⟨m,hm⟩⟩ := Nat.exists_prime_and_dvd (by omega : n≠1)
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm; omega
  have hpow : y^n=(y^m)^p := by rw [hm,Nat.mul_comm,pow_mul]
  rw [hpow] at he
  have hy1 : 1<y^m := by
    have hp0 := Nat.pow_pos (n:=m) hy
    by_contra! h
    have heq : y^m=1 := by omega
    rw [heq,one_pow] at he
    nlinarith
  have hp2 : p≠2 := by rintro rfl; exact ho.not_two_dvd_nat ⟨m,hm⟩
  by_cases hp3 : p=3
  · rw [hp3] at he
    exact fermatLastTheoremThree x (y^m) (x+1) hx.ne' (by omega) (by omega) he
  · have hp5 : 5≤p := by
      have ht := hp.two_le
      have hh := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
      omega
    exact consecutive_cubic_norm_not_prime_exponent (x:=x) hy1 hp hp5 (by nlinarith [he])

end BealLayers



namespace BealLayers

/- The elementary odd-index case in A.-J.-J. Meyl, "Question 1194",
Nouvelles annales de mathématiques, 2e série 17 (1878), pp. 466–467.
Source: https://www.numdam.org/item/NAM_1878_2_17__464_1/
The Lean implementation and its cubic-chord application are new here. -/

private theorem meyl_square_factors {a b c:ℕ} (h:a.Coprime b) (he:a*b=c^2) :
    ∃ v w:ℕ, a=v^2 ∧ b=w^2 := by
  have hu : IsUnit (GCDMonoid.gcd a b) := by
    change IsUnit (Nat.gcd a b)
    rw [h.gcd_eq_one]; exact isUnit_one
  obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow hu he
  obtain ⟨w,hw⟩ := exists_eq_pow_of_mul_eq_pow (by simpa only [gcd_comm b a] using hu :
    IsUnit (GCDMonoid.gcd b a)) (by rw [mul_comm]; exact he : b*a=c^2)
  exact ⟨v,w,hv,hw⟩

private theorem meyl_split_three {a b c:ℕ} (h:a.Coprime b) (he:a*b=3*c^2)
    (h3:3∣b) : ∃ s t:ℕ, a=s^2 ∧ b=3*t^2 := by
  obtain ⟨b',hb⟩ := h3
  have hc := h.coprime_dvd_right (show b'∣b from hb ▸ dvd_mul_left _ _)
  have hh : a*b'=c^2 := by rw [hb] at he; nlinarith
  obtain ⟨s,t,hs,ht⟩ := meyl_square_factors hc hh
  exact ⟨s,t,hs,by rw [hb,ht]⟩

private theorem meyl_first_factors {x y:ℕ} (he : 4*y^4=3*(2*x+1)^2+1) :
    ∃ s t:ℕ, s^2+1=2*y^2 ∧ 3*t^2=2*y^2+1 := by
  have hy : 0<y := by
    by_contra! h
    have hy0 : y=0 := by omega
    rw [hy0] at he
    norm_num at he
  let a := 2*y^2-1
  let b := 2*y^2+1
  have ha : a+1=2*y^2 := Nat.sub_add_cancel (by nlinarith [Nat.pow_pos (n:=2) hy])
  have hb : b=2*y^2+1 := rfl
  have hf : a*b=3*(2*x+1)^2 := by
    rw [hb]
    nlinarith only [he,congrArg (fun n:ℕ => n*(2*y^2+1)) ha]
  have hc : a.Coprime b := by
    apply Nat.coprime_of_dvd
    intro p hp hpA hpB
    have hd := Nat.dvd_sub hpB hpA
    have hab : b-a=2 := by omega
    rw [hab] at hd
    have h2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd
    subst p
    omega
  have h3 : 3∣b := by
    have hz : y%3≠0 := by
      intro h
      obtain ⟨v,hv⟩ := Nat.dvd_of_mod_eq_zero h
      rw [hv] at he
      ring_nf at he
      omega
    have hs := Nat.mod_lt y (by decide : 0<3)
    apply Nat.dvd_of_mod_eq_zero
    rw [hb,Nat.add_mod,Nat.mul_mod,Nat.pow_mod y]
    interval_cases v : y%3 <;> norm_num at * 
  obtain ⟨s,t,hs,ht⟩ := meyl_split_three hc hf h3
  exact ⟨s,t,by omega,by omega⟩

private theorem meyl_second_factors {s t y:ℕ} (hs:s^2+1=2*y^2)
    (ht:3*t^2=2*y^2+1) :
    ∃ p r:ℕ, 4*y=3*p^2+r^2 ∧
      (2*s+r^2=3*p^2 ∨ 2*s+3*p^2=r^2) ∧ ¬ (2:ℕ)∣r := by
  have hle : s≤2*y := by nlinarith
  let a := 2*y-s
  let b := 2*y+s
  have ha : a+s=2*y := Nat.sub_add_cancel hle
  have hb : b=2*y+s := rfl
  have hsum : a+b=4*y := by omega
  have hdiff : b-a=2*s := by omega
  have hodd : ¬2∣s := by
    rintro ⟨d,hd⟩
    rw [hd] at hs
    ring_nf at hs
    omega
  have habodd : ¬ 2∣a ∧ ¬ 2∣b := by omega
  have hsc : s.Coprime y := by
    apply Nat.coprime_of_dvd'
    intro p hp hps hpy
    have h1 := (hpy.trans (dvd_pow_self y (by decide : (2:ℕ)≠0))).mul_left 2
    rw [←hs] at h1
    exact (Nat.dvd_add_right (hps.trans (dvd_pow_self s (by decide : (2:ℕ)≠0)))).mp h1
  have hc : a.Coprime b := by
    apply Nat.coprime_of_dvd
    intro p hp hpa hpb
    have hp2 : p≠2 := by rintro rfl; exact habodd.1 hpa
    have hpd := Nat.dvd_sub hpb hpa
    rw [hdiff] at hpd
    have h' : ¬p∣2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    have hps := (hp.dvd_mul.mp hpd).resolve_left h'
    have hpsum := dvd_add hpa hpb
    rw [hsum,show (4:ℕ)=2^2 by decide] at hpsum
    have hpy := (hp.dvd_mul.mp hpsum).resolve_left (fun h => h' (hp.dvd_of_dvd_pow h))
    exact (hp.coprime_iff_not_dvd.mp (hsc.coprime_dvd_left hps)) hpy
  have hef : a*b=3*t^2 := by
    rw [hb]
    nlinarith only [hs,ht,congrArg (fun n:ℕ => n*(2*y+s)) ha]
  have h3 := Nat.prime_three.dvd_mul.mp (show 3∣a*b from hef ▸ dvd_mul_right _ _)
  rcases h3 with h3|h3
  · obtain ⟨r,p,hr,hp⟩ := meyl_split_three hc.symm (by rw [mul_comm]; exact hef) h3
    exact ⟨p,r,by omega,Or.inr (by omega),fun h => habodd.2 (hr ▸ h.trans
      (dvd_pow_self r (by decide : (2:ℕ)≠0)))⟩
  · obtain ⟨r,p,hr,hp⟩ := meyl_split_three hc hef h3
    exact ⟨p,r,by omega,Or.inl (by omega),fun h => habodd.1 (hr ▸ h.trans
      (dvd_pow_self r (by decide : (2:ℕ)≠0)))⟩

private theorem meyl_discriminant_identity {s y p r:ℕ} (hs:s^2+1=2*y^2)
    (hh:4*y=3*p^2+r^2) (hd:2*s+r^2=3*p^2 ∨ 2*s+3*p^2=r^2) :
    (3*(p:ℤ)^2-3*(r:ℤ)^2)^2=8*((r:ℤ)^4-1) := by
    have hs' : (s:ℤ)^2+1=2*(y:ℤ)^2 := by exact_mod_cast hs
    have hh' : 4*(y:ℤ)=3*(p:ℤ)^2+(r:ℤ)^2 := by exact_mod_cast hh
    have hsum := congrArg (fun a:ℤ => a^2) hh'
    rcases hd with hd|hd
    · have ht : 2*(s:ℤ)+(r:ℤ)^2=3*(p:ℤ)^2 := by exact_mod_cast hd
      have hdif : 2*(s:ℤ)=3*(p:ℤ)^2-(r:ℤ)^2 := by linarith only [ht]
      have hsq := congrArg (fun a:ℤ => a^2) hdif
      linarith only [hs',hsum,hsq]
    · have ht : 2*(s:ℤ)+3*(p:ℤ)^2=(r:ℤ)^2 := by exact_mod_cast hd
      have hdif : 2*(s:ℤ)=(r:ℤ)^2-3*(p:ℤ)^2 := by linarith only [ht]
      have hsq := congrArg (fun a:ℤ => a^2) hdif
      linarith only [hs',hsum,hsq]
 
private theorem meyl_square_discriminant {p r:ℕ}
    (hdisc : (3*(p:ℤ)^2-3*(r:ℤ)^2)^2=8*((r:ℤ)^4-1))
    (hr : ¬2∣r) : r=1 ∧ p=1 := by
  let u := (r^2+1)/2
  let v := r^2-1
  obtain ⟨e,he⟩ := Nat.not_even_iff_odd.mp (fun h => hr (even_iff_two_dvd.mp h))
  have h1 : 1≤r^2 := by nlinarith only [he,Nat.zero_le e]
  have hv : v+1=r^2 := Nat.sub_add_cancel h1
  have hsq : r^2=4*(e^2+e)+1 := by rw [he]; ring
  have hu : u=2*(e^2+e)+1 := by dsimp [u]; rw [hsq]; omega
  have hu' : 2*u=r^2+1 := by omega
  have hcop : v.Coprime u := by
    apply Nat.coprime_of_dvd
    intro l hl hlv hlu
    have h2 := Nat.dvd_sub (hlu.mul_left 2) hlv
    have hd : 2*u-v=2 := by omega
    rw [hd] at h2
    have hl2 := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp h2
    subst l; omega
  have hu'' : 2*(u:ℤ)=(r:ℤ)^2+1 := by exact_mod_cast hu'
  have hv' : (v:ℤ)+1=(r:ℤ)^2 := by exact_mod_cast hv
  have hh' : (3*(p:ℤ)^2-3*(r:ℤ)^2)^2=16*((v:ℤ)*(u:ℤ)) := by
    calc
      _ = 8*((r:ℤ)^2-1)*((r:ℤ)^2+1) := by linear_combination hdisc
      _ = _ := by rw [←hu'',←hv']; ring
  have hnat := congrArg Int.natAbs hh'
  let z := (3*(p:ℤ)^2-3*(r:ℤ)^2).natAbs
  have hz : z^2=16*(v*u) := by
    simpa only [z,Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast,
      show (16:ℤ).natAbs=16 by decide] using hnat
  have hz4 : 4∣z := (Nat.pow_dvd_pow_iff (by decide : (2:ℕ)≠0)).mp
    (show 4^2∣z^2 from hz ▸ dvd_mul_right 16 _)
  obtain ⟨a,ha⟩ := hz4
  rw [ha] at hz
  obtain ⟨b,_,hb,_⟩ := meyl_square_factors (c:=a) hcop (by nlinarith only [hz])
  have hr1 : r=1 := by
    have hlt : b<r := by nlinarith [hb,hv]
    have hle : b+1≤r := by omega
    have hpow := Nat.pow_le_pow_left hle 2
    nlinarith only [hpow,hb,hv,hle]
  refine ⟨hr1,?_⟩
  rw [hr1] at hdisc
  norm_num at hdisc
  have hpc : (p:ℤ)^2=1 := by nlinarith [sq_nonneg (3*(p:ℤ)^2-3)]
  exact_mod_cast (show (p:ℤ)=1 by nlinarith [Nat.cast_nonneg (α:=ℤ) p])

/-- Two consecutive cubes with positive lower endpoint never differ by a fourth power.
The only nonnegative solution of the associated quartic Pell equation has y=1. -/
theorem consecutive_cubes_no_fourth_power {x y:ℕ} (hx:0<x) : x^3+y^4 ≠ (x+1)^3 := by
  intro he
  have he' : 4*y^4=3*(2*x+1)^2+1 := by nlinarith
  obtain ⟨s,t,hs,ht⟩ := meyl_first_factors he'
  obtain ⟨p,r,hh,hd,hr⟩ := meyl_second_factors hs ht
  obtain ⟨rfl,rfl⟩ := meyl_square_discriminant (meyl_discriminant_identity hs hh hd) hr
  norm_num at hh
  have hy : y=1 := by omega
  rw [hy] at he
  nlinarith

end BealLayers



namespace BealLayers

/-- The difference of successive positive cubes cannot be a perfect power
of exponent at least three. Odd exponents and fourth powers suffice. -/
theorem consecutive_cubes_no_perfect_power {x y j:ℕ} (hx:0<x) (hy:0<y) (hj:3≤j) :
    x^3+y^j ≠ (x+1)^3 := by
  rcases Nat.even_or_odd j with ⟨m,hm⟩|ho
  · have hjm : j=2*m := by omega
    rcases Nat.even_or_odd m with ⟨t,ht⟩|hodd
    · have h : j=t*4 := by omega
      rw [h,pow_mul]
      exact consecutive_cubes_no_fourth_power hx
    · rw [hjm,pow_mul]
      exact consecutive_cubes_no_odd_power hx (Nat.pow_pos hy) (by omega) hodd
  · exact consecutive_cubes_no_odd_power hx hy (by omega) ho

/-- A prime-power base to any Beal exponent cannot bridge coprime positive cubes. -/
theorem cubic_chord_no_prime_power {x z q k j : ℕ}
    (hx : 0<x) (hc : x.Coprime z) (hq : q.Prime) (hj : 3≤j) :
    x^3+(q^k)^j ≠ z^3 := by
  intro he
  have hb : 0 < (q^k)^j := Nat.pow_pos (Nat.pow_pos hq.pos)
  have hz : x < z := by
    by_contra! h
    have hh := Nat.pow_le_pow_left h 3
    omega
  have hd : z^3-x^3 = q^(k*j) := by rw [pow_mul]; omega
  have hadj := odd_prime_power_chord_consecutive hx hz hc (by decide : 1<3) (by decide) hq hd
  exact consecutive_cubes_no_perfect_power hx (Nat.pow_pos hq.pos) hj (by rwa [←hadj])

/-- The cube marks can come from the written exponents or from the bases
themselves. The remaining base may be an arbitrary prime power. -/
theorem cube_marked_prime_power_exclusion {a b c i j r : ℕ}
    (ha : 0<a) (hc : a.Coprime c) (hj : 3≤j)
    (hmA : ∃ x : ℕ, a^i=x^3) (hmC : ∃ z : ℕ, c^r=z^3)
    (hmB : ∃ q k : ℕ, q.Prime ∧ b=q^k) : a^i+b^j ≠ c^r := by
  obtain ⟨x,hx⟩ := hmA
  obtain ⟨z,hz⟩ := hmC
  obtain ⟨q,k,hq,rfl⟩ := hmB
  have hp : 0 < x := by
    have hp0 := Nat.pow_pos (n:=i) ha
    by_contra! h
    have : x=0 := by omega
    simp_all
  have hcp := (hc.pow_left i).pow_right r
  rw [hx,hz,Nat.coprime_pow_left_iff (by decide : 0<3),
    Nat.coprime_pow_right_iff (by decide : 0<3)] at hcp
  rw [hx,hz]
  exact cubic_chord_no_prime_power hp hcp hq hj

end BealLayers

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1.H3 := by
  intro a b c i j r ha hc hj ma mc pp
  exact BealLayers.cube_marked_prime_power_exclusion ha hc hj ma mc pp
