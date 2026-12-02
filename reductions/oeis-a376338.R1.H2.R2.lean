import OMAReductions.R_oeis_a376338_R1

/-!
# Reduction of the non-prime terms of OEIS A376338

Every term has a single odd prime divisor, congruent to 3 modulo 4.
Squares give only 49; odd exponents at least three are impossible.
For an odd prime power with a remaining even exponent, its exponent must
be divisible by 4 and cannot contain an odd prime dividing p or p−1.
The odd part of the next number is squarefree, with at least three
distinct prime factors all exceeding p and congruent to 1 modulo 8.
Moreover 2048 divides p+1. For any s with 2^s dividing the exponent,
2^(s+1) divides each prime factor minus one, and 2^((s+1)r+1)
divides p+1, where r is the number of distinct prime factors.
-/

namespace OMA.R_oeis_a376338_R1_H2_R2
open OMA.S_oeis_a376338
open Nat

theorem term_nat {k : ℕ} (h : IsTerm k) :
    k.totient = 2 * (k+1).totient + 2 := by
  have he : (k.totient : ℚ) = 2 * ((k+1).totient : ℚ) + 2 := by linarith [h.2]
  exact_mod_cast he

theorem term_four_not_dvd {k : ℕ} (h : IsTerm k) : ¬4 ∣ k.totient := by
  have hk : 1 < k := by
    have h0 := h.1
    by_contra! hn
    have he : k = 1 := by omega
    subst k
    norm_num [IsTerm] at h
  obtain ⟨t, ht⟩ := Nat.totient_even (n := k+1) (by omega)
  have he := term_nat h
  omega

theorem prime_totient_even {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : 2 ∣ p.totient := by
  obtain ⟨a, ha⟩ := hp.odd_of_ne_two h2
  rw [Nat.totient_prime hp]
  omega

theorem unique_odd_prime_of_term {k p q : ℕ} (hk : IsTerm k)
    (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpk : p ∣ k) (hqk : q ∣ k) : p = q := by
  by_contra hne
  have hc := (Nat.coprime_primes hp hq).2 hne
  have hd := Nat.totient_dvd_of_dvd (hc.mul_dvd_of_dvd_of_dvd hpk hqk)
  have h4 : 4 ∣ (p*q).totient := by
    rw [Nat.totient_mul hc]
    simpa using mul_dvd_mul (prime_totient_even hp hp2) (prime_totient_even hq hq2)
  exact term_four_not_dvd hk (h4.trans hd)

theorem exists_odd_part {n : ℕ} (hn : 0 < n) :
    ∃ b u : ℕ, n = 2^b * u ∧ Odd u := by
  refine ⟨n.factorization 2, n / 2^(n.factorization 2), ?_, ?_⟩
  · exact (Nat.ordProj_mul_ordCompl_eq_self n 2).symm
  · have hd := Nat.not_dvd_ordCompl Nat.prime_two hn.ne'
    change ¬ 2 ∣ n / 2 ^ n.factorization 2 at hd
    exact not_even_iff_odd.mp (fun he => hd he.two_dvd)

theorem term_structure {k : ℕ} (h : IsTerm k) :
    ∃ p a : ℕ, p.Prime ∧ p % 4 = 3 ∧ 0 < a ∧
      (k = p^a ∨ k = 2*p^a) := by
  obtain ⟨b,u,hku,huodd⟩ := exists_odd_part (n := k) (by have := h.1; omega)
  obtain ⟨w,hw⟩ := huodd
  have hu : 0 < u := by omega
  have huk : u ∣ k := ⟨2^b, by rw [hku,mul_comm]⟩
  have hnb : ¬4 ∣ k.totient := term_four_not_dvd h
  have hub : u ≠ 1 := by
    intro h1
    have he : k = 2^b := by simp [hku,h1]
    by_cases hb : b ≤ 2
    · interval_cases b <;> norm_num at he <;>
        have ht := term_nat h <;> rw [he] at ht <;>
        norm_num [show Nat.totient 1 = 1 by decide, show Nat.totient 2 = 1 by decide,
          show Nat.totient 3 = 2 by decide, show Nat.totient 4 = 2 by decide,
          show Nat.totient 5 = 4 by decide] at ht
    · have hd : 8 ∣ k := by
        rw [he]
        exact Nat.pow_dvd_pow 2 (by omega : 3 ≤ b)
      have hh := Nat.totient_dvd_of_dvd hd
      have h8 : Nat.totient 8 = 4 := by decide
      exact hnb (h8 ▸ hh)
  obtain ⟨p,hp,hpu⟩ := Nat.exists_prime_and_dvd hub
  have hp2 : p ≠ 2 := by
    intro he
    rw [he] at hpu
    omega
  have hpk := hpu.trans huk
  have huniq : ∀ {q : ℕ}, q.Prime → q ∣ u → q = p := by
    intro q hq hqu
    have hq2 : q ≠ 2 := by
      intro he
      rw [he] at hqu
      omega
    exact unique_odd_prime_of_term h hq hp hq2 hp2 (hqu.trans huk) hpk
  obtain ⟨a,ha⟩ : ∃ a : ℕ, u = p^a :=
    ⟨u.primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd hu.ne' huniq⟩
  have ha0 : 0 < a := by
    by_contra! ha0
    have : a = 0 := by omega
    simp [ha, this] at hub
  have hpm : p % 4 = 3 := by
    have hdiv := Nat.totient_dvd_of_dvd hpk
    rw [Nat.totient_prime hp] at hdiv
    have hm : ¬4 ∣ p-1 := fun hh => hnb (hh.trans hdiv)
    obtain ⟨z,hz⟩ := hp.odd_of_ne_two hp2
    have := hp.two_le
    omega
  have hb : b ≤ 1 := by
    by_contra! hb
    have h4 : 4 ∣ 2^b := Nat.pow_dvd_pow 2 (by omega : 2 ≤ b)
    have hd : 4*p ∣ k := by rw [hku]; exact mul_dvd_mul h4 hpu
    have ht := Nat.totient_dvd_of_dvd hd
    have hc : Nat.Coprime 4 p := by
      have hc := (Nat.coprime_primes Nat.prime_two hp).2 hp2.symm
      exact hc.pow_left 2
    have hh : 4 ∣ (4*p).totient := by
      rw [Nat.totient_mul hc, show Nat.totient 4 = 2 by decide]
      simpa using mul_dvd_mul (dvd_refl 2) (prime_totient_even hp hp2)
    exact hnb (hh.trans ht)
  refine ⟨p,a,hp,hpm,ha0,?_⟩
  interval_cases b <;> simp [hku,ha]

theorem totient_bound_prime {q n : ℕ} (hq : q.Prime) (hn : 0 < n) (hqn : q ∣ n) :
    q * n.totient ≤ (q-1)*n := by
  let e := n.factorization q
  let u := n / q^e
  have he : 0 < e := hq.factorization_pos_of_dvd hn.ne' hqn
  have hnu : n = q^e*u := (Nat.ordProj_mul_ordCompl_eq_self n q).symm
  have hc : Nat.Coprime q u := Nat.coprime_ordCompl hq hn.ne'
  have hφ : n.totient = q^(e-1)*(q-1)*u.totient := by
    rw [hnu, Nat.totient_mul (hc.pow_left e), Nat.totient_prime_pow hq he]
  have hpow : q*q^(e-1) = q^e := by
    rw [←pow_succ', show Nat.succ (e-1)=e by omega]
  calc
    q*n.totient = q^e*(q-1)*u.totient := by rw [hφ, ←hpow]; ring
    _ ≤ q^e*(q-1)*u := Nat.mul_le_mul_left _ (Nat.totient_le u)
    _ = (q-1)*n := by rw [hnu]; ring

theorem odd_pow_mod {p m j : ℕ} (h : p^2 % m = 1) (hm : 1 < m) :
    p^(2*j) % m = 1 := by
  rw [pow_mul, Nat.pow_mod, h]
  simp [Nat.mod_eq_of_lt hm]

theorem square_case {p : ℕ} (hp : p.Prime) (hpm : p % 4 = 3)
    (h : IsTerm (p^2)) : p = 7 := by
  have hp3 : 3 ≤ p := by omega
  have hsq : p^2 % 4 = 1 := by
    norm_num [pow_two, Nat.mul_mod, hpm]
  obtain ⟨v,hv⟩ : ∃ v : ℕ, p^2+1 = 2*v := ⟨(p^2+1)/2, by omega⟩
  have hvodd : Odd v := by
    refine ⟨v/2, ?_⟩
    omega
  have hvp : 0 < v := by nlinarith
  have hφ := term_nat h
  rw [Nat.totient_prime_pow_succ hp 1, hv, Nat.totient_two_mul_of_odd hvodd] at hφ
  simp only [pow_one] at hφ
  have hp_sub : p-1+1=p := by omega
  have he : 2*v = 2*v.totient + p+3 := by
    have hh : p*(p-1)+p=p^2 := by nlinarith
    omega
  have hvnp : ¬v.Prime := by
    intro hpr
    rw [Nat.totient_prime hpr] at he
    have := hpr.two_le
    omega
  let q := v.minFac
  have hv1 : v ≠ 1 := by nlinarith
  have hq : q.Prime := Nat.minFac_prime hv1
  have hqd : q ∣ v := Nat.minFac_dvd v
  have hqle : q^2 ≤ v := Nat.minFac_sq_le_self hvp hvnp
  have hqφ := totient_bound_prime hq hvp hqd
  have hq2 : q-1+1=q := by have := hq.two_le; omega
  have hdef : 2*v ≤ q*(p+3) := by nlinarith
  have hh : q*(2*q) ≤ q*(p+3) := by nlinarith
  have hqsmall : 2*q ≤ p+3 := Nat.le_of_mul_le_mul_left hh hq.pos
  have hhh := Nat.mul_le_mul_right (p+3) hqsmall
  have hbound : 4*v ≤ (p+3)^2 := by nlinarith
  have hple : p ≤ 7 := by
    by_contra! hn
    have hsub : p-7+7=p := by omega
    have hprod : 0 < (p-7)*(p+1) := Nat.mul_pos (by omega) (by omega)
    nlinarith
  by_cases heq : p = 7
  · exact heq
  ·
    have h3 : p = 3 := by omega
    subst p
    have hf := term_nat h
    norm_num [show Nat.totient 9 = 6 by decide, show Nat.totient 10 = 4 by decide] at hf

theorem three_pow_odd_prime_factor {j q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 3^(2*j+1)+1) : 3 ∣ q-1 := by
  have hq3 : q ≠ 3 := by
    intro he
    rw [he] at hd
    have hd' : 3 ∣ 3^(2*j+1) := dvd_pow_self 3 (by omega)
    omega
  let : Fact q.Prime := ⟨hq⟩
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro he
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).1 he
    exact hq2 ((Nat.dvd_prime_two_le Nat.prime_two hq.two_le).1 hd)
  have h3 : (3 : ZMod q) ≠ 0 := by
    intro he
    have hd : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).1 he
    exact hq3 ((Nat.dvd_prime_two_le Nat.prime_three hq.two_le).1 hd)
  have hp : (3 : ZMod q)^(2*j+1)+1=0 := by
    have he := (ZMod.natCast_eq_zero_iff (3^(2*j+1)+1) q).2 hd
    push_cast at he
    exact he
  let z : ZMod q := 3^(j+1)
  have hz : z^2 = -3 := by
    dsimp [z]
    rw [←pow_mul, show (j+1)*2 = (2*j+1)+1 by omega, pow_succ]
    linear_combination 3*hp
  let y : ZMod q := (z-1)/2
  have hy : y^2+y+1=0 := by
    dsimp [y]
    field_simp [h2]
    linear_combination hz
  have hy1 : y ≠ 1 := by
    intro he
    rw [he] at hy
    norm_num at hy
    exact h3 hy
  have hy3 : y^3=1 := by linear_combination (y-1)*hy
  have hy0 : y ≠ 0 := by
    intro he
    simp [he] at hy
  have ho : orderOf y = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).1 (orderOf_dvd_of_pow_eq_one hy3) with hh|hh
    · exact False.elim (hy1 (orderOf_eq_one_iff.1 hh))
    · exact hh
  rw [←ho]
  exact ZMod.orderOf_dvd_card_sub_one hy0

theorem no_odd_exp {p j : ℕ} (hp : p.Prime) (hpm : p%4=3) (hj : 0<j)
    (h : IsTerm (p^(2*j+1))) : False := by
  have hp3 : 3 ≤ p := by omega
  have hp8 : p%8=3 ∨ p%8=7 := by omega
  have hp2m : p^2%8=1 := by
    rcases hp8 with h3|h7
    · norm_num [pow_two, Nat.mul_mod, h3]
    · norm_num [pow_two, Nat.mul_mod, h7]
  have hxmod : p^(2*j)%8=1 := odd_pow_mod hp2m (by decide)
  have hpmod : p^(2*j+1)%8=p%8 := by
    rw [pow_succ, Nat.mul_mod, hxmod, one_mul, Nat.mod_mod]
  have ht := term_nat h
  rw [Nat.totient_prime_pow_succ hp (2*j)] at ht
  have hpm8 : p%8=3 := by
    rcases hp8 with h3|h7
    · exact h3
    · exfalso
      have hd : 8 ∣ p^(2*j+1)+1 := by omega
      have h4 := (show 4 ∣ Nat.totient 8 by decide).trans (Nat.totient_dvd_of_dvd hd)
      have hm : (p^(2*j)*(p-1))%8=6 := by
        rw [Nat.mul_mod, hxmod, show (p-1)%8=6 by omega]
      omega
  obtain ⟨u,hu⟩ : ∃ u : ℕ, p^(2*j+1)+1=4*u :=
    ⟨(p^(2*j+1)+1)/4,by omega⟩
  have huodd : Odd u := ⟨u/2, by omega⟩
  have huφ : (4*u).totient=2*u.totient := by
    rw [show 4*u=2*(2*u) by ring, Nat.totient_two_mul_of_even ⟨u,by ring⟩,
      Nat.totient_two_mul_of_odd huodd]
  rw [hu,huφ] at ht
  rw [pow_succ] at hu
  have hx : 1 < p^(2*j) := one_lt_pow₀ (by omega) (by omega)
  have hu1 : 1 < u := by nlinarith
  have hp_sub : p-1+1=p := by omega
  have hdef : 4*u = 4*u.totient + p^(2*j)+3 := by
    have he : p^(2*j)*(p-1)+p^(2*j)=p^(2*j)*p := by nlinarith
    omega
  by_cases hp_eq : p=3
  · subst p
    obtain ⟨q,hq,hqu⟩ := Nat.exists_prime_and_dvd (show u≠1 by omega)
    have hq2 : q ≠ 2 := by
      intro hh
      rw [hh] at hqu
      rcases huodd with ⟨v,hv⟩
      omega
    have hd : q ∣ 3^(2*j+1)+1 := by
      rw [pow_succ,hu]
      exact dvd_mul_of_dvd_right hqu 4
    have h3 := three_pow_odd_prime_factor hq hq2 hd
    have hqφ := Nat.totient_dvd_of_dvd hqu
    rw [Nat.totient_prime hq] at hqφ
    have h3φ := h3.trans hqφ
    have hd3 : 3 ∣ 3^(2*j) := dvd_pow_self 3 (by omega)
    omega
  · let v := (p+1)/4
    have hv : p+1=4*v := by dsimp [v]; omega
    have hv1 : 1<v := by omega
    have hd : p+1 ∣ p^(2*j+1)+1 := by
      have ho : Odd (2*j+1) := ⟨j,by ring⟩
      simpa using ho.nat_add_dvd_pow_add_pow (x:=p) (y:=1)
    rw [pow_succ,hu,hv] at hd
    obtain ⟨t,ht'⟩ := hd
    rw [mul_assoc] at ht'
    have hvu : v ∣ u := ⟨t,by omega⟩
    obtain ⟨q,hq,hqv⟩ := Nat.exists_prime_and_dvd (show v≠1 by omega)
    have hqle : q≤v := Nat.le_of_dvd (by omega) hqv
    have hqbound := totient_bound_prime hq (by omega) (hqv.trans hvu)
    have hqsub : q-1+1=q := by have := hq.two_le; omega
    have hdef' : 4*u ≤ q*(p^(2*j)+3) := by nlinarith
    have hq4 : 4*q ≤ p+1 := by omega
    have hmul := Nat.mul_le_mul_right (p^(2*j)+3) hq4
    have hpos : 0 < (3*p-1)*(p^(2*j)-1) := Nat.mul_pos (by omega) (by omega)
    have hsub1 : 3*p-1+1=3*p := by omega
    have hsub2 : p^(2*j)-1+1=p^(2*j) := by omega
    nlinarith

theorem four_dvd_sub_of_sq_add_one {q x : ℕ} (hq : q.Prime) (hq2 : q≠2)
    (hd : q∣x^2+1) : 4∣q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro he
    exact hq2 ((Nat.dvd_prime_two_le Nat.prime_two hq.two_le).1
      ((ZMod.natCast_eq_zero_iff 2 q).1 he))
  have hx : (x : ZMod q)^2 + 1 = 0 := by
    have he := (ZMod.natCast_eq_zero_iff (x^2+1) q).2 hd
    push_cast at he
    exact he
  have hx2 : (x : ZMod q)^2 ≠ 1 := by
    intro he
    rw [he] at hx
    norm_num at hx
    exact h2 hx
  have hx4 : (x : ZMod q)^4 = 1 := by
    rw [show 4=2*2 by decide, pow_mul, show (x:ZMod q)^2 = -1 by linear_combination hx]
    norm_num
  have hx0 : (x : ZMod q) ≠ 0 := by
    intro he
    simp [he] at hx
  have ho := orderOf_dvd_of_pow_eq_one hx4
  have horder : orderOf (x:ZMod q) = 4 := by
    have hdiv : ∀ t : ℕ, t∣4 → t=1∨t=2∨t=4 := by
      intro t ht
      have htle := Nat.le_of_dvd (by decide : 0<4) ht
      interval_cases t <;> (first | decide | norm_num at ht)
    rcases hdiv _ ho with h1|h1|h1
    · have he := orderOf_eq_one_iff.1 h1
      exact False.elim (hx2 (by simp [he]))
    · have he := pow_orderOf_eq_one (x:ZMod q)
      rw [h1] at he
      exact False.elim (hx2 he)
    · exact h1
  rw [←horder]
  exact ZMod.orderOf_dvd_card_sub_one hx0

set_option maxHeartbeats 4000000 in
theorem even_exp_residual {p j : ℕ} (hp : p.Prime) (hpm : p%4=3) (hj : 0<j)
    (h : IsTerm (p^(2*j+2))) :
    ∃ u : ℕ, p^(2*j+2)+1=2*u ∧ Squarefree u ∧ 3≤u.primeFactors.card ∧
      (∀ q : ℕ, q.Prime → q∣u → p<q ∧ 4∣q-1) ∧ 128∣p+1 := by
  have hp3 : 3 ≤ p := by omega
  have hp2m : p^2%4=1 := by norm_num [pow_two,Nat.mul_mod,hpm]
  have hpmod : p^(2*j+2)%4=1 := by
    rw [show 2*j+2=2*(j+1) by ring]
    exact odd_pow_mod hp2m (by decide)
  obtain ⟨u,hu⟩ : ∃ u : ℕ, p^(2*j+2)+1=2*u :=
    ⟨(p^(2*j+2)+1)/2,by omega⟩
  have huodd : Odd u := ⟨u/2,by omega⟩
  have hup : 0<u := by omega
  let x := p^(2*j+1)
  have hxp : p^3≤x := Nat.pow_le_pow_right (by omega) (by omega)
  have hpp : p^(2*j+2)=x*p := by rw [show 2*j+2=(2*j+1)+1 by omega,pow_succ]
  have hu' : x*p+1=2*u := by rw [←hpp,hu]
  have hu1 : 1<u := by
    have hh : 27≤x := le_trans (Nat.pow_le_pow_left hp3 3) hxp
    nlinarith only [hh, hu', hp3] 
  have ht := term_nat h
  rw [show 2*j+2=(2*j+1)+1 by omega,Nat.totient_prime_pow_succ hp (2*j+1),
    show p^(2*j+1+1)+1=2*u by simpa using hu,
    Nat.totient_two_mul_of_odd huodd] at ht
  change x*(p-1)=2*u.totient+2 at ht
  have hp_sub : p-1+1=p := by omega
  have hdef : 2*u = 2*u.totient+x+3 := by
    have he : x*(p-1)+x=x*p := by nlinarith only [hp_sub]
    omega
  have hppi : p*p≥3*p := Nat.mul_le_mul_right p hp3
  have hppi' : p*p*p≥3*p*p := Nat.mul_le_mul_right p hppi
  have hxstrong : 3*p*p≤x := by nlinarith only [hxp, hppi', pow_succ p 2, pow_two p]
  have hxp' : 3*p < x+4 := by nlinarith only [hxstrong,hppi,hp3]
  have hqcond (q : ℕ) (hq : q.Prime) (hqu : q∣u) : p<q ∧ 4∣q-1 := by
    have hqφ := totient_bound_prime hq hup hqu
    have hq_sub : q-1+1=q := by have := hq.two_le; omega
    have hdefq : 2*u ≤ q*(x+3) := by nlinarith only [hdef,hq_sub,hqφ]
    have hqge : p≤q := by
      by_contra! hn
      have hmul := Nat.mul_le_mul_right (x+3) (show q≤p-1 by omega)
      nlinarith only [hmul,hdefq,hu',hp_sub,hxp']
    have hqne : p≠q := by
      intro he
      rw [←he] at hqu
      have hd := dvd_mul_of_dvd_right hqu 2
      rw [←hu'] at hd
      have hmul : p∣x*p := dvd_mul_left p x
      have h1 : p∣1 := (Nat.dvd_add_iff_right hmul).2 hd
      exact hp.not_dvd_one h1
    have hqgt : p<q := by omega
    have hq2 : q≠2 := by omega
    have hd : q∣(p^(j+1))^2+1 := by
      rw [←pow_mul,show (j+1)*2=2*j+2 by ring,hu]
      exact dvd_mul_of_dvd_right hqu 2
    exact ⟨hqgt,four_dvd_sub_of_sq_add_one hq hq2 hd⟩
  have hu_sf : Squarefree u := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqd
    have hqu : q∣u := (dvd_mul_right q q).trans hqd
    have hqgt := (hqcond q hq hqu).1
    have hqφ := Nat.totient_dvd_of_dvd hqd
    rw [←pow_two,Nat.totient_prime_pow_succ hq 1,pow_one] at hqφ
    have hqφ' : q∣u.totient := (dvd_mul_right q (q-1)).trans hqφ
    have hq1 : q∣2*u := dvd_mul_of_dvd_right hqu 2
    have hq2 : q∣2*u.totient := dvd_mul_of_dvd_right hqφ' 2
    have hq3 : q∣x+3 := by
      have hsum : 2*u=2*u.totient+(x+3) := by omega
      rw [hsum] at hq1
      exact (Nat.dvd_add_iff_right hq2).2 hq1
    have hpmul : q∣(x+3)*p := dvd_mul_of_dvd_left hq3 p
    have hrel : (x+3)*p=2*u+(3*p-1) := by
      have hh : (x+3)*p=x*p+3*p := by ring
      omega
    rw [hrel] at hpmul
    have hdiv := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hqu 2)).2 hpmul
    let v := (3*p-1)/4
    have hv : 3*p-1=4*v := by dsimp [v]; omega
    rw [hv] at hdiv
    have hq4 : ¬q∣4 := by
      intro hd
      have hh := Nat.le_of_dvd (by decide : 0<4) hd
      have hqeq : q=4 := by omega
      subst q
      contradiction
    have hqv := (hq.dvd_mul.1 hdiv).resolve_left hq4
    have hvp : 0<v := by omega
    have hqle := Nat.le_of_dvd hvp hqv
    omega
  have hprod := Nat.prod_primeFactors_of_squarefree hu_sf
  have hcard : 3≤u.primeFactors.card := by
    by_contra! hn
    have hcardcases : u.primeFactors.card=0 ∨ u.primeFactors.card=1 ∨ u.primeFactors.card=2 := by omega
    rcases hcardcases with h0|h1|h2
    · have hempty := Finset.card_eq_zero.1 h0
      have hz := Nat.primeFactors_eq_empty.1 hempty
      omega
    · obtain ⟨q,hqf⟩ := Finset.card_eq_one.1 h1
      rw [hqf,Finset.prod_singleton] at hprod
      have hqmem : q∈u.primeFactors := by simp [hqf]
      have hq := Nat.prime_of_mem_primeFactors hqmem
      have hupr : u.Prime := hprod ▸ hq
      rw [Nat.totient_prime hupr] at hdef
      have := hupr.two_le
      omega
    · obtain ⟨q,r,hqr,hqr_f⟩ := Finset.card_eq_two.1 h2
      have hqm : q∈u.primeFactors := by simp [hqr_f]
      have hrm : r∈u.primeFactors := by simp [hqr_f]
      have ⟨hq,hqu,_⟩ := Nat.mem_primeFactors.1 hqm
      have ⟨hr,hru,_⟩ := Nat.mem_primeFactors.1 hrm
      have ⟨hqgt,hq4⟩ := hqcond q hq hqu
      have ⟨hrgt,hr4⟩ := hqcond r hr hru
      have hqle : p+2≤q := by omega
      have hrle : p+2≤r := by omega
      rw [hqr_f,Finset.prod_insert (by simpa using hqr),Finset.prod_singleton] at hprod
      have hφ : u.totient=(q-1)*(r-1) := by
        rw [←hprod,Nat.totient_mul ((Nat.coprime_primes hq hr).2 hqr),
          Nat.totient_prime hq,Nat.totient_prime hr]
      have hqsub : q-1+1=q := by omega
      have hrsub : r-1+1=r := by omega
      have hφ' : u.totient+q+r=u+1 := by
        rw [hφ,←hprod]
        nlinarith only [hqsub,hrsub]
      have hsum : 2*(q+r)=x+5 := by omega
      have hineq : (p+2)*(q+r)≤q*r+(p+2)^2 := by
        have hqz : (p:ℤ)+2≤q := by exact_mod_cast hqle
        have hrz : (p:ℤ)+2≤r := by exact_mod_cast hrle
        have hz : ((p:ℤ)+2)*(q+r)≤(q:ℤ)*r+((p:ℤ)+2)^2 := by
          nlinarith only [mul_nonneg (sub_nonneg.2 hqz) (sub_nonneg.2 hrz)]
        exact_mod_cast hz
      have hmul := congrArg (fun n : ℕ => (p+2)*n) hsum
      have hineq' : (p+2)*(x+5)≤2*u+2*(p+2)^2 := by nlinarith only [hmul,hineq,hprod]
      have hxl : x≥p^3 := hxp
      have hs : p*p*p ≥ 3*p*p := hppi'
      nlinarith only [hineq',hu',hxstrong,hppi,hp3]
  have h4prod : (∏ q ∈ u.primeFactors, (4:ℕ)) ∣ ∏ q ∈ u.primeFactors,(q-1) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro q hqm
    exact (hqcond q (Nat.prime_of_mem_primeFactors hqm) (Nat.dvd_of_mem_primeFactors hqm)).2
  rw [Finset.prod_const] at h4prod
  have h64 : 64∣u.totient := by
    have hdp : 64∣4^u.primeFactors.card := Nat.pow_dvd_pow 4 hcard
    rw [Nat.totient_eq_div_primeFactors_mul]
    exact dvd_mul_of_dvd_right (hdp.trans h4prod) _
  have hx1 : p+1∣x+1 := by
    have ho : Odd (2*j+1) := ⟨j,by ring⟩
    dsimp [x]
    simpa using ho.nat_add_dvd_pow_add_pow (x:=p) (y:=1)
  obtain ⟨t,htx⟩ := hx1
  let v := (p-1)*t-1
  have htpos : 0<t := by
    by_contra! hn
    have : t=0 := by omega
    simp [this] at htx
  have hvsub : v+1=(p-1)*t := by
    have : 0<(p-1)*t := Nat.mul_pos (by omega) htpos
    dsimp [v]; omega
  have hvodd : Odd v := by
    have hpeven : Even (p-1) := ⟨(p-1)/2,by omega⟩
    have he : Even ((p-1)*t) := hpeven.mul_right t
    rcases he with ⟨a,ha⟩
    exact ⟨v/2,by omega⟩
  have hvφ : (p+1)*v=2*u.totient := by
    have hrel : (p+1)*(v+1)=(p-1)*(x+1) := by rw [hvsub,htx]; ring
    nlinarith only [hrel,ht,hp_sub]
  have h128 : 128∣(p+1)*v := by
    rw [hvφ]
    simpa using mul_dvd_mul (dvd_refl 2) h64
  have hc : Nat.Coprime 128 v := by
    have hcp : Nat.Coprime 2 v := Nat.prime_two.coprime_iff_not_dvd.2 (by
      rcases hvodd with ⟨a,ha⟩; omega)
    exact hcp.pow_left 7
  exact ⟨u,hu,hu_sf,hcard,hqcond,hc.dvd_of_dvd_mul_right h128⟩

theorem no_even_exp_two_mod_four {p j : ℕ} (hp : p.Prime) (hpm : p%4=3)
    (hj : 0<j) (h : IsTerm (p^(4*j+2))) : False := by
  have hp3 : 3≤p := by omega
  have h' : IsTerm (p^(2*(2*j)+2)) := by
    rwa [show 2*(2*j)+2=4*j+2 by ring]
  obtain ⟨u,hu,hf,hc,hq,h128⟩ := even_exp_residual hp hpm (show 0<2*j by omega) h'
  rw [show 2*(2*j)+2=4*j+2 by ring] at hu
  have hp2m : p^2%4=1 := by norm_num [pow_two,Nat.mul_mod,hpm]
  obtain ⟨v,hv⟩ : ∃ v : ℕ, p^2+1=2*v := ⟨(p^2+1)/2,by omega⟩
  have hv1 : 1<v := by nlinarith
  have hvsmall : v < p^2 := by nlinarith
  have hd : p^2+1∣p^(4*j+2)+1 := by
    have ho : Odd (2*j+1) := ⟨j,by ring⟩
    have hh : p^2+1 ∣ (p^2)^(2*j+1)+1 := by
      simpa using ho.nat_add_dvd_pow_add_pow (x:=p^2) (y:=1)
    simpa [←pow_mul,show 2*(2*j+1)=4*j+2 by ring] using hh
  rw [hv,hu] at hd
  obtain ⟨t,ht⟩ := hd
  rw [mul_assoc] at ht
  have hvu : v∣u := ⟨t,by omega⟩
  have hvpr : v.Prime := by
    by_contra! hn
    let q := v.minFac
    have hqpr : q.Prime := Nat.minFac_prime (by omega)
    have hqv : q∣v := Nat.minFac_dvd v
    have hqgt := (hq q hqpr (hqv.trans hvu)).1
    have hqle : q^2≤v := Nat.minFac_sq_le_self (by omega) hn
    nlinarith only [hqgt,hqle,hvsmall]
  have hvdiv : p-1∣v-1 := by
    let w := (p+1)/2
    have hw : p+1=2*w := by dsimp [w]; omega
    have hp_sub : p-1+1=p := by omega
    have hv_sub : v-1+1=v := by omega
    refine ⟨w,?_⟩
    nlinarith only [hw,hv,hp_sub,hv_sub]
  have hφ := Nat.totient_dvd_of_dvd hvu
  rw [Nat.totient_prime hvpr] at hφ
  have hpφ := hvdiv.trans hφ
  have huodd : Odd u := by
    have hpm4 : p^(4*j+2)%4=1 := by
      rw [show 4*j+2=2*(2*j+1) by ring]
      exact odd_pow_mod hp2m (by decide)
    exact ⟨u/2,by omega⟩
  have ht := term_nat h
  rw [show 4*j+2=(4*j+1)+1 by omega,Nat.totient_prime_pow_succ hp (4*j+1),
    show p^(4*j+1+1)+1=2*u by simpa using hu,
    Nat.totient_two_mul_of_odd huodd] at ht
  have hdiv1 : p-1∣p^(4*j+1)*(p-1) := dvd_mul_left _ _
  rw [ht] at hdiv1
  have hdiv2 : p-1∣2*u.totient := dvd_mul_of_dvd_right hpφ 2
  have hdiv3 : p-1∣2 := (Nat.dvd_add_iff_right hdiv2).2 hdiv1
  have hp_le := Nat.le_of_dvd (by decide : 0<2) hdiv3
  have hpeq : p=3 := by omega
  omega

theorem four_dvd_exp_of_even_residual {p j : ℕ} (hp : p.Prime) (hpm : p%4=3)
    (hj : 0<j) (h : IsTerm (p^(2*j+2))) : 4∣2*j+2 := by
  by_contra! hn
  let i := j/2
  have hji : j=2*i := by dsimp [i]; omega
  have hip : 0 < i := by dsimp [i]; omega
  have hri : IsTerm (p^(4*i+2)) := by
    rwa [←show 2*j+2=4*i+2 by omega]
  exact no_even_exp_two_mod_four hp hpm hip hri

theorem odd_prime_exponent_constraint {p j l : ℕ} (hp : p.Prime) (hpm : p%4=3)
    (hj : 0<j) (h : IsTerm (p^(2*j+2))) (hl : l.Prime) (hl2 : l≠2)
    (hld : l∣2*j+2) : ¬l∣p*(p-1) := by
  obtain ⟨u,hu,hf,hc,hqcond,h128⟩ := even_exp_residual hp hpm hj h
  obtain ⟨b,hb⟩ := hld
  have hbpos : 0<b := by
    by_contra! hn
    have he : b=0 := by omega
    simp [he] at hb
  let t := p^b
  have hp3 : 3≤p := by omega
  have ht : 1<t := one_lt_pow₀ (by omega) (by omega)
  have htmod : t%2=1 := by
    dsimp [t]
    rw [Nat.pow_mod,show p%2=1 by omega]
    norm_num
  obtain ⟨v,hv⟩ : ∃ v : ℕ, t+1=2*v := ⟨(t+1)/2,by omega⟩
  have hlodd := hl.odd_of_ne_two hl2
  have hd : t+1∣t^l+1 := by
    simpa using hlodd.nat_add_dvd_pow_add_pow (x:=t) (y:=1)
  obtain ⟨w,hw⟩ := hd
  have hw1 : 1<w := by
    have hl3 : 3≤l := by have := hl.two_le; omega
    have hlt : t<t^l := by simpa using pow_lt_pow_right₀ ht (show 1<l by omega)
    by_contra! hn
    interval_cases w <;> simp at hw <;> omega
  have hpow : p^(2*j+2)+1=t^l+1 := by rw [hb,mul_comm l b,pow_mul]
  have hprod : u=v*w := by
    rw [hpow,hw,hv,mul_assoc] at hu
    omega
  obtain ⟨q,hq,hqw⟩ := Nat.exists_prime_and_dvd (show w≠1 by omega)
  have hqu : q∣u := by rw [hprod]; exact dvd_mul_of_dvd_right hqw v
  have hqgt := (hqcond q hq hqu).1
  have hq2 : q≠2 := by omega
  have hqv_not : ¬q∣t+1 := by
    intro hd
    rw [hv] at hd
    have hnot : ¬q∣2 := fun hh => hq2 ((Nat.dvd_prime_two_le Nat.prime_two hq.two_le).1 hh)
    have hqv := (hq.dvd_mul.1 hd).resolve_left hnot
    have hqq : q*q∣u := by rw [hprod]; exact mul_dvd_mul hqv hqw
    exact (Nat.squarefree_iff_prime_squarefree.1 hf q hq) hqq
  have hqpow : q∣t^l+1 := by rw [hw]; exact dvd_mul_of_dvd_right hqw (t+1)
  let : Fact q.Prime := ⟨hq⟩
  have hcast : (t:ZMod q)^l+1=0 := by
    have he := (ZMod.natCast_eq_zero_iff (t^l+1) q).2 hqpow
    push_cast at he
    exact he
  let z : ZMod q := -(t:ZMod q)
  have hzpow : z^l=1 := by
    dsimp [z]
    rw [hlodd.neg_pow]
    linear_combination -hcast
  have hz1 : z≠1 := by
    intro he
    have hh : (t:ZMod q)+1=0 := by dsimp [z] at he; linear_combination -he
    have he' : ((t+1:ℕ):ZMod q)=0 := by push_cast; exact hh
    exact hqv_not ((ZMod.natCast_eq_zero_iff (t+1) q).1 he')
  have hz0 : z≠0 := by
    intro he
    rw [he,zero_pow hl.ne_zero] at hzpow
    exact zero_ne_one hzpow
  have horder : orderOf z=l := by
    rcases (Nat.dvd_prime hl).1 (orderOf_dvd_of_pow_eq_one hzpow) with he|he
    · exact False.elim (hz1 (orderOf_eq_one_iff.1 he))
    · exact he
  have hlq : l∣q-1 := horder ▸ ZMod.orderOf_dvd_card_sub_one hz0
  have hqφ := Nat.totient_dvd_of_dvd hqu
  rw [Nat.totient_prime hq] at hqφ
  have hlφ := hlq.trans hqφ
  have hp2m : p^2%4=1 := by norm_num [pow_two,Nat.mul_mod,hpm]
  have huodd : Odd u := by
    have hpm4 : p^(2*j+2)%4=1 := by
      rw [show 2*j+2=2*(j+1) by ring]
      exact odd_pow_mod hp2m (by decide)
    exact ⟨u/2,by omega⟩
  have he := term_nat h
  rw [show 2*j+2=(2*j+1)+1 by omega,Nat.totient_prime_pow_succ hp (2*j+1),
    show p^(2*j+1+1)+1=2*u by simpa using hu,
    Nat.totient_two_mul_of_odd huodd] at he
  intro hlprod
  have hlprod' : l∣p^(2*j+1)*(p-1) := by
    rcases hl.dvd_mul.1 hlprod with h1|h1
    · exact dvd_mul_of_dvd_left (h1.trans (dvd_pow_self p (by omega))) _
    · exact dvd_mul_of_dvd_right h1 _
  rw [he] at hlprod'
  have hl2φ : l∣2*u.totient := dvd_mul_of_dvd_right hlφ 2
  have hltwo := (Nat.dvd_add_iff_right hl2φ).2 hlprod'
  exact hl2 ((Nat.dvd_prime_two_le Nat.prime_two hl.two_le).1 hltwo)


theorem power_two_dvd_sub_of_pow_add_one {q x s : ℕ} (hq : q.Prime) (hq2 : q≠2)
    (hd : q∣x^(2^s)+1) : 2^(s+1)∣q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro he
    exact hq2 ((Nat.dvd_prime_two_le Nat.prime_two hq.two_le).1
      ((ZMod.natCast_eq_zero_iff 2 q).1 he))
  have hx : (x : ZMod q)^(2^s)+1=0 := by
    have he := (ZMod.natCast_eq_zero_iff (x^(2^s)+1) q).2 hd
    push_cast at he
    exact he
  have hxne : (x : ZMod q)^(2^s)≠1 := by
    intro he
    rw [he] at hx
    norm_num at hx
    exact h2 hx
  have hxpow : (x : ZMod q)^(2^(s+1))=1 := by
    rw [pow_succ 2 s,pow_mul,show (x:ZMod q)^(2^s) = -1 by linear_combination hx]
    norm_num
  have hx0 : (x : ZMod q)≠0 := by
    intro he
    have hs : (2^s:ℕ)≠0 := pow_ne_zero _ (by decide)
    simp [he,hs] at hx
  obtain ⟨t,ht,htord⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (orderOf_dvd_of_pow_eq_one hxpow)
  have hte : t=s+1 := by
    by_contra! hn
    have ht_le : t ≤ s := by omega
    have hdiv : orderOf (x:ZMod q)∣2^s := by rw [htord]; exact Nat.pow_dvd_pow 2 ht_le
    exact hxne (orderOf_dvd_iff_pow_eq_one.1 hdiv)
  rw [hte] at htord
  rw [←htord]
  exact ZMod.orderOf_dvd_card_sub_one hx0

theorem factor_order_constraint {p a u q s : ℕ} (hq : q.Prime) (hq2 : q≠2)
    (hu : p^a+1=2*u) (hqu : q∣u) (hs : 2^s∣a) : 2^(s+1)∣q-1 := by
  obtain ⟨b,hb⟩ := hs
  apply power_two_dvd_sub_of_pow_add_one (x:=p^b) hq hq2
  rw [←pow_mul, mul_comm b,←hb,hu]
  exact dvd_mul_of_dvd_right hqu 2

theorem even_phi_odd_factor {p j u : ℕ} (hp : p.Prime) (hpm : p%4=3)
    (h : IsTerm (p^(2*j+2))) (hu : p^(2*j+2)+1=2*u) :
    ∃ v : ℕ, Odd v ∧ (p+1)*v=2*u.totient := by
  have hp3 : 3≤p := by omega
  have hp2m : p^2%4=1 := by norm_num [pow_two,Nat.mul_mod,hpm]
  have huodd : Odd u := by
    have hpm4 : p^(2*j+2)%4=1 := by
      rw [show 2*j+2=2*(j+1) by ring]
      exact odd_pow_mod hp2m (by decide)
    exact ⟨u/2,by omega⟩
  let x := p^(2*j+1)
  have ht := term_nat h
  rw [show 2*j+2=(2*j+1)+1 by omega,Nat.totient_prime_pow_succ hp (2*j+1),
    show p^(2*j+1+1)+1=2*u by simpa using hu,
    Nat.totient_two_mul_of_odd huodd] at ht
  change x*(p-1)=2*u.totient+2 at ht
  have hx1 : p+1∣x+1 := by
    have ho : Odd (2*j+1) := ⟨j,by ring⟩
    dsimp [x]
    simpa using ho.nat_add_dvd_pow_add_pow (x:=p) (y:=1)
  obtain ⟨t,htx⟩ := hx1
  let v := (p-1)*t-1
  have htpos : 0<t := by
    by_contra! hn
    have : t=0 := by omega
    simp [this] at htx
  have hvsub : v+1=(p-1)*t := by
    have : 0<(p-1)*t := Nat.mul_pos (by omega) htpos
    dsimp [v]; omega
  have hvodd : Odd v := by
    have hpeven : Even (p-1) := ⟨(p-1)/2,by omega⟩
    have he : Even ((p-1)*t) := hpeven.mul_right t
    rcases he with ⟨a,ha⟩
    exact ⟨v/2,by omega⟩
  have hvφ : (p+1)*v=2*u.totient := by
    have hrel : (p+1)*(v+1)=(p-1)*(x+1) := by rw [hvsub,htx]; ring
    have hp_sub : p-1+1=p := by omega
    nlinarith only [hrel,ht,hp_sub]
  exact ⟨v,hvodd,hvφ⟩

theorem pow_two_dvd_p_add_one_of_phi {p u n : ℕ}
    (hv : ∃ v : ℕ, Odd v ∧ (p+1)*v=2*u.totient)
    (hd : 2^n∣u.totient) : 2^(n+1)∣p+1 := by
  obtain ⟨v,hvodd,hvφ⟩ := hv
  have hd2 : 2^(n+1)∣(p+1)*v := by
    rw [hvφ,pow_succ']
    exact mul_dvd_mul (dvd_refl 2) hd
  have hc : Nat.Coprime (2^(n+1)) v := by
    have hcp : Nat.Coprime 2 v := Nat.prime_two.coprime_iff_not_dvd.2 (by
      rcases hvodd with ⟨a,ha⟩; omega)
    exact hcp.pow_left (n+1)
  exact hc.dvd_of_dvd_mul_right hd2

theorem pow_two_dvd_phi_of_factors {u n : ℕ}
    (hq : ∀ q ∈ u.primeFactors, 2^n∣q-1) :
    2^(n*u.primeFactors.card)∣u.totient := by
  have hprod : (∏ q ∈ u.primeFactors, (2:ℕ)^n) ∣ ∏ q ∈ u.primeFactors,(q-1) := by
    apply Finset.prod_dvd_prod_of_dvd
    exact hq
  rw [Finset.prod_const,←pow_mul] at hprod
  rw [Nat.totient_eq_div_primeFactors_mul]
  exact dvd_mul_of_dvd_right hprod _

set_option maxHeartbeats 3000000 in
theorem strengthened_even_constraints {p j u : ℕ} (hp : p.Prime) (hpm : p%4=3)
    (h : IsTerm (p^(2*j+2))) (hu : p^(2*j+2)+1=2*u)
    (hf : Squarefree u) (hc : 3≤u.primeFactors.card) (ha4 : 4∣2*j+2)
    (hq : ∀ q : ℕ, q.Prime → q∣u → p<q ∧ 4∣q-1) :
    (∀ q : ℕ, q.Prime → q∣u → p<q ∧ 8∣q-1 ∧
      (∀ s : ℕ, 2^s∣2*j+2 → 2^(s+1)∣q-1)) ∧
    (∀ s : ℕ, 2^s∣2*j+2 → 2^((s+1)*u.primeFactors.card+1)∣p+1) ∧
    2048∣p+1 := by
  have hp3 : 3≤p := by omega
  have hv := even_phi_odd_factor hp hpm h hu
  have hqord (q : ℕ) (hqp : q.Prime) (hqu : q∣u) (s : ℕ) (hs : 2^s∣2*j+2) :
      2^(s+1)∣q-1 :=
    factor_order_constraint hqp (by have := (hq q hqp hqu).1; omega) hu hqu hs
  have hq8 (q : ℕ) (hqp : q.Prime) (hqu : q∣u) : 8∣q-1 :=
    hqord q hqp hqu 2 ha4
  have hphi3 : 2^(3*u.primeFactors.card)∣u.totient :=
    pow_two_dvd_phi_of_factors (fun q hqm =>
      hq8 q (Nat.prime_of_mem_primeFactors hqm) (Nat.dvd_of_mem_primeFactors hqm))
  have hbound (s : ℕ) (hs : 2^s∣2*j+2) : 2^((s+1)*u.primeFactors.card+1)∣p+1 :=
    pow_two_dvd_p_add_one_of_phi hv (pow_two_dvd_phi_of_factors (fun q hqm =>
      hqord q (Nat.prime_of_mem_primeFactors hqm) (Nat.dvd_of_mem_primeFactors hqm) s hs))
  refine ⟨fun q hqp hqu => ⟨(hq q hqp hqu).1,hq8 q hqp hqu,hqord q hqp hqu⟩,hbound,?_⟩
  have h1024 : 1024∣p+1 :=
    (Nat.pow_dvd_pow 2 (show 10≤(2+1)*u.primeFactors.card+1 by omega)).trans (hbound 2 ha4)
  by_contra! hn
  have hnphi : ¬1024∣u.totient := by
    intro hd
    exact hn (pow_two_dvd_p_add_one_of_phi (n:=10) hv hd)
  have hcard3 : u.primeFactors.card=3 := by
    by_contra! hne
    have hdd : 1024∣2^(3*u.primeFactors.card) := Nat.pow_dvd_pow 2 (by omega : 10≤3*u.primeFactors.card)
    exact hnphi (hdd.trans hphi3)
  have hq16 (q : ℕ) (hqm : q∈u.primeFactors) : ¬16∣q-1 := by
    intro hd
    have hprod : (∏ r ∈ u.primeFactors.erase q, (8:ℕ)) ∣
        ∏ r ∈ u.primeFactors.erase q,(r-1) := by
      apply Finset.prod_dvd_prod_of_dvd
      intro r hr
      have hrm := Finset.mem_of_mem_erase hr
      exact hq8 r (Nat.prime_of_mem_primeFactors hrm) (Nat.dvd_of_mem_primeFactors hrm)
    rw [Finset.prod_const,Finset.card_erase_of_mem hqm,hcard3] at hprod
    have hdiv : 1024∣(q-1)*∏ r ∈ u.primeFactors.erase q,(r-1) := mul_dvd_mul hd hprod
    rw [Finset.mul_prod_erase _ (fun r : ℕ => r-1) hqm] at hdiv
    apply hnphi
    rw [Nat.totient_eq_div_primeFactors_mul]
    exact dvd_mul_of_dvd_right hdiv _
  have hqmod (q : ℕ) (hqm : q∈u.primeFactors) : q%16=9 := by
    have h8 := hq8 q (Nat.prime_of_mem_primeFactors hqm) (Nat.dvd_of_mem_primeFactors hqm)
    have h16 := hq16 q hqm
    have := (Nat.prime_of_mem_primeFactors hqm).two_le
    omega
  have huc : (u:ZMod 16)=9 := by
    rw [←Nat.prod_primeFactors_of_squarefree hf,Nat.cast_prod]
    calc
      (∏ q ∈ u.primeFactors, (q:ZMod 16)) =
          ∏ q ∈ u.primeFactors, (9:ZMod 16) := by
        apply Finset.prod_congr rfl
        intro q hqm
        exact (ZMod.natCast_eq_natCast_iff' q 9 16).2 (by simpa using hqmod q hqm)
      _ = 9 := by rw [Finset.prod_const,hcard3]; decide
  have humod9 : u%16=9 := by
    have := (ZMod.natCast_eq_natCast_iff' u 9 16).1 huc
    simpa using this
  have hpm32 : p%32=31 := by omega
  have hp2m32 : p^2%32=1 := by norm_num [pow_two,Nat.mul_mod,hpm32]
  have hpowmod : p^(2*j+2)%32=1 := by
    rw [show 2*j+2=2*(j+1) by ring]
    exact odd_pow_mod hp2m32 (by decide)
  omega


/-- Exclude twice a positive power of a prime congruent to three modulo four. -/
def H1 : Prop :=
  ∀ p a : ℕ, p.Prime → p % 4 = 3 → 0 < a → ¬ IsTerm (2*p^a)

/-- Exclude the remaining odd prime powers, whose adjacent odd part is highly restricted. -/
def H2 : Prop :=
  ∀ p j u : ℕ, p.Prime → p % 4 = 3 → 0 < j → 2048 ∣ p+1 → 4 ∣ 2*j+2 →
    p^(2*j+2)+1=2*u → Squarefree u → 3 ≤ u.primeFactors.card →
    (∀ q : ℕ, q.Prime → q ∣ u → p < q ∧ 8 ∣ q-1 ∧
      (∀ s : ℕ, 2^s ∣ 2*j+2 → 2^(s+1) ∣ q-1)) →
    (∀ s : ℕ, 2^s ∣ 2*j+2 → 2^((s+1)*u.primeFactors.card+1) ∣ p+1) →
    (∀ l : ℕ, l.Prime → l ≠ 2 → l ∣ 2*j+2 → ¬ l ∣ p*(p-1)) →
    ¬ IsTerm (p^(2*j+2))

theorem main : H1 → H2 → OMA.R_oeis_a376338_R1.H2 := by
  intro h1 h2 k hnp hk
  obtain ⟨p,a,hp,hpm,ha,hka|hka⟩ := term_structure hk
  · subst k
    have ha1 : a ≠ 1 := by
      intro he
      subst a
      exact hnp (by simpa using hp)
    by_cases ha2 : a = 2
    · subst a
      rw [square_case hp hpm hk]
      decide
    · have ha3 : 3 ≤ a := by omega
      by_cases he : a % 2 = 0
      · let j := (a-2)/2
        have hae : a = 2*j+2 := by dsimp [j]; omega
        have hj : 0<j := by dsimp [j]; omega
        rw [hae] at hk
        obtain ⟨u,hu,hf,hc,hq,h128⟩ := even_exp_residual hp hpm hj hk
        have h4 := four_dvd_exp_of_even_residual hp hpm hj hk
        have hl : ∀ l : ℕ, l.Prime → l≠2 → l∣2*j+2 → ¬l∣p*(p-1) :=
          fun l hl hl2 hld => odd_prime_exponent_constraint hp hpm hj hk hl hl2 hld
        obtain ⟨hqstrong,hbound,h2048⟩ := strengthened_even_constraints hp hpm hk hu hf hc h4 hq
        exact False.elim (h2 p j u hp hpm hj h2048 h4 hu hf hc hqstrong hbound hl hk)
      · let j := a/2
        have hae : a=2*j+1 := by dsimp [j]; omega
        have hj : 0<j := by dsimp [j]; omega
        rw [hae] at hk
        exact False.elim (no_odd_exp hp hpm hj hk)
  · rw [hka] at hk
    exact False.elim (h1 p a hp hpm ha hk)

end OMA.R_oeis_a376338_R1_H2_R2
