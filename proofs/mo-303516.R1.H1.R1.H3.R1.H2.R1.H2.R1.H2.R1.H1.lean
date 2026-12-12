import OMAReductions.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-!
# Three coprime residue classes below 8φ(m)
Credit: @Topgrace
Source: https://mathoverflow.net/questions/303516

Set A=m+F and L=m+2F. A counterexample forces A to be
supported on 3,5,7 and (2m+F)/2 on 3,5,7,11,13. Each prime
p>3 dividing L gives the shift n=2(p−1)F−m. A second prime
factor of n would supply the missing factor two in φ(n), so
n is a power of p. In the three classes here its exponent is odd.

For m=5 modulo 8, all prime factors of L would be 3 modulo 8.
For m=3, one gets 3 dividing L and F=1 modulo 3, which makes
the shift impossible for any other prime p by reduction modulo 3.
For m=1, unless A is a square, 3,5,7 all divide A. Then
(2m+F)/2 is a square and all prime factors of L would be
−1 modulo 5, contradicting L being a nonresidue there.
In the square case two distinct large prime factors of L
would force −2 to be a square modulo a prime that is 7 modulo 8.

The only remaining configuration L=3^c is excluded by the same
two finite congruence tests as in the shared-three branch.
-/

namespace SunCoprime
open Finset

private theorem two_power {m k : ℕ} (ho : Odd m) (hk : k ≤ m.primeFactors.card) :
    2^k ∣ m.totient := by
  have each (p : ℕ) (hp : p ∈ m.primeFactors) : 2 ∣ p-1 := by
    have prime := Nat.prime_of_mem_primeFactors hp
    have ne : p ≠ 2 := by
      intro e
      exact ho.not_two_dvd_nat (e ▸ Nat.dvd_of_mem_primeFactors hp)
    rw [← Nat.totient_prime prime]
    exact (Nat.totient_even (by have := prime.two_le; omega : 2 < p)).two_dvd
  have dv := Finset.prod_dvd_prod_of_dvd (fun _ : ℕ => 2) (fun p => p-1) each
  rw [Finset.prod_const] at dv
  rw [Nat.totient_eq_div_primeFactors_mul]
  exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow 2 hk) dv) _

private theorem residue (x e : ℕ) (hx : x%2 = 1) :
    (x^e)%8 = if e%2 = 0 then 1 else x%8 := by
  have sq : x*x%8 = 1 := by
    rw [Nat.mul_mod]
    have : x%8 = 1 ∨ x%8 = 3 ∨ x%8 = 5 ∨ x%8 = 7 := by omega
    rcases this with h | h | h | h <;> rw [h]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases he : e%2 = 0
    · rw [if_pos he, if_neg (by omega : (e+1)%2 ≠ 0), one_mul, Nat.mod_mod]
    · rw [if_neg he, if_pos (by omega : (e+1)%2 = 0), ← Nat.mul_mod, sq]

private theorem smooth (A B w : ℕ) (positive : 0 < w)
    (factors : ∀ p : ℕ, p.Prime → p ∣ w → p = A ∨ p = B) :
    ∃ b c : ℕ, w = A^b*B^c := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    by_cases one : w = 1
    · exact ⟨0, 0, by simpa⟩
    obtain ⟨p, hp, dvd⟩ := Nat.exists_prime_and_dvd one
    have dich := factors p hp dvd
    obtain ⟨t, rfl⟩ := dvd
    have pos : 0 < t := Nat.pos_of_mul_pos_left positive
    have lt : t < p*t := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt pos
    obtain ⟨b, c, he⟩ := ih t lt pos (fun q hq d => factors q hq (dvd_mul_of_dvd_right d _))
    rcases dich with e | e
    · exact ⟨b+1, c, by rw [he, e, pow_succ]; ring⟩
    · exact ⟨b, c+1, by rw [he, e, pow_succ]; ring⟩



private structure Bad (m F : ℕ) : Prop where
  high : 42 < m
  odd : Odd m
  mult : 64 ∣ F
  lt : m < 8*F
  none : ¬ (∃ n : ℕ, 0 < n ∧ (m+n) ∣ F*n.totient)

private theorem Bad.eight {m F : ℕ} (h : Bad m F) : 8 ∣ F := by
  have := h.mult
  omega

private theorem Bad.reject {m F k : ℕ} (h : Bad m F) (lt : m < k*F)
    (dv : k ∣ (k*F-m).totient) : False := by
  apply h.none
  refine ⟨k*F-m,by omega,?_⟩
  rw [Nat.add_sub_of_le lt.le,mul_comm k F]
  exact Nat.mul_dvd_mul_left _ (by rwa [mul_comm F k])

private theorem Bad.first {m F : ℕ} (h : Bad m F) (p : ℕ)
    (mem : p ∈ (m+F).primeFactors) : (p-1)*F ≤ m := by
  by_contra! lt
  apply h.reject lt
  have pr := Nat.prime_of_mem_primeFactors mem
  have raw := Nat.dvd_sub (dvd_mul_right p F) (Nat.dvd_of_mem_primeFactors mem)
  rw [show (p-1)*F-m=p*F-(m+F) by rw [Nat.sub_mul,one_mul]; omega,← Nat.totient_prime pr]
  exact Nat.totient_dvd_of_dvd raw

private theorem Bad.second {m F : ℕ} (h : Bad m F) (k : ℕ)
    (hp : (2*k+1).Prime) (dv : 2*k+1 ∣ 2*m+F) : k*F ≤ m := by
  by_contra! large
  let n := k*F-m
  have hn : n+m=k*F := Nat.sub_add_cancel large.le
  have eq : 2*n+(2*m+F)=(2*k+1)*F := by
    calc
      _ = 2*(n+m)+F := by ring
      _ = _ := by rw [hn]; ring
  have both : 2*k+1 ∣ 2*n+(2*m+F) := eq ▸ dvd_mul_right _ _
  have dn : 2*k+1 ∣ n := by
    rcases hp.dvd_mul.mp ((Nat.dvd_add_left dv).mp both) with two|done
    · have bound := Nat.le_of_dvd (by decide : 0 < 2) two
      have lo := hp.two_le
      omega
    · exact done
  apply h.reject large
  have phi := Nat.totient_dvd_of_dvd dn
  rw [Nat.totient_prime hp,Nat.add_sub_cancel] at phi
  exact dvd_trans (dvd_mul_left k 2) phi


private def M : ℕ := 16*27*5*7*13*37
private def N : ℕ := 64*5*17

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem sieve18a : ∀ i j : Fin 19, ∀ h : Fin 18,
    let X := 25^i.val*49^j.val
    let Y := 27*9^h.val
    X%13 = Y%13 →
    ∀ k : Fin 18, X%7 = (Y+22*121^k.val)%7 →
    ∀ l : Fin 18, X%M ≠ (Y+22*121^k.val*169^(l.val+1))%M := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem sieve18b : ∀ i j : Fin 19, ∀ h : Fin 18,
    let X := 25^i.val*49^j.val
    let Y := 27*9^h.val
    ∀ k : Fin 9, X%M ≠ (Y+22*121^(2*k.val+1))%M := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem sieve8 : ∀ i : Fin 9, ∀ j h : Fin 8,
    let X := 25^i.val*49^j.val
    let Y := 27*9^h.val
    X%64 = 3*Y%64 →
    ∀ k : Fin 4, X%N ≠ (Y+22*121^(2*k.val))%N := by
  decide +kernel

private theorem cyc {m t : ℕ} (a b n : ℕ) (ht : 0 < t)
    (r : a ≡ a*b^t [MOD m]) : a*b^(n%t) ≡ a*b^n [MOD m] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases lt : n < t
    · rw [Nat.mod_eq_of_lt lt]
    have e := r.mul_right (b^(n-t))
    rw [mul_assoc,← pow_add,show t+(n-t)=n by omega] at e
    have s := ih (n-t) (by omega)
    rw [show (n-t)%t=n%t by
      conv => rhs; rw [← Nat.sub_add_cancel (by omega : t ≤ n)]
      rw [Nat.add_mod_right]] at s
    exact s.trans e

private def clip (t n : ℕ) := if n=0 then 0 else (n-1)%t+1

private theorem per {m t : ℕ} (b n : ℕ) (ht : 0 < t)
    (r : b ≡ b*b^t [MOD m]) : b^(clip t n) ≡ b^n [MOD m] := by
  unfold clip
  split
  · subst n; exact Nat.ModEq.refl _
  · rw [pow_succ']
    have c := cyc b b (n-1) ht r
    rw [← pow_succ' b (n-1),Nat.sub_add_cancel (by omega : 1 ≤ n)] at c
    exact c

private theorem shorter (b n : ℕ) {m t : ℕ} (ht : 0 < t)
    (r : 1 ≡ b^t [MOD m]) : b^(n%t) ≡ b^n [MOD m] := by
  have e := cyc 1 b n ht (by rw [one_mul]; exact r : 1 ≡ 1*b^t [MOD m])
  simpa only [one_mul] using e

set_option maxHeartbeats 1000000 in
private theorem reduce18 (i j h k l : ℕ)
    (eq : 25^i*49^j=27*9^h+22*121^k*169^l) :
    l=0 ∧ k%2=0 := by
  have x := (per (m:=M) (t:=18) 25 i (by decide) (by decide)).mul
    (per (m:=M) (t:=18) 49 j (by decide) (by decide))
  have y := cyc (m:=M) (t:=18) 27 9 h (by decide) (by decide)
  have z := cyc (m:=M) (t:=18) 22 121 k (by decide) (by decide)
  have v := per (m:=M) (t:=18) 169 l (by decide) (by decide)
  rw [eq] at x
  have s := x.trans (y.add (z.mul v)).symm
  have small (a : ℕ) : clip 18 a < 19 := by unfold clip; split <;> omega
  let a : Fin 19 := ⟨clip 18 i,small i⟩
  let b : Fin 19 := ⟨clip 18 j,small j⟩
  let c : Fin 18 := ⟨h%18,by omega⟩
  have zero : l=0 := by
    by_contra ne
    rw [show clip 18 l=(l-1)%18+1 by unfold clip; rw [if_neg ne]] at s
    have s13 := s.of_dvd (by decide : 13 ∣ M)
    have d13 : 13 ∣ 22*121^(k%18)*169^((l-1)%18+1) :=
      dvd_mul_of_dvd_right (dvd_pow (by decide : 13 ∣ 169) (by omega)) _
    have r13 := s13.trans ((Nat.modEq_zero_iff_dvd.mpr d13).add_left (27*9^(h%18)))
    rw [add_zero] at r13
    have s7 := s.of_dvd (by decide : 7 ∣ M)
    have one : 169^((l-1)%18+1) ≡ 1 [MOD 7] := by
      simpa using (by decide : 169 ≡ 1 [MOD 7]).pow ((l-1)%18+1)
    have r7 := s7.trans ((one.mul_left (22*121^(k%18))).add_left (27*9^(h%18)))
    rw [mul_one] at r7
    exact sieve18a a b c r13 ⟨k%18,by omega⟩ r7 ⟨(l-1)%18,by omega⟩ s
  refine ⟨zero,?_⟩
  by_contra ne
  rw [zero,show clip 18 0=0 by decide,pow_zero,mul_one,
      show k%18=2*((k%18)/2)+1 by omega] at s
  exact sieve18b a b c ⟨(k%18)/2,by omega⟩ s

private theorem reduce8 (i j h k l : ℕ)
    (eq : 25^i*49^j=27*9^h+22*121^k*169^l)
    (match64 : 25^i*49^j ≡ 3*(27*9^h) [MOD 64]) : False := by
  obtain ⟨rfl,even⟩ := reduce18 i j h k l eq
  rw [pow_zero,mul_one] at eq
  have x := (per (m:=N) (t:=8) 25 i (by decide) (by decide)).mul
    (shorter (m:=N) (t:=8) 49 j (by decide) (by decide))
  have y := cyc (m:=N) (t:=8) 27 9 h (by decide) (by decide)
  have z := cyc (m:=N) (t:=8) 22 121 k (by decide) (by decide)
  have r := ((x.of_dvd (by decide : 64 ∣ N)).trans match64).trans
    ((y.mul_left 3).of_dvd (by decide : 64 ∣ N)).symm
  rw [eq] at x
  have s := x.trans (y.add z).symm
  rw [show k%8=2*((k%8)/2) by omega] at s
  exact sieve8 ⟨clip 8 i,by unfold clip; split <;> omega⟩ ⟨j%8,by omega⟩
    ⟨h%8,by omega⟩ r ⟨(k%8)/2,by omega⟩ s

private theorem no_small {T w e : ℕ} (odd : e%2=1) (eq : 2*T+3^e=w^2) :
    ¬ 5 ∣ T ∧ ¬ 7 ∣ T := by
  have table : ∀ i : Fin 35, ∀ j : Fin 12, j.val%2=1 →
    (3^j.val)%5 ≠ i.val^2%5 ∧ (3^j.val)%7 ≠ i.val^2%7 := by decide +kernel
  have unit := shorter (m:=35) (t:=12) 3 e (by decide) (by decide)
  have v := ((Nat.mod_modEq w 35).pow 2)
  rw [← eq] at v
  have test := table ⟨w%35,by omega⟩ ⟨e%12,by omega⟩ (by change e%12%2=1; omega)
  constructor
  · intro d
    apply test.1
    have h := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right d 2)
    have a := h.add_right (3^e)
    rw [zero_add] at a
    exact ((unit.of_dvd (by decide : 5 ∣ 35)).trans a.symm).trans
      (v.of_dvd (by decide : 5 ∣ 35)).symm
  · intro d
    apply test.2
    have h := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right d 2)
    have a := h.add_right (3^e)
    rw [zero_add] at a
    exact ((unit.of_dvd (by decide : 7 ∣ 35)).trans a.symm).trans
      (v.of_dvd (by decide : 7 ∣ 35)).symm

private theorem anisotropic (x y : ℕ) (bad : 5 ∣ 2*x^2+y^2) (ok : ¬ 5 ∣ y) : False := by
  have tab : ∀ i j : Fin 5, (2*i.val^2+j.val^2)%5=0 → j.val=0 := by decide
  have a := (((Nat.mod_modEq x 5).pow 2).mul_left 2).add ((Nat.mod_modEq y 5).pow 2)
  apply ok
  apply Nat.dvd_of_mod_eq_zero
  exact tab ⟨x%5,by omega⟩ ⟨y%5,by omega⟩ (a.trans (Nat.modEq_zero_iff_dvd.mpr bad))

private theorem power_product (x y i j : ℕ) (a : i%2=0) (b : j%2=0) :
    x^i*y^j=(x^(i/2)*y^(j/2))^2 := by
  rw [mul_pow,← pow_mul,← pow_mul,show i/2*2=i by omega,show j/2*2=j by omega]

set_option maxHeartbeats 1000000 in
private theorem last {U T d : ℕ} (hd : 4 ≤ d)
    (mod64 : U ≡ 3^(d-1) [MOD 64])
    (eq : 2*T+3^(d-2)=U) (tu : T%8=3^d%8)
    (i j k l : ℕ) (hu : U=5^i*7^j) (ht : T=11^k*13^l) : False := by
  have t8 : (11^k*13^l)%8=3^d%8 := by rwa [← ht]
  rw [Nat.mul_mod,residue 11 k (by decide),residue 13 l (by decide),residue 3 d (by decide)] at t8
  by_cases even : d%2=0
  · rw [if_pos even] at t8
    have par : k%2=0 ∧ l%2=0 := by split_ifs at t8 <;> norm_num at t8; omega
    have u8 : U%8=3 := by
      have h : U%8=3^(d-1)%8 := mod64.of_dvd (by decide : 8 ∣ 64)
      rw [h,residue 3 _ (by decide),if_neg (by omega : (d-1)%2≠0)]
    have dv : 5 ∣ U := by
      rw [hu] at u8 ⊢
      rw [Nat.mul_mod,residue 5 i (by decide),residue 7 j (by decide)] at u8
      have ne : i ≠ 0 := by
        intro z
        rw [z,if_pos (by decide : 0%2=0)] at u8
        split at u8 <;> norm_num at u8
      exact dvd_mul_of_dvd_left (dvd_pow_self _ ne) _
    apply anisotropic (11^(k/2)*13^(l/2)) (3^((d-2)/2))
    · rw [← power_product _ _ _ _ par.1 par.2,← ht,← pow_mul,
        show (d-2)/2*2=d-2 by omega,eq]
      exact dv
    · exact fun h => (by decide : ¬ 5 ∣ 3) ((by decide : Nat.Prime 5).dvd_of_dvd_pow h)
  · rw [if_neg even] at t8
    have par : k%2=1 ∧ l%2=0 := by split_ifs at t8 <;> norm_num at t8; omega
    have u8 : U%8=1 := by
      have h : U%8=3^(d-1)%8 := mod64.of_dvd (by decide : 8 ∣ 64)
      rw [h,residue 3 _ (by decide),if_pos (by omega : (d-1)%2=0)]
    rw [hu,Nat.mul_mod,residue 5 i (by decide),residue 7 j (by decide)] at u8
    have pp : i%2=0 ∧ j%2=0 := by split_ifs at u8 <;> norm_num at u8; omega
    have x : 25^(i/2)*49^(j/2)=U := by
      rw [hu,show 25=(5:ℕ)^2 by decide,show 49=(7:ℕ)^2 by decide,
        ← pow_mul,← pow_mul,show 2*(i/2)=i by omega,show 2*(j/2)=j by omega]
    have y : 27*9^((d-5)/2)=3^(d-2) := by
      rw [show 27=(3:ℕ)^3 by decide,show 9=(3:ℕ)^2 by decide,← pow_mul,← pow_add,
        show 3+2*((d-5)/2)=d-2 by omega]
    have z : 22*121^(k/2)*169^(l/2)=2*T := by
      rw [ht,show 121=(11:ℕ)^2 by decide,show 169=(13:ℕ)^2 by decide,
        ← pow_mul,← pow_mul,show 2*(l/2)=l by omega,
        show 11^k=11*11^(2*(k/2)) by rw [← pow_succ', show 2*(k/2)+1=k by omega]]
      ring
    apply reduce8 (i/2) (j/2) ((d-5)/2) (k/2) (l/2)
    · rw [x,y,z,add_comm,eq]
    · rw [x,y,← pow_succ',show d-2+1=d-1 by omega]
      exact mod64

private theorem Bad.left {m F : ℕ} (h : Bad m F)
    (p : ℕ) (pr : p.Prime) (d : p ∣ m+F) : p=3 ∨ p=5 ∨ p=7 := by
  have high := h.high
  have test := h.first p (pr.mem_primeFactors d (by omega))
  have small : p-1 < 8 := by
    by_contra! ge
    exact h.lt.not_ge ((Nat.mul_le_mul_right F ge).trans test)
  have n := h.odd.not_two_dvd_nat
  have dv := h.mult
  have odd : ¬ 2 ∣ p := fun t => (by omega : ¬ 2 ∣ m+F) (t.trans d)
  have := pr.two_le
  omega

private theorem Bad.right {m F : ℕ} (h : Bad m F)
    (p : ℕ) (pr : p.Prime) (d : p ∣ 2*m+F)
    (no2 : p≠2) (no3 : p≠3) (no5 : p≠5) (no7 : p≠7) : p=11 ∨ p=13 := by
  have odd := (pr.odd_of_ne_two no2).not_two_dvd_nat
  have e : 2*(p/2)+1=p := by omega
  have test := h.second (p/2) (by rwa [e]) (by rwa [e])
  have small : p/2 < 8 := by
    by_contra! ge
    exact h.lt.not_ge ((Nat.mul_le_mul_right F ge).trans test)
  exact (by decide : ∀ x : Fin 16, x.val.Prime → x.val≠2 → x.val≠3 → x.val≠5 →
    x.val≠7 → x.val=11 ∨ x.val=13) ⟨p,by omega⟩ pr no2 no3 no5 no7

private theorem remove {d U T : ℕ} (hd : 4 ≤ d)
    (mod64 : U ≡ 3^(d-1) [MOD 64]) (eq : 2*T+3^(d-2)=U)
    (i j : ℕ) (hu : U=5^i*7^j) : ¬ 5 ∣ T ∧ ¬ 7 ∣ T := by
  have r : U%8=3^(d-1)%8 := mod64.of_dvd (by decide : 8 ∣ 64)
  rw [hu,Nat.mul_mod,residue 5 i (by decide),residue 7 j (by decide),
      residue 3 (d-1) (by decide)] at r
  by_cases even : d%2=0
  · rw [if_neg (by omega : (d-1)%2≠0)] at r
    have par : i%2=1 ∧ j%2=1 := by split_ifs at r <;> norm_num at r; omega
    have u5 : 5 ∣ U := by rw [hu]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    have u7 : 7 ∣ U := by rw [hu]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    constructor
    · intro h
      have dv : 5 ∣ 3^(d-2) := by omega
      exact (by decide : ¬ 5 ∣ 3) ((by decide : Nat.Prime 5).dvd_of_dvd_pow dv)
    · intro h
      have dv : 7 ∣ 3^(d-2) := by omega
      exact (by decide : ¬ 7 ∣ 3) ((by decide : Nat.Prime 7).dvd_of_dvd_pow dv)
  · rw [if_pos (by omega : (d-1)%2=0)] at r
    have par : i%2=0 ∧ j%2=0 := by split_ifs at r <;> norm_num at r; omega
    exact no_small (by omega : (d-2)%2=1) (eq.trans (hu.trans
        (power_product 5 7 i j par.1 par.2)))

/- If p divides m+2φ(m), use the shift by 2(p−1). Any second
prime divisor of the shift supplies the missing factor of two. -/
set_option maxHeartbeats 900000 in
private theorem Bad.forced {m F p : ℕ} (h : Bad m F) (hp : p.Prime) (big : 5 ≤ p)
    (dv : p ∣ m+2*F) :
    ∃ j : ℕ, 0 < j ∧ m+2*F+p^j = 2*p*F := by
  have hi := h.high
  have lt := h.lt
  let n := 2*(p-1)*F-m
  have raw : 2*(p-1)*F=2*p*F-2*F := by
    rw [Nat.mul_sub, Nat.sub_mul, mul_one]
  have bound : m+2*F < 2*p*F := by
    have l := Nat.mul_le_mul_right F (Nat.mul_le_mul_left 2 big)
    omega
  have pn : 0 < n := by dsimp [n]; omega
  have eq : m+2*F+n = 2*p*F := by dsimp [n]; omega
  have dp : p ∣ n := by
    apply (Nat.dvd_add_right dv).mp
    rw [eq]
    exact dvd_mul_of_dvd_left (dvd_mul_left p 2) _
  have no := h.odd.not_two_dvd_nat
  have no2 : ¬ 2 ∣ n := by
    have e : 2 ∣ 2*p*F := dvd_mul_of_dvd_left (dvd_mul_right 2 p) _
    omega
  obtain ⟨j,e⟩ : ∃ j : ℕ, n = p^j := by
    refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
    intro q hq dq
    by_contra ne
    have cop := (Nat.coprime_primes hp hq).mpr (Ne.symm ne)
    have phi := Nat.totient_dvd_of_dvd (cop.mul_dvd_of_dvd_of_dvd dp dq)
    rw [Nat.totient_mul cop,Nat.totient_prime hp,Nat.totient_prime hq] at phi
    have oq : ¬ 2 ∣ q := fun d => no2 (d.trans dq)
    have fact : 2*(p-1) ∣ n.totient := by
      rw [mul_comm]
      exact dvd_trans (Nat.mul_dvd_mul_left _ (by omega : 2 ∣ q-1)) phi
    have test : m+n ∣ F*n.totient := by
      rw [show m+n=2*(p-1)*F by omega,mul_comm (2*(p-1))]
      exact Nat.mul_dvd_mul_left _ fact
    exact h.none ⟨n,by omega,test⟩
  refine ⟨j,?_,by rwa [← e]⟩
  by_contra! small
  have z : j=0 := by omega
  rw [z,pow_zero] at e
  have := Nat.le_of_dvd pn dp
  omega

set_option maxHeartbeats 900000 in
private theorem Bad.narrow {m F p : ℕ} (h : Bad m F) (hp : p.Prime)
    (big : 5 ≤ p) (dv : p ∣ m+2*F)
    (ne : m%8 ≠ 7) :
    p%8+m%8=8 ∧ ∃ z : ℕ, m+2*F+p*z^2=2*p*F := by
  obtain ⟨j,_,eq⟩ := h.forced hp big dv
  have odd := hp.odd_of_ne_two (by omega)
  have rem := residue p j (Nat.odd_iff.mp odd)
  have eight := h.eight
  have d : 8 ∣ 2*p*F := dvd_mul_of_dvd_right eight _
  have jo : j%2=1 := by split at rem <;> omega
  rw [if_neg (by omega : j%2 ≠ 0)] at rem
  have po := odd.not_two_dvd_nat
  have mo := h.odd.not_two_dvd_nat
  refine ⟨by omega,p^(j/2),?_⟩
  rw [← pow_mul,← pow_succ',show j/2*2+1=j by omega,eq]

private theorem factor_mod_eight (w r : ℕ) (pos : 0 < w) (odd : r%2=1)
    (same : ∀ p : ℕ, p.Prime → p ∣ w → p%8=r%8) :
    w%8=1 ∨ w%8=r%8 := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    by_cases one : w=1
    · exact Or.inl (by omega)
    obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd one
    have rem := same p pr dv
    obtain ⟨t,e⟩ := dv
    rw [e] at pos
    have tp : 0 < t := Nat.pos_of_mul_pos_left pos
    have tl : t < w := by rw [e]; simpa using Nat.mul_lt_mul_of_pos_right pr.one_lt tp
    have rest := ih t tl tp (fun q hq d => same q hq (by rw [e]; exact dvd_mul_of_dvd_right d _))
    rw [e,Nat.mul_mod,rem]
    rcases rest with a | a
    · exact Or.inr (by rw [a,mul_one,Nat.mod_mod])
    · left
      rw [a,← Nat.mul_mod,← pow_two,residue r 2 odd,if_pos (by decide : 2%2=0)]

set_option maxHeartbeats 900000 in
private theorem different {m F p q z X : ℕ} (hp : p.Prime) (rp : p%8=7) (hq : q.Prime)
    (ne : q ≠ p) (dp : p ∣ m+2*F) (cop : m.Coprime F)
    (ha : m+F=X^2) (eq : m+2*F+q*z^2=2*q*F) : False := by
  let : Fact p.Prime := ⟨hp⟩
  have nq : (q : ZMod p) ≠ 0 := by
    intro e
    exact ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp ((ZMod.natCast_eq_zero_iff q p).mp e)).symm
  have L : (m : ZMod p)+2*(F : ZMod p)=0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ p).mpr dp
  have sum : (m : ZMod p)+(F : ZMod p)=(X : ZMod p)^2 := by
    simpa using congrArg (fun n : ℕ => (n : ZMod p)) ha
  have nz : (X : ZMod p) ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide : 2 ≠ 0)] at sum
    have f : (F : ZMod p)=0 := by linear_combination L - sum
    have mm : (m : ZMod p)=0 := by rw [f,add_zero] at sum; exact sum
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,
      (ZMod.natCast_eq_zero_iff _ _).mp mm,(ZMod.natCast_eq_zero_iff _ _).mp f⟩) cop
  have z2 : (z : ZMod p)^2 = -2*(X : ZMod p)^2 := by
    have rr : (m : ZMod p)+2*(F : ZMod p)+(q : ZMod p)*(z : ZMod p)^2 =
        2*(q : ZMod p)*(F : ZMod p) := by simpa using congrArg (fun n : ℕ => (n : ZMod p)) eq
    rw [L,zero_add,mul_comm (2 : ZMod p),mul_assoc] at rr
    have e := mul_left_cancel₀ nq rr
    linear_combination e + 2 * L - 2 * sum
  have sq : IsSquare (-2 : ZMod p) := by
    refine ⟨(z : ZMod p) / X,?_⟩
    rw [← pow_two,div_pow,z2,mul_div_cancel_right₀ _ (pow_ne_zero 2 nz)]
  have := (ZMod.exists_sq_eq_neg_two_iff (by omega : p ≠ 2)).mp sq
  omega

set_option maxHeartbeats 1200000 in
private theorem Bad.only_three {m F : ℕ} (h : Bad m F) (cop : m.Coprime F)
    (rem : m%8=1) (X : ℕ) (ha : m+F=X^2) :
    ∃ c : ℕ, m+2*F=3^c := by
  have high := h.high
  have eight := h.eight
  have n2 := h.odd.not_two_dvd_nat
  refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
  intro p hp dp
  by_contra ne
  have lo : 5 ≤ p := by
    have l := hp.two_le
    have odd : ¬ 2 ∣ p := fun d => (by omega : ¬ 2 ∣ m+2*F) (d.trans dp)
    omega
  have rp : p%8=7 := by have := (h.narrow hp lo dp (by omega)).1; omega
  obtain ⟨a,b,pow⟩ := smooth 3 p (m+2*F) (by omega) (by
    intro q hq dq
    have l := hq.two_le
    have odd : ¬ 2 ∣ q := fun d => (by omega : ¬ 2 ∣ m+2*F) (d.trans dq)
    by_cases q3 : q=3
    · exact Or.inl q3
    right
    by_contra notp
    obtain ⟨z,eq⟩ := (h.narrow hq (by omega) dq (by omega)).2
    exact different hp rp hq notp dp cop ha eq)
  have b1 : b=1 := by
    by_cases bz : b=0
    · rw [pow,bz,pow_zero,mul_one] at dp
      exact (ne ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp
        (hp.dvd_of_dvd_pow dp))).elim
    by_contra bad
    obtain ⟨j,ge,eq⟩ := h.forced hp lo dp
    have ge : 2 ≤ j := by
      by_contra! sm
      have e : j=1 := by omega
      rw [e,pow_one] at eq
      have size := Nat.mul_le_mul_left (2*F-1) (by omega : 7 ≤ p)
      rw [Nat.sub_mul,Nat.sub_mul,mul_right_comm 2 F p] at size
      have lt := h.lt
      omega
    have sq : p^2 ∣ m+2*F := by
      rw [pow]; exact dvd_mul_of_dvd_right (pow_dvd_pow p (by omega)) _
    have dv := dvd_add sq (pow_dvd_pow p ge)
    rw [eq,pow_two,mul_comm 2 p,mul_assoc] at dv
    have dd := (Nat.dvd_of_mul_dvd_mul_left hp.pos dv)
    have df := (hp.dvd_mul.mp dd).resolve_left (by intro d; have := Nat.le_of_dvd (by decide : 0 < 2) d; omega)
    have dm := (Nat.dvd_add_left (dvd_mul_of_dvd_right df 2)).mp dp
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,dm,df⟩) cop
  have L : (m+2*F)%8=1 := by omega
  rw [pow,b1,pow_one,Nat.mul_mod,rp,residue 3 a (by decide)] at L
  split at L <;> norm_num at L

private theorem Bad.nonThree {m F p : ℕ} (h : Bad m F) (pr : p.Prime)
    (dv : p ∣ m+2*F) (ne : p≠3) : 5 ≤ p := by
  have odd := h.odd.not_two_dvd_nat
  have n2 : ¬ 2 ∣ p := fun e => (by omega : ¬ 2 ∣ m+2*F) (e.trans dv)
  have := pr.two_le
  omega

private theorem Bad.five {m F : ℕ} (h : Bad m F) (rem : m%8=5) : False := by
  have hi := h.high
  have even := h.eight
  have s := factor_mod_eight (m+2*F) 3 (by omega) (by decide) (by
    intro p pr dv
    by_cases e : p=3
    · rw [e]
    have := (h.narrow pr (h.nonThree pr dv e) dv (by omega)).1
    omega)
  omega

private theorem Bad.leftPair {m F : ℕ} (h : Bad m F) (cop : m.Coprime F)
    (dv : 3 ∣ m+2*F) : ∃ i j : ℕ, m+F=5^i*7^j := by
  have hi := h.high
  refine smooth 5 7 _ (by omega) ?_
  intro p pr dp
  exact (h.left p pr dp).resolve_left (by
    rintro rfl
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨3,pr,by omega,by omega⟩) cop)

private theorem not_square (p z : ℕ) (ne : ¬ 3 ∣ p)
    (F : ℕ) (rem : F%3=1) (rel : p*z^2 ≡ 2*p*F [MOD 3]) : False := by
  have tab : ∀ x y : Fin 3, ¬ 3 ∣ x.val → (x.val*y.val^2)%3 ≠ (2*x.val)%3 := by decide
  have a := (Nat.mod_modEq p 3).mul ((Nat.mod_modEq z 3).pow 2)
  have b := ((Nat.mod_modEq p 3).mul_left 2).mul (show 1 ≡ F [MOD 3] from rem.symm)
  rw [mul_one] at b
  exact tab ⟨p%3,by omega⟩ ⟨z%3,by omega⟩ (by change ¬ 3 ∣ p%3; omega)
    ((a.trans rel).trans b.symm)

set_option maxHeartbeats 800000 in
private theorem Bad.three {m F : ℕ} (h : Bad m F) (cop : m.Coprime F)
    (rem : m%8=3) : ∃ c : ℕ, m+2*F=3^c := by
  have hi := h.high
  have even := h.eight
  have dv : 3 ∣ m+2*F := by
    by_contra no
    have s := factor_mod_eight (m+2*F) 5 (by omega) (by decide) (by
      intro p pr dp
      have ne : p ≠ 3 := fun e => no (e ▸ dp)
      have := (h.narrow pr (h.nonThree pr dp ne) dp (by omega)).1
      omega)
    omega
  obtain ⟨i,j,A⟩ := h.leftPair cop dv
  have odd : i%2=1 := by
    have r : (5^i*7^j)%8=3 := by omega
    rw [Nat.mul_mod,residue 5 _ (by decide),residue 7 _ (by decide)] at r
    split_ifs at r <;> norm_num at r; omega
  have a : (m+F)%3=2 := by
    have b := ((by decide : (5:ℕ)^2 ≡ 1 [MOD 3]).pow (i/2)).mul
      ((by decide : 7 ≡ 1 [MOD 3]).pow j)
    rw [one_pow,one_pow,mul_one,← pow_mul] at b
    have r := b.mul_left 5
    rw [← mul_assoc,← pow_succ',show 2*(i/2)+1=i by omega,← A] at r
    exact r
  refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
  intro p pr dp
  by_contra ne
  obtain ⟨z,eq⟩ := (h.narrow pr (h.nonThree pr dp ne) dp (by omega)).2
  have rel := (Nat.modEq_zero_iff_dvd.mpr dv).add_right (p*z^2)
  rw [eq,zero_add] at rel
  exact not_square p z (fun d => ne ((Nat.prime_dvd_prime_iff_eq
      (by decide : Nat.Prime 3) pr).mp d).symm) F (by omega) rel.symm

set_option maxHeartbeats 900000 in
private theorem Bad.lastThree {m F : ℕ} (h : Bad m F) (cop : m.Coprime F)
    (c : ℕ) (hc : m+2*F=3^c) : False := by
  have hi := h.high
  have odd := h.odd.not_two_dvd_nat
  have full := h.mult
  have gt : 3 ≤ c := by by_contra! e; interval_cases c <;> norm_num at hc <;> omega
  have d3 : 3 ∣ 3^c := dvd_pow_self _ (by omega)
  have d9 : 9 ∣ 3^c := pow_dvd_pow 3 (by omega : 2 ≤ c)
  obtain ⟨i,j,hu⟩ := h.leftPair cop (by omega)
  let T := (2*m+F)/6
  have td : 2*m+F=6*T := by dsimp [T]; omega
  have tz : ¬ 3 ∣ T := by
    intro y
    have du : 3 ∣ m+F := by omega
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨3,by decide,by omega,by omega⟩) cop
  have mod64 : m+F ≡ 3^(c+1-1) [MOD 64] := by
    rw [Nat.add_sub_cancel,← hc]
    unfold Nat.ModEq
    omega
  have tu : T%8=3^(c+1)%8 := by rw [pow_succ,← hc]; omega
  have eq : 2*T+3^(c+1-2)=m+F := by
    have e : 3*3^(c+1-2)=m+2*F := by rw [← pow_succ',show c+1-2+1=c by omega,← hc]
    omega
  obtain ⟨n5,n7⟩ := remove (d:=c+1) (by omega) mod64 eq i j hu
  obtain ⟨k,l,ht⟩ := smooth 11 13 T (by omega) (by
    intro p pr dv
    apply h.right p pr (by rw [td]; exact dvd_mul_of_dvd_right dv _)
    · rintro rfl; omega
    · exact fun e => tz (e ▸ dv)
    · exact fun e => n5 (e ▸ dv)
    · exact fun e => n7 (e ▸ dv))
  exact last (d:=c+1) (by omega) mod64 eq tu i j k l hu ht

/-- If 5 divides m+F and (2m+F)/2 is a square, then m+2F
is a quadratic nonresidue modulo 5. But every prime factor
would be −1 modulo 5. -/
private theorem mod5 (F p z y : ℕ) (nonzero : ¬ 5 ∣ p)
    (nz : ¬ 5 ∣ F) (square : 5 ∣ F+2*y^2)
    (eq : F+p*z^2 ≡ 2*p*F [MOD 5]) (notz : ¬ 5 ∣ z) :
    p%5=4 := by
  have tab : ∀ f q t v : Fin 5,
      f.val≠0 → q.val≠0 → t.val≠0 → (f.val+2*v.val^2)%5=0 →
      (f.val+q.val*t.val^2)%5=(2*q.val*f.val)%5 → q.val=4 := by
    decide +kernel
  have a := (Nat.mod_modEq F 5).add (((Nat.mod_modEq y 5).pow 2).mul_left 2)
  have b := (Nat.mod_modEq F 5).add ((Nat.mod_modEq p 5).mul ((Nat.mod_modEq z 5).pow 2))
  have c := ((Nat.mod_modEq p 5).mul_left 2).mul (Nat.mod_modEq F 5)
  exact tab ⟨F%5,by omega⟩ ⟨p%5,by omega⟩ ⟨z%5,by omega⟩ ⟨y%5,by omega⟩
    (by change F%5 ≠ 0; omega) (by change p%5 ≠ 0; omega) (by change z%5 ≠ 0; omega)
    (a.trans (Nat.modEq_zero_iff_dvd.mpr square)) ((b.trans eq).trans c.symm)

private theorem pure5 (n : ℕ) (hn : 0<n) (h : ∀ p : ℕ, p.Prime → p ∣ n → p%5=4) :
    n%5=1 ∨ n%5=4 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases one : n=1
    · exact Or.inl (by omega)
    obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd one
    have rem := h p pr dv
    obtain ⟨t,e⟩ := dv
    rw [e] at hn
    have tp : 0 < t := Nat.pos_of_mul_pos_left hn
    have tl : t < n := by rw [e]; simpa using Nat.mul_lt_mul_of_pos_right pr.one_lt tp
    have s := ih t tl tp (fun q qr d => h q qr (by rw [e]; exact dvd_mul_of_dvd_right d _))
    rw [e,Nat.mul_mod,rem]
    rcases s with a|a <;> rw [a] <;> decide

set_option maxHeartbeats 1100000 in
private theorem Bad.divFive {m F : ℕ} (h : Bad m F) (cop : m.Coprime F)
    (rem : m%8=1) (d3 : 3 ∣ m+F) (d5 : 5 ∣ m+F) (d7 : 7 ∣ m+F) : False := by
  have hi := h.high
  have full := h.mult
  obtain ⟨T,td⟩ := (by clear * - full; omega : 2 ∣ 2*m+F)
  have clash {p : ℕ} (pr : p.Prime) (dp : p ∣ m+F) (dt : p ∣ T) : False := by
    have d : p ∣ m+(m+F) := by
      rw [show m+(m+F)=2*m+F by ring,td]
      exact dvd_mul_of_dvd_right dt _
    have dm := (Nat.dvd_add_left dp).mp d
    have df := (Nat.dvd_add_right dm).mp dp
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pr,dm,df⟩) cop
  obtain ⟨a,b,ht⟩ := smooth 11 13 T (by clear * - td hi; omega) (by
    intro p pr dv
    apply h.right p pr (by rw [td]; exact dvd_mul_of_dvd_right dv _)
    · rintro rfl; clear * - full rem td dv; omega
    · rintro rfl; exact clash pr d3 dv
    · rintro rfl; exact clash pr d5 dv
    · rintro rfl; exact clash pr d7 dv)
  clear d7 clash
  have par : a%2=0 ∧ b%2=0 := by
    have e : (11^a*13^b)%8=1 := by clear * - ht td rem full; omega
    rw [Nat.mul_mod,residue 11 _ (by decide),residue 13 _ (by decide)] at e
    split_ifs at e <;> norm_num at e; omega
  let y := 11^(a/2)*13^(b/2)
  have sq : T=y^2 := ht.trans (power_product _ _ _ _ par.1 par.2)
  have nz : ¬ 5 ∣ F := fun e =>
    (Nat.Prime.not_coprime_iff_dvd.mpr ⟨5,by decide,(Nat.dvd_add_left e).mp d5,e⟩) cop
  have nf : 5 ∣ F+2*y^2 := by clear * - sq td d5; omega
  have res := pure5 (m+2*F) (by clear * - hi; omega) (by
    intro p pr dv
    have n3 : p ≠ 3 := by
      rintro rfl
      clear * - cop d3 dv pr
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨3,pr,by omega,by omega⟩) cop
    have n5 : ¬ 5 ∣ p := fun e => (by clear * - d5 nz; omega : ¬ 5 ∣ m+2*F) (e.trans dv)
    have big := h.nonThree pr dv n3
    obtain ⟨z,eq⟩ := (h.narrow pr big dv (by clear * - rem; omega)).2
    obtain ⟨j,_,pow⟩ := h.forced pr big dv
    have notz : ¬ 5 ∣ z := by
      intro dz
      have v : 5 ∣ p*z^2 := dvd_mul_of_dvd_right (dvd_pow dz (by decide : 2 ≠ 0)) _
      exact n5 ((by decide : Nat.Prime 5).dvd_of_dvd_pow (by clear * - v eq pow; omega : 5 ∣ p^j))
    exact mod5 F p z y n5 nz nf (by clear * - eq d5; unfold Nat.ModEq; omega) notz)
  have test : y^2%5=0 ∨ y^2%5=1 ∨ y^2%5=4 := by
    rw [pow_two,Nat.mul_mod]
    have r : y%5=0 ∨ y%5=1 ∨ y%5=2 ∨ y%5=3 ∨ y%5=4 := by omega
    rcases r with e|e|e|e|e <;> rw [e] <;> decide
  clear * - test res d5 nf nz
  omega

private theorem twoPrimes (p q n : ℕ) (hn : 0<n) (r : n%8=1)
    (ok : (p=5 ∧ q=7) ∨ (p=3 ∧ q=7) ∨ (p=3 ∧ q=5))
    (factors : ∀ t : ℕ, t.Prime → t ∣ n → t=p ∨ t=q) : ∃ x : ℕ, n=x^2 := by
  obtain ⟨a,b,eq⟩ := smooth p q n hn factors
  have par : a%2=0 ∧ b%2=0 := by
    rw [eq,Nat.mul_mod,residue p _ (by omega),residue q _ (by omega)] at r
    rcases ok with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      split_ifs at r <;> norm_num at r <;> omega
  exact ⟨_,eq.trans (power_product _ _ _ _ par.1 par.2)⟩

private theorem Bad.square {m F : ℕ} (h : Bad m F) (cop : m.Coprime F)
    (rem : m%8=1) : ∃ x : ℕ, m+F=x^2 := by
  have hi := h.high
  have full := h.mult
  by_cases d3 : 3 ∣ m+F
  · by_cases d5 : 5 ∣ m+F
    · by_cases d7 : 7 ∣ m+F
      · exact (h.divFive cop rem d3 d5 d7).elim
      apply twoPrimes 3 5 _ (by omega) (by omega) (by decide)
      intro p pr dv
      rcases h.left p pr dv with a|b|rfl
      · exact Or.inl a
      · exact Or.inr b
      · exact (d7 dv).elim
    · apply twoPrimes 3 7 _ (by omega) (by omega) (by decide)
      intro p pr dv
      rcases h.left p pr dv with a|rfl|b
      · exact Or.inl a
      · exact (d5 dv).elim
      · exact Or.inr b
  · apply twoPrimes 5 7 _ (by omega) (by omega) (by decide)
    intro p pr dv
    exact (h.left p pr dv).resolve_left (fun e => d3 (e ▸ dv))

private def p (i : ℕ) : ℕ := #[3,5,7,11,13,17][i]!
private def A (k : ℕ) : ℕ := ∏ i ∈ range k, p i
private def B (k : ℕ) : ℕ := ∏ i ∈ range k, (p i-1)

private theorem rank {q : ℕ} {S : Finset ℕ} (top : ∀ r ∈ S, r<q)
    (pr : ∀ r ∈ S, r.Prime ∧ r≠2) (few : S.card ≤ 5) (hq : q.Prime ∧ q≠2) : p S.card ≤ q := by
  have bound : ∀ i : Fin 6, p i.val ≤ 17 := by decide +kernel
  have table : ∀ i : Fin 6, ∀ x : Fin 17, x.val.Prime ∧ x.val≠2 → x.val < p i.val →
      ((range x.val).filter (fun t => t.Prime ∧ t≠2)).card < i.val := by decide +kernel
  by_contra! lt
  have le : p S.card ≤ 17 := bound ⟨S.card,by omega⟩
  have card : S.card ≤ ((range q).filter (fun t => t.Prime ∧ t≠2)).card :=
    card_le_card (fun x hx => mem_filter.mpr ⟨mem_range.mpr (top x hx),pr x hx⟩)
  exact card.not_gt (table ⟨S.card,by omega⟩ ⟨q,by omega⟩ hq lt)

private theorem compare (S : Finset ℕ) (pr : ∀ q ∈ S, q.Prime ∧ q≠2) (few : S.card ≤ 6) :
    A S.card ≤ ∏ q ∈ S,q ∧
    B S.card * (∏ q ∈ S,q) ≤ A S.card * (∏ q ∈ S,(q-1)) := by
  induction S using Finset.induction_on_max with
  | empty => simp [A,B]
  | insert q S top ih =>
    have nq : q ∉ S := fun h => (top q h).false
    rw [Finset.card_insert_of_notMem nq] at few ⊢
    have hq := pr q (Finset.mem_insert_self ..)
    have sub (r : ℕ) (hr : r ∈ S) := pr r (Finset.mem_insert_of_mem hr)
    have le := rank top sub (by omega) hq
    have lo : 2 ≤ p S.card := (by decide +kernel : ∀ i : Fin 6, 2 ≤ p i.val)
      ⟨S.card,by omega⟩
    have step : (p S.card-1)*q ≤ p S.card*(q-1) := by
      rw [Nat.sub_mul,Nat.mul_sub,one_mul,mul_one]
      omega
    obtain ⟨size,ratio⟩ := ih sub (by omega)
    have data := Nat.mul_le_mul ratio step
    rw [mul_mul_mul_comm (B S.card),mul_mul_mul_comm (A S.card)] at data
    rw [show A (S.card+1)=A S.card*p S.card by unfold A; rw [Finset.prod_range_succ],
        show B (S.card+1)=B S.card*(p S.card-1) by unfold B; rw [Finset.prod_range_succ],
        Finset.prod_insert nq, Finset.prod_insert nq, mul_comm q, mul_comm (q-1)]
    exact ⟨Nat.mul_le_mul size le,data⟩

private theorem small_support {m : ℕ} (hm : 42 < m) (ho : Odd m) (few : m.primeFactors.card ≤ 6) :
    m < 3*m.totient := by
  have ratio := (compare m.primeFactors (fun _ h => ⟨Nat.prime_of_mem_primeFactors h,
    fun e => ho.not_two_dvd_nat (e ▸ Nat.dvd_of_mem_primeFactors h)⟩)
    (by omega)).2
  have strict : A m.primeFactors.card < 3*B m.primeFactors.card :=
    (by decide +kernel : ∀ i : Fin 7, A i.val < 3*B i.val) ⟨m.primeFactors.card,by omega⟩
  have pos := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd m) (by omega)
  have scaled := Nat.mul_le_mul_left m ratio
  rw [← mul_assoc,mul_comm m (B _),mul_assoc,← mul_assoc m,mul_comm m (A _),
      mul_assoc,← Nat.totient_mul_prod_primeFactors] at scaled
  have rel := Nat.le_of_mul_le_mul_right (by simpa only [mul_assoc] using scaled :
      B m.primeFactors.card * m * (∏ p ∈ m.primeFactors,p) ≤
      A m.primeFactors.card * m.totient * (∏ p ∈ m.primeFactors,p)) pos
  have t := Nat.mul_lt_mul_of_pos_right strict (Nat.totient_pos.mpr (by omega : 0 < m))
  rw [mul_comm 3 _,mul_assoc] at t
  exact lt_of_mul_lt_mul_left (rel.trans_lt t) (Nat.zero_le _)


theorem close : OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m F high odd scale lo lt cop ne
  have many : 7 ≤ m.primeFactors.card := by
    by_contra! few
    have := small_support high odd (by omega)
    omega
  have full : 64 ∣ F := by
    have u : 128 ∣ m.totient := two_power odd many
    omega
  by_contra none
  let h : Bad m F := ⟨high,odd,full,lt,none⟩
  have n2 := odd.not_two_dvd_nat
  rcases (by omega : m%8=1 ∨ m%8=3 ∨ m%8=5) with r|r|r
  · obtain ⟨x,hx⟩ := h.square cop r
    obtain ⟨c,hc⟩ := h.only_three cop r x hx
    exact h.lastThree cop c hc
  · obtain ⟨c,hc⟩ := h.three cop r
    exact h.lastThree cop c hc
  · exact h.five r

end SunCoprime

theorem OMA.solution : OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := SunCoprime.close
