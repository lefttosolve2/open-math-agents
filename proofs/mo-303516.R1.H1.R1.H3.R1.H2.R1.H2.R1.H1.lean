import OMAReductions.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1

/-!
# Three as a common divisor for 6φ(m) ≤ m < 8φ(m)
Credit: @Topgrace
Source: https://mathoverflow.net/questions/303516

After removing factors of two, let m be the odd input and F the
effective totient. We have 64 ∣ F from the totient ratio. Failure
forces m+2F=3^d and m+F=3U where U has only prime factors 5 and 7.
Writing T=(2m+F)/18 gives 2T+3^(d−2)=U. The second divisor test
leaves only prime factors 11 and 13 in T. If d is even, modulo
5 this makes −2 a square. For odd d, putting d=2h+5 gives
25^i 49^j = 27·9^h + 22·121^k 169^l. Reduction of the exponents
with period 18 forces l=0 and k even. The period 8 test then uses
the extra relation U=3^(d−1) modulo 64 for a contradiction.
-/

namespace SunThree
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
  dm : 3 ∣ m
  df : 3 ∣ F
  n9 : ¬ 9 ∣ m
  none : ¬ (∃ n : ℕ, 0 < n ∧ (m+n) ∣ F*n.totient)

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

private theorem Bad.power {m F : ℕ} (h : Bad m F) :
    ∃ d : ℕ, m+2*F=3^d := by
  have high := h.high
  have n2 := h.odd.not_two_dvd_nat
  refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
  intro q hq dq
  by_contra ne
  have odd : ¬ 2 ∣ q := fun d => (by omega : ¬ 2 ∣ m+2*F) (d.trans dq)
  have low := hq.two_le
  have hi : m < (q-1)*(2*F) := by
    have ge := Nat.mul_le_mul_right (2*F) (by omega : 4 ≤ q-1)
    have lt := h.lt
    omega
  let n := (q-1)*(2*F)-m
  have qn : q ∣ n := by
    have raw := Nat.dvd_sub (dvd_mul_right q (2*F)) dq
    rwa [show n=q*(2*F)-(m+2*F) by dsimp [n]; rw [Nat.sub_mul,one_mul]; omega]
  have dn : 3 ∣ n := Nat.dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h.df 2) _) h.dm
  have cop := (Nat.coprime_primes hq (by decide : Nat.Prime 3)).mpr ne
  have dv := Nat.totient_dvd_of_dvd (cop.mul_dvd_of_dvd_of_dvd qn dn)
  rw [Nat.totient_mul cop,Nat.totient_prime hq,show Nat.totient 3=2 by decide] at dv
  apply h.reject (k:=(q-1)*2)
  · rwa [mul_assoc]
  · rw [mul_assoc]
    exact dv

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

set_option maxHeartbeats 1300000 in
private theorem impossible {m F : ℕ} (h : Bad m F) : False := by
  obtain ⟨d,hd⟩ := h.power
  have high := h.high
  have dm := h.dm
  have df := h.df
  have n9 := h.n9
  have mult := h.mult
  have odd := h.odd.not_two_dvd_nat
  have ge : 4 ≤ d := by by_contra! sm; interval_cases d <;> norm_num at hd <;> omega
  have sq : 9 ∣ 3^d := pow_dvd_pow 3 (by omega : 2 ≤ d)
  let U := (m+F)/3
  have A : m+F=3*U := by dsimp [U]; omega
  have n3 : ¬ 3 ∣ U := by omega
  have r : U ≡ 3^(d-1) [MOD 64] := by
    apply Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 64 3=1)
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ d),← A,← hd]
    unfold Nat.ModEq
    omega
  obtain ⟨i,j,hu⟩ := smooth 5 7 U (by omega) (by
    intro p hp dp
    have dv : p ∣ m+F := by rw [A]; exact dvd_mul_of_dvd_right dp _
    rcases h.left p hp dv with rfl | t
    · exact (n3 dp).elim
    · exact t)
  let T := (2*m+F)/18
  have td : 2*m+F=18*T := by dsimp [T]; omega
  have tu : T%8=3^d%8 := by omega
  have pow : 3^d=9*3^(d-2) := by
    rw [show 9=(3:ℕ)^2 by decide,← pow_add,show 2+(d-2)=d by omega]
  have eq : 2*T+3^(d-2)=U := by omega
  obtain ⟨n5,n7⟩ := remove ge r eq i j hu
  have d3 : 3 ∣ 3^(d-2) := dvd_pow_self _ (by omega)
  obtain ⟨k,l,ht⟩ := smooth 11 13 T (by omega) (by
    intro p hp dp
    apply h.right p hp (by rw [td]; exact dvd_mul_of_dvd_right dp _)
    · rintro rfl; omega
    · rintro rfl; omega
    · exact fun e => n5 (e ▸ dp)
    · exact fun e => n7 (e ▸ dp))
  exact last ge r eq tu i j k l hu ht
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

private theorem big {s : ℕ} (ho : Odd s) (lo : 2*s.totient ≤ s) : 42 < s := by
  by_contra! sm
  exact (by decide +kernel : ∀ i : Fin 43, i.val%2=1 → ¬ 2*i.val.totient ≤ i.val)
    ⟨s,by omega⟩ (Nat.odd_iff.mp ho) lo

private theorem lift {s F : ℕ} (phi : (2*s).totient=2*F)
    (w : ∃ n : ℕ, 0 < n ∧ (s+n) ∣ F*n.totient) :
    ∃ n : ℕ, 0 < n ∧ (2*s+n) ∣ (2*s).totient*n.totient := by
  obtain ⟨n,hn,dv⟩ := w
  refine ⟨2*n,by omega,?_⟩
  rw [phi,← Nat.mul_add,mul_assoc]
  exact Nat.mul_dvd_mul_left 2 (dv.trans (Nat.mul_dvd_mul_left F
    (Nat.totient_dvd_of_dvd (dvd_mul_left n 2))))


private theorem enough {s : ℕ} (ho : Odd s) (lo : 3*s.totient ≤ s) :
    42 < s ∧ 128 ∣ s.totient := by
  have high := big ho (by omega)
  refine ⟨high,?_⟩
  have many : 7 ≤ s.primeFactors.card := by
    by_contra! few
    have bad := small_support high ho (by omega)
    omega
  exact two_power ho many

theorem close : OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro m _hm lo lt
  clear _hm
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro dm df n9
    rcases Nat.even_or_odd m with he|ho
    · obtain ⟨s,rfl⟩ := he.two_dvd
      rcases Nat.even_or_odd s with se|so
      · have phi := Nat.totient_two_mul_of_even se
        apply lift phi
        exact ih s (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · have phi := Nat.totient_two_mul_of_odd so
        obtain ⟨high,dv⟩ := enough so (by omega)
        apply lift (F:=s.totient/2) (by omega)
        by_contra none
        exact impossible (m:=s) (F:=s.totient/2)
          ⟨high,so,by omega,by omega,by omega,by omega,by omega,none⟩
    · obtain ⟨high,dv⟩ := enough ho (by omega)
      by_contra none
      exact impossible (m:=m) (F:=m.totient)
        ⟨high,ho,by omega,lt,dm,df,n9,none⟩

end SunThree

theorem OMA.solution : OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 :=
  SunThree.close
