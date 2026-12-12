import OMAReductions.R_mo_303516_R1_H1_R1_H3_R1

/-!
# Sun's totient conjecture in the interval 4φ(m) ≤ m < 6φ(m)
Credit: @Topgrace
Source: https://mathoverflow.net/questions/303516

Removing factors of two leaves an odd input m. We use F=φ(m)
for an originally odd input and F=φ(m)/2 otherwise. It suffices
to show (m+n) ∣ Fφ(n) for some positive n. Both cases have 8 ∣ F.

A common prime p of m and F can be paired with any other prime q
of m+(p−1)F. The product pq divides (p−1)(q−1)F−m, providing a
witness. So m+(p−1)F must be a power of p. The possibilities 3
and 5 then give contradictions by elementary congruences.

In the coprime case, every prime p≥5 dividing L=m+2F forces
2pF−L=p^j. Indeed, any other prime factor would supply the
missing factor of two in the totient. Reducing modulo 8 excludes
m=3,5 mod 8. For m=1 mod 8 two such primes would force −2 to
be a square modulo a prime that is 7 mod 8. This leaves a pair
of prime powers that is impossible modulo 63.

Finally, m=7 mod 8 forces m+F=15x². One of the shifts 2pF−L
is a square, so −15 is a square modulo F. Quadratic reciprocity
forces every prime divisor of m to be 2 mod 15. Since m is
squarefree, m mod 15 is in {1,2,4,8} and φ(m) is 1 mod 15.
But m+F=15x² then requires m to be 14 or 7 mod 15.
-/

open private OMA.R_mo_303516_R1.few_primes from OMAReductions.R_mo_303516_R1

namespace SunCommon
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

private theorem period {M k : ℕ} (t n : ℕ) (h : t^k ≡ 1 [MOD M]) :
    t^(n%k) ≡ t^n [MOD M] := by
  have r := ((h.pow (n/k)).symm).mul_left (t^(n%k))
  rw [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] at r
  exact r



private structure Bad (m F : ℕ) : Prop where
  high : 42 < m
  odd : Odd m
  eight : 8 ∣ F
  lo : 4*F ≤ m
  lt : m < 6*F
  scale : m.totient=F ∨ m.totient=2*F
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

private theorem Bad.common {m F : ℕ} (h : Bad m F) (d : ℕ)
    (dv : d ∣ m) (compat : d ∣ d.totient*F) : d.totient*F ≤ m := by
  by_contra! lt
  exact h.reject lt (Nat.totient_dvd_of_dvd (Nat.dvd_sub compat dv))

private theorem Bad.bound {m F p : ℕ} (h : Bad m F) (pr : p.Prime)
    (dv : p ∣ m+F) : p=3 ∨ p=5 := by
  have high := h.high
  have test := h.first p (pr.mem_primeFactors dv (by omega))
  have n2 := h.odd.not_two_dvd_nat
  have e := h.eight
  have odd : ¬ 2 ∣ p := fun d => (by omega : ¬ 2 ∣ m+F) (d.trans dv)
  have small : p-1 < 6 := by
    by_contra! ge
    exact h.lt.not_ge ((Nat.mul_le_mul_right _ ge).trans test)
  have := pr.two_le
  omega

set_option maxHeartbeats 600000 in
private theorem Bad.pair {m F p q : ℕ} (h : Bad m F) (hp : p.Prime) (hq : q.Prime)
    (dm : p ∣ m) (df : p ∣ F) (dq : q ∣ m+(p-1)*F) : p=q := by
  by_contra ne
  have cop := (Nat.coprime_primes hp hq).mpr ne
  have n2 := h.odd.not_two_dvd_nat
  have ev : 2 ∣ (p-1)*F := dvd_mul_of_dvd_right (by have := h.eight; omega) _
  have odd : ¬ 2 ∣ q := fun d =>
    (by omega : ¬ 2 ∣ m+(p-1)*F) (d.trans dq)
  have large : 6 ≤ (p-1)*(q-1) := by
    have low := hq.two_le
    rcases h.bound hp (dvd_add dm df) with rfl | rfl <;> omega
  let k := (p-1)*(q-1)
  have lt : m < k*F := lt_of_lt_of_le h.lt (Nat.mul_le_mul_right _ large)
  let n := k*F-m
  have dp : p ∣ n := Nat.dvd_sub (dvd_mul_of_dvd_right df k) dm
  have qn : q ∣ n := by
    have e : q*((p-1)*F) = k*F+(p-1)*F := by
      dsimp [k]
      rw [mul_comm (p-1) (q-1),mul_assoc,← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hq.one_le]
    have sub := Nat.dvd_sub (dvd_mul_right q ((p-1)*F)) dq
    rwa [show n=q*((p-1)*F)-(m+(p-1)*F) by dsimp [n]; rw [e]; omega]
  have phi := Nat.totient_dvd_of_dvd (cop.mul_dvd_of_dvd_of_dvd dp qn)
  rw [Nat.totient_mul cop,Nat.totient_prime hp,Nat.totient_prime hq] at phi
  have dv : m+n ∣ F*n.totient := by
    rw [show m+n=k*F by dsimp [n]; omega,mul_comm k]
    exact Nat.mul_dvd_mul_left _ phi
  exact h.none ⟨n,by dsimp [n]; omega,dv⟩

private theorem Bad.power {m F p : ℕ} (h : Bad m F) (hp : p.Prime)
    (dm : p ∣ m) (df : p ∣ F) :
    ∃ c : ℕ, m+(p-1)*F = p^c := by
  have high := h.high
  refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
  intro q hq dq
  exact (h.pair hp hq dm df dq).symm

private theorem five {m F : ℕ} (h : Bad m F) (dm : 5 ∣ m) (df : 5 ∣ F) : False := by
  have high := h.high
  have lt := h.lt
  obtain ⟨c,hc⟩ := h.power (by decide : Nat.Prime 5) dm df
  obtain ⟨a,ha⟩ : ∃ a : ℕ, m+F = 5^a := by
    refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
    intro p hp dv
    rcases h.bound hp dv with rfl | d
    · have dp : 3 ∣ 5^c := by omega
      exact ((by decide : ¬ 3 ∣ 5) (hp.dvd_of_dvd_pow dp)).elim
    · exact d
  have ac : a<c := by
    by_contra! le
    have := Nat.pow_le_pow_right (by decide : 0 < 5) le
    omega
  have le := Nat.pow_le_pow_right (by decide : 0 < 5) (show a+1 ≤ c from ac)
  rw [pow_succ] at le
  omega

private theorem cycle (j : ℕ) : 27*9^(j%3) ≡ 27*9^j [MOD 63] := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases lt : j < 3
    · rw [Nat.mod_eq_of_lt lt]
    have e := (show 27 ≡ 27*9^3 [MOD 63] by decide).mul_right (9^(j-3))
    rw [mul_assoc,← pow_add,show 3+(j-3)=j by omega] at e
    have res := ih (j-3) (by omega)
    rw [show (j-3)%3=j%3 by omega] at res
    exact res.trans e

private theorem sieve (b j T : ℕ) (eq : 2*T+27*9^j = 25^b) :
    (¬ 3 ∣ T) ∧ (¬ 7 ∣ T) ∧ ∀ e : ℕ, T ≠ 11^e := by
  have table : ∀ i k : Fin 3, ∀ t : Fin 63,
      (2*t.val+27*9^k.val)%63 = 25^i.val%63 →
      (¬ 3 ∣ t.val) ∧ (¬ 7 ∣ t.val) ∧ ∀ e : Fin 6, t.val ≠ 11^e.val%63 := by
    decide +kernel
  have z := ((Nat.mod_modEq T 63).mul_left 2).add (cycle j)
  rw [eq] at z
  have ok := table ⟨b%3,by omega⟩ ⟨j%3,by omega⟩ ⟨T%63,by omega⟩
    (z.trans (period 25 b (by decide : 25^3 ≡ 1 [MOD 63])).symm)
  change (¬ 3 ∣ T%63) ∧ (¬ 7 ∣ T%63) ∧ ∀ e : Fin 6, T%63 ≠ 11^e.val%63 at ok
  refine ⟨by omega,by omega,?_⟩
  intro e he
  apply ok.2.2 ⟨e%6,by omega⟩
  rw [he]
  exact (period 11 e (by decide : 11^6 ≡ 1 [MOD 63])).symm

private theorem Bad.second_bound {m F p : ℕ} (h : Bad m F) (pr : p.Prime)
    (odd : ¬ 2 ∣ p) (dv : p ∣ 2*m+F) : p ≤ 11 := by
  have e : 2*(p/2)+1=p := by omega
  have h' := h.second (p/2) (by rwa [e]) (by rwa [e])
  have hi : p/2 < 6 := by
    by_contra! ge
    exact h.lt.not_ge ((Nat.mul_le_mul_right _ ge).trans h')
  omega

private theorem finish {m F : ℕ} (h : Bad m F) (b j T : ℕ)
    (eq : 2*T+27*9^j=25^b) (td : T ∣ 2*m+F)
    (pos : b ≠ 0) (oddT : ¬ 2 ∣ T) (tpos : T ≠ 0) : False := by
  have n5 : ¬ 5 ∣ T := by
    intro d
    have dv : 5 ∣ 25^b := dvd_pow (by decide : 5 ∣ 25) pos
    rw [← eq] at dv
    have raw := (Nat.dvd_add_right (dvd_mul_of_dvd_right d 2)).mp dv
    have : 5 ∣ 9^j := ((by decide : Nat.Prime 5).dvd_mul.mp raw).resolve_left
      (by decide : ¬ 5 ∣ 27)
    exact (by decide : ¬ 5 ∣ 9) ((by decide : Nat.Prime 5).dvd_of_dvd_pow this)
  obtain ⟨n3,n7,no⟩ := sieve b j T eq
  apply no T.primeFactorsList.length
  apply Nat.eq_prime_pow_of_unique_prime_dvd tpos
  intro p hp dp
  have odd : ¬ 2 ∣ p := fun d => oddT (d.trans dp)
  have bound := h.second_bound hp odd (dp.trans td)
  have np3 : p ≠ 3 := fun e => n3 (e ▸ dp)
  have np5 : p ≠ 5 := fun e => n5 (e ▸ dp)
  have np7 : p ≠ 7 := fun e => n7 (e ▸ dp)
  exact (by decide : ∀ r : Fin 12, r.val.Prime → ¬ 2 ∣ r.val → r.val ≠ 3 →
    r.val ≠ 5 → r.val ≠ 7 → r.val=11) ⟨p,by omega⟩ hp odd np3 np5 np7

set_option maxHeartbeats 1600000 in
private theorem three_end {m F : ℕ} (h : Bad m F) (b j : ℕ)
    (ha : m+F=3*25^b) (hc : m+2*F=243*9^j) : False := by
  have high := h.high
  have n2 := h.odd.not_two_dvd_nat
  have dt := h.eight
  let T := (2*m+F)/18
  have td : 2*m+F=18*T := by dsimp [T]; omega
  have eq : 2*T+27*9^j=25^b := by omega
  apply finish h b j T eq
  · exact ⟨18,by omega⟩
  · intro e; rw [e,pow_zero] at ha; omega
  · omega
  · omega

set_option maxHeartbeats 700000 in
private theorem three {m F : ℕ} (h : Bad m F) (dm : 3 ∣ m) (df : 3 ∣ F) : False := by
  have high := h.high
  have lt := h.lt
  have n9 : ¬ 9 ∣ m := by
    intro d
    have test := h.common 9 d (by rw [show Nat.totient 9=6 by decide]; omega)
    rw [show Nat.totient 9=6 by decide] at test
    omega
  obtain ⟨c,hc⟩ := h.power (by decide : Nat.Prime 3) dm df
  change m+2*F=3^c at hc
  have c4 : 4 ≤ c := by by_contra! sm; interval_cases c <;> norm_num at hc <;> omega
  have d9 : 9 ∣ 3^c := pow_dvd_pow 3 (by omega : 2 ≤ c)
  let A := (m+F)/3
  have eq : m+F=3*A := by dsimp [A]; omega
  obtain ⟨b,hb⟩ : ∃ b : ℕ, A=5^b := by
    refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
    intro p hp dp
    rcases h.bound hp (by rw [eq]; exact dvd_mul_of_dvd_right dp _) with rfl | e
    · omega
    · exact e
  have even := h.eight
  have rc := residue 3 c (by decide)
  have rb := residue 5 b (by decide)
  have par : c%2=1 ∧ b%2=0 := by
    split_ifs at rc rb <;> norm_num at rc rb <;> omega
  apply three_end h (b/2) ((c-5)/2)
  · rw [eq,hb,show 25=(5:ℕ)^2 by decide,← pow_mul,show 2*(b/2)=b by omega]
  · rw [hc,show 243=(3:ℕ)^5 by decide,show 9=(3:ℕ)^2 by decide,← pow_mul,
        ← pow_add,show 5+2*((c-5)/2)=c by omega]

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



/- If p divides m+2φ(m), use the shift by 2(p−1). Any second
prime divisor of the shift supplies the missing factor of two. -/
set_option maxHeartbeats 900000 in
private theorem Bad.forced {m F p : ℕ} (h : Bad m F) (hp : p.Prime) (big : 5 ≤ p)
    (dv : p ∣ m+2*F) :
    ∃ j : ℕ, 2 ≤ j ∧ m+2*F+p^j = 2*p*F := by
  have hi := h.high
  have lt := h.lt
  let n := 2*(p-1)*F-m
  have raw : 2*(p-1)*F=2*p*F-2*F := by
    rw [Nat.mul_sub, Nat.sub_mul, mul_one]
  have bound : m+2*F+p < 2*p*F := by
    have l := Nat.mul_le_mul_left (2*F-1) big
    rw [Nat.sub_mul,Nat.sub_mul,mul_right_comm 2 F p] at l
    omega
  have pn : p < n := by dsimp [n]; omega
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
  interval_cases j <;> norm_num at e <;> omega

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

private theorem Bad.alpha {m F : ℕ} (h : Bad m F) :
    ∃ a b : ℕ, m+F=3^a*5^b := by
  refine smooth 3 5 _ (by have := h.high; omega) ?_
  exact fun _ hp dv => h.bound hp dv

set_option maxHeartbeats 900000 in
private theorem Bad.one {m F : ℕ} (h : Bad m F) (cop : m.Coprime F)
    (rem : m%8=1) : False := by
  have high := h.high
  have eight := h.eight
  obtain ⟨a,b,ha⟩ := h.alpha
  have par : a%2=0 ∧ b%2=0 := by
    have r : (m+F)%8=1 := by omega
    rw [ha,Nat.mul_mod,residue 3 a (by decide),residue 5 b (by decide)] at r
    split_ifs at r <;> norm_num at r
    omega
  obtain ⟨c,hc⟩ := h.only_three cop rem (3^(a/2)*5^(b/2)) (by
    rw [ha,mul_pow,← pow_mul,← pow_mul,show a/2*2=a by omega,show b/2*2=b by omega])
  have c4 : 4 ≤ c := by by_contra! sm; interval_cases c <;> norm_num at hc <;> omega
  have ce : c%2=0 := by
    have e := residue 3 c (by decide)
    split at e <;> omega
  have az : a=0 := by
    by_contra ne
    have d : 3 ∣ m+F := by rw [ha]; exact dvd_mul_of_dvd_left (dvd_pow_self _ ne) _
    have d' : 3 ∣ 3^c := dvd_pow_self _ (by omega)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨3,by decide,by omega,by omega⟩) cop
  have A : m+F=25^(b/2) := by
    rw [ha,az,pow_zero,one_mul,show 25=(5:ℕ)^2 by decide,← pow_mul,show 2*(b/2)=b by omega]
  have L : m+2*F=81*9^((c-4)/2) := by
    rw [hc,show 81=(3:ℕ)^4 by decide,show 9=(3:ℕ)^2 by decide,← pow_mul,← pow_add,
      show 4+2*((c-4)/2)=c by omega]
  let T := (2*m+F)/6
  have td : 2*m+F=6*T := by dsimp [T]; omega
  apply finish h (b/2) ((c-4)/2) T
  · omega
  · exact ⟨6,by omega⟩
  · intro e; rw [e,pow_zero] at A; omega
  · omega
  · omega

set_option maxHeartbeats 900000 in
private theorem Bad.other {m F : ℕ} (h : Bad m F) (cop : m.Coprime F)
    (rem : m%8=3 ∨ m%8=5) : False := by
  have high := h.high
  have eight := h.eight
  have n2 := h.odd.not_two_dvd_nat
  have test := factor_mod_eight (m+2*F) (8-m%8) (by omega) (by omega) (by
    intro p hp dp
    have lo := hp.two_le
    have odd : ¬ 2 ∣ p := fun d => (by omega : ¬ 2 ∣ m+2*F) (d.trans dp)
    by_cases e : p=3
    · subst p
      have r : m%8=5 := by
        by_contra ne
        obtain ⟨a,b,ha⟩ := h.alpha
        by_cases az : a=0
        · rw [az,pow_zero,one_mul] at ha
          have := residue 5 b (by decide)
          split at this <;> omega
        have d : 3 ∣ m+F := by rw [ha]; exact dvd_mul_of_dvd_left (dvd_pow_self _ az) _
        exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨3,hp,by omega,by omega⟩) cop
      omega
    · have := (h.narrow hp (by omega) dp (by omega)).1
      omega)
  omega

/-- The classes on which the quadratic character of −15 is negative. -/
private def forbidden (d : ℕ) : Prop := d%15=7 ∨ d%15=11 ∨ d%15=13 ∨ d%15=14

set_option maxHeartbeats 900000 in
private theorem symbol {d : ℕ} (odd : Odd d) (bad : forbidden d) :
    jacobiSym (-15) d = -1 := by
  rw [jacobiSym.mod_right _ odd]
  change jacobiSym (-15) (d%60) = -1
  have cases : d%60=7 ∨ d%60=11 ∨ d%60=13 ∨ d%60=29 ∨ d%60=37 ∨ d%60=41 ∨
      d%60=43 ∨ d%60=59 := by
    have check : ∀ r : Fin 60, r.val%2=1 → forbidden r.val →
        r.val=7 ∨ r.val=11 ∨ r.val=13 ∨ r.val=29 ∨ r.val=37 ∨ r.val=41 ∨
        r.val=43 ∨ r.val=59 := by unfold forbidden; decide +kernel
    apply check ⟨d%60,by omega⟩
    · change d%60%2=1
      rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 60)]
      exact Nat.odd_iff.mp odd
    · change forbidden (d%60)
      unfold forbidden
      rw [Nat.mod_mod_of_dvd _ (by decide : 15 ∣ 60)]
      exact bad
  rcases cases with e|e|e|e|e|e|e|e <;> rw [e] <;> norm_num

set_option maxHeartbeats 900000 in
private theorem no_forbidden {F : ℕ} (sq : ∀ d : ℕ, d ∣ F → IsSquare (-15 : ZMod d))
    (d : ℕ) (dv : d ∣ 2*F) : ¬ forbidden d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro bad
    rcases Nat.even_or_odd d with he | ho
    · obtain ⟨w,eq⟩ := he.two_dvd
      have ne : d ≠ 0 := by rintro rfl; exact (by unfold forbidden; decide : ¬ forbidden 0) bad
      have less : w < d := by omega
      have wd : w ∣ d := by rw [eq]; exact dvd_mul_left _ _
      apply ih w less (wd.trans dv)
      have table : ∀ r : Fin 15, forbidden (2*r.val) → forbidden r.val := by
        unfold forbidden; decide +kernel
      have bad' : forbidden (2*(w%15)) := by
        rw [eq] at bad
        unfold forbidden at *
        rw [Nat.mul_mod] at bad ⊢
        rw [Nat.mod_mod]
        exact bad
      have res : forbidden (w%15) := table ⟨w%15,by omega⟩ bad'
      unfold forbidden at res
      rw [Nat.mod_mod] at res
      exact res
    · apply (ZMod.nonsquare_of_jacobiSym_eq_neg_one (symbol ho bad))
      simpa using sq d (ho.coprime_two_right.dvd_of_dvd_mul_left dv)

private theorem square_fifteen {m F x q z : ℕ} (cop : m.Coprime F)
    (ha : m+F=15*x^2) (eq : m+2*F+z^2=2*q*F)
    (d : ℕ) (dv : d ∣ F) : IsSquare (-15 : ZMod d) := by
  have cx : x.Coprime d := Nat.Coprime.of_dvd
    (by rw [ha]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _)
    dv (Nat.coprime_add_self_left.mpr cop)
  have f : (F : ZMod d)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  have a : (m : ZMod d)=15*(x : ZMod d)^2 := by
    simpa [f] using congrArg (fun t : ℕ => (t : ZMod d)) ha
  have b : (m : ZMod d)+(z : ZMod d)^2=0 := by
    simpa [f] using congrArg (fun t : ℕ => (t : ZMod d)) eq
  have z2 : (z : ZMod d)^2= -15*(x : ZMod d)^2 := by linear_combination b - a
  refine ⟨(z : ZMod d)*(x : ZMod d)⁻¹,?_⟩
  rw [← pow_two,mul_pow,z2,mul_assoc,← mul_pow,ZMod.coe_mul_inv_eq_one _ cx,one_pow,mul_one]
set_option maxHeartbeats 900000 in
private theorem Bad.seven_square {m F : ℕ} (h : Bad m F) (cop : m.Coprime F)
    (rem : m%8=7) (x : ℕ) (ha : m+F=15*x^2) :
    ∀ d : ℕ, d ∣ F → IsSquare (-15 : ZMod d) := by
  have high := h.high
  have eight := h.eight
  have n2 := h.odd.not_two_dvd_nat
  obtain ⟨q,hq,dq,no⟩ : ∃ q : ℕ, q.Prime ∧ q ∣ m+2*F ∧ q%8≠1 := by
    by_contra! none
    have par := factor_mod_eight (m+2*F) 1 (by omega) (by decide) none
    omega
  have sm : 5 ≤ q := by
    have lo := hq.two_le
    have odd : ¬ 2 ∣ q := fun d => (by omega : ¬ 2 ∣ m+2*F) (d.trans dq)
    by_contra! small
    have e : q=3 := by omega
    subst q
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨3,hq,by omega,by omega⟩) cop
  obtain ⟨j,_,eq⟩ := h.forced hq sm dq
  have even : j%2=0 := by
    have r := residue q j (Nat.odd_iff.mp (hq.odd_of_ne_two (by omega)))
    have d : 8 ∣ 2*q*F := dvd_mul_of_dvd_right eight _
    split at r <;> omega
  exact square_fifteen (q:=q) (z:=q^(j/2)) cop ha (by
    rw [← pow_mul,show j/2*2=j by omega,eq])

set_option maxHeartbeats 900000 in
private theorem support15 {m F : ℕ} (scale : m.totient=F ∨ m.totient=2*F) (sf : Squarefree m) (nm : ¬ 3 ∣ m)
    (n3 : ¬ 3 ∣ F) (n5 : ¬ 5 ∣ m) (nf : ¬ 5 ∣ F)
    (sq : ∀ d : ℕ, d ∣ F → IsSquare (-15 : ZMod d)) (pos : 0 < m)
    (d15 : 15 ∣ m+F) : False := by
  have each (p : ℕ) (hp : p ∈ m.primeFactors) : p%15=2 := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have dp := Nat.dvd_of_mem_primeFactors hp
    have dv := Nat.totient_dvd_of_dvd dp
    rw [Nat.totient_prime pr] at dv
    have dv2 : p-1 ∣ 2*F := by
      rcases scale with e|e
      · rw [e] at dv; exact dvd_mul_of_dvd_right dv _
      · rwa [e] at dv
    have r := no_forbidden sq (p-1) dv2
    have lo := pr.two_le
    have a : ¬ 3 ∣ p-1 := fun d => n3 ((by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left (d.trans dv2))
    have b : ¬ 5 ∣ p := fun d => n5 (d.trans dp)
    have c : ¬ 3 ∣ p := fun d => nm (d.trans dp)
    have e : ¬ 5 ∣ p-1 := fun d => nf ((by decide : Nat.Coprime 5 2).dvd_of_dvd_mul_left (d.trans dv2))
    have table : ∀ v : Fin 15, v.val%3=1 → v.val%5≠0 → v.val%5≠4 →
        ¬ forbidden v.val → v.val=1 := by unfold forbidden; decide +kernel
    have w : (p-1)%15=1 := by
      apply table ⟨(p-1)%15,by omega⟩
      · change (p-1)%15%3=1
        rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 15)]
        omega
      · change (p-1)%15%5≠0
        rw [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 15)]
        omega
      · change (p-1)%15%5≠4
        rw [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 15)]
        omega
      · change ¬ forbidden ((p-1)%15)
        unfold forbidden
        rw [Nat.mod_mod]
        exact r
    omega
  have aux (S : Finset ℕ) (h : ∀ p ∈ S, p%15=2) :
      (∏ p ∈ S,p)%15=1 ∨ (∏ p ∈ S,p)%15=2 ∨ (∏ p ∈ S,p)%15=4 ∨
      (∏ p ∈ S,p)%15=8 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S hp ih =>
      rw [Finset.prod_insert hp,Nat.mul_mod,h p (Finset.mem_insert_self p S)]
      rcases ih (fun q hq => h q (Finset.mem_insert_of_mem hq)) with e | e | e | e <;>
        rw [e] <;> decide
  have aux2 (S : Finset ℕ) (h : ∀ p ∈ S, p%15=2) : (∏ p ∈ S,(p-1))%15=1 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S hp ih =>
      have rp := h p (Finset.mem_insert_self ..)
      rw [Finset.prod_insert hp,Nat.mul_mod,show (p-1)%15=1 by omega,
        ih (fun q hq => h q (Finset.mem_insert_of_mem hq))]
  have r := aux _ each
  rw [Nat.prod_primeFactors_of_squarefree sf] at r
  have phi : m.totient%15=1 := by
    rw [Nat.totient_eq_div_primeFactors_mul,Nat.prod_primeFactors_of_squarefree sf,
        Nat.div_self pos,one_mul]
    exact aux2 _ each
  omega

set_option maxHeartbeats 900000 in
private theorem Bad.seven {m F : ℕ} (h : Bad m F) (cop : m.Coprime F)
    (rem : m%8=7) : False := by
  have high := h.high
  have eight := h.eight
  obtain ⟨a,b,pow⟩ := h.alpha
  have par : a%2=1 ∧ b%2=1 := by
    have r : (m+F)%8=7 := by omega
    rw [pow,Nat.mul_mod,residue 3 a (by decide),residue 5 b (by decide)] at r
    split_ifs at r <;> norm_num at r
    omega
  let x := 3^(a/2)*5^(b/2)
  have ha : m+F=15*x^2 := by
    dsimp [x]
    rw [pow,mul_pow,← pow_mul,← pow_mul,show 3^a=3*3^(a/2*2) by
      rw [← pow_succ',show a/2*2+1=a by omega],show 5^b=5*5^(b/2*2) by
      rw [← pow_succ',show b/2*2+1=b by omega]]
    ring
  have sq := h.seven_square cop rem x ha
  have d3 : 3 ∣ m+F := by omega
  have d5 : 5 ∣ m+F := by omega
  have n3 : ¬ 3 ∣ F := fun d =>
    (Nat.Prime.not_coprime_iff_dvd.mpr ⟨3,by decide,by omega,d⟩) cop
  have n5 : ¬ 5 ∣ F := fun d =>
    (Nat.Prime.not_coprime_iff_dvd.mpr ⟨5,by decide,by omega,d⟩) cop
  have sf : Squarefree m := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p pr d
    have dv := Nat.totient_dvd_of_dvd d
    rw [← pow_two,Nat.totient_prime_pow_succ pr 1,pow_one] at dv
    have dp : p ∣ m := dvd_trans (dvd_mul_right _ _) d
    have tp : p ∣ m.totient := dvd_trans (dvd_mul_right _ _) dv
    have ne : p ≠ 2 := by rintro rfl; exact h.odd.not_two_dvd_nat dp
    have pf : p ∣ F := by
      rcases h.scale with e|e
      · rwa [e] at tp
      · rw [e] at tp
        exact (pr.odd_of_ne_two ne).coprime_two_right.dvd_of_dvd_mul_left tp
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pr,dp,pf⟩) cop
  exact support15 h.scale sf (by omega) n3 (by omega) n5 sq (by omega) (by omega)

private theorem impossible {m F : ℕ} (h : Bad m F) : False := by
  by_cases cop : m.Coprime F
  · have odd := h.odd.not_two_dvd_nat
    rcases (show m%8=1 ∨ m%8=7 ∨ m%8=3 ∨ m%8=5 by omega) with r|r|r
    · exact h.one cop r
    · exact h.seven cop r
    · exact h.other cop r
  obtain ⟨p,pr,dm,df⟩ := Nat.Prime.not_coprime_iff_dvd.mp cop
  rcases h.bound pr (dvd_add dm df) with rfl | rfl
  · exact three h dm df
  · exact five h dm df

private def lower (n : ℕ) : ℕ :=
  if n=0 then 1 else if n=1 then 2 else if n=2 then 12 else 120

private def upper (n : ℕ) : ℕ :=
  if n=0 then 1 else if n=1 then 3 else if n=2 then 21 else 231

set_option maxHeartbeats 900000 in
private theorem ratio (S : Finset ℕ) (few : S.card ≤ 3)
    (all : ∀ p ∈ S, p%4=3) :
    lower S.card*(∏ p ∈ S,p) ≤ upper S.card*(∏ p ∈ S,(p-1)) := by
  induction S using Finset.induction_on_max with
  | empty => simp [lower,upper]
  | insert p S top ih =>
    have np : p ∉ S := fun h => (top p h).false
    rw [Finset.card_insert_of_notMem np] at few ⊢
    have rp := all p (Finset.mem_insert_self ..)
    have sub (q : ℕ) (hq : q ∈ S) := all q (Finset.mem_insert_of_mem hq)
    have rank : S.card ≤ p/4 := by
      rw [← Finset.card_range (p/4)]
      refine Finset.card_le_card_of_injOn (fun q => q/4) ?_ ?_
      · intro q hq
        have := sub q hq
        have := top q hq
        exact Finset.mem_range.mpr (show q/4 < p/4 by omega)
      · intro q hq r hr eq
        have := sub q hq
        have := sub r hr
        change q/4=r/4 at eq
        omega
    have comp := ih (by omega) sub
    have high : 4*S.card+3 ≤ p := by omega
    have bound : S.card ≤ 2 := by omega
    have step : (4*S.card+2)*p ≤ (4*S.card+3)*(p-1) := by
      interval_cases i : S.card <;> norm_num <;> omega
    have combined := Nat.mul_le_mul comp step
    rw [mul_mul_mul_comm (lower S.card),mul_mul_mul_comm (upper S.card)] at combined
    rw [Finset.prod_insert np,Finset.prod_insert np,mul_comm p,mul_comm (p-1)]
    interval_cases i : S.card <;> norm_num [lower,upper] at combined ⊢ <;> exact combined

set_option maxHeartbeats 900000 in
private theorem sixteen {s : ℕ} (ho : Odd s) (lo : 2*s.totient ≤ s)
    (many : 3 ≤ s.primeFactors.card) : 16 ∣ s.totient := by
  by_contra no
  have card : s.primeFactors.card=3 := by
    by_contra ne
    exact no (two_power ho (by omega : 4 ≤ s.primeFactors.card))
  have each (q : ℕ) (hq : q ∈ s.primeFactors) : 2 ∣ q-1 := by
    have ne : ¬ 2 ∣ q := fun d => ho.not_two_dvd_nat (d.trans (Nat.dvd_of_mem_primeFactors hq))
    omega
  have all (p : ℕ) (hp : p ∈ s.primeFactors) : p%4=3 := by
    have ev := each p hp
    have high := (Nat.prime_of_mem_primeFactors hp).two_le
    by_contra ne
    have d4 : 4 ∣ p-1 := by omega
    have dv := Finset.prod_dvd_prod_of_dvd (fun _ : ℕ => 2) (fun q => q-1)
        (fun q hq => each q (Finset.mem_of_mem_erase hq) :
          ∀ q ∈ s.primeFactors.erase p, 2 ∣ q-1)
    rw [Finset.prod_const,Finset.card_erase_of_mem hp,card] at dv
    apply no
    rw [Nat.totient_eq_div_primeFactors_mul,← Finset.mul_prod_erase _ (fun q : ℕ => q-1) hp]
    exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul d4 dv) _
  have h := ratio _ (by omega : s.primeFactors.card ≤ 3) all
  rw [card] at h
  change 120*(∏ p ∈ s.primeFactors,p) ≤ 231*(∏ p ∈ s.primeFactors,(p-1)) at h
  have scaled := Nat.mul_le_mul_left s h
  have eq := Nat.totient_mul_prod_primeFactors s
  rw [← mul_assoc,mul_comm s 120,mul_assoc,← mul_assoc s,mul_comm s 231,mul_assoc,← eq] at scaled
  have pos : 0 < s := by have := ho.not_two_dvd_nat; omega
  have pp := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd s) pos
  have endpt := Nat.le_of_mul_le_mul_right (by simpa only [mul_assoc] using scaled :
    120*s*(∏ p ∈ s.primeFactors,p) ≤ 231*s.totient*(∏ p ∈ s.primeFactors,p)) pp
  omega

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

theorem close (few : ∀ {s : ℕ}, 30 < s → Odd s → s.primeFactors.card ≤ 2 →
    s + 2 < 2*s.totient) : OMA.R_mo_303516_R1_H1_R1_H3_R1.H1 := by
  intro m _hm lo lt
  clear _hm
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases Nat.even_or_odd m with he|ho
    · obtain ⟨s,rfl⟩ := he.two_dvd
      rcases Nat.even_or_odd s with se|so
      · have phi := Nat.totient_two_mul_of_even se
        apply lift phi
        exact ih s (by omega) (by omega) (by omega)
      · have phi := Nat.totient_two_mul_of_odd so
        have high := big so (by omega)
        have many : 3 ≤ s.primeFactors.card := by
          by_contra! sm
          have := few (by omega) so (by omega)
          omega
        have d := sixteen so (by omega) many
        apply lift (F:=s.totient/2) (by omega)
        by_contra none
        exact impossible (m:=s) (F:=s.totient/2)
          ⟨high,so,by omega,by omega,by omega,Or.inr (by omega),none⟩
    · have high := big ho (by omega)
      have many : 3 ≤ m.primeFactors.card := by
        by_contra! sm
        have := few (by omega) ho (by omega)
        omega
      by_contra none
      exact impossible (m:=m) (F:=m.totient)
        ⟨high,ho,two_power ho many,lo,lt,Or.inl rfl,none⟩

end SunCommon

theorem OMA.solution : OMA.R_mo_303516_R1_H1_R1_H3_R1.H1 :=
  SunCommon.close OMA.R_mo_303516_R1.few_primes
