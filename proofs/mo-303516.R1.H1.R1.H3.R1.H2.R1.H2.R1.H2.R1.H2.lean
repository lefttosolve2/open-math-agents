import OMAReductions.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-!
# Five shifts by the totient
Credit: @Topgrace
Source: https://mathoverflow.net/questions/303516

This closes the remaining odd case below eight times the totient.
The main lemma also handles F = φ(m)/2 for lifting to even inputs.

For d in 1,2,4,8,16 write A,B,C,D,E for m+F/d in this order.
If p divides m+F/d and p>8d, then n=(p−1)F/d−m works. In the
remaining cases the prime factors of all five integers are small.

A divisor q of m+2F gives a second kind of trial with n=2(q−1)F−m.
Failure forces −m to be a square modulo F. Quadratic reciprocity at
15 then leaves only A=7x², B=Ky² with K in 39,55,143. For a prime
dividing C, the identity 2C+A=3B forces 21K to be a square modulo p.
This determines short lists of possible squarefree parts for C.

The cases K=55 and K=143 are ruled out modulo the primes dividing
7K. For K=39 repeat the argument with D,E. Only C=55z², D=7u²,
E=4087w² survive until the last congruence, 2E+C=3D modulo 11.
-/

open private OMA.R_mo_303516_R1.prime_witness from OMAReductions.R_mo_303516_R1

namespace SunSift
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

private theorem size {m : ℕ} (pos : 0 < m) (ho : Odd m) (lo : 6*m.totient ≤ m) :
    32 ∣ m.totient := by
  apply two_power (k:=5) ho
  by_contra! few
  let S := m.primeFactors
  have each (p : ℕ) (hp : p ∈ S) : 2*p ≤ 3*(p-1) := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have := pr.two_le
    have ne : p≠2 := by rintro rfl;exact ho.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    omega
  have ratio := Finset.prod_le_prod' each
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const] at ratio
  have test : 3^S.card < 6*2^S.card :=
    (by decide : ∀ i : Fin 5, 3^i.val < 6*2^i.val) ⟨S.card,few⟩
  have low := Nat.mul_le_mul_left m ratio
  rw [← mul_assoc,mul_comm m (2^S.card),mul_assoc,← mul_assoc m,mul_comm m (3^S.card),
    mul_assoc,← Nat.totient_mul_prod_primeFactors] at low
  have positive := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd m) pos
  have rel := Nat.le_of_mul_le_mul_right (by simpa only [mul_assoc] using low :
    2^S.card*m*(∏ p ∈ S,p) ≤ 3^S.card*m.totient*(∏ p ∈ S,p)) positive
  have high := Nat.mul_lt_mul_of_pos_right test (Nat.totient_pos.mpr pos)
  rw [mul_comm 6 _,mul_assoc] at high
  exact high.not_ge ((Nat.mul_le_mul_left _ lo).trans rel)

private theorem kernel {a M : ℕ} (big : 0 < M) (rem : a%8=7)
    (allowed : ∀ p : ℕ, p.Prime → p ∣ a → p ∣ M) :
    ∃ k x : ℕ, a=k*x^2 ∧ k ∣ M ∧ k%8=7 := by
  obtain ⟨k,x,e,sf⟩ := Nat.sq_mul_squarefree a
  have dv : k ∣ a := ⟨x^2,by rw [mul_comm];exact e.symm⟩
  have sub : k.primeFactors ⊆ M.primeFactors := by
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    exact pr.mem_primeFactors (allowed p pr ((Nat.dvd_of_mem_primeFactors hp).trans dv)) big.ne'
  have kd : k ∣ M := by
    rw [← Nat.prod_primeFactors_of_squarefree sf]
    exact (Finset.prod_dvd_prod_of_subset _ _ (fun q => q) sub).trans (Nat.prod_primeFactors_dvd M)
  have odd : Odd x := (Nat.odd_iff.mpr (by omega : a%2=1)).of_dvd_nat
    (by rw [← e];exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _)
  have sq : x^2%8=1 := by simpa using residue x 2 (Nat.odd_iff.mp odd)
  rw [← e,Nat.mul_mod,sq,one_mul,Nat.mod_mod] at rem
  exact ⟨k,x,e.symm.trans (mul_comm _ _),kd,rem⟩

private structure Bad (m F : ℕ) : Prop where
  high : 42 < m
  odd : Odd m
  mult : 16 ∣ F
  lt : m < 8*F
  first : ∀ p ∈ (m+F).primeFactors, (p-1)*F ≤ m
  second : ∀ k : ℕ, (2*k+1).Prime → 2*k+1 ∣ 2*m+F → k*F ≤ m
  none : ¬ (∃ n : ℕ, 0 < n ∧ (m+n) ∣ F*n.totient)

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

private theorem modL (w : ℕ) (pos : 0 < w)
    (allowed : ∀ p : ℕ, p.Prime → p ∣ w → p=3 ∨ p%8=1) :
    w%8=1 ∨ w%8=3 := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    by_cases small : w=1
    · omega
    obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd small
    have rem := allowed p pr dv
    obtain ⟨t,e⟩ := dv
    rw [e] at pos
    have tp : 0 < t := Nat.pos_of_mul_pos_left pos
    have tl : t < w := by rw [e]; simpa using Nat.mul_lt_mul_of_pos_right pr.one_lt tp
    have rest := ih t tl tp (fun q hq d => allowed q hq (by rw [e];exact dvd_mul_of_dvd_right d _))
    rw [e,Nat.mul_mod]
    rcases rem with h|h <;> rcases rest with r|r <;> rw [h,r] <;> decide

private theorem Bad.square {m F : ℕ} (h : Bad m F) (rem : m%8=7) :
    ∃ q z : ℕ, m+2*F+z^2=2*q*F := by
  have hi := h.high
  have full := h.mult
  obtain ⟨q,pr,dv,n3,bad⟩ : ∃ q : ℕ, q.Prime ∧ q ∣ m+2*F ∧ q≠3 ∧ q%8≠1 := by
    by_contra! none
    have a := modL (m+2*F) (by omega) (by
      intro p pp pd
      by_cases eq : p=3
      · exact Or.inl eq
      exact Or.inr (none p pp pd eq))
    omega
  have nq : q≠2 := by rintro rfl;omega
  have low := pr.two_le
  have odd := pr.odd_of_ne_two nq
  have op := odd.not_two_dvd_nat
  obtain ⟨j,_,eq⟩ := h.forced pr (by omega) dv
  have even : j%2=0 := by
    have r := residue q j (Nat.odd_iff.mp odd)
    have d : 16 ∣ 2*q*F := dvd_mul_of_dvd_right full _
    split at r <;> omega
  refine ⟨q,q^(j/2),?_⟩
  rw [← pow_mul,show j/2*2=j by omega,eq]

private theorem negSquare {m F a k x q z : ℕ} (cop : m.Coprime a)
    (ha : m+a=k*x^2) (eq : m+2*F+z^2=2*q*F)
    (d : ℕ) (dv : d ∣ F) (da : d ∣ a) : IsSquare (-(k : ZMod d)) := by
  have cx : x.Coprime d := Nat.Coprime.of_dvd
    (by rw [ha]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _)
    da (Nat.coprime_add_self_left.mpr cop)
  have f : (F : ZMod d)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  have v : (a : ZMod d)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr da
  have e : (m : ZMod d)=(k : ZMod d)*(x : ZMod d)^2 := by
    simpa [v] using congrArg (fun t : ℕ => (t : ZMod d)) ha
  have b : (m : ZMod d)+(z : ZMod d)^2=0 := by
    simpa [f] using congrArg (fun t : ℕ => (t : ZMod d)) eq
  have z2 : (z : ZMod d)^2= -(k : ZMod d)*(x : ZMod d)^2 := by linear_combination b - e
  refine ⟨(z : ZMod d)*(x : ZMod d)⁻¹,?_⟩
  rw [← pow_two,mul_pow,z2,mul_assoc,← mul_pow,ZMod.coe_mul_inv_eq_one _ cx,one_pow,mul_one]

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
private theorem no_forbidden {F : ℕ} (sq : ∀ d : ℕ, d ∣ F → Odd d → IsSquare (-15 : ZMod d))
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
      simpa using sq d (ho.coprime_two_right.dvd_of_dvd_mul_left dv) ho

set_option maxHeartbeats 900000 in
private theorem support15 {m F : ℕ} (scale : m.totient=F ∨ m.totient=2*F) (sf : Squarefree m) (nm : ¬ 3 ∣ m)
    (n3 : ¬ 3 ∣ F) (n5 : ¬ 5 ∣ m) (nf : ¬ 5 ∣ F)
    (sq : ∀ d : ℕ, d ∣ F → Odd d → IsSquare (-15 : ZMod d)) (pos : 0 < m)
    (d15 : 15 ∣ m+F ∨ (2 ∣ F ∧ 15 ∣ m+F/2)) : False := by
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
  clear * - scale d15 phi r
  omega

private theorem squarefree {m : ℕ} (cop : m.Coprime m.totient) : Squarefree m := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p pr d
  have dv := Nat.totient_dvd_of_dvd d
  rw [← pow_two,Nat.totient_prime_pow_succ pr 1,pow_one] at dv
  exact (Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨p,pr,dvd_trans (dvd_mul_right _ _) d,dvd_trans (dvd_mul_right _ _) dv⟩) cop


private theorem Bad.sevenAll {m F : ℕ} (h : Bad m F) (cop : m.Coprime F)
    (scale : m.totient=F ∨ m.totient=2*F) (sf : Squarefree m) (rem : m%8=7) : ∃ x : ℕ, m+F=7*x^2 := by
  have high := h.high
  have full := h.mult
  obtain ⟨k,x,e,dk,r⟩ := kernel (by decide : 0<105) (by omega : (m+F)%8=7) (by
    intro p pr dv
    rcases h.left p pr dv with rfl|rfl|rfl <;> decide)
  have lim := Nat.le_of_dvd (by decide : 0 < 105) dk
  have ks : k=7 ∨ k=15 :=
    (by decide +kernel : ∀ i : Fin 106, i.val ∣ 105 → i.val%8=7 → i.val=7 ∨ i.val=15)
      ⟨k,by omega⟩ dk r
  rcases ks with rfl|rfl
  · exact ⟨x,e⟩
  obtain ⟨q,z,eq⟩ := h.square rem
  have sq (d : ℕ) (dv : d ∣ F) : IsSquare (-15 : ZMod d) := by
    simpa using negSquare cop e eq d dv dv
  have d3 : 3 ∣ m+F := by omega
  have d5 : 5 ∣ m+F := by omega
  have n3 : ¬ 3 ∣ F := fun d =>
    (Nat.Prime.not_coprime_iff_dvd.mpr ⟨3,by decide,by omega,d⟩) cop
  have n5 : ¬ 5 ∣ F := fun d =>
    (Nat.Prime.not_coprime_iff_dvd.mpr ⟨5,by decide,by omega,d⟩) cop
  exact (support15 scale sf (by omega) n3 (by omega) n5 (fun d t _ => sq d t)
    (by omega) (by omega)).elim

/-- A residue that must be a square, written without integer subtraction. -/
private def Sq (p a b : ℕ) := ∃ i : Fin p, (i.val^2+a)%p=b%p

private instance sqDec (p a b : ℕ) : Decidable (Sq p a b) := by
  unfold Sq
  infer_instance

/-- The congruence a x² + b y² ≡ c y² modulo p forces a(c−b) to be a square. -/
private theorem squareTest {p x y X Y : ℕ} (a b c : ℕ) (hp : p.Prime)
    (cy : y.Coprime p) (u : p ∣ X) (v : p ∣ Y)
    (e : a*x^2+b*y^2+X=c*y^2+Y) : Sq p (a*b) (a*c) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have xx : (X : ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr u
  have yy : (Y : ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr v
  have h : (a:ZMod p)*(x:ZMod p)^2+b*(y:ZMod p)^2=c*(y:ZMod p)^2 := by
    simpa [xx,yy] using congrArg (fun n : ℕ => (n:ZMod p)) e
  let z := ((a:ZMod p)*(x:ZMod p))*(y:ZMod p)⁻¹
  have hz : z^2=(a:ZMod p)*c-a*b := by
    have eq : ((a:ZMod p)*x)^2=((a:ZMod p)*c-a*b)*(y:ZMod p)^2 := by linear_combination (a:ZMod p)*h
    unfold z
    rw [mul_pow,eq,mul_assoc,← mul_pow,ZMod.coe_mul_inv_eq_one _ cy,one_pow,mul_one]
  refine ⟨⟨z.val,ZMod.val_lt z⟩,?_⟩
  change (z.val^2+a*b)%p=a*c%p
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  rw [Nat.cast_add,Nat.cast_pow,ZMod.natCast_zmod_val,hz,Nat.cast_mul,Nat.cast_mul,sub_add_cancel]

private theorem possible {M k : ℕ} (r : ℕ) (pos : 0 < M) (small : M < r*r)
    (P : ℕ → Prop) (dv : k ∣ M) (rem : k%8=7)
    (check : ∀ t : Fin r, t.val ∣ M →
      (t.val%8=7 → P t.val) ∧ ((M/t.val)%8=7 → P (M/t.val))) : P k := by
  by_cases lt : k < r
  · exact (check ⟨k,lt⟩ dv).1 rem
  obtain ⟨j,e⟩ := dv
  have jl : j < r := by
    by_contra! hj
    rw [e] at small
    exact small.not_ge (Nat.mul_le_mul (not_lt.mp lt) hj)
  have dj : j ∣ M := by rw [e];exact dvd_mul_left _ _
  have q : M/j=k := by
    have jp : 0 < j := by
      by_contra! z
      have : M=0 := by rw [e,show j=0 by omega,mul_zero]
      exact False.elim (by omega)
    rw [e,Nat.mul_div_cancel _ jp]
  have final := (check ⟨j,jl⟩ dj).2
  change (M/j)%8=7 → P (M/j) at final
  rw [q] at final
  exact final rem

private theorem Bad.short {m F p d : ℕ} (h : Bad m F)
    (pr : p.Prime) (dd : d ∣ F) (dv : p ∣ m+F/d) : p ≤ 8*d := by
  by_contra! big
  have low := h.lt
  have lim := Nat.mul_le_mul_right (F/d) (by omega : 8*d ≤ p-1)
  rw [mul_assoc,Nat.mul_div_cancel' dd] at lim
  have good : m < (p-1)*(F/d) := by omega
  have dp : p ∣ (p-1)*(F/d)-m := by
    rw [Nat.sub_mul, one_mul, Nat.sub_sub,add_comm (F/d) m]
    exact Nat.dvd_sub (dvd_mul_right _ _) dv
  have ph := Nat.totient_dvd_of_dvd dp
  rw [Nat.totient_prime pr] at ph
  apply h.none
  refine ⟨(p-1)*(F/d)-m,by omega,?_⟩
  rw [mul_comm (p-1)] at ph
  rw [Nat.add_sub_of_le good.le,mul_comm (p-1)]
  exact Nat.mul_dvd_mul ⟨d,by rw [mul_comm];exact (Nat.mul_div_cancel' dd).symm⟩ ph

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1900000 in
private theorem c143 {p : ℕ} (pr : p.Prime) (big : p ≤ 32) (two : p≠2)
    (np : ¬ p ∣ 143) (n7 : p≠7) (good : Sq p 0 (7*429)) :
    p ∣ 38019 :=
  (by decide +kernel : ∀ i : Fin 33, i.val.Prime → i.val≠2 → ¬ i.val ∣ 143 →
    i.val≠7 → Sq i.val 0 (7*429) → i.val ∣ 38019) ⟨p,by omega⟩ pr two np n7 good

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1900000 in
private theorem c39 {p : ℕ} (pr : p.Prime) (big : p ≤ 32) (two : p≠2)
    (np : ¬ p ∣ 39) (n7 : p≠7) (good : Sq p 0 (7*117)) :
    p ∣ 1595 :=
  (by decide +kernel : ∀ i : Fin 33, i.val.Prime → i.val≠2 → ¬ i.val ∣ 39 →
    i.val≠7 → Sq i.val 0 (7*117) → i.val ∣ 1595) ⟨p,by omega⟩ pr two np n7 good

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1900000 in
private theorem d39 {p : ℕ} (pr : p.Prime) (big : p ≤ 64) (two : p≠2)
    (np : ¬ p ∣ 55) (n3 : ¬ p ∣ 39) (good : Sq p 0 (21*273))
    (other : Sq p 0 (39*165)) : p ∣ 8211 :=
  (by decide +kernel : ∀ i : Fin 65, i.val.Prime → i.val≠2 → ¬ i.val ∣ 55 →
    ¬ i.val ∣ 39 → Sq i.val 0 (21*273) → Sq i.val 0 (39*165) → i.val ∣ 8211)
    ⟨p,by omega⟩ pr two np n3 good other

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2500000 in
private theorem e39 {p : ℕ} (pr : p.Prime) (big : p ≤ 128) (two : p≠2)
    (n3 : p≠3) (n5 : p≠5) (n7 : p≠7) (good : Sq p 0 (49*585))
    (other : Sq p 0 (55*21)) (last : Sq p 0 (39*49)) : p ∣ 4087 :=
  (by decide +kernel : ∀ i : Fin 129, i.val.Prime → i.val≠2 → i.val≠3 → i.val≠5 →
    i.val≠7 → Sq i.val 0 (49*585) → Sq i.val 0 (55*21) → Sq i.val 0 (39*49) →
    i.val ∣ 4087) ⟨p,by omega⟩ pr two n3 n5 n7 good other last

private theorem gap {p m F t : ℕ} (cp : m.Coprime F) (pr : p.Prime)
    (dt : t ∣ F) (k : ℕ) (avoid : ¬ p ∣ k)
    (u : p ∣ m+t) (v : p ∣ m+t+k*t) : False := by
  have small := (pr.dvd_mul.mp ((Nat.dvd_add_right u).mp v)).resolve_left avoid
  exact (Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨p,pr,(Nat.dvd_add_left small).mp u,small.trans dt⟩) cp

private theorem root {p x a : ℕ} (pr : p.Prime) (no : ¬ p ∣ a*x^2) :
    x.Coprime p ∧ ¬ p ∣ a := by
  refine ⟨Nat.Coprime.symm (pr.coprime_iff_not_dvd.mpr ?_),fun d => no (dvd_mul_of_dvd_left d _)⟩
  exact fun d => no (dvd_mul_of_dvd_right (d.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) _)

private theorem Bad.atC {m F K x y p : ℕ} (h : Bad m F) (cp : m.Coprime F)
    (full : 32 ∣ F) (a : m+F=7*x^2) (b : m+F/2=K*y^2)
    (pr : p.Prime) (dv : p ∣ m+F/4) :
    p ≤ 32 ∧ p≠2 ∧ ¬ p ∣ K ∧ p≠7 ∧ Sq p 0 (7*(3*K)) := by
  have dd : F/4 ∣ F := ⟨4,by clear * - full;rw [mul_comm];omega⟩
  have nb : ¬ p ∣ K*y^2 := by
    rw [← b,show m+F/2=m+F/4+1*(F/4) by clear * - full;omega]
    exact gap cp pr dd 1 pr.not_dvd_one dv
  obtain ⟨cy,nk⟩ := root pr nb
  have n7 : p≠7 := by
    rintro rfl
    exact gap cp pr dd 3 (by decide) dv (by clear * - full a;omega)
  have cc := h.short pr (by clear * - full;omega : 4 ∣ F) dv
  have odd := h.odd.not_two_dvd_nat
  refine ⟨cc,by rintro rfl;clear * - full odd dv;omega,nk,n7,?_⟩
  simpa only [mul_zero] using squareTest (x:=x) 7 0 (3*K) pr cy
    (dvd_mul_of_dvd_right dv 2) (dvd_zero p) (by rw [mul_assoc 3,← b,← a,zero_mul,add_zero,add_zero];clear * - full;omega)

set_option maxHeartbeats 1100000 in
private theorem Bad.no143 {m F x y : ℕ} (h : Bad m F) (cp : m.Coprime F)
    (full : 32 ∣ F) (rem : m%8=7) (a : m+F=7*x^2) (b : m+F/2=143*y^2) : False := by
  obtain ⟨k,z,e,dk,rk⟩ := kernel (by decide : 0 < 38019) (by clear * - full rem;omega : (m+F/4)%8=7) (by
    intro p pr dv
    obtain ⟨mx,ne,nk,n7,t⟩ := h.atC cp full a b pr dv
    exact c143 pr mx ne nk n7 t)
  have ks : k=23 ∨ k=87 ∨ k=551 ∨ k=1311 :=
    possible 195 (by decide) (by decide)
      (fun i => i=23 ∨ i=87 ∨ i=551 ∨ i=1311) dk rk (by decide +kernel)
  have dd : F/2 ∣ F := ⟨2,by clear * - full;rw [mul_comm];omega⟩
  have cx (p : ℕ) (pr : p.Prime) (dv : p ∣ 143*y^2) : x.Coprime p := by
    refine (root (a:=7) pr ?_).1
    rw [← b] at dv
    rw [← a,show m+F=m+F/2+1*(F/2) by clear * - full;omega]
    exact gap cp pr dd 1 pr.not_dvd_one dv
  have cy : y.Coprime 7 := by
    refine (root (a:=143) (by decide : Nat.Prime 7) ?_).1
    rw [← b]
    intro u
    exact gap cp (by decide : Nat.Prime 7) dd 1 (by decide) u (by clear * - full a;omega)
  have non (p : ℕ) (pr : p.Prime) (dv : p ∣ 143*y^2) : Sq p (2*k*7) 0 := by
    simpa only [mul_zero] using squareTest (x:=z) (2*k) 7 0 pr (cx p pr dv) (dvd_zero p)
      (dvd_mul_of_dvd_right dv 3) (by rw [mul_assoc 2,← e,← a];clear * - full b;omega)
  have t11 := non 11 (by decide) (dvd_mul_of_dvd_left (by decide) _)
  have t13 := non 13 (by decide) (dvd_mul_of_dvd_left (by decide) _)
  have t7 : Sq 7 0 (2*k*429) := by
    simpa only [mul_zero] using squareTest (x:=z) (2*k) 0 429 (by decide : Nat.Prime 7)
      cy (dvd_mul_right 7 (x^2)) (dvd_zero 7) (by rw [mul_assoc 2,← e,← a];clear * - full b;omega)
  rcases ks with rfl|rfl|rfl|rfl
  · exact (by decide +kernel : ¬ Sq 11 (2*23*7) 0) t11
  · exact (by decide +kernel : ¬ Sq 7 0 (2*87*429)) t7
  · exact (by decide +kernel : ¬ Sq 11 (2*551*7) 0) t11
  · exact (by decide +kernel : ¬ Sq 13 (2*1311*7) 0) t13

set_option maxHeartbeats 1100000 in
private theorem Bad.haveC {m F x y : ℕ} (h : Bad m F) (cp : m.Coprime F)
    (full : 32 ∣ F) (rem : m%8=7) (a : m+F=7*x^2) (b : m+F/2=39*y^2) :
    ∃ z : ℕ, m+F/4=55*z^2 := by
  obtain ⟨k,z,e,dk,rk⟩ := kernel (by decide : 0 < 1595) (by clear * - full rem;omega : (m+F/4)%8=7) (by
    intro p pr dv
    obtain ⟨mx,ne,nk,n7,t⟩ := h.atC cp full a b pr dv
    exact c39 pr mx ne nk n7 t)
  have ks : k=55 ∨ k=319 :=
    possible 40 (by decide) (by decide) (fun i => i=55 ∨ i=319) dk rk (by decide +kernel)
  rcases ks with rfl|rfl
  · exact ⟨z,e⟩
  have dd : F/2 ∣ F := ⟨2,by clear * - full;rw [mul_comm];omega⟩
  have cy : y.Coprime 7 := by
    refine (root (a:=39) (by decide : Nat.Prime 7) ?_).1
    rw [← b]
    intro u
    exact gap cp (by decide : Nat.Prime 7) dd 1 (by decide) u (by clear * - full a;omega)
  have t := squareTest (x:=z) 638 0 117 (by decide : Nat.Prime 7) cy
    (dvd_mul_right 7 (x^2)) (dvd_zero 7) (by rw [show 638*z^2=2*(319*z^2) by ring,← e,← a,show 117*y^2=3*(39*y^2) by ring,← b];clear * - full;omega)
  exact ((by decide +kernel : ¬ Sq 7 (638*0) (638*117)) t).elim

set_option maxHeartbeats 1300000 in
private theorem Bad.haveD {m F x y z : ℕ} (h : Bad m F) (cp : m.Coprime F)
    (full : 64 ∣ F) (rem : m%8=7) (a : m+F=7*x^2) (b : m+F/2=39*y^2)
    (c : m+F/4=55*z^2) : ∃ u : ℕ, m+F/8=7*u^2 := by
  have dd : F/8 ∣ F := ⟨8,by clear * - full;rw [mul_comm];omega⟩
  obtain ⟨k,u,e,dk,rk⟩ := kernel (by decide : 0 < 8211) (by clear * - full rem;omega : (m+F/8)%8=7) (by
    intro p pr dv
    by_cases eq : p=3
    · rw [eq];decide
    have mx := h.short pr (by clear * - full;omega : 8 ∣ F) dv
    have n3 : ¬ p ∣ 3 := fun d => eq ((Nat.prime_dvd_prime_iff_eq pr (by decide)).mp d)
    have nb : ¬ p ∣ 39*y^2 := by
      rw [← b,show m+F/2=m+F/8+3*(F/8) by clear * - full;omega]
      exact gap cp pr dd 3 n3 dv
    have nc : ¬ p ∣ 55*z^2 := by
      rw [← c,show m+F/4=m+F/8+1*(F/8) by clear * - full;omega]
      exact gap cp pr dd 1 pr.not_dvd_one dv
    have cy := (root pr nb).1
    obtain ⟨cz,np⟩ := root pr nc
    have one := squareTest (x:=x) 21 0 273 pr cy (dvd_mul_of_dvd_right dv 4) (dvd_zero p) (by rw [show 21*x^2=3*(7*x^2) by ring,← a,show 273*y^2=7*(39*y^2) by ring,← b];clear * - full;omega)
    have two := squareTest (x:=y) 39 0 165 pr cz (dvd_mul_of_dvd_right dv 2) (dvd_zero p) (by rw [← b,show 165*z^2=3*(55*z^2) by ring,← c];clear * - full;omega)
    exact d39 pr mx (by rintro rfl;clear * - full rem dv;omega) np (root pr nb).2 (by simpa only [mul_zero] using one)
      (by simpa only [mul_zero] using two))
  have ks : k=7 ∨ k=23 ∨ k=119 ∨ k=391 :=
    possible 91 (by decide) (by decide)
      (fun i => i=7 ∨ i=23 ∨ i=119 ∨ i=391) dk rk (by decide +kernel)
  have cx : x.Coprime 13 := by
    refine (root (a:=7) (by decide : Nat.Prime 13) ?_).1
    rw [← a]
    intro v
    exact gap cp (by decide : Nat.Prime 13)
      (show F/2 ∣ F from ⟨2,by clear * - full;rw [mul_comm];omega⟩) 1 (by decide) (by clear * - full b;omega) (by clear * - full v;omega)
  have cy : y.Coprime 5 := by
    refine (root (a:=39) (by decide : Nat.Prime 5) ?_).1
    rw [← b]
    intro v
    exact gap cp (by decide : Nat.Prime 5)
      (show F/4 ∣ F from ⟨4,by clear * - full;rw [mul_comm];omega⟩) 1 (by decide) (by clear * - full c;omega) (by clear * - full v;omega)
  have t5 := squareTest (x:=u) (2*k) 39 0 (by decide : Nat.Prime 5) cy (dvd_zero 5)
    (dvd_mul_of_dvd_left (by decide : 5 ∣ 165) (z^2)) (by rw [mul_assoc 2,← e,← b,show 165*z^2=3*(55*z^2) by ring,← c];clear * - full;omega)
  have t13 := squareTest (x:=u) (4*k) 21 0 (by decide : Nat.Prime 13) cx (dvd_zero 13)
    (dvd_mul_of_dvd_left (by decide : 13 ∣ 273) (y^2)) (by rw [mul_assoc 4,← e,show 21*x^2=3*(7*x^2) by ring,← a,show 273*y^2=7*(39*y^2) by ring,← b];clear * - full;omega)
  rcases ks with rfl|rfl|rfl|rfl
  · exact ⟨u,e⟩
  · exact ((by decide +kernel : ¬ Sq 13 (4*23*21) (4*23*0)) t13).elim
  · exact ((by decide +kernel : ¬ Sq 5 (2*119*39) (2*119*0)) t5).elim
  · exact ((by decide +kernel : ¬ Sq 5 (2*391*39) (2*391*0)) t5).elim

set_option maxHeartbeats 1300000 in
private theorem Bad.noE {m F x y z u : ℕ} (h : Bad m F) (cp : m.Coprime F)
    (full : 128 ∣ F) (rem : m%8=7) (a : m+F=7*x^2) (b : m+F/2=39*y^2)
    (c : m+F/4=55*z^2) (d : m+F/8=7*u^2) : False := by
  have dd : F/16 ∣ F := ⟨16,by clear * - full;rw [mul_comm];omega⟩
  obtain ⟨k,w,e,dk,rk⟩ := kernel (by decide : 0 < 4087) (by clear * - full rem;omega : (m+F/16)%8=7) (by
    intro p pr dv
    have mx := h.short pr (by clear * - full;omega : 16 ∣ F) dv
    have nd : ¬ p ∣ 7*u^2 := by
      rw [← d,show m+F/8=m+F/16+1*(F/16) by clear * - full;omega]
      exact gap cp pr dd 1 pr.not_dvd_one dv
    obtain ⟨cu,n7⟩ := root pr nd
    have nb : ¬ p ∣ 39*y^2 := by
      rw [← b,show m+F/2=m+F/16+7*(F/16) by clear * - full;omega]
      exact gap cp pr dd 7 n7 dv
    obtain ⟨cy,n39⟩ := root pr nb
    have n5 : p≠5 := by
      rintro rfl
      exact gap cp pr dd 3 (by decide) dv (by clear * - full c;omega)
    have one := squareTest (x:=x) 49 0 585 pr cy (dvd_mul_of_dvd_right dv 8) (dvd_zero p) (by rw [show 49*x^2=7*(7*x^2) by ring,← a,show 585*y^2=15*(39*y^2) by ring,← b];clear * - full;omega)
    have two := squareTest (x:=z) 55 0 21 pr cu (dvd_mul_of_dvd_right dv 2) (dvd_zero p) (by rw [← c,show 21*u^2=3*(7*u^2) by ring,← d];clear * - full;omega)
    have three := squareTest (x:=y) 39 0 49 pr cu (dvd_mul_of_dvd_right dv 6) (dvd_zero p) (by rw [← b,show 49*u^2=7*(7*u^2) by ring,← d];clear * - full;omega)
    exact e39 pr mx (by rintro rfl;clear * - full rem dv;omega) (by rintro rfl;exact n39 (by decide)) n5 (by rintro rfl;exact n7 (by decide))
      (by simpa only [mul_zero] using one) (by simpa only [mul_zero] using two)
      (by simpa only [mul_zero] using three))
  have ks : k=4087 :=
    possible 64 (by decide) (by decide) (fun i => i=4087) dk rk (by decide +kernel)
  subst k
  have cu : u.Coprime 11 := by
    refine (root (a:=7) (by decide : Nat.Prime 11) ?_).1
    rw [← d]
    intro v
    exact gap cp (by decide : Nat.Prime 11)
      (show F/8 ∣ F from ⟨8,by clear * - full;rw [mul_comm];omega⟩) 1 (by decide) v (by clear * - full c;omega)
  have t11 := squareTest (x:=w) 8174 0 21 (by decide : Nat.Prime 11) cu
    (dvd_mul_of_dvd_left (by decide : 11 ∣ 55) (z^2)) (dvd_zero 11) (by rw [show 8174*w^2=2*(4087*w^2) by ring,← e,← c,show 21*u^2=3*(7*u^2) by ring,← d];clear * - full;omega)
  exact (by decide +kernel : ¬ Sq 11 (8174*0) (8174*21)) t11

private theorem manyPrimes {m : ℕ} (pos : 0 < m) (ho : Odd m) (lo : 3*m.totient ≤ m)
    (n3 : ¬ 3 ∣ m) (n5 : ¬ 5 ∣ m) : 8 ≤ m.primeFactors.card := by
  by_contra! few
  let S := m.primeFactors
  have each (p : ℕ) (hp : p ∈ S) : 6*p ≤ 7*(p-1) := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have dv := Nat.dvd_of_mem_primeFactors hp
    have ne : p ≠ 2 := by rintro rfl; exact ho.not_two_dvd_nat dv
    have ne3 : p ≠ 3 := by rintro rfl; exact n3 dv
    have ne5 : p ≠ 5 := by rintro rfl; exact n5 dv
    have odd := (pr.odd_of_ne_two ne).not_two_dvd_nat
    have := pr.two_le
    omega
  have ratio := Finset.prod_le_prod' each
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const] at ratio
  have test : 7^S.card < 3*6^S.card :=
    (by decide : ∀ i : Fin 8, 7^i.val < 3*6^i.val) ⟨S.card,few⟩
  have low := Nat.mul_le_mul_left m ratio
  rw [← mul_assoc,mul_comm m (6^S.card),mul_assoc,← mul_assoc m,mul_comm m (7^S.card),
    mul_assoc,← Nat.totient_mul_prod_primeFactors] at low
  have positive := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd m) pos
  have rel := Nat.le_of_mul_le_mul_right (by simpa only [mul_assoc] using low :
    6^S.card*m*(∏ p ∈ S,p) ≤ 7^S.card*m.totient*(∏ p ∈ S,p)) positive
  have high := Nat.mul_lt_mul_of_pos_right test (Nat.totient_pos.mpr pos)
  rw [mul_comm 3 _,mul_assoc] at high
  exact high.not_ge ((Nat.mul_le_mul_left _ lo).trans rel)

set_option maxHeartbeats 600000 in
private theorem Bad.no39 {m F x y : ℕ} (h : Bad m F) (cp : m.Coprime F)
    (scale : m.totient=F ∨ m.totient=2*F) (lo : 6*F ≤ m)
    (full : 32 ∣ F) (rem : m%8=7) (a : m+F=7*x^2) (b : m+F/2=39*y^2) : False := by
  obtain ⟨z,c⟩ := h.haveC cp full rem a b
  have hi := h.high
  have n3 : ¬ 3 ∣ m := fun v =>
    (Nat.Prime.not_coprime_iff_dvd.mpr ⟨3,by decide,v,by clear * - v full b;omega⟩) cp
  have n5 : ¬ 5 ∣ m := fun v =>
    (Nat.Prime.not_coprime_iff_dvd.mpr ⟨5,by decide,v,by clear * - v full c;omega⟩) cp
  have many := manyPrimes (by clear * - hi;omega) h.odd (by clear * - scale lo;omega) n3 n5
  have high : 256 ∣ m.totient := two_power h.odd many
  obtain ⟨u,d⟩ := h.haveD cp (by clear * - scale high;omega) rem a b c
  exact h.noE cp (by clear * - scale high;omega) rem a b c d

set_option maxHeartbeats 1100000 in
private theorem Bad.no55 {m F x y : ℕ} (h : Bad m F) (cp : m.Coprime F)
    (full : 32 ∣ F) (rem : m%8=7) (a : m+F=7*x^2) (b : m+F/2=55*y^2) : False := by
  obtain ⟨k,z,e,dk,rk⟩ := kernel (by decide : 0 < 45849) (by clear * - full rem;omega : (m+F/4)%8=7) (by
    intro p pr dv
    obtain ⟨mx,ne,nk,n7,t⟩ := h.atC cp full a b pr dv
    exact (by decide +kernel : ∀ i : Fin 33, i.val.Prime → i.val≠2 → ¬ i.val ∣ 55 →
      i.val≠7 → Sq i.val 0 (7*165) → i.val ∣ 45849) ⟨p,by omega⟩ pr ne nk n7 t)
  have ks : k=31 ∨ k=527 ∨ k=87 ∨ k=1479 :=
    possible 215 (by decide) (by decide)
      (fun i => i=31 ∨ i=527 ∨ i=87 ∨ i=1479) dk rk (by decide +kernel)
  have dd : F/2 ∣ F := ⟨2,by clear * - full;rw [mul_comm];omega⟩
  have non (p : ℕ) (pr : p.Prime) (dv : p ∣ 55*y^2) : Sq p (2*k*7) 0 := by
    have cx : x.Coprime p := by
      refine (root (a:=7) pr ?_).1
      rw [← b] at dv
      rw [← a,show m+F=m+F/2+1*(F/2) by clear * - full;omega]
      exact gap cp pr dd 1 pr.not_dvd_one dv
    simpa only [mul_zero] using squareTest (x:=z) (2*k) 7 0 pr cx (dvd_zero p)
      (dvd_mul_of_dvd_right dv 3) (by rw [mul_assoc 2,← e,← a];clear * - full b;omega)
  have t5 := non 5 (by decide) (dvd_mul_of_dvd_left (by decide) _)
  have t11 := non 11 (by decide) (dvd_mul_of_dvd_left (by decide) _)
  rcases ks with rfl|rfl|rfl|rfl
  · exact (by decide +kernel : ¬ Sq 11 (2*31*7) 0) t11
  · exact (by decide +kernel : ¬ Sq 5 (2*527*7) 0) t5
  · exact (by decide +kernel : ¬ Sq 5 (2*87*7) 0) t5
  · exact (by decide +kernel : ¬ Sq 11 (2*1479*7) 0) t11

set_option maxHeartbeats 2000000 in
theorem oddSeven (m F : ℕ) (hi : 42 < m) (odd : Odd m)
    (scale : m.totient=F ∨ m.totient=2*F) (lo : 6*F ≤ m) (lt : m < 8*F)
    (cop : m.Coprime m.totient) (rem : m%8=7) (full : 32 ∣ F) :
    ∃ n : ℕ, 0 < n ∧ (m+n) ∣ F*n.totient := by
  have cf : m.Coprime F := by
    rcases scale with e|e
    · rwa [← e]
    · exact Nat.Coprime.of_dvd (dvd_refl _) ⟨2,by rwa [mul_comm]⟩ cop
  by_contra no
  let h : Bad m F := ⟨hi,odd,by omega,lt,
    fun p mem => by
      by_contra! big
      let h0 := Nat.prime_of_mem_primeFactors mem
      have ph := Nat.totient_dvd_of_dvd
        (Nat.dvd_sub (dvd_mul_right p F) (Nat.dvd_of_mem_primeFactors mem))
      rw [Nat.totient_prime h0,show p*F-(m+F)=(p-1)*F-m by rw [Nat.sub_mul,one_mul];omega] at ph
      apply no
      refine ⟨(p-1)*F-m,by omega,?_⟩
      rw [Nat.add_sub_of_le big.le,mul_comm (p-1)]
      exact Nat.mul_dvd_mul_left _ (by rwa [mul_comm F (p-1)]),
    fun k pr dv => by
      by_contra! big
      let n := k*F-m
      have hn : n+m=k*F := Nat.sub_add_cancel big.le
      have eq : 2*n+(2*m+F)=(2*k+1)*F := by
        calc
          _ = 2*(n+m)+F := by ring
          _ = _ := by rw [hn];ring
      have both : 2*k+1 ∣ 2*n+(2*m+F) := eq ▸ dvd_mul_right _ _
      have dn : 2*k+1 ∣ n := by
        rcases pr.dvd_mul.mp ((Nat.dvd_add_left dv).mp both) with two|done
        · have bound := Nat.le_of_dvd (by decide : 0 < 2) two
          have low := pr.two_le
          omega
        · exact done
      have phi := Nat.totient_dvd_of_dvd dn
      rw [Nat.totient_prime pr,Nat.add_sub_cancel] at phi
      apply no
      refine ⟨n,by omega,?_⟩
      rw [mul_comm k F] at hn
      rw [add_comm m n,hn]
      exact Nat.mul_dvd_mul_left _ ((dvd_mul_left k 2).trans phi),
    no⟩
  obtain ⟨x,a⟩ := h.sevenAll cf scale (squarefree cop) rem
  obtain ⟨q,z,eq⟩ := h.square rem
  have n7 : ¬ 7 ∣ 2*m+F := by
    intro d
    have d7 : 7 ∣ m+F := by omega
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨7,by decide,by omega,by omega⟩) cf
  have sup (p : ℕ) (pr : p.Prime) (dv : p ∣ m+F/2) : p ∣ 2145 := by
    have d : p ∣ 2*m+F := by
      rw [show 2*m+F=2*(m+F/2) by omega]
      exact dvd_mul_of_dvd_right dv _
    by_cases five : p=5
    · rw [five];decide
    by_cases three : p=3
    · rw [three];decide
    rcases h.right p pr d (by rintro rfl;omega) three five (fun e => n7 (e ▸ d))
      with rfl|rfl <;> decide
  obtain ⟨K,y,b,dk,rk⟩ := kernel (by decide : 0<2145) (by omega : (m+F/2)%8=7) sup
  have ks : K=15 ∨ K=39 ∨ K=55 ∨ K=143 :=
    possible 47 (by decide) (by decide)
      (fun i => i=15 ∨ i=39 ∨ i=55 ∨ i=143) dk rk (by decide +kernel)
  rcases ks with rfl|rfl|rfl|rfl
  · have e : F=2*(F/2) := by clear * - full;omega
    have half : m.Coprime (F/2) :=
      Nat.Coprime.of_dvd (dvd_refl _) ⟨2,by rw [mul_comm];exact e⟩ cf
    have sq (d : ℕ) (dv : d ∣ F) (od : Odd d) : IsSquare (-15 : ZMod d) := by
      have dd : d ∣ F/2 := od.coprime_two_right.dvd_of_dvd_mul_left (e ▸ dv : d ∣ 2*(F/2))
      simpa using negSquare half b eq d dv dd
    have n3 : ¬ 3 ∣ F := fun d =>
      (Nat.Prime.not_coprime_iff_dvd.mpr ⟨3,by decide,by clear * - full b d;omega,d⟩) cf
    have n5 : ¬ 5 ∣ F := fun d =>
      (Nat.Prime.not_coprime_iff_dvd.mpr ⟨5,by decide,by clear * - full b d;omega,d⟩) cf
    exact support15 scale (squarefree cop) (by clear * - full b n3;omega) n3
      (by clear * - full b n5;omega) n5 sq (by clear * - hi;omega)
      (Or.inr ⟨by clear * - full;omega,by clear * - b;omega⟩)
  · exact h.no39 cf scale lo full rem a b
  · exact h.no55 cf full rem a b
  · exact h.no143 cf full rem a b

theorem close : OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro m hi odd _ lo lt cop rem _ _ _ _ hs
  have full := size (by omega) odd lo
  obtain ⟨n,hn,test⟩ := oddSeven m m.totient hi odd (Or.inl rfl) lo lt cop rem full
  refine ⟨n,hn,?_,test⟩
  intro prime
  have raw := (OMA.R_mo_303516_R1.prime_witness prime).mp test
  exact hs (m+n) raw (by omega) (by simpa using prime)

end SunSift

theorem OMA.solution : OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := SunSift.close
