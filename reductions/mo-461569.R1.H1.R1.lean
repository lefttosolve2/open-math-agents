import OMAReductions.R_mo_461569_R1
import Mathlib

/-!
A necessary condition for squares with digit sum nine, ending in 25.
Credit: @Aranduil. We start from the reduction by @RobVanProd.

In k(k+1)=10^a+10^b, the unsolved even leading exponent range is impossible.
For odd a, set M=160626866400. We show that either 2a-b is a positive
multiple of M, or both a and b are 1 modulo M. Thus a > 80313433200.
The key is lifting congruences on a,b through small periods D of the base
modulo explicit primes. At each lift, Euler's criterion applied to
(2k+1)^2=1+4*10^a+4*10^b rules out all unwanted classes. Each certificate
is kernel checked by ascend. No bound on a,b is assumed in the sieve.
-/

namespace OMA.R_mo_461569_R1_H1_R1

lemma five (k a b : ℕ) (hb : b ≤ a) (eq : k*(k+1) = 10^a + 10^b) :
    5^b ≤ k+1 := by
  have hp : Nat.Prime 5 := by decide
  have hd : 5^b ∣ 10^b := pow_dvd_pow_of_dvd (by decide) b
  have hm : 5^b ∣ k*(k+1) := by
    rw [eq]
    exact dvd_add (hd.trans (pow_dvd_pow _ hb)) hd
  by_cases hk : 5 ∣ k
  · have hh : ¬ 5 ∣ k+1 := by omega
    have := ((hp.coprime_iff_not_dvd.mpr hh).pow_left b).dvd_of_dvd_mul_right hm
    have hpos : 0 < k := by
      by_contra! h
      rw [show k = 0 by omega, zero_mul] at eq
      exact (show 0 < 10^a + 10^b by positivity).ne eq
    exact (Nat.le_of_dvd hpos this).trans (by omega)
  · exact Nat.le_of_dvd (by omega)
      (((hp.coprime_iff_not_dvd.mpr hk).pow_left b).dvd_of_dvd_mul_left hm)

/-- In the range b>h the displacement r from 10^h is positive.
    Divisibility of r(r+1) forces h<2(b-h), contradicting 5^b ≤ k+1. -/
theorem even_exclusion (k h b : ℕ) (hb : h < b) (hu : b ≤ 2*h)
    (eq : k*(k+1) = 10^(2*h) + 10^b) : False := by
  have hd := five _ _ _ hu eq
  have hl := Nat.pow_lt_pow_right (by decide : 1 < 10) hb
  have hh := Nat.pow_le_pow_right (by decide : 0 < 10) hu
  rw [mul_comm 2, pow_mul] at eq hh
  have hs : 0 < 10^h := by positivity
  have hk : 10^h < k := by
    by_contra! hn
    nlinarith
  have hk' : k + 1 ≤ 2*10^h := by
    by_contra! hn
    have : 2*10^h ≤ k := by omega
    nlinarith
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hb.le
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hk.le
  rw [pow_add] at eq
  have hdiv : 10^h ∣ r*(r+1) := by
    have e : 10^h * (10^h+2*r+1) + r*(r+1) = (10^h)^2+10^h*10^d := by
      rw [← eq]; ring
    have hh : 10^h ∣ 10^h * (10^h+2*r+1) + r*(r+1) := by
      rw [e]
      exact dvd_add (dvd_pow_self _ (by decide : 2 ≠ 0)) (dvd_mul_right _ _)
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp hh
  have hr : r + 1 ≤ 10^d := by
    by_contra! he
    have := Nat.mul_le_mul_left (10^h) (show 10^d ≤ r by omega)
    nlinarith
  have had : h < 2*d := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp
    rw [mul_comm 2, pow_mul]
    have hr0 : 0 < r := by omega
    have := Nat.le_of_dvd (by positivity) hdiv
    nlinarith
  have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2) (show h+1 ≤ 2*d from had)
  rw [pow_succ, pow_mul] at h₂
  have h₃ := Nat.pow_lt_pow_left (by decide : 2^2 < 5) (show d ≠ 0 by omega)
  have he : 2*10^h < 5^(h+d) := by
    rw [show (10:ℕ) = 2*5 by decide, mul_pow, pow_add]
    nlinarith [Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt h₂ h₃) (pow_pos (by decide : 0 < 5) h)]
  omega

lemma periodic (p m x : ℕ) (h : 10^m % p = 1) :
    10 ^ x ≡ 10 ^ (x%m) [MOD p] := by
  have hh : 10 ^ m ≡ 1 [MOD p] := by
    change 10^m % p = 1 % p
    rw [← h, Nat.mod_mod]
  conv_lhs => rw [← Nat.mod_add_div x m, pow_add, pow_mul]
  simpa using (Nat.ModEq.refl (10^(x%m))).mul (hh.pow (x/m))

lemma jac (p x y : ℕ) (hp : p.Prime) (ho : p%2=1) (hm : x ≡ y^2 [MOD p]) :
    x^((p-1)/2)%p ≤ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hh := hm.pow ((p-1)/2)
  change x^((p-1)/2)%p = (y^2)^((p-1)/2)%p at hh
  rw [hh, ← pow_mul, show 2*((p-1)/2) = p-1 by omega]
  by_cases hy : (y : ZMod p) = 0
  · have hz : ((y^(p-1) : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_pow, hy, zero_pow (by have := hp.two_le; omega)]
    rw [Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ _).mp hz)]
    omega
  · have he := ZMod.pow_card_sub_one_eq_one hy
    have hc : ((y^(p-1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      simpa only [Nat.cast_pow, Nat.cast_one] using he
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mp hc
    exact (le_of_eq h).trans (Nat.mod_le _ _)

lemma split_exp (x l p : ℕ) :
    ((x^(l/128)%p)^128 * x^(l%128))%p = x^l % p := by
  have h : (x^(l/128)%p) ≡ x^(l/128) [MOD p] := Nat.mod_mod _ _
  have hx := (h.pow 128).mul (Nat.ModEq.refl (x^(l%128)))
  rw [← pow_mul, ← pow_add, Nat.div_add_mod'] at hx
  exact hx


/-- In even b test the odd residues of a and lifts of 2a modulo m.
    In odd b both a and b lift 1. The input prime list has period dividing D.
    This proves the claimed progression restriction modulo L. -/
lemma ascend (a b k : ℕ) (ha : a%2=1) (eq : k*(k+1)=10^a+10^b)
    (m D L : ℕ) (ps : List ℕ)
    (hm : 0 < m) (hD : 0 < D) (hmD : m ∣ D) (hLD : L ∣ D) (h2 : 2 ∣ D)
    (old : if b%2=0 then b%m=2*a%m else a%m=1 ∧ b%m=1)
    (hprime : ∀ p ∈ ps, Nat.Prime p)
    (hps : ps.all (fun p => decide (p%2=1) && decide (10^D%p=1)) = true)
    (cert :
      let all := fun (n : ℕ) (f : ℕ → Bool) =>
        Nat.rec (motive := fun _ => Bool) true (fun i r => r && f i) n
      let bad := fun (x y : ℕ) => ps.any (fun p =>
        let z := (1+4*10^x+4*10^y) % p
        let l := (p-1)/2
        decide (1 < ((z^(l/128)%p)^128 * z^(l%128))%p))
      ((all (D/2) fun i => all (D/m) fun j =>
        let x := 2*i+1
        let y := (2*x)%m + m*j
        decide (y%L=2*x%L) || bad x y) &&
      (all (D/m) fun i => all (D/m) fun j =>
        let x := 1+m*i
        let y := 1+m*j
        (decide (x%L=1) && decide (y%L=1)) || bad x y)) = true) :
    if b%2=0 then b%L=2*a%L else a%L=1 ∧ b%L=1 := by
  let all := fun (n : ℕ) (f : ℕ → Bool) =>
    Nat.rec (motive := fun _ => Bool) true (fun i r => r && f i) n
  have get {n : ℕ} {f : ℕ → Bool} (h : all n f = true) (i : ℕ) (hi : i<n) : f i=true := by
    induction n with
    | zero => omega
    | succ n ih =>
      change (all n f && f n) = true at h
      rw [Bool.and_eq_true] at h
      by_cases he : i=n
      · exact he.symm ▸ h.2
      · exact ih h.1 (by omega)
  let bad := fun (x y : ℕ) => ps.any (fun p =>
    let z := (1+4*10^x+4*10^y) % p
    let l := (p-1)/2
    decide (1 < ((z^(l/128)%p)^128 * z^(l%128))%p))
  let x := a%D
  let y := b%D
  have hx : x < D := Nat.mod_lt _ hD
  have hy : y < D := Nat.mod_lt _ hD
  have notbad : bad x y ≠ true := by
    intro ht
    obtain ⟨p,hp,h⟩ := List.any_eq_true.mp ht
    have H := List.all_eq_true.mp hps p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at H
    have he : (2*k+1)^2=1+4*10^a+4*10^b := by nlinarith
    have hz : (1+4*10^x+4*10^y)%p ≡ (2*k+1)^2 [MOD p] := by
      rw [he]
      apply Nat.ModEq.trans (show _ ≡ (1+4*10^x+4*10^y) [MOD p] from Nat.mod_mod _ _)
      exact (((Nat.ModEq.refl 1).add ((periodic p D a H.2).symm.mul_left 4)).add
        ((periodic p D b H.2).symm.mul_left 4))
    simp only [decide_eq_true_eq, split_exp] at h
    exact (not_lt_of_ge (jac _ _ _ (hprime p hp) H.1 hz)) h
  have small (z : ℕ) (hz : z < D) : z/m < D/m := by
    rw [Nat.div_lt_iff_lt_mul hm, Nat.div_mul_cancel hmD]
    exact hz
  have hm₁ : x%m=a%m := Nat.mod_mod_of_dvd _ hmD
  have hm₂ : y%m=b%m := Nat.mod_mod_of_dvd _ hmD
  have hL₁ : x%L=a%L := Nat.mod_mod_of_dvd _ hLD
  have hL₂ : y%L=b%L := Nat.mod_mod_of_dvd _ hLD
  dsimp only at cert
  rw [Bool.and_eq_true] at cert
  split
  · rename_i h
    rw [if_pos h] at old
    have hi : x/2 < D/2 := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2), Nat.div_mul_cancel h2]; exact hx
    have hi' : 2*(x/2)+1=x := by
      have hh : x%2=1 := (Nat.mod_mod_of_dvd _ h2).trans ha
      omega
    have hj : (2*x)%m + m*(y/m) = y := by
      have hm' : (2*x)%m = 2*a%m := Nat.ModEq.mul_left 2 hm₁
      rw [hm', ← old, ← hm₂, Nat.mod_add_div]
    have ht := get (n:=D/m) (get (n:=D/2) cert.1 (x/2) hi) (y/m) (small y hy)
    rw [hi', hj, Bool.or_eq_true, decide_eq_true_eq] at ht
    exact hL₂.symm.trans ((ht.resolve_right notbad).trans (Nat.ModEq.mul_left 2 hL₁))
  · rename_i h
    rw [if_neg h] at old
    have hi : 1 + m*(x/m) = x := by rw [← old.1, ← hm₁, Nat.mod_add_div]
    have hj : 1 + m*(y/m) = y := by rw [← old.2, ← hm₂, Nat.mod_add_div]
    have ht := get (n:=D/m) (get (n:=D/m) cert.2 (x/m) (small x hx)) (y/m) (small y hy)
    rw [hi, hj, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at ht
    rw [← hL₁, ← hL₂]
    exact ht.resolve_right notbad

lemma merge (a b m d M : ℕ) (ha : a%2=1) (hb : b ≤ a)
    (hm : 1 < m) (hd : 1 < d) (hmul : Nat.lcm m d=M)
    (A : if b%2=0 then b%m=2*a%m else a%m=1 ∧ b%m=1)
    (B : if b%2=0 then b%d=2*a%d else a%d=1 ∧ b%d=1) :
    if b%2=0 then b%M=2*a%M else a%M=1 ∧ b%M=1 := by
  subst M
  have combine (u v : ℕ) (le : u ≤ v) (h : u%m=v%m) (h' : u%d=v%d) :
      u%(Nat.lcm m d)=v%(Nat.lcm m d) :=
    (Nat.modEq_iff_dvd' le).mpr (Nat.lcm_dvd ((Nat.modEq_iff_dvd' le).mp h)
      ((Nat.modEq_iff_dvd' le).mp h'))
  split
  · rename_i h
    rw [if_pos h] at A B
    exact combine _ _ (by omega) A B
  · rename_i h
    rw [if_neg h] at A B
    have hl := Nat.lcm_pos (by omega : 0 < m) (by omega : 0 < d)
    have hL : 1 < Nat.lcm m d := hm.trans_le (Nat.le_of_dvd hl (Nat.dvd_lcm_left _ _))
    rw [← Nat.mod_eq_of_lt hm] at A
    rw [← Nat.mod_eq_of_lt hd] at B
    rw [← Nat.mod_eq_of_lt hL]
    exact ⟨(combine 1 a (by omega) A.1.symm B.1.symm).symm,
      (combine 1 b (by omega) A.2.symm B.2.symm).symm⟩

lemma weaken (a b m d : ℕ) (hd : 1 < d) (hm : d ∣ m)
    (A : if b%2=0 then b%m=2*a%m else a%m=1 ∧ b%m=1) :
    if b%2=0 then b%d=2*a%d else a%d=1 ∧ b%d=1 := by
  split
  · rename_i h
    rw [if_pos h] at A
    exact Nat.ModEq.of_dvd hm A
  · rename_i h
    rw [if_neg h] at A
    rw [← Nat.mod_mod_of_dvd a hm, ← Nat.mod_mod_of_dvd b hm, A.1,A.2,
      Nat.mod_eq_of_lt hd]
    exact ⟨rfl,rfl⟩


set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
lemma stage6 (a b k : ℕ) (ha : a%2=1) (eq : k*(k+1)=10^a+10^b)
    (h : if b%2=0 then b%2=2*a%2 else a%2=1 ∧ b%2=1) :
    if b%2=0 then b%6=2*a%6 else a%6=1 ∧ b%6=1 :=
  ascend a b k ha eq 2 60 6
    [7, 13, 31, 37, 41, 61, 101, 211, 241, 2161, 3541, 9091, 27961]
    (by decide) (by decide) (by decide) (by decide) (by decide) h
    (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
lemma stage48 (a b k : ℕ) (ha : a%2=1) (eq : k*(k+1)=10^a+10^b)
    (h : if b%2=0 then b%6=2*a%6 else a%6=1 ∧ b%6=1) :
    if b%2=0 then b%48=2*a%48 else a%48=1 ∧ b%48=1 :=
  ascend a b k ha eq 6 96 48
    [17, 73, 97, 101, 137, 353, 449, 641, 1409, 69857, 206209]
    (by decide) (by decide) (by decide) (by decide) (by decide) h
    (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
lemma stage96 (a b k : ℕ) (ha : a%2=1) (eq : k*(k+1)=10^a+10^b)
    (h : if b%2=0 then b%48=2*a%48 else a%48=1 ∧ b%48=1) :
    if b%2=0 then b%96=2*a%96 else a%96=1 ∧ b%96=1 :=
  ascend a b k ha eq 48 192 96
    [97, 193, 353, 641, 769, 1409, 19841]
    (by decide) (by decide) (by decide) (by decide) (by decide) h
    (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
lemma stage288 (a b k : ℕ) (ha : a%2=1) (eq : k*(k+1)=10^a+10^b)
    (h : if b%2=0 then b%96=2*a%96 else a%96=1 ∧ b%96=1) :
    if b%2=0 then b%288=2*a%288 else a%288=1 ∧ b%288=1 :=
  ascend a b k ha eq 96 288 288
    [19, 3169, 8929, 13249, 98641]
    (by decide) (by decide) (by decide) (by decide) (by decide) h
    (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
lemma stage180 (a b k : ℕ) (ha : a%2=1) (eq : k*(k+1)=10^a+10^b)
    (h : if b%2=0 then b%36=2*a%36 else a%36=1 ∧ b%36=1) :
    if b%2=0 then b%180=2*a%180 else a%180=1 ∧ b%180=1 :=
  ascend a b k ha eq 36 180 180
    [31, 41, 61, 181, 211, 241, 2161, 3541]
    (by decide) (by decide) (by decide) (by decide) (by decide) h
    (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
lemma stage252 (a b k : ℕ) (ha : a%2=1) (eq : k*(k+1)=10^a+10^b)
    (h : if b%2=0 then b%36=2*a%36 else a%36=1 ∧ b%36=1) :
    if b%2=0 then b%252=2*a%252 else a%252=1 ∧ b%252=1 :=
  ascend a b k ha eq 36 252 252
    [29, 43, 127, 239, 281, 1009, 1933, 2689, 10837, 23311, 45613, 226549]
    (by decide) (by decide) (by decide) (by decide) (by decide) h
    (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
lemma stage220 (a b k : ℕ) (ha : a%2=1) (eq : k*(k+1)=10^a+10^b)
    (h : if b%2=0 then b%20=2*a%20 else a%20=1 ∧ b%20=1) :
    if b%2=0 then b%220=2*a%220 else a%220=1 ∧ b%220=1 :=
  ascend a b k ha eq 20 220 220
    [23, 89, 331, 661, 1321, 4093, 5171, 8779, 18041, 21649, 62921, 148721]
    (by decide) (by decide) (by decide) (by decide) (by decide) h
    (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
lemma stage600 (a b k : ℕ) (ha : a%2=1) (eq : k*(k+1)=10^a+10^b)
    (h : if b%2=0 then b%120=2*a%120 else a%120=1 ∧ b%120=1) :
    if b%2=0 then b%600=2*a%600 else a%600=1 ∧ b%600=1 :=
  ascend a b k ha eq 120 600 600
    [151, 251, 401, 601, 1201, 1601, 4201, 5051, 21401, 32401]
    (by decide) (by decide) (by decide) (by decide) (by decide) h
    (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
lemma stage780 (a b k : ℕ) (ha : a%2=1) (eq : k*(k+1)=10^a+10^b)
    (h : if b%2=0 then b%60=2*a%60 else a%60=1 ∧ b%60=1) :
    if b%2=0 then b%780=2*a%780 else a%780=1 ∧ b%780=1 :=
  ascend a b k ha eq 60 780 780
    [53, 79, 131, 157, 521, 859, 1951, 3121, 6397, 15601, 19501]
    (by decide) (by decide) (by decide) (by decide) (by decide) h
    (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
lemma stage540 (a b k : ℕ) (ha : a%2=1) (eq : k*(k+1)=10^a+10^b)
    (h : if b%2=0 then b%180=2*a%180 else a%180=1 ∧ b%180=1) :
    if b%2=0 then b%540=2*a%540 else a%540=1 ∧ b%540=1 :=
  ascend a b k ha eq 180 1620 540
    [109, 163, 541, 757, 811, 1459, 1621, 6481, 8101, 9397, 19441, 21871, 27541, 61561, 119881]
    (by decide) (by decide) (by decide) (by decide) (by decide) h
    (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
lemma stage1140 (a b k : ℕ) (ha : a%2=1) (eq : k*(k+1)=10^a+10^b)
    (h : if b%2=0 then b%60=2*a%60 else a%60=1 ∧ b%60=1) :
    if b%2=0 then b%1140=2*a%1140 else a%1140=1 ∧ b%1140=1 :=
  ascend a b k ha eq 60 1140 1140
    [191, 229, 571, 761, 1901, 2281, 3041, 4789, 20521, 21319, 59281, 63841, 74861]
    (by decide) (by decide) (by decide) (by decide) (by decide) h
    (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
lemma stage3060 (a b k : ℕ) (ha : a%2=1) (eq : k*(k+1)=10^a+10^b)
    (h : if b%2=0 then b%180=2*a%180 else a%180=1 ∧ b%180=1) :
    if b%2=0 then b%3060=2*a%3060 else a%3060=1 ∧ b%3060=1 :=
  ascend a b k ha eq 180 3060 3060
    [103, 307, 409, 613, 1021, 1531, 3061, 4013, 6121, 8161, 9181, 18973, 26861, 54469, 87211]
    (by decide) (by decide) (by decide) (by decide) (by decide) h
    (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
lemma stage2760 (a b k : ℕ) (ha : a%2=1) (eq : k*(k+1)=10^a+10^b)
    (h : if b%2=0 then b%120=2*a%120 else a%120=1 ∧ b%120=1) :
    if b%2=0 then b%2760=2*a%2760 else a%2760=1 ∧ b%2760=1 :=
  ascend a b k ha eq 120 2760 2760
    [47, 139, 277, 461, 691, 829, 1289, 1381, 1657, 2393, 2531, 5521, 9661, 31051, 74521]
    (by decide) (by decide) (by decide) (by decide) (by decide) h
    (by norm_num) (by decide +kernel) (by decide +kernel)

theorem congruences (a b k : ℕ) (ha : a%2=1) (hb : b ≤ a) (eq : k*(k+1)=10^a+10^b) :
    if b%2=0 then b%160626866400=2*a%160626866400 else a%160626866400=1 ∧ b%160626866400=1 := by

  have h2 : if b%2=0 then b%2=2*a%2 else a%2=1 ∧ b%2=1 := by split <;> omega
  have h6 := stage6 a b k ha eq h2
  have h48 := stage48 a b k ha eq h6
  have h96 := stage96 a b k ha eq h48
  have h288 := stage288 a b k ha eq h96
  have h180 := stage180 a b k ha eq (weaken a b 288 36 (by decide) (by decide) h288)
  have h1440 := merge a b 288 180 1440 ha hb (by decide) (by decide) (by decide) h288 h180
  have h252 := stage252 a b k ha eq (weaken a b 1440 36 (by decide) (by decide) h1440)
  have h10080 := merge a b 1440 252 10080 ha hb (by decide) (by decide) (by decide) h1440 h252
  have h220 := stage220 a b k ha eq (weaken a b 10080 20 (by decide) (by decide) h10080)
  have h110880 := merge a b 10080 220 110880 ha hb (by decide) (by decide) (by decide) h10080 h220
  have h600 := stage600 a b k ha eq (weaken a b 110880 120 (by decide) (by decide) h110880)
  have h554400 := merge a b 110880 600 554400 ha hb (by decide) (by decide) (by decide) h110880 h600
  have h780 := stage780 a b k ha eq (weaken a b 554400 60 (by decide) (by decide) h554400)
  have h7207200 := merge a b 554400 780 7207200 ha hb (by decide) (by decide) (by decide) h554400 h780
  have h540 := stage540 a b k ha eq h180
  have h21621600 := merge a b 7207200 540 21621600 ha hb (by decide) (by decide) (by decide) h7207200 h540
  have h1140 := stage1140 a b k ha eq (weaken a b 21621600 60 (by decide) (by decide) h21621600)
  have h410810400 := merge a b 21621600 1140 410810400 ha hb (by decide) (by decide) (by decide) h21621600 h1140
  have h3060 := stage3060 a b k ha eq h180
  have h6983776800 := merge a b 410810400 3060 6983776800 ha hb (by decide) (by decide) (by decide) h410810400 h3060
  have h2760 := stage2760 a b k ha eq (weaken a b 6983776800 120 (by decide) (by decide) h6983776800)
  have h160626866400 := merge a b 6983776800 2760 160626866400 ha hb (by decide) (by decide) (by decide) h6983776800 h2760
  exact h160626866400


lemma ratio_bound (a b k : ℕ) (ha : 100 ≤ a) (hb : b ≤ a) (hk : 0 < k)
    (eq : k*(k+1)=10^a+10^b) : 25*b < 18*a := by
  have hf := five k a b hb eq
  have h₁ : 5^(2*b) ≤ 4*10^a := by
    rw [mul_comm, pow_mul]
    have := Nat.pow_le_pow_right (by decide : 0 < 10) hb
    nlinarith [Nat.pow_le_pow_left hf 2, Nat.pow_le_pow_left hk 2]
  have h₂ : 4^25 * (10^25)^a < (5^36)^a := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ha
    rw [pow_add, pow_add, ← mul_assoc]
    exact Nat.mul_lt_mul_of_lt_of_le (by decide) (Nat.pow_le_pow_left (by decide) n)
      (by positivity)
  have he := (Nat.pow_le_pow_left h₁ 25).trans_lt (by
    rw [mul_pow, ← pow_mul, mul_comm a, pow_mul]; exact h₂)
  rw [← pow_mul, ← pow_mul] at he
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 5)).mp he
  omega

lemma a_lower (a b k : ℕ) (hk : 375501 < 10*k+5) (ha : a%2=1) (hb : b ≤ a)
    (eq : k*(k+1)=10^a+10^b) :
    0 < b ∧ 80313433200 < a := by
  have hpos : 0 < b := by
    by_contra! h
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 1 ≤ a by omega)
    rw [hj, pow_add, pow_one, show b=0 by omega, pow_zero] at eq
    have hh : Even (k*(k+1)) := by
      exact Nat.even_mul.mpr (by simp only [Nat.even_iff]; omega)
    rw [Nat.even_iff, eq] at hh
    omega
  have hh : 1 < a := by
    by_contra! h
    rw [show a=1 by omega, show b=1 by omega, pow_one] at eq
    nlinarith
  have hu := congruences a b k ha hb eq
  split at hu <;> exact ⟨hpos,by omega⟩

/-- On the even-b branch, 2a-b is a positive multiple of M. Completing
    the square makes the remaining test one about complementary divisors
    of a decimal repunit times nine. -/
def H1 : Prop :=
  ∀ r t : ℕ, 0 < t → r%2=1 → 16*r < 9*(80313433200*t) →
    ∀ d e : ℕ, d*e+1 = 10^(160626866400*t) →
      d+e ≠ 2*10^(80313433200*t) + 4*10^r

/-- The odd-b branch only needs two powers in base 10^M. -/
def H2 : Prop :=
  ∀ u v : ℕ, u < v → 25*(1+160626866400*u) < 18*(1+160626866400*v) →
    ¬ IsSquare (1 + 40 * (10^(160626866400*u) + 10^(160626866400*v)) : ℕ)

theorem main : H1 → H2 → OMA.R_mo_461569_R1.H1 := by
  intro h₁ h₂ k a b hk hb hgap eq
  exfalso
  have ha : a%2=1 := by
    by_contra h
    have hx : a=2*(a/2) := by omega
    exact even_exclusion k (a/2) b (hgap _ hx) (by omega) (by rwa [← hx])
  have cc := congruences _ _ _ ha hb eq
  obtain ⟨hbp,ha'⟩ := a_lower _ _ _ hk ha hb eq
  have hbd := ratio_bound a b k (by omega) hb (by omega) eq
  split at cc
  · rename_i he
    have hd : 160626866400 ∣ 2*a-b :=
      (Nat.modEq_iff_dvd' (show b ≤ 2*a by omega)).mp cc
    obtain ⟨t,ht⟩ := hd
    let r := b / 2
    have hr : b=2*r := by unfold r; omega
    have had : a=80313433200*t+r := by omega
    let z := 10^(80313433200*t) + 2*10^r
    let y := 2*k+1
    have hi : z^2+1 = y^2+10^(160626866400*t) := by
      rw [hr, had, pow_add, mul_comm 2 r, pow_mul 10 r 2] at eq
      rw [show 160626866400*t=80313433200*t*2 by omega, pow_mul]
      unfold y z
      nlinarith
    have hz : y ≤ z := by
      have : 0 < 10^(160626866400*t) := by positivity
      by_contra! h
      nlinarith
    apply h₁ r t (by omega) (by omega) (by omega) (z-y) (z+y)
    · have h : (z-y)*(z+y)+y^2=z^2 := by
        have := Nat.sub_add_cancel hz
        nlinarith
      omega
    · unfold z at *
      omega
  · let u := b / 160626866400
    let v := a / 160626866400
    have hu : b=1+160626866400*u := by unfold u; omega
    have hv : a=1+160626866400*v := by unfold v; omega
    apply h₂ u v (by omega) (by omega)
    refine ⟨2*k+1, ?_⟩
    rw [hu, hv, pow_add, pow_add, pow_one] at eq
    nlinarith

end OMA.R_mo_461569_R1_H1_R1
