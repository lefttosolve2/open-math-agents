import OMAReductions.R_oeis_a328899_R2
import Mathlib

/-! Exact prime support at record candidates 660 and 840. Candidate factors
are from FactorDB and Granlund's tables. The modular powering code is reused
from the project's accepted OEIS A037057 disproof. Each primality proof
checks a Lucas certificate in the kernel. -/

namespace RepunitPrimes
open OMA.S_oeis_a328899
private def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    if e = 0 then acc
    else powModAux m fuel ((b * b) % m) (e / 2) (if e % 2 = 1 then (acc * b) % m else acc)

private def powMod (a e m : ℕ) : ℕ :=
  if m = 0 then 0 else powModAux m (e.log2 + 1) (a % m) e 1

private lemma powModAux_eq (m : ℕ) (hm : m ≠ 0) :
    ∀ fuel b e acc, e < 2 ^ fuel → acc < m →
      powModAux m fuel b e acc = (acc * b ^ e) % m
  | 0, b, e, acc, he, hacc => by
    have : e = 0 := by omega
    subst this; simp [powModAux, Nat.mod_eq_of_lt hacc]
  | fuel + 1, b, e, acc, he, hacc => by
    unfold powModAux
    have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    split_ifs with h0 h1
    · subst h0; simp [Nat.mod_eq_of_lt hacc]
    · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      rw [powModAux_eq m hm fuel _ _ _ hlt (Nat.mod_lt _ hmpos)]
      have heq : e = 2 * (e / 2) + 1 := by omega
      have hmod : (acc * b % m) * (b * b % m) ^ (e / 2) ≡ acc * b ^ e [MOD m] := by
        have h1' : acc * b % m ≡ acc * b [MOD m] := Nat.mod_modEq _ _
        have h2' : (b * b % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] := (Nat.mod_modEq _ _).pow _
        refine (h1'.mul h2').trans ?_
        conv_rhs => rw [heq, pow_add, pow_one, pow_mul, sq]
        rw [mul_assoc, mul_comm b ((b * b) ^ (e / 2)), ← mul_assoc]
      exact hmod
    · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      rw [powModAux_eq m hm fuel _ _ _ hlt hacc]
      have heq : e = 2 * (e / 2) := by omega
      have hmod : acc * (b * b % m) ^ (e / 2) ≡ acc * b ^ e [MOD m] := by
        have h2' : (b * b % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] := (Nat.mod_modEq _ _).pow _
        refine (Nat.ModEq.refl acc |>.mul h2').trans ?_
        conv_rhs => rw [heq, pow_mul, sq]
      exact hmod

private lemma powMod_eq (a e m : ℕ) (hm : 1 < m) : powMod a e m = a ^ e % m := by
  unfold powMod
  have hm0 : m ≠ 0 := by omega
  rw [if_neg hm0]
  have he : e < 2 ^ (e.log2 + 1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) e
  rw [powModAux_eq m hm0 _ _ _ _ he hm, one_mul]
  exact (Nat.mod_modEq a m).pow e

private theorem cast_test (p a n : ℕ) (hp : 1 < p) :
    (a : ZMod p)^n = 1 ↔ powMod a n p = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff', powMod_eq _ _ _ hp,
    Nat.mod_eq_of_lt hp]

private theorem prime_in_prod {q : ℕ} (hq : q.Prime) (xs : List ℕ)
    (hp : ∀ v ∈ xs, Nat.Prime v) (hd : q ∣ xs.prod) : q ∈ xs := by
  induction xs with
  | nil => simp_all [Nat.Prime.not_dvd_one hq]
  | cons x xs ih =>
    rcases hq.dvd_mul.mp (by simpa using hd) with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (hp x (by simp))).mp h))
    · exact List.mem_cons.mpr (Or.inr (ih (fun v hv => hp v (by simp [hv])) h))

private theorem certify (p g : ℕ) (fs : List ℕ) (hp : 1 < p) (hprod : fs.prod = p-1)
    (hps : ∀ q ∈ fs, Nat.Prime q) (hg : powMod g (p-1) p = 1)
    (ht : fs.all (fun q => powMod g ((p-1)/q) p != 1) = true) : Nat.Prime p := by
  apply lucas_primality p (g : ZMod p) ((cast_test p g _ hp).mpr hg)
  intro q hq hd he
  rw [← hprod] at hd
  have hm := prime_in_prod hq fs hps hd
  have hn := List.all_eq_true.mp ht q hm
  simp [(cast_test p g _ hp).mp he] at hn

private theorem cons_primes {p : ℕ} {fs : List ℕ} (hp : p.Prime)
    (hs : ∀ q ∈ fs, Nat.Prime q) : ∀ q ∈ p :: fs, Nat.Prime q := by
  simpa only [List.forall_mem_cons] using And.intro hp hs

private theorem nil_primes : ∀ q ∈ ([] : List ℕ), Nat.Prime q := by simp

private theorem exact_support (n : ℕ) (fs : List ℕ) (h : fs.prod = n)
    (hne : n ≠ 0) (hp : ∀ q ∈ fs, Nat.Prime q) : n.primeFactors = fs.toFinset := by
  ext q
  rw [List.mem_toFinset, Nat.mem_primeFactors]
  constructor
  · rintro ⟨hq,hd,_⟩
    exact prime_in_prod hq fs hp (h.symm ▸ hd)
  · intro hm
    exact ⟨hp q hm, h ▸ List.dvd_prod hm, hne⟩

private theorem p2 : Nat.Prime 2 := by norm_num

private theorem p3 : Nat.Prime 3 := by norm_num

private theorem p5 : Nat.Prime 5 := by norm_num

private theorem p7 : Nat.Prime 7 := by norm_num

private theorem p11 : Nat.Prime 11 := by norm_num

private theorem p13 : Nat.Prime 13 := by norm_num

private theorem p17 : Nat.Prime 17 := by norm_num

private theorem p19 : Nat.Prime 19 := by norm_num

private theorem p23 : Nat.Prime 23 := by norm_num

private theorem p29 : Nat.Prime 29 := by norm_num

private theorem p31 : Nat.Prime 31 := by norm_num

private theorem p37 : Nat.Prime 37 := by norm_num

private theorem p41 : Nat.Prime 41 := by norm_num

private theorem p43 : Nat.Prime 43 := by norm_num

private theorem p47 : Nat.Prime 47 := by norm_num

private theorem p53 : Nat.Prime 53 := by norm_num

private theorem p59 : Nat.Prime 59 := by norm_num

private theorem p61 : Nat.Prime 61 := by norm_num

private theorem p67 : Nat.Prime 67 := by norm_num

private theorem p71 : Nat.Prime 71 := by norm_num

private theorem p73 : Nat.Prime 73 := by norm_num

private theorem p79 : Nat.Prime 79 := by norm_num

private theorem p83 : Nat.Prime 83 := by norm_num

private theorem p89 : Nat.Prime 89 := by norm_num

private theorem p97 : Nat.Prime 97 := by norm_num

private theorem p101 : Nat.Prime 101 := by norm_num

private theorem p103 : Nat.Prime 103 := by norm_num

private theorem p107 : Nat.Prime 107 := by norm_num

private theorem p109 : Nat.Prime 109 := by norm_num

private theorem p113 : Nat.Prime 113 := by norm_num

private theorem p127 : Nat.Prime 127 := by norm_num

private theorem p131 : Nat.Prime 131 := by norm_num

private theorem p137 : Nat.Prime 137 := by norm_num

private theorem p139 : Nat.Prime 139 := by norm_num

private theorem p149 : Nat.Prime 149 := by norm_num

private theorem p151 : Nat.Prime 151 := by norm_num

private theorem p157 : Nat.Prime 157 := by norm_num

private theorem p163 : Nat.Prime 163 := by norm_num

private theorem p167 : Nat.Prime 167 := by norm_num

private theorem p179 : Nat.Prime 179 := by norm_num

private theorem p181 : Nat.Prime 181 := by norm_num

private theorem p193 : Nat.Prime 193 := by norm_num

private theorem p197 : Nat.Prime 197 := by norm_num

private theorem p199 : Nat.Prime 199 := by norm_num

private theorem p211 : Nat.Prime 211 := by norm_num

private theorem p223 : Nat.Prime 223 := by norm_num

private theorem p227 : Nat.Prime 227 := by norm_num

private theorem p233 : Nat.Prime 233 := by norm_num

private theorem p239 : Nat.Prime 239 := by norm_num

private theorem p241 : Nat.Prime 241 := by norm_num

private theorem p257 : Nat.Prime 257 := by norm_num

private theorem p271 : Nat.Prime 271 := by norm_num

private theorem p277 : Nat.Prime 277 := by norm_num

private theorem p281 : Nat.Prime 281 := by norm_num

private theorem p283 : Nat.Prime 283 := by norm_num

private theorem p293 : Nat.Prime 293 := by norm_num

private theorem p307 : Nat.Prime 307 := by norm_num

private theorem p313 : Nat.Prime 313 := by norm_num

private theorem p317 : Nat.Prime 317 := by norm_num

private theorem p331 : Nat.Prime 331 := by norm_num

private theorem p347 : Nat.Prime 347 := by norm_num

private theorem p349 : Nat.Prime 349 := by norm_num

private theorem p353 : Nat.Prime 353 := by norm_num

private theorem p383 : Nat.Prime 383 := by norm_num

private theorem p389 : Nat.Prime 389 := by norm_num

private theorem p397 : Nat.Prime 397 := by norm_num

private theorem p419 : Nat.Prime 419 := by norm_num

private theorem p421 : Nat.Prime 421 := by norm_num

private theorem p431 : Nat.Prime 431 := by norm_num

private theorem p433 : Nat.Prime 433 := by norm_num

private theorem p443 : Nat.Prime 443 := by norm_num

private theorem p467 : Nat.Prime 467 := by norm_num

private theorem p491 : Nat.Prime 491 := by norm_num

private theorem p503 : Nat.Prime 503 := by norm_num

private theorem p541 : Nat.Prime 541 := by norm_num

private theorem p547 : Nat.Prime 547 := by norm_num

private theorem p557 : Nat.Prime 557 := by norm_num

private theorem p569 : Nat.Prime 569 := by norm_num

private theorem p571 : Nat.Prime 571 := by norm_num

private theorem p577 : Nat.Prime 577 := by norm_num

private theorem p607 : Nat.Prime 607 := by norm_num

private theorem p617 : Nat.Prime 617 := by norm_num

private theorem p619 : Nat.Prime 619 := by norm_num

private theorem p653 : Nat.Prime 653 := by norm_num

private theorem p661 : Nat.Prime 661 := by norm_num

private theorem p709 : Nat.Prime 709 := by norm_num

private theorem p733 : Nat.Prime 733 := by norm_num

private theorem p823 : Nat.Prime 823 := by norm_num

private theorem p859 : Nat.Prime 859 := by norm_num

private theorem p907 : Nat.Prime 907 := by norm_num

private theorem p919 : Nat.Prime 919 := by norm_num

private theorem p941 : Nat.Prime 941 := by norm_num

private theorem p953 : Nat.Prime 953 := by norm_num

private theorem p1009 : Nat.Prime 1009 := by norm_num

private theorem p1019 : Nat.Prime 1019 := by norm_num

private theorem p1049 : Nat.Prime 1049 := by norm_num

private theorem p1109 : Nat.Prime 1109 := by norm_num

private theorem p1181 : Nat.Prime 1181 := by norm_num

private theorem p1201 : Nat.Prime 1201 := by norm_num

private theorem p1213 : Nat.Prime 1213 := by norm_num

private theorem p1249 : Nat.Prime 1249 := by norm_num

private theorem p1279 : Nat.Prime 1279 := by norm_num

private theorem p1291 : Nat.Prime 1291 := by norm_num

private theorem p1307 : Nat.Prime 1307 := by norm_num

private theorem p1321 : Nat.Prime 1321 := by norm_num

private theorem p1367 : Nat.Prime 1367 := by norm_num

private theorem p1409 : Nat.Prime 1409 := by norm_num

private theorem p1439 : Nat.Prime 1439 := by norm_num

private theorem p1499 : Nat.Prime 1499 := by norm_num

private theorem p1553 : Nat.Prime 1553 := by norm_num

private theorem p1567 : Nat.Prime 1567 := by norm_num

private theorem p1597 : Nat.Prime 1597 := by norm_num

private theorem p1619 : Nat.Prime 1619 := by norm_num

private theorem p1669 : Nat.Prime 1669 := by norm_num

private theorem p1873 : Nat.Prime 1873 := by norm_num

private theorem p1907 : Nat.Prime 1907 := by norm_num

private theorem p1933 : Nat.Prime 1933 := by norm_num

private theorem p1979 : Nat.Prime 1979 := by norm_num

private theorem p2003 : Nat.Prime 2003 := by norm_num

private theorem p2099 : Nat.Prime 2099 := by norm_num

private theorem p2111 : Nat.Prime 2111 := by norm_num

private theorem p2143 : Nat.Prime 2143 := by norm_num

private theorem p2161 : Nat.Prime 2161 := by norm_num

private theorem p2341 : Nat.Prime 2341 := by norm_num

private theorem p2383 : Nat.Prime 2383 := by norm_num

private theorem p2459 : Nat.Prime 2459 := by norm_num

private theorem p2689 : Nat.Prime 2689 := by norm_num

private theorem p2767 : Nat.Prime 2767 := by norm_num

private theorem p2791 : Nat.Prime 2791 := by norm_num

private theorem p2887 : Nat.Prime 2887 := by norm_num

private theorem p3041 : Nat.Prime 3041 := by norm_num

private theorem p3209 : Nat.Prime 3209 := by norm_num

private theorem p3253 : Nat.Prime 3253 := by norm_num

private theorem p3469 : Nat.Prime 3469 := by norm_num

private theorem p3541 : Nat.Prime 3541 := by norm_num

private theorem p3547 : Nat.Prime 3547 := by norm_num

private theorem p3733 : Nat.Prime 3733 := by norm_num

private theorem p3739 : Nat.Prime 3739 := by norm_num

private theorem p3779 : Nat.Prime 3779 := by norm_num

private theorem p3833 : Nat.Prime 3833 := by norm_num

private theorem p4093 : Nat.Prime 4093 := by norm_num

private theorem p4273 : Nat.Prime 4273 := by norm_num

private theorem p4339 : Nat.Prime 4339 := by norm_num

private theorem p4547 : Nat.Prime 4547 := by norm_num

private theorem p4649 : Nat.Prime 4649 := by norm_num

private theorem p4801 : Nat.Prime 4801 := by norm_num

private theorem p4933 : Nat.Prime 4933 := by norm_num

private theorem p5003 : Nat.Prime 5003 := by norm_num

private theorem p5167 : Nat.Prime 5167 := by norm_num

private theorem p5171 : Nat.Prime 5171 := by norm_num

private theorem p5407 : Nat.Prime 5407 := by norm_num

private theorem p5827 : Nat.Prime 5827 := by norm_num

private theorem p6737 : Nat.Prime 6737 := by norm_num

private theorem p6793 : Nat.Prime 6793 := by norm_num

private theorem p7247 : Nat.Prime 7247 := by norm_num

private theorem p7321 : Nat.Prime 7321 := by norm_num

private theorem p7457 : Nat.Prime 7457 := by norm_num

private theorem p7507 : Nat.Prime 7507 := by norm_num

private theorem p7517 : Nat.Prime 7517 := by norm_num

private theorem p7649 : Nat.Prime 7649 := by norm_num

private theorem p7669 : Nat.Prime 7669 := by norm_num

private theorem p7753 : Nat.Prime 7753 := by norm_num

private theorem p7841 : Nat.Prime 7841 := by norm_num

private theorem p8447 : Nat.Prime 8447 := by norm_num

private theorem p8563 : Nat.Prime 8563 := by norm_num

private theorem p8779 : Nat.Prime 8779 := by norm_num

private theorem p8923 : Nat.Prime 8923 := by norm_num

private theorem p9091 : Nat.Prime 9091 := by norm_num

private theorem p9293 : Nat.Prime 9293 := by norm_num

private theorem p9829 : Nat.Prime 9829 := by norm_num

private theorem p9901 : Nat.Prime 9901 := by norm_num

private theorem p9907 : Nat.Prime 9907 := by norm_num

set_option maxRecDepth 8000 in
private theorem p10061 : Nat.Prime 10061 := 
  certify 10061 3 [2,2,5,503] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p5 (cons_primes p503 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p10477 : Nat.Prime 10477 := 
  certify 10477 2 [2,2,3,3,3,97] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p3 (cons_primes p97 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p10891 : Nat.Prime 10891 := 
  certify 10891 2 [2,3,3,5,11,11] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p5 (cons_primes p11 (cons_primes p11 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p11549 : Nat.Prime 11549 := 
  certify 11549 2 [2,2,2887] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2887 nil_primes))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p11969 : Nat.Prime 11969 := 
  certify 11969 3 [2,2,2,2,2,2,11,17] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p11 (cons_primes p17 nil_primes)))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p12109 : Nat.Prime 12109 := 
  certify 12109 6 [2,2,3,1009] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p1009 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p13933 : Nat.Prime 13933 := 
  certify 13933 2 [2,2,3,3,3,3,43] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p3 (cons_primes p3 (cons_primes p43 nil_primes))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p13963 : Nat.Prime 13963 := 
  certify 13963 3 [2,3,13,179] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p13 (cons_primes p179 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p14197 : Nat.Prime 14197 := 
  certify 14197 11 [2,2,3,7,13,13] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p7 (cons_primes p13 (cons_primes p13 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p14593 : Nat.Prime 14593 := 
  certify 14593 5 [2,2,2,2,2,2,2,2,3,19] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p19 nil_primes)))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p14939 : Nat.Prime 14939 := 
  certify 14939 2 [2,7,11,97] (by decide) (by decide)
    (cons_primes p2 (cons_primes p7 (cons_primes p11 (cons_primes p97 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p15607 : Nat.Prime 15607 := 
  certify 15607 3 [2,3,3,3,17,17] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p3 (cons_primes p17 (cons_primes p17 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p15971 : Nat.Prime 15971 := 
  certify 15971 2 [2,5,1597] (by decide) (by decide)
    (cons_primes p2 (cons_primes p5 (cons_primes p1597 nil_primes))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p16007 : Nat.Prime 16007 := 
  certify 16007 5 [2,53,151] (by decide) (by decide)
    (cons_primes p2 (cons_primes p53 (cons_primes p151 nil_primes))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p16087 : Nat.Prime 16087 := 
  certify 16087 5 [2,3,7,383] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p7 (cons_primes p383 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p16747 : Nat.Prime 16747 := 
  certify 16747 2 [2,3,2791] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p2791 nil_primes))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p16811 : Nat.Prime 16811 := 
  certify 16811 7 [2,5,41,41] (by decide) (by decide)
    (cons_primes p2 (cons_primes p5 (cons_primes p41 (cons_primes p41 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p17093 : Nat.Prime 17093 := 
  certify 17093 2 [2,2,4273] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p4273 nil_primes))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p17321 : Nat.Prime 17321 := 
  certify 17321 3 [2,2,2,5,433] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p5 (cons_primes p433 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p17959 : Nat.Prime 17959 := 
  certify 17959 6 [2,3,41,73] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p41 (cons_primes p73 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p18041 : Nat.Prime 18041 := 
  certify 18041 3 [2,2,2,5,11,41] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p5 (cons_primes p11 (cons_primes p41 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p18307 : Nat.Prime 18307 := 
  certify 18307 11 [2,3,3,3,3,113] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p3 (cons_primes p3 (cons_primes p113 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p19489 : Nat.Prime 19489 := 
  certify 19489 19 [2,2,2,2,2,3,7,29] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p7 (cons_primes p29 nil_primes)))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p19963 : Nat.Prime 19963 := 
  certify 19963 2 [2,3,3,1109] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p1109 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p21649 : Nat.Prime 21649 := 
  certify 21649 14 [2,2,2,2,3,11,41] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p11 (cons_primes p41 nil_primes))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p22369 : Nat.Prime 22369 := 
  certify 22369 11 [2,2,2,2,2,3,233] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p233 nil_primes))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p24889 : Nat.Prime 24889 := 
  certify 24889 11 [2,2,2,3,17,61] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p17 (cons_primes p61 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p25057 : Nat.Prime 25057 := 
  certify 25057 5 [2,2,2,2,2,3,3,3,29] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p3 (cons_primes p29 nil_primes))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p26251 : Nat.Prime 26251 := 
  certify 26251 2 [2,3,5,5,5,5,7] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p5 (cons_primes p5 (cons_primes p5 (cons_primes p7 nil_primes))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p26699 : Nat.Prime 26699 := 
  certify 26699 2 [2,7,1907] (by decide) (by decide)
    (cons_primes p2 (cons_primes p7 (cons_primes p1907 nil_primes))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p26993 : Nat.Prime 26993 := 
  certify 26993 3 [2,2,2,2,7,241] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p7 (cons_primes p241 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p27697 : Nat.Prime 27697 := 
  certify 27697 5 [2,2,2,2,3,577] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p577 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p27961 : Nat.Prime 27961 := 
  certify 27961 13 [2,2,2,3,5,233] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p233 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p28591 : Nat.Prime 28591 := 
  certify 28591 3 [2,3,5,953] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p953 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p28807 : Nat.Prime 28807 := 
  certify 28807 11 [2,3,4801] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p4801 nil_primes))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p29879 : Nat.Prime 29879 := 
  certify 29879 11 [2,14939] (by decide) (by decide)
    (cons_primes p2 (cons_primes p14939 nil_primes)) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p30781 : Nat.Prime 30781 := 
  certify 30781 2 [2,2,3,3,3,3,5,19] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p3 (cons_primes p3 (cons_primes p5 (cons_primes p19 nil_primes)))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p31177 : Nat.Prime 31177 := 
  certify 31177 7 [2,2,2,3,3,433] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p433 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p31249 : Nat.Prime 31249 := 
  certify 31249 23 [2,2,2,2,3,3,7,31] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p7 (cons_primes p31 nil_primes)))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p31649 : Nat.Prime 31649 := 
  certify 31649 3 [2,2,2,2,2,23,43] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p23 (cons_primes p43 nil_primes))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p33629 : Nat.Prime 33629 := 
  certify 33629 2 [2,2,7,1201] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p7 (cons_primes p1201 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p37357 : Nat.Prime 37357 := 
  certify 37357 6 [2,2,3,11,283] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p11 (cons_primes p283 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p43391 : Nat.Prime 43391 := 
  certify 43391 17 [2,5,4339] (by decide) (by decide)
    (cons_primes p2 (cons_primes p5 (cons_primes p4339 nil_primes))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p45821 : Nat.Prime 45821 := 
  certify 45821 2 [2,2,5,29,79] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p5 (cons_primes p29 (cons_primes p79 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p49307 : Nat.Prime 49307 := 
  certify 49307 2 [2,89,277] (by decide) (by decide)
    (cons_primes p2 (cons_primes p89 (cons_primes p277 nil_primes))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p49529 : Nat.Prime 49529 := 
  certify 49529 3 [2,2,2,41,151] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p41 (cons_primes p151 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p51263 : Nat.Prime 51263 := 
  certify 51263 5 [2,19,19,71] (by decide) (by decide)
    (cons_primes p2 (cons_primes p19 (cons_primes p19 (cons_primes p71 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p55733 : Nat.Prime 55733 := 
  certify 55733 2 [2,2,13933] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p13933 nil_primes))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p59197 : Nat.Prime 59197 := 
  certify 59197 2 [2,2,3,4933] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p4933 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p61141 : Nat.Prime 61141 := 
  certify 61141 6 [2,2,3,5,1019] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p1019 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p62921 : Nat.Prime 62921 := 
  certify 62921 14 [2,2,2,5,11,11,13] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p5 (cons_primes p11 (cons_primes p11 (cons_primes p13 nil_primes))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p63299 : Nat.Prime 63299 := 
  certify 63299 2 [2,31649] (by decide) (by decide)
    (cons_primes p2 (cons_primes p31649 nil_primes)) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p71983 : Nat.Prime 71983 := 
  certify 71983 3 [2,3,3,3,31,43] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p3 (cons_primes p31 (cons_primes p43 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p81197 : Nat.Prime 81197 := 
  certify 81197 2 [2,2,53,383] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p53 (cons_primes p383 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p86729 : Nat.Prime 86729 := 
  certify 86729 3 [2,2,2,37,293] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p37 (cons_primes p293 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p89477 : Nat.Prime 89477 := 
  certify 89477 2 [2,2,22369] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p22369 nil_primes))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p92899 : Nat.Prime 92899 := 
  certify 92899 7 [2,3,3,13,397] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p13 (cons_primes p397 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p94873 : Nat.Prime 94873 := 
  certify 94873 5 [2,2,2,3,59,67] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p59 (cons_primes p67 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p100483 : Nat.Prime 100483 := 
  certify 100483 3 [2,3,16747] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p16747 nil_primes))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p106861 : Nat.Prime 106861 := 
  certify 106861 7 [2,2,3,5,13,137] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p13 (cons_primes p137 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p109387 : Nat.Prime 109387 := 
  certify 109387 2 [2,3,3,59,103] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p59 (cons_primes p103 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p111467 : Nat.Prime 111467 := 
  certify 111467 2 [2,55733] (by decide) (by decide)
    (cons_primes p2 (cons_primes p55733 nil_primes)) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p117563 : Nat.Prime 117563 := 
  certify 117563 2 [2,43,1367] (by decide) (by decide)
    (cons_primes p2 (cons_primes p43 (cons_primes p1367 nil_primes))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p120929 : Nat.Prime 120929 := 
  certify 120929 3 [2,2,2,2,2,3779] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3779 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p123551 : Nat.Prime 123551 := 
  certify 123551 7 [2,5,5,7,353] (by decide) (by decide)
    (cons_primes p2 (cons_primes p5 (cons_primes p5 (cons_primes p7 (cons_primes p353 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p130969 : Nat.Prime 130969 := 
  certify 130969 13 [2,2,2,3,3,17,107] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p17 (cons_primes p107 nil_primes))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p131779 : Nat.Prime 131779 := 
  certify 131779 2 [2,3,3,7321] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p7321 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p134401 : Nat.Prime 134401 := 
  certify 134401 19 [2,2,2,2,2,2,2,2,3,5,5,7] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p5 (cons_primes p7 nil_primes)))))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p148721 : Nat.Prime 148721 := 
  certify 148721 6 [2,2,2,2,5,11,13,13] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p5 (cons_primes p11 (cons_primes p13 (cons_primes p13 nil_primes)))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p166237 : Nat.Prime 166237 := 
  certify 166237 2 [2,2,3,7,1979] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p7 (cons_primes p1979 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p179591 : Nat.Prime 179591 := 
  certify 179591 11 [2,5,17959] (by decide) (by decide)
    (cons_primes p2 (cons_primes p5 (cons_primes p17959 nil_primes))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p226549 : Nat.Prime 226549 := 
  certify 226549 18 [2,2,3,3,7,29,31] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p7 (cons_primes p29 (cons_primes p31 nil_primes))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p238109 : Nat.Prime 238109 := 
  certify 238109 2 [2,2,13,19,241] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p13 (cons_primes p19 (cons_primes p241 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p248723 : Nat.Prime 248723 := 
  certify 248723 2 [2,23,5407] (by decide) (by decide)
    (cons_primes p2 (cons_primes p23 (cons_primes p5407 nil_primes))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p260893 : Nat.Prime 260893 := 
  certify 260893 2 [2,2,3,3,7247] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p7247 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p265091 : Nat.Prime 265091 := 
  certify 265091 6 [2,5,7,7,541] (by decide) (by decide)
    (cons_primes p2 (cons_primes p5 (cons_primes p7 (cons_primes p7 (cons_primes p541 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p287933 : Nat.Prime 287933 := 
  certify 287933 2 [2,2,71983] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p71983 nil_primes))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p290663 : Nat.Prime 290663 := 
  certify 290663 5 [2,19,7649] (by decide) (by decide)
    (cons_primes p2 (cons_primes p19 (cons_primes p7649 nil_primes))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p296729 : Nat.Prime 296729 := 
  certify 296729 3 [2,2,2,29,1279] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p29 (cons_primes p1279 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p299681 : Nat.Prime 299681 := 
  certify 299681 3 [2,2,2,2,2,5,1873] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p5 (cons_primes p1873 nil_primes))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p317491 : Nat.Prime 317491 := 
  certify 317491 3 [2,3,5,19,557] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p19 (cons_primes p557 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p333737 : Nat.Prime 333737 := 
  certify 333737 3 [2,2,2,13,3209] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p13 (cons_primes p3209 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p338707 : Nat.Prime 338707 := 
  certify 338707 3 [2,3,3,31,607] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p31 (cons_primes p607 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p359731 : Nat.Prime 359731 := 
  certify 359731 2 [2,3,3,5,7,571] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p5 (cons_primes p7 (cons_primes p571 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p412849 : Nat.Prime 412849 := 
  certify 412849 14 [2,2,2,2,3,3,47,61] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p47 (cons_primes p61 nil_primes)))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p425911 : Nat.Prime 425911 := 
  certify 425911 6 [2,3,5,14197] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p14197 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p458593 : Nat.Prime 458593 := 
  certify 458593 10 [2,2,2,2,2,3,17,281] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p17 (cons_primes p281 nil_primes)))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p459691 : Nat.Prime 459691 := 
  certify 459691 3 [2,3,5,7,11,199] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p7 (cons_primes p11 (cons_primes p199 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p471241 : Nat.Prime 471241 := 
  certify 471241 19 [2,2,2,3,3,5,7,11,17] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p5 (cons_primes p7 (cons_primes p11 (cons_primes p17 nil_primes))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p476219 : Nat.Prime 476219 := 
  certify 476219 2 [2,238109] (by decide) (by decide)
    (cons_primes p2 (cons_primes p238109 nil_primes)) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p487183 : Nat.Prime 487183 := 
  certify 487183 3 [2,3,81197] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p81197 nil_primes))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p513239 : Nat.Prime 513239 := 
  certify 513239 11 [2,11,41,569] (by decide) (by decide)
    (cons_primes p2 (cons_primes p11 (cons_primes p41 (cons_primes p569 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p520313 : Nat.Prime 520313 := 
  certify 520313 3 [2,2,2,13,5003] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p13 (cons_primes p5003 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p539351 : Nat.Prime 539351 := 
  certify 539351 13 [2,5,5,7,23,67] (by decide) (by decide)
    (cons_primes p2 (cons_primes p5 (cons_primes p5 (cons_primes p7 (cons_primes p23 (cons_primes p67 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p546239 : Nat.Prime 546239 := 
  certify 546239 7 [2,7,11,3547] (by decide) (by decide)
    (cons_primes p2 (cons_primes p7 (cons_primes p11 (cons_primes p3547 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p558469 : Nat.Prime 558469 := 
  certify 558469 2 [2,2,3,3,3,5171] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p3 (cons_primes p5171 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p575867 : Nat.Prime 575867 := 
  certify 575867 2 [2,287933] (by decide) (by decide)
    (cons_primes p2 (cons_primes p287933 nil_primes)) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p597581 : Nat.Prime 597581 := 
  certify 597581 2 [2,2,5,29879] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p5 (cons_primes p29879 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p604729 : Nat.Prime 604729 := 
  certify 604729 7 [2,2,2,3,3,37,227] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p37 (cons_primes p227 nil_primes))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p606899 : Nat.Prime 606899 := 
  certify 606899 6 [2,19,15971] (by decide) (by decide)
    (cons_primes p2 (cons_primes p19 (cons_primes p15971 nil_primes))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p655121 : Nat.Prime 655121 := 
  certify 655121 3 [2,2,2,2,5,19,431] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p5 (cons_primes p19 (cons_primes p431 nil_primes))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p704309 : Nat.Prime 704309 := 
  certify 704309 2 [2,2,11,16007] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p11 (cons_primes p16007 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p746671 : Nat.Prime 746671 := 
  certify 746671 3 [2,3,5,24889] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p24889 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p788023 : Nat.Prime 788023 := 
  certify 788023 3 [2,3,3,3,14593] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p3 (cons_primes p14593 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p800549 : Nat.Prime 800549 := 
  certify 800549 2 [2,2,7,28591] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p7 (cons_primes p28591 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p851761 : Nat.Prime 851761 := 
  certify 851761 29 [2,2,2,2,3,3,5,7,13,13] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p5 (cons_primes p7 (cons_primes p13 (cons_primes p13 nil_primes)))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p909091 : Nat.Prime 909091 := 
  certify 909091 7 [2,3,3,3,5,7,13,37] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p3 (cons_primes p5 (cons_primes p7 (cons_primes p13 (cons_primes p37 nil_primes)))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p949391 : Nat.Prime 949391 := 
  certify 949391 7 [2,5,13,67,109] (by decide) (by decide)
    (cons_primes p2 (cons_primes p5 (cons_primes p13 (cons_primes p67 (cons_primes p109 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p952439 : Nat.Prime 952439 := 
  certify 952439 11 [2,476219] (by decide) (by decide)
    (cons_primes p2 (cons_primes p476219 nil_primes)) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p1050041 : Nat.Prime 1050041 := 
  certify 1050041 3 [2,2,2,5,26251] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p5 (cons_primes p26251 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p1092479 : Nat.Prime 1092479 := 
  certify 1092479 11 [2,546239] (by decide) (by decide)
    (cons_primes p2 (cons_primes p546239 nil_primes)) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p1236727 : Nat.Prime 1236727 := 
  certify 1236727 3 [2,3,3,127,541] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p127 (cons_primes p541 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p1261177 : Nat.Prime 1261177 := 
  certify 1261177 10 [2,2,2,3,7,7507] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p7 (cons_primes p7507 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p1329457 : Nat.Prime 1329457 := 
  certify 1329457 7 [2,2,2,2,3,27697] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p27697 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p1389769 : Nat.Prime 1389769 := 
  certify 1389769 7 [2,2,2,3,79,733] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p79 (cons_primes p733 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p1676321 : Nat.Prime 1676321 := 
  certify 1676321 3 [2,2,2,2,2,5,10477] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p5 (cons_primes p10477 nil_primes))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p1926611 : Nat.Prime 1926611 := 
  certify 1926611 6 [2,5,7,17,1619] (by decide) (by decide)
    (cons_primes p2 (cons_primes p5 (cons_primes p7 (cons_primes p17 (cons_primes p1619 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p2308529 : Nat.Prime 2308529 := 
  certify 2308529 3 [2,2,2,2,157,919] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p157 (cons_primes p919 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p2326403 : Nat.Prime 2326403 := 
  certify 2326403 2 [2,13,89477] (by decide) (by decide)
    (cons_primes p2 (cons_primes p13 (cons_primes p89477 nil_primes))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p2369453 : Nat.Prime 2369453 := 
  certify 2369453 2 [2,2,19,31177] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p19 (cons_primes p31177 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p2411593 : Nat.Prime 2411593 := 
  certify 2411593 10 [2,2,2,3,100483] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p100483 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p2448389 : Nat.Prime 2448389 := 
  certify 2448389 2 [2,2,53,11549] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p53 (cons_primes p11549 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p2672003 : Nat.Prime 2672003 := 
  certify 2672003 2 [2,23,29,2003] (by decide) (by decide)
    (cons_primes p2 (cons_primes p23 (cons_primes p29 (cons_primes p2003 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p2859673 : Nat.Prime 2859673 := 
  certify 2859673 13 [2,2,2,3,17,43,163] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p17 (cons_primes p43 (cons_primes p163 nil_primes))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p2906161 : Nat.Prime 2906161 := 
  certify 2906161 7 [2,2,2,2,3,5,12109] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p12109 nil_primes))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p2992267 : Nat.Prime 2992267 := 
  certify 2992267 2 [2,3,3,166237] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p166237 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p3196639 : Nat.Prime 3196639 := 
  certify 3196639 6 [2,3,3,3,59197] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p3 (cons_primes p59197 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p3341501 : Nat.Prime 3341501 := 
  certify 3341501 2 [2,2,5,5,5,41,163] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p5 (cons_primes p5 (cons_primes p5 (cons_primes p41 (cons_primes p163 nil_primes))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p3471301 : Nat.Prime 3471301 := 
  certify 3471301 6 [2,2,3,3,5,5,7,19,29] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p5 (cons_primes p5 (cons_primes p7 (cons_primes p19 (cons_primes p29 nil_primes))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p3730619 : Nat.Prime 3730619 := 
  certify 3730619 6 [2,29,131,491] (by decide) (by decide)
    (cons_primes p2 (cons_primes p29 (cons_primes p131 (cons_primes p491 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p3845263 : Nat.Prime 3845263 := 
  certify 3845263 3 [2,3,37,17321] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p37 (cons_primes p17321 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p3905191 : Nat.Prime 3905191 := 
  certify 3905191 3 [2,3,3,5,43391] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p5 (cons_primes p43391 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p4147571 : Nat.Prime 4147571 := 
  certify 4147571 2 [2,5,7,193,307] (by decide) (by decide)
    (cons_primes p2 (cons_primes p5 (cons_primes p7 (cons_primes p193 (cons_primes p307 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p4188901 : Nat.Prime 4188901 := 
  certify 4188901 2 [2,2,3,5,5,13963] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p5 (cons_primes p13963 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p5110933 : Nat.Prime 5110933 := 
  certify 5110933 5 [2,2,3,425911] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p425911 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p5570801 : Nat.Prime 5570801 := 
  certify 5570801 3 [2,2,2,2,5,5,19,733] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p5 (cons_primes p5 (cons_primes p19 (cons_primes p733 nil_primes)))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p5599679 : Nat.Prime 5599679 := 
  certify 5599679 13 [2,7,61,79,83] (by decide) (by decide)
    (cons_primes p2 (cons_primes p7 (cons_primes p61 (cons_primes p79 (cons_primes p83 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p5788589 : Nat.Prime 5788589 := 
  certify 5788589 2 [2,2,13,13,8563] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p13 (cons_primes p13 (cons_primes p8563 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p5882353 : Nat.Prime 5882353 := 
  certify 5882353 15 [2,2,2,2,3,7,7,41,61] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p7 (cons_primes p7 (cons_primes p41 (cons_primes p61 nil_primes))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p6357101 : Nat.Prime 6357101 := 
  certify 6357101 2 [2,2,5,5,151,421] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p5 (cons_primes p5 (cons_primes p151 (cons_primes p421 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p10838689 : Nat.Prime 10838689 := 
  certify 10838689 29 [2,2,2,2,2,3,7,127,127] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p7 (cons_primes p127 (cons_primes p127 nil_primes))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p10905173 : Nat.Prime 10905173 := 
  certify 10905173 2 [2,2,101,26993] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p101 (cons_primes p26993 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p11133823 : Nat.Prime 11133823 := 
  certify 11133823 3 [2,3,7,265091] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p7 (cons_primes p265091 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p11835503 : Nat.Prime 11835503 := 
  certify 11835503 5 [2,7,17,223,223] (by decide) (by decide)
    (cons_primes p2 (cons_primes p7 (cons_primes p17 (cons_primes p223 (cons_primes p223 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p11958029 : Nat.Prime 11958029 := 
  certify 11958029 2 [2,2,919,3253] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p919 (cons_primes p3253 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p12733429 : Nat.Prime 12733429 := 
  certify 12733429 2 [2,2,3,47,107,211] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p47 (cons_primes p107 (cons_primes p211 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p13489841 : Nat.Prime 13489841 := 
  certify 13489841 11 [2,2,2,2,5,7,13,17,109] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p5 (cons_primes p7 (cons_primes p13 (cons_primes p17 (cons_primes p109 nil_primes))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p17247781 : Nat.Prime 17247781 := 
  certify 17247781 6 [2,2,3,3,5,11,31,281] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p5 (cons_primes p11 (cons_primes p31 (cons_primes p281 nil_primes)))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p20517313 : Nat.Prime 20517313 := 
  certify 20517313 5 [2,2,2,2,2,2,3,106861] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p106861 nil_primes)))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p23071579 : Nat.Prime 23071579 := 
  certify 23071579 2 [2,3,3845263] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p3845263 nil_primes))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p24419779 : Nat.Prime 24419779 := 
  certify 24419779 3 [2,3,37,317,347] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p37 (cons_primes p317 (cons_primes p347 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p26186357 : Nat.Prime 26186357 := 
  certify 26186357 2 [2,2,7,181,5167] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p7 (cons_primes p181 (cons_primes p5167 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p26792783 : Nat.Prime 26792783 := 
  certify 26792783 5 [2,17,788023] (by decide) (by decide)
    (cons_primes p2 (cons_primes p17 (cons_primes p788023 nil_primes))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p32486761 : Nat.Prime 32486761 := 
  certify 32486761 7 [2,2,2,3,3,5,31,41,71] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p5 (cons_primes p31 (cons_primes p41 (cons_primes p71 nil_primes))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p35500141 : Nat.Prime 35500141 := 
  certify 35500141 2 [2,2,3,3,3,5,13,13,389] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p3 (cons_primes p5 (cons_primes p13 (cons_primes p13 (cons_primes p389 nil_primes))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p37879999 : Nat.Prime 37879999 := 
  certify 37879999 3 [2,3,13,13,37357] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p13 (cons_primes p13 (cons_primes p37357 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p39526741 : Nat.Prime 39526741 := 
  certify 39526741 6 [2,2,3,3,5,11,19963] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p5 (cons_primes p11 (cons_primes p19963 nil_primes))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p39776281 : Nat.Prime 39776281 := 
  certify 39776281 7 [2,2,2,3,5,109,3041] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p109 (cons_primes p3041 nil_primes))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p44797433 : Nat.Prime 44797433 := 
  certify 44797433 3 [2,2,2,5599679] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p5599679 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p50945771 : Nat.Prime 50945771 := 
  certify 50945771 2 [2,5,17,299681] (by decide) (by decide)
    (cons_primes p2 (cons_primes p5 (cons_primes p17 (cons_primes p299681 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p79165873 : Nat.Prime 79165873 := 
  certify 79165873 5 [2,2,2,2,3,3,17,73,443] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p17 (cons_primes p73 (cons_primes p443 nil_primes))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p83251631 : Nat.Prime 83251631 := 
  certify 83251631 11 [2,5,7,11,11,9829] (by decide) (by decide)
    (cons_primes p2 (cons_primes p5 (cons_primes p7 (cons_primes p11 (cons_primes p11 (cons_primes p9829 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p99990001 : Nat.Prime 99990001 := 
  certify 99990001 13 [2,2,2,2,3,3,5,5,5,5,11,101] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p5 (cons_primes p5 (cons_primes p5 (cons_primes p5 (cons_primes p11 (cons_primes p101 nil_primes)))))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p121499449 : Nat.Prime 121499449 := 
  certify 121499449 23 [2,2,2,3,7,73,9907] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p7 (cons_primes p73 (cons_primes p9907 nil_primes))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p133600151 : Nat.Prime 133600151 := 
  certify 133600151 11 [2,5,5,2672003] (by decide) (by decide)
    (cons_primes p2 (cons_primes p5 (cons_primes p5 (cons_primes p2672003 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p142026037 : Nat.Prime 142026037 := 
  certify 142026037 2 [2,2,3,11835503] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p11835503 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p149828537 : Nat.Prime 149828537 := 
  certify 149828537 3 [2,2,2,11,13,130969] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p11 (cons_primes p13 (cons_primes p130969 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p185264483 : Nat.Prime 185264483 := 
  certify 185264483 2 [2,13,139,51263] (by decide) (by decide)
    (cons_primes p2 (cons_primes p13 (cons_primes p139 (cons_primes p51263 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p215601229 : Nat.Prime 215601229 := 
  certify 215601229 2 [2,2,3,3,709,8447] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p709 (cons_primes p8447 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p222695849 : Nat.Prime 222695849 := 
  certify 222695849 3 [2,2,2,3733,7457] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3733 (cons_primes p7457 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p238657687 : Nat.Prime 238657687 := 
  certify 238657687 3 [2,3,39776281] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p39776281 nil_primes))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p244766167 : Nat.Prime 244766167 := 
  certify 244766167 3 [2,3,347,117563] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p347 (cons_primes p117563 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p245689621 : Nat.Prime 245689621 := 
  certify 245689621 2 [2,2,3,5,11,37,10061] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p11 (cons_primes p37 (cons_primes p10061 nil_primes))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p272805733 : Nat.Prime 272805733 := 
  certify 272805733 2 [2,2,3,3,3,3,17,49529] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p3 (cons_primes p3 (cons_primes p17 (cons_primes p49529 nil_primes)))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p287847523 : Nat.Prime 287847523 := 
  certify 287847523 5 [2,3,3,349,45821] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p349 (cons_primes p45821 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p501140147 : Nat.Prime 501140147 := 
  certify 501140147 2 [2,13,23,43,19489] (by decide) (by decide)
    (cons_primes p2 (cons_primes p13 (cons_primes p23 (cons_primes p43 (cons_primes p19489 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p556734911 : Nat.Prime 556734911 := 
  certify 556734911 23 [2,5,107,520313] (by decide) (by decide)
    (cons_primes p2 (cons_primes p5 (cons_primes p107 (cons_primes p520313 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p575794801 : Nat.Prime 575794801 := 
  certify 575794801 19 [2,2,2,2,3,3,5,5,7,73,313] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p5 (cons_primes p5 (cons_primes p7 (cons_primes p73 (cons_primes p313 nil_primes))))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p599144041 : Nat.Prime 599144041 := 
  certify 599144041 7 [2,2,2,3,3,3,3,5,11,16811] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p3 (cons_primes p3 (cons_primes p5 (cons_primes p11 (cons_primes p16811 nil_primes)))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p600315857 : Nat.Prime 600315857 := 
  certify 600315857 3 [2,2,2,2,7,7,7,109387] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p7 (cons_primes p7 (cons_primes p7 (cons_primes p109387 nil_primes)))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p654310381 : Nat.Prime 654310381 := 
  certify 654310381 2 [2,2,3,5,10905173] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p10905173 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p906241927 : Nat.Prime 906241927 := 
  certify 906241927 3 [2,3,1249,120929] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p1249 (cons_primes p120929 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p1052788969 : Nat.Prime 1052788969 := 
  certify 1052788969 23 [2,2,2,3,3,3,7,11,63299] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p3 (cons_primes p7 (cons_primes p11 (cons_primes p63299 nil_primes))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p1056689261 : Nat.Prime 1056689261 := 
  certify 1056689261 17 [2,2,5,11,281,17093] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p5 (cons_primes p11 (cons_primes p281 (cons_primes p17093 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p1082745841 : Nat.Prime 1082745841 := 
  certify 1082745841 13 [2,2,2,2,3,5,11,107,3833] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p11 (cons_primes p107 (cons_primes p3833 nil_primes))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p1121407321 : Nat.Prime 1121407321 := 
  certify 1121407321 7 [2,2,2,3,5,11,23,43,859] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p11 (cons_primes p23 (cons_primes p43 (cons_primes p859 nil_primes))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p1384194841 : Nat.Prime 1384194841 := 
  certify 1384194841 11 [2,2,2,3,5,7,19,86729] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p7 (cons_primes p19 (cons_primes p86729 nil_primes)))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p3426229039 : Nat.Prime 3426229039 := 
  certify 3426229039 6 [2,3,241,2369453] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p241 (cons_primes p2369453 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p3946008139 : Nat.Prime 3946008139 := 
  certify 3946008139 2 [2,3,61,73,113,1307] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p61 (cons_primes p73 (cons_primes p113 (cons_primes p1307 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p4124507971 : Nat.Prime 4124507971 := 
  certify 4124507971 2 [2,3,5,11,43,290663] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p11 (cons_primes p43 (cons_primes p290663 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p5419170769 : Nat.Prime 5419170769 := 
  certify 5419170769 7 [2,2,2,2,3,11,59,73,2383] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p11 (cons_primes p59 (cons_primes p73 (cons_primes p2383 nil_primes))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p5964848081 : Nat.Prime 5964848081 := 
  certify 5964848081 6 [2,2,2,2,5,59,163,7753] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p5 (cons_primes p59 (cons_primes p163 (cons_primes p7753 nil_primes)))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p5986984933 : Nat.Prime 5986984933 := 
  certify 5986984933 2 [2,2,3,3,491,338707] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p491 (cons_primes p338707 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p10432548197 : Nat.Prime 10432548197 := 
  certify 10432548197 2 [2,2,7,19,23,53,16087] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p7 (cons_primes p19 (cons_primes p23 (cons_primes p53 (cons_primes p16087 nil_primes))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p11189053009 : Nat.Prime 11189053009 := 
  certify 11189053009 11 [2,2,2,2,3,3,7,443,25057] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p7 (cons_primes p443 (cons_primes p25057 nil_primes))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p16952581117 : Nat.Prime 16952581117 := 
  certify 16952581117 6 [2,2,3,3,37,137,92899] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p37 (cons_primes p137 (cons_primes p92899 nil_primes))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p20163494891 : Nat.Prime 20163494891 := 
  certify 20163494891 2 [2,5,7,11,26186357] (by decide) (by decide)
    (cons_primes p2 (cons_primes p5 (cons_primes p7 (cons_primes p11 (cons_primes p26186357 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p25385949143 : Nat.Prime 25385949143 := 
  certify 25385949143 5 [2,17,197,1619,2341] (by decide) (by decide)
    (cons_primes p2 (cons_primes p17 (cons_primes p197 (cons_primes p1619 (cons_primes p2341 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p28165825547 : Nat.Prime 28165825547 := 
  certify 28165825547 2 [2,151,167,558469] (by decide) (by decide)
    (cons_primes p2 (cons_primes p151 (cons_primes p167 (cons_primes p558469 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p29970369241 : Nat.Prime 29970369241 := 
  certify 29970369241 11 [2,2,2,3,5,7,59,604729] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p7 (cons_primes p59 (cons_primes p604729 nil_primes)))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p30703738801 : Nat.Prime 30703738801 := 
  certify 30703738801 19 [2,2,2,2,3,5,5,7,1321,2767] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p5 (cons_primes p7 (cons_primes p1321 (cons_primes p2767 nil_primes)))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p42681134161 : Nat.Prime 42681134161 := 
  certify 42681134161 22 [2,2,2,2,3,3,5,7,271,31249] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p5 (cons_primes p7 (cons_primes p271 (cons_primes p31249 nil_primes)))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p47879202347 : Nat.Prime 47879202347 := 
  certify 47879202347 2 [2,43,556734911] (by decide) (by decide)
    (cons_primes p2 (cons_primes p43 (cons_primes p556734911 nil_primes))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p53566430329 : Nat.Prime 53566430329 := 
  certify 53566430329 35 [2,2,2,3,3,3,227,1092479] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p3 (cons_primes p227 (cons_primes p1092479 nil_primes)))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p60368344121 : Nat.Prime 60368344121 := 
  certify 60368344121 3 [2,2,2,5,7,215601229] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p5 (cons_primes p7 (cons_primes p215601229 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p153899397859 : Nat.Prime 153899397859 := 
  certify 153899397859 2 [2,3,397,2099,30781] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p397 (cons_primes p2099 (cons_primes p30781 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p183411838171 : Nat.Prime 183411838171 := 
  certify 183411838171 2 [2,3,3,5,11,185264483] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p5 (cons_primes p11 (cons_primes p185264483 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p190265502043 : Nat.Prime 190265502043 := 
  certify 190265502043 2 [2,3,3,3,7,11,37,1236727] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p3 (cons_primes p7 (cons_primes p11 (cons_primes p37 (cons_primes p1236727 nil_primes)))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p205822159007 : Nat.Prime 205822159007 := 
  certify 205822159007 5 [2,23,167,26792783] (by decide) (by decide)
    (cons_primes p2 (cons_primes p23 (cons_primes p167 (cons_primes p26792783 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p315372190597 : Nat.Prime 315372190597 := 
  certify 315372190597 2 [2,2,3,29,906241927] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p29 (cons_primes p906241927 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p408311635937 : Nat.Prime 408311635937 := 
  certify 408311635937 3 [2,2,2,2,2,29,29,61,248723] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p29 (cons_primes p29 (cons_primes p61 (cons_primes p248723 nil_primes))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p424451728681 : Nat.Prime 424451728681 := 
  certify 424451728681 13 [2,2,2,3,5,7,149,907,3739] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p7 (cons_primes p149 (cons_primes p907 (cons_primes p3739 nil_primes))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p625437743071 : Nat.Prime 625437743071 := 
  certify 625437743071 11 [2,3,5,7,2143,1389769] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p7 (cons_primes p2143 (cons_primes p1389769 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p810233027011 : Nat.Prime 810233027011 := 
  certify 810233027011 3 [2,3,3,3,5,11,272805733] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p3 (cons_primes p5 (cons_primes p11 (cons_primes p272805733 nil_primes))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p974405036887 : Nat.Prime 974405036887 := 
  certify 974405036887 3 [2,3,661,245689621] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p661 (cons_primes p245689621 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p988915631437 : Nat.Prime 988915631437 := 
  certify 988915631437 5 [2,2,3,3,3,3,3,1553,655121] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p3 (cons_primes p3 (cons_primes p3 (cons_primes p1553 (cons_primes p655121 nil_primes))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p1577461435967 : Nat.Prime 1577461435967 := 
  certify 1577461435967 5 [2,13,10891,5570801] (by decide) (by decide)
    (cons_primes p2 (cons_primes p13 (cons_primes p10891 (cons_primes p5570801 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p1767145276621 : Nat.Prime 1767145276621 := 
  certify 1767145276621 6 [2,2,3,3,3,5,257,12733429] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p3 (cons_primes p5 (cons_primes p257 (cons_primes p12733429 nil_primes)))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p5707965061291 : Nat.Prime 5707965061291 := 
  certify 5707965061291 17 [2,3,5,190265502043] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p190265502043 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p6963635942771 : Nat.Prime 6963635942771 := 
  certify 6963635942771 2 [2,5,13,53566430329] (by decide) (by decide)
    (cons_primes p2 (cons_primes p5 (cons_primes p13 (cons_primes p53566430329 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p13350691154467 : Nat.Prime 13350691154467 := 
  certify 13350691154467 2 [2,3,3,3,3,3,347,79165873] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p3 (cons_primes p3 (cons_primes p3 (cons_primes p347 (cons_primes p79165873 nil_primes)))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p17641564632247 : Nat.Prime 17641564632247 := 
  certify 17641564632247 5 [2,3,199,7669,1926611] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p199 (cons_primes p7669 (cons_primes p1926611 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p18516980928601 : Nat.Prime 18516980928601 := 
  certify 18516980928601 31 [2,2,2,3,3,5,5,7,11,133600151] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p5 (cons_primes p5 (cons_primes p7 (cons_primes p11 (cons_primes p133600151 nil_primes)))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p23201825377597 : Nat.Prime 23201825377597 := 
  certify 23201825377597 7 [2,2,3,19,89,467,2448389] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p19 (cons_primes p89 (cons_primes p467 (cons_primes p2448389 nil_primes))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p23391218758511 : Nat.Prime 23391218758511 := 
  certify 23391218758511 13 [2,5,59,79,79,347,18307] (by decide) (by decide)
    (cons_primes p2 (cons_primes p5 (cons_primes p59 (cons_primes p79 (cons_primes p79 (cons_primes p347 (cons_primes p18307 nil_primes))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p76609449775087 : Nat.Prime 76609449775087 := 
  certify 76609449775087 6 [2,3,41,383,1669,487183] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p41 (cons_primes p383 (cons_primes p1669 (cons_primes p487183 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p277627225872587 : Nat.Prime 277627225872587 := 
  certify 277627225872587 2 [2,23,949391,6357101] (by decide) (by decide)
    (cons_primes p2 (cons_primes p23 (cons_primes p949391 (cons_primes p6357101 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p363839284394951 : Nat.Prime 363839284394951 := 
  certify 363839284394951 7 [2,5,5,7,13,2111,37879999] (by decide) (by decide)
    (cons_primes p2 (cons_primes p5 (cons_primes p5 (cons_primes p7 (cons_primes p13 (cons_primes p2111 (cons_primes p37879999 nil_primes))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p459638726866343 : Nat.Prime 459638726866343 := 
  certify 459638726866343 5 [2,458593,501140147] (by decide) (by decide)
    (cons_primes p2 (cons_primes p458593 (cons_primes p501140147 nil_primes))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p507868012934701 : Nat.Prime 507868012934701 := 
  certify 507868012934701 7 [2,2,3,5,5,11,153899397859] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p5 (cons_primes p11 (cons_primes p153899397859 nil_primes))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p789390798020221 : Nat.Prime 789390798020221 := 
  certify 789390798020221 7 [2,2,3,5,11,26699,44797433] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p11 (cons_primes p26699 (cons_primes p44797433 nil_primes))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p1198040533840103 : Nat.Prime 1198040533840103 := 
  certify 1198040533840103 5 [2,113,1499,5827,606899] (by decide) (by decide)
    (cons_primes p2 (cons_primes p113 (cons_primes p1499 (cons_primes p5827 (cons_primes p606899 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p1661378260814161 : Nat.Prime 1661378260814161 := 
  certify 1661378260814161 17 [2,2,2,2,3,5,7,988915631437] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p7 (cons_primes p988915631437 nil_primes)))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p2361000305507449 : Nat.Prime 2361000305507449 := 
  certify 2361000305507449 13 [2,2,2,3,11,23,11969,32486761] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p11 (cons_primes p23 (cons_primes p11969 (cons_primes p32486761 nil_primes)))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p9000931379651641 : Nat.Prime 9000931379651641 := 
  certify 9000931379651641 14 [2,2,2,3,3,5,11,13,61141,2859673] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p5 (cons_primes p11 (cons_primes p13 (cons_primes p61141 (cons_primes p2859673 nil_primes)))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p9041622791926391 : Nat.Prime 9041622791926391 := 
  certify 9041622791926391 7 [2,5,1181,575867,1329457] (by decide) (by decide)
    (cons_primes p2 (cons_primes p5 (cons_primes p1181 (cons_primes p575867 (cons_primes p1329457 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p18083245583852783 : Nat.Prime 18083245583852783 := 
  certify 18083245583852783 5 [2,9041622791926391] (by decide) (by decide)
    (cons_primes p2 (cons_primes p9041622791926391 nil_primes)) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p29466318229548191 : Nat.Prime 29466318229548191 := 
  certify 29466318229548191 29 [2,5,127,23201825377597] (by decide) (by decide)
    (cons_primes p2 (cons_primes p5 (cons_primes p127 (cons_primes p23201825377597 nil_primes)))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p43284751220413471 : Nat.Prime 43284751220413471 := 
  certify 43284751220413471 3 [2,3,5,17,597581,142026037] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p17 (cons_primes p597581 (cons_primes p142026037 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p64198718911522907 : Nat.Prime 64198718911522907 := 
  certify 64198718911522907 2 [2,419,76609449775087] (by decide) (by decide)
    (cons_primes p2 (cons_primes p419 (cons_primes p76609449775087 nil_primes))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p102598800232111471 : Nat.Prime 102598800232111471 := 
  certify 102598800232111471 3 [2,3,3,5,7,3196639,50945771] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p5 (cons_primes p7 (cons_primes p3196639 (cons_primes p50945771 nil_primes))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p265212793249617641 : Nat.Prime 265212793249617641 := 
  certify 265212793249617641 6 [2,2,2,5,7,33629,28165825547] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p5 (cons_primes p7 (cons_primes p33629 (cons_primes p28165825547 nil_primes))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p404268786754791533 : Nat.Prime 404268786754791533 := 
  certify 404268786754791533 2 [2,2,7,2411593,5986984933] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p7 (cons_primes p2411593 (cons_primes p5986984933 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p454297330754947453 : Nat.Prime 454297330754947453 := 
  certify 454297330754947453 2 [2,2,3,1279,49307,600315857] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p1279 (cons_primes p49307 (cons_primes p600315857 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p603812429055411913 : Nat.Prime 603812429055411913 := 
  certify 603812429055411913 5 [2,2,2,3,3,7,1198040533840103] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p7 (cons_primes p1198040533840103 nil_primes))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p808537573509583067 : Nat.Prime 808537573509583067 := 
  certify 808537573509583067 2 [2,404268786754791533] (by decide) (by decide)
    (cons_primes p2 (cons_primes p404268786754791533 nil_primes)) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p1344628210313298373 : Nat.Prime 1344628210313298373 := 
  certify 1344628210313298373 2 [2,2,3,7,11,109,13350691154467] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p7 (cons_primes p11 (cons_primes p109 (cons_primes p13350691154467 nil_primes))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p4458192223320340849 : Nat.Prime 4458192223320340849 := 
  certify 4458192223320340849 17 [2,2,2,2,3,3,7,260893,16952581117] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p7 (cons_primes p260893 (cons_primes p16952581117 nil_primes))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p9339373750053032813 : Nat.Prime 9339373750053032813 := 
  certify 9339373750053032813 2 [2,2,7,7,37,73,17641564632247] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p7 (cons_primes p7 (cons_primes p37 (cons_primes p73 (cons_primes p17641564632247 nil_primes))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p18501244163823605953 : Nat.Prime 18501244163823605953 := 
  certify 18501244163823605953 5 [2,2,2,2,2,2,3,24419779,3946008139] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p24419779 (cons_primes p3946008139 nil_primes))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p127522001020150503761 : Nat.Prime 127522001020150503761 := 
  certify 127522001020150503761 3 [2,2,2,2,5,7,53,617,6963635942771] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p5 (cons_primes p7 (cons_primes p53 (cons_primes p617 (cons_primes p6963635942771 nil_primes))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p148029423400750506553 : Nat.Prime 148029423400750506553 := 
  certify 148029423400750506553 15 [2,2,2,3,3,3,7,41,53,941,47879202347] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p3 (cons_primes p7 (cons_primes p41 (cons_primes p53 (cons_primes p941 (cons_primes p47879202347 nil_primes))))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p185012441638236059531 : Nat.Prime 185012441638236059531 := 
  certify 185012441638236059531 2 [2,5,18501244163823605953] (by decide) (by decide)
    (cons_primes p2 (cons_primes p5 (cons_primes p18501244163823605953 nil_primes))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p554935198817071735459 : Nat.Prime 554935198817071735459 := 
  certify 554935198817071735459 2 [2,3,4547,15607,333737,3905191] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p4547 (cons_primes p15607 (cons_primes p333737 (cons_primes p3905191 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p848654483879497562821 : Nat.Prime 848654483879497562821 := 
  certify 848654483879497562821 6 [2,2,3,3,5,7,29,1213,539351,35500141] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p5 (cons_primes p7 (cons_primes p29 (cons_primes p1213 (cons_primes p539351 (cons_primes p35500141 nil_primes)))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p1039792426486615352867 : Nat.Prime 1039792426486615352867 := 
  certify 1039792426486615352867 2 [2,7,443,94873,1767145276621] (by decide) (by decide)
    (cons_primes p2 (cons_primes p7 (cons_primes p443 (cons_primes p94873 (cons_primes p1767145276621 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p17981300399776199983877 : Nat.Prime 17981300399776199983877 := 
  certify 17981300399776199983877 2 [2,2,19,19,257,7517,1261177,5110933] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p19 (cons_primes p19 (cons_primes p257 (cons_primes p7517 (cons_primes p1261177 (cons_primes p5110933 nil_primes)))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p18276168846821336356291 : Nat.Prime 18276168846821336356291 := 
  certify 18276168846821336356291 2 [2,3,5,7,7,11,2459,459638726866343] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p7 (cons_primes p7 (cons_primes p11 (cons_primes p2459 (cons_primes p459638726866343 nil_primes)))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p61490436770349168040793 : Nat.Prime 61490436770349168040793 := 
  certify 61490436770349168040793 3 [2,2,2,823,9339373750053032813] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p823 (cons_primes p9339373750053032813 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p123890181030534232928479 : Nat.Prime 123890181030534232928479 := 
  certify 123890181030534232928479 3 [2,3,1567,2308529,5707965061291] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p1567 (cons_primes p2308529 (cons_primes p5707965061291 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p318727841165674579776721 : Nat.Prime 318727841165674579776721 := 
  certify 318727841165674579776721 28 [2,2,2,2,3,5,11,17,131,149,363839284394951] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p11 (cons_primes p17 (cons_primes p131 (cons_primes p149 (cons_primes p363839284394951 nil_primes))))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p860866114784888352571103 : Nat.Prime 860866114784888352571103 := 
  certify 860866114784888352571103 5 [2,7,61490436770349168040793] (by decide) (by decide)
    (cons_primes p2 (cons_primes p7 (cons_primes p61490436770349168040793 nil_primes))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p1300635692678058358830121 : Nat.Prime 1300635692678058358830121 := 
  certify 1300635692678058358830121 31 [2,2,2,3,3,3,5,11,3730619,131779,222695849] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p3 (cons_primes p5 (cons_primes p11 (cons_primes p3730619 (cons_primes p131779 (cons_primes p222695849 nil_primes))))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p6143203800519931376420641 : Nat.Prime 6143203800519931376420641 := 
  certify 6143203800519931376420641 34 [2,2,2,2,2,3,5,11,1439,808537573509583067] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p11 (cons_primes p1439 (cons_primes p808537573509583067 nil_primes)))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p19835636682880495867311241 : Nat.Prime 19835636682880495867311241 := 
  certify 19835636682880495867311241 7 [2,2,2,3,5,11,2992267,20517313,244766167] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p11 (cons_primes p2992267 (cons_primes p20517313 (cons_primes p244766167 nil_primes))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p40179571467862951248023209 : Nat.Prime 40179571467862951248023209 := 
  certify 40179571467862951248023209 11 [2,2,2,3,547,6737,454297330754947453] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p547 (cons_primes p6737 (cons_primes p454297330754947453 nil_primes))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p57802050308786191965409441 : Nat.Prime 57802050308786191965409441 := 
  certify 57802050308786191965409441 33 [2,2,2,2,2,3,5,7,31,554935198817071735459] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p7 (cons_primes p31 (cons_primes p554935198817071735459 nil_primes)))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p62065493609107587160915267 : Nat.Prime 62065493609107587160915267 := 
  certify 62065493609107587160915267 2 [2,3,181,3469,704309,23391218758511] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p181 (cons_primes p3469 (cons_primes p704309 (cons_primes p23391218758511 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p139790941013628227711346421 : Nat.Prime 139790941013628227711346421 := 
  certify 139790941013628227711346421 6 [2,2,3,5,7,11,9293,3341501,974405036887] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p7 (cons_primes p11 (cons_primes p9293 (cons_primes p3341501 (cons_primes p974405036887 nil_primes))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p1395900370916327245555441901 : Nat.Prime 1395900370916327245555441901 := 
  certify 1395900370916327245555441901 2 [2,2,5,5,11,19,19,19,185012441638236059531] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p5 (cons_primes p5 (cons_primes p11 (cons_primes p19 (cons_primes p19 (cons_primes p19 (cons_primes p185012441638236059531 nil_primes))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p8096223330345412121876102651 : Nat.Prime 8096223330345412121876102651 := 
  certify 8096223330345412121876102651 2 [2,5,5,1307,123890181030534232928479] (by decide) (by decide)
    (cons_primes p2 (cons_primes p5 (cons_primes p5 (cons_primes p1307 (cons_primes p123890181030534232928479 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p67501680066009758096678991121 : Nat.Prime 67501680066009758096678991121 := 
  certify 67501680066009758096678991121 33 [2,2,2,2,3,5,7,40179571467862951248023209] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p7 (cons_primes p40179571467862951248023209 nil_primes)))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p186817135763413837354354953671 : Nat.Prime 186817135763413837354354953671 := 
  certify 186817135763413837354354953671 7 [2,5,7,43,62065493609107587160915267] (by decide) (by decide)
    (cons_primes p2 (cons_primes p5 (cons_primes p7 (cons_primes p43 (cons_primes p62065493609107587160915267 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p5978148344429242795339358517473 : Nat.Prime 5978148344429242795339358517473 := 
  certify 5978148344429242795339358517473 3 [2,2,2,2,2,186817135763413837354354953671] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p186817135763413837354354953671 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p36380545029953205956377406702261 : Nat.Prime 36380545029953205956377406702261 := 
  certify 36380545029953205956377406702261 2 [2,2,5,7,11,111467,412849,149828537,3426229039] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p5 (cons_primes p7 (cons_primes p11 (cons_primes p111467 (cons_primes p412849 (cons_primes p149828537 (cons_primes p3426229039 nil_primes))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p100009999999899989999000000010001 : Nat.Prime 100009999999899989999000000010001 := 
  certify 100009999999899989999000000010001 23 [2,2,2,2,3,3,5,5,5,5,11,17,73,101,137,1050041,952439,5882353] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p5 (cons_primes p5 (cons_primes p5 (cons_primes p5 (cons_primes p11 (cons_primes p17 (cons_primes p73 (cons_primes p101 (cons_primes p137 (cons_primes p1050041 (cons_primes p952439 (cons_primes p5882353 nil_primes)))))))))))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p138267770127916457629034873443951 : Nat.Prime 138267770127916457629034873443951 := 
  certify 138267770127916457629034873443951 6 [2,3,5,5,11,800549,5788589,18083245583852783] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p5 (cons_primes p11 (cons_primes p800549 (cons_primes p5788589 (cons_primes p18083245583852783 nil_primes)))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p788800512642263085235897701931201 : Nat.Prime 788800512642263085235897701931201 := 
  certify 788800512642263085235897701931201 13 [2,2,2,2,2,2,3,5,5,317491,11958029,43284751220413471] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p5 (cons_primes p317491 (cons_primes p11958029 (cons_primes p43284751220413471 nil_primes)))))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p12573272907559818117031149894949981 : Nat.Prime 12573272907559818117031149894949981 := 
  certify 12573272907559818117031149894949981 6 [2,2,3,5,11,13,181,8096223330345412121876102651] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p11 (cons_primes p13 (cons_primes p181 (cons_primes p8096223330345412121876102651 nil_primes)))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p282448028612066894256984424869264385801 : Nat.Prime 282448028612066894256984424869264385801 := 
  certify 282448028612066894256984424869264385801 11 [2,2,2,3,5,5,7,41,1577461435967,1039792426486615352867] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p5 (cons_primes p7 (cons_primes p41 (cons_primes p1577461435967 (cons_primes p1039792426486615352867 nil_primes)))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p81090046817672902899738765448699224348721 : Nat.Prime 81090046817672902899738765448699224348721 := 
  certify 81090046817672902899738765448699224348721 29 [2,2,2,2,3,5,11,13,67,653,1291,2326403,17981300399776199983877] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p11 (cons_primes p13 (cons_primes p67 (cons_primes p653 (cons_primes p1291 (cons_primes p2326403 (cons_primes p17981300399776199983877 nil_primes))))))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p1703548913892494075097664562023844278044121 : Nat.Prime 1703548913892494075097664562023844278044121 := 
  certify 1703548913892494075097664562023844278044121 13 [2,2,2,3,5,11,29,179591,287847523,860866114784888352571103] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p11 (cons_primes p29 (cons_primes p179591 (cons_primes p287847523 (cons_primes p860866114784888352571103 nil_primes)))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p1112314101311286003379752617807870409611285281 : Nat.Prime 1112314101311286003379752617807870409611285281 := 
  certify 1112314101311286003379752617807870409611285281 17 [2,2,2,2,2,3,3,5,11,1409,296729,746671,810233027011,277627225872587] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p5 (cons_primes p11 (cons_primes p1409 (cons_primes p296729 (cons_primes p746671 (cons_primes p810233027011 (cons_primes p277627225872587 nil_primes)))))))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p46330426743766687260500254536833697211967631649003 : Nat.Prime 46330426743766687260500254536833697211967631649003 := 
  certify 46330426743766687260500254536833697211967631649003 2 [2,3,7,6793,8923,23071579,788800512642263085235897701931201] (by decide) (by decide)
    (cons_primes p2 (cons_primes p3 (cons_primes p7 (cons_primes p6793 (cons_primes p8923 (cons_primes p23071579 (cons_primes p788800512642263085235897701931201 nil_primes))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p662097871685136712211074519859348946008069343693571523 : Nat.Prime 662097871685136712211074519859348946008069343693571523 := 
  certify 662097871685136712211074519859348946008069343693571523 2 [2,13,10432548197,408311635937,5978148344429242795339358517473] (by decide) (by decide)
    (cons_primes p2 (cons_primes p13 (cons_primes p10432548197 (cons_primes p408311635937 (cons_primes p5978148344429242795339358517473 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p12277773462769951655163554483110321671979833741194935269131 : Nat.Prime 12277773462769951655163554483110321671979833741194935269131 := 
  certify 12277773462769951655163554483110321671979833741194935269131 2 [2,5,7,97,359731,11133823,238657687,29466318229548191,64198718911522907] (by decide) (by decide)
    (cons_primes p2 (cons_primes p5 (cons_primes p7 (cons_primes p97 (cons_primes p359731 (cons_primes p11133823 (cons_primes p238657687 (cons_primes p29466318229548191 (cons_primes p64198718911522907 nil_primes))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p538743539058988127387014776847326424929085704376996527014807747741 : Nat.Prime 538743539058988127387014776847326424929085704376996527014807747741 := 
  certify 538743539058988127387014776847326424929085704376996527014807747741 10 [2,2,5,37,619,25385949143,46330426743766687260500254536833697211967631649003] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p5 (cons_primes p37 (cons_primes p619 (cons_primes p25385949143 (cons_primes p46330426743766687260500254536833697211967631649003 nil_primes))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p1146780383632163283649175272843774050715065531735480891145232027761 : Nat.Prime 1146780383632163283649175272843774050715065531735480891145232027761 := 
  certify 1146780383632163283649175272843774050715065531735480891145232027761 13 [2,2,2,2,3,5,7,53,1049,12277773462769951655163554483110321671979833741194935269131] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p7 (cons_primes p53 (cons_primes p1049 (cons_primes p12277773462769951655163554483110321671979833741194935269131 nil_primes)))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p2732495106972651463470014407457701619883722751129410209972115254352389740221 : Nat.Prime 2732495106972651463470014407457701619883722751129410209972115254352389740221 := 
  certify 2732495106972651463470014407457701619883722751129410209972115254352389740221 2 [2,2,5,315372190597,654310381,662097871685136712211074519859348946008069343693571523] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p5 (cons_primes p315372190597 (cons_primes p654310381 (cons_primes p662097871685136712211074519859348946008069343693571523 nil_primes)))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p3104790034085403146212109151165213164648439543271557701577198876374342117489237 : Nat.Prime 3104790034085403146212109151165213164648439543271557701577198876374342117489237 := 
  certify 3104790034085403146212109151165213164648439543271557701577198876374342117489237 2 [2,2,7,205822159007,538743539058988127387014776847326424929085704376996527014807747741] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p7 (cons_primes p205822159007 (cons_primes p538743539058988127387014776847326424929085704376996527014807747741 nil_primes))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p10033722032803576173861892904184680348213029942147194291017607213981975126091513 : Nat.Prime 10033722032803576173861892904184680348213029942147194291017607213981975126091513 := 
  certify 10033722032803576173861892904184680348213029942147194291017607213981975126091513 5 [2,2,2,3,3,3,17,2732495106972651463470014407457701619883722751129410209972115254352389740221] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p3 (cons_primes p17 (cons_primes p2732495106972651463470014407457701619883722751129410209972115254352389740221 nil_primes)))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p166913512232431273140362987966641859731500109846278942036790211593884632236221381121 : Nat.Prime 166913512232431273140362987966641859731500109846278942036790211593884632236221381121 := 
  certify 166913512232431273140362987966641859731500109846278942036790211593884632236221381121 13 [2,2,2,2,2,2,2,2,2,3,5,7,3104790034085403146212109151165213164648439543271557701577198876374342117489237] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p5 (cons_primes p7 (cons_primes p3104790034085403146212109151165213164648439543271557701577198876374342117489237 nil_primes))))))))))))) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem p1174155661036370531158387153086358732085761158354280249987966107746175275693416345665039841 : Nat.Prime 1174155661036370531158387153086358732085761158354280249987966107746175275693416345665039841 := 
  certify 1174155661036370531158387153086358732085761158354280249987966107746175275693416345665039841 51 [2,2,2,2,2,3,3,5,7,13,31,28807,10033722032803576173861892904184680348213029942147194291017607213981975126091513] (by decide) (by decide)
    (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p2 (cons_primes p3 (cons_primes p3 (cons_primes p5 (cons_primes p7 (cons_primes p13 (cons_primes p31 (cons_primes p28807 (cons_primes p10033722032803576173861892904184680348213029942147194291017607213981975126091513 nil_primes))))))))))))) (by decide) (by decide)

private def factors660 : List ℕ := [3,7,11,11,13,23,31,37,41,61,67,89,101,211,241,271,331,661,1321,2161,3541,4093,5171,8779,9091,9901,18041,21649,27961,62921,148721,471241,513239,2906161,4188901,17247781,39526741,83251631,599144041,1052788969,1056689261,1082745841,1121407321,4124507971,5419170769,20163494891,183411838171,18516980928601,507868012934701,789390798020221,2361000305507449,9000931379651641,1344628210313298373,318727841165674579776721,1300635692678058358830121,6143203800519931376420641,19835636682880495867311241,1395900370916327245555441901,36380545029953205956377406702261,138267770127916457629034873443951,12573272907559818117031149894949981,81090046817672902899738765448699224348721,1703548913892494075097664562023844278044121,1112314101311286003379752617807870409611285281]

set_option maxRecDepth 8000 in
private theorem score660 : (repunit 660).primeFactors.card = 63 := by
  rw [exact_support (repunit 660) factors660 (by decide +kernel) (by decide +kernel) (cons_primes p3 (cons_primes p7 (cons_primes p11 (cons_primes p11 (cons_primes p13 (cons_primes p23 (cons_primes p31 (cons_primes p37 (cons_primes p41 (cons_primes p61 (cons_primes p67 (cons_primes p89 (cons_primes p101 (cons_primes p211 (cons_primes p241 (cons_primes p271 (cons_primes p331 (cons_primes p661 (cons_primes p1321 (cons_primes p2161 (cons_primes p3541 (cons_primes p4093 (cons_primes p5171 (cons_primes p8779 (cons_primes p9091 (cons_primes p9901 (cons_primes p18041 (cons_primes p21649 (cons_primes p27961 (cons_primes p62921 (cons_primes p148721 (cons_primes p471241 (cons_primes p513239 (cons_primes p2906161 (cons_primes p4188901 (cons_primes p17247781 (cons_primes p39526741 (cons_primes p83251631 (cons_primes p599144041 (cons_primes p1052788969 (cons_primes p1056689261 (cons_primes p1082745841 (cons_primes p1121407321 (cons_primes p4124507971 (cons_primes p5419170769 (cons_primes p20163494891 (cons_primes p183411838171 (cons_primes p18516980928601 (cons_primes p507868012934701 (cons_primes p789390798020221 (cons_primes p2361000305507449 (cons_primes p9000931379651641 (cons_primes p1344628210313298373 (cons_primes p318727841165674579776721 (cons_primes p1300635692678058358830121 (cons_primes p6143203800519931376420641 (cons_primes p19835636682880495867311241 (cons_primes p1395900370916327245555441901 (cons_primes p36380545029953205956377406702261 (cons_primes p138267770127916457629034873443951 (cons_primes p12573272907559818117031149894949981 (cons_primes p81090046817672902899738765448699224348721 (cons_primes p1703548913892494075097664562023844278044121 (cons_primes p1112314101311286003379752617807870409611285281 nil_primes))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))]
  decide +kernel

private def factors840 : List ℕ := [3,7,7,11,13,29,31,37,41,43,61,71,73,101,127,137,211,239,241,271,281,421,1933,2161,2689,3541,4649,7841,9091,9901,27961,123551,134401,226549,459691,851761,909091,1676321,2906161,3471301,4147571,4188901,10838689,13489841,39526741,99990001,121499449,575794801,1384194841,5964848081,11189053009,29970369241,30703738801,42681134161,60368344121,424451728681,625437743071,1661378260814161,102598800232111471,265212793249617641,603812429055411913,4458192223320340849,127522001020150503761,148029423400750506553,848654483879497562821,18276168846821336356291,57802050308786191965409441,139790941013628227711346421,67501680066009758096678991121,100009999999899989999000000010001,282448028612066894256984424869264385801,1146780383632163283649175272843774050715065531735480891145232027761,166913512232431273140362987966641859731500109846278942036790211593884632236221381121,1174155661036370531158387153086358732085761158354280249987966107746175275693416345665039841]

set_option maxRecDepth 8000 in
private theorem score840 : (repunit 840).primeFactors.card = 73 := by
  rw [exact_support (repunit 840) factors840 (by decide +kernel) (by decide +kernel) (cons_primes p3 (cons_primes p7 (cons_primes p7 (cons_primes p11 (cons_primes p13 (cons_primes p29 (cons_primes p31 (cons_primes p37 (cons_primes p41 (cons_primes p43 (cons_primes p61 (cons_primes p71 (cons_primes p73 (cons_primes p101 (cons_primes p127 (cons_primes p137 (cons_primes p211 (cons_primes p239 (cons_primes p241 (cons_primes p271 (cons_primes p281 (cons_primes p421 (cons_primes p1933 (cons_primes p2161 (cons_primes p2689 (cons_primes p3541 (cons_primes p4649 (cons_primes p7841 (cons_primes p9091 (cons_primes p9901 (cons_primes p27961 (cons_primes p123551 (cons_primes p134401 (cons_primes p226549 (cons_primes p459691 (cons_primes p851761 (cons_primes p909091 (cons_primes p1676321 (cons_primes p2906161 (cons_primes p3471301 (cons_primes p4147571 (cons_primes p4188901 (cons_primes p10838689 (cons_primes p13489841 (cons_primes p39526741 (cons_primes p99990001 (cons_primes p121499449 (cons_primes p575794801 (cons_primes p1384194841 (cons_primes p5964848081 (cons_primes p11189053009 (cons_primes p29970369241 (cons_primes p30703738801 (cons_primes p42681134161 (cons_primes p60368344121 (cons_primes p424451728681 (cons_primes p625437743071 (cons_primes p1661378260814161 (cons_primes p102598800232111471 (cons_primes p265212793249617641 (cons_primes p603812429055411913 (cons_primes p4458192223320340849 (cons_primes p127522001020150503761 (cons_primes p148029423400750506553 (cons_primes p848654483879497562821 (cons_primes p18276168846821336356291 (cons_primes p57802050308786191965409441 (cons_primes p139790941013628227711346421 (cons_primes p67501680066009758096678991121 (cons_primes p100009999999899989999000000010001 (cons_primes p282448028612066894256984424869264385801 (cons_primes p1146780383632163283649175272843774050715065531735480891145232027761 (cons_primes p166913512232431273140362987966641859731500109846278942036790211593884632236221381121 (cons_primes p1174155661036370531158387153086358732085761158354280249987966107746175275693416345665039841 nil_primes))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))]
  decide +kernel

end RepunitPrimes

theorem OMA.solution : OMA.R_oeis_a328899_R2.H4 := ⟨RepunitPrimes.score660, RepunitPrimes.score840⟩
