import OMAReductions.R_oeis_a123375_R1
import Mathlib.NumberTheory.LucasPrimality

/-! Certificates for consecutive semiprimes. The endpoints have two prime
factors. Every number strictly between them is prime or has at least three
factors greater than one. Lucas certificates verify the larger primes. -/

namespace SemiGap

open OMA.S_oeis_a123375

private def powR (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | k+1, e =>
    if e = 0 then 1 % m else
      let v := powR m (a*a % m) k (e/2)
      if e%2 = 0 then v else v*a % m

private theorem powR_cast (m k a e : ℕ) (bound : e < 2^k) :
    (powR m a k e : ZMod m) = (a : ZMod m)^e := by
  induction k generalizing a e with
  | zero =>
    have he : e = 0 := by simpa using bound
    subst e
    simp [powR, ZMod.natCast_mod]
  | succ k ih =>
    have half : e/2 < 2^k := by rw [pow_succ] at bound; omega
    by_cases he : e = 0
    · subst e
      simp [powR, ZMod.natCast_mod]
    · have step : (powR m (a*a%m) k (e/2) : ZMod m) = (a : ZMod m)^(2*(e/2)) := by
        simpa only [ZMod.natCast_mod, Nat.cast_mul, pow_mul, pow_two] using ih (a*a%m) (e/2) half
      rw [powR, if_neg he]
      dsimp only
      by_cases parity : e%2 = 0
      · rw [if_pos parity, step, show 2*(e/2)=e by omega]
      · rw [if_neg parity, ZMod.natCast_mod, Nat.cast_mul, step, ← pow_succ,
            show 2*(e/2)+1=e by omega]

private def Known : List ℕ → Prop
  | [] => True
  | p::xs => p.Prime ∧ Known xs

private theorem factor_mem {q : ℕ} (hq : q.Prime) : ∀ (xs : List ℕ),
    Known xs → q ∣ xs.prod → q ∈ xs
  | [], _, h => False.elim (hq.not_dvd_one h)
  | a::xs, hs, h => by
    rcases hq.dvd_mul.mp h with left | right
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hs.1).mp left))
    · exact List.mem_cons_of_mem a (factor_mem hq xs hs.2 right)

private abbrev Valid (p a : ℕ) (fs : List ℕ) : Prop :=
  p < 2^48 ∧ fs.prod = p-1 ∧ powR p a 48 (p-1) = 1 ∧
    fs.all (fun q => decide (powR p a 48 ((p-1)/q) % p ≠ 1 % p)) = true

private theorem cert (p a : ℕ) (fs : List ℕ) (known : Known fs) (h : Valid p a fs) : p.Prime := by
  obtain ⟨size, prod, full, tests⟩ := h
  have small : p-1 < 2^48 := by omega
  apply lucas_primality p (a : ZMod p)
  · rw [← powR_cast p 48 a (p-1) small, full, Nat.cast_one]
  · intro q hq hd eqn
    have mem := factor_mem hq fs known (prod ▸ hd)
    have test := List.all_eq_true.mp tests q mem
    have neq := of_decide_eq_true test
    have bound := lt_of_le_of_lt (Nat.div_le_self (p-1) q) small
    rw [← powR_cast p 48 a ((p-1)/q) bound] at eqn
    exact neq ((ZMod.natCast_eq_natCast_iff' _ 1 p).mp (eqn.trans Nat.cast_one.symm))

private theorem primeOnly {p : ℕ} (hp : p.Prime) : ¬ IsSemiprime p := by
  rintro ⟨a,b,ha,hb,rfl⟩
  exact Nat.not_prime_mul ha.ne_one hb.ne_one hp

private theorem triple (a b c : ℕ) : ¬ IsSemiprime ((a+2)*(b+2)*(c+2)) := by
  rintro ⟨p,q,hp,hq,eqn⟩
  have lens {i j : ℕ} (hi : i ≠ 0) (hj : j ≠ 0) :
      (i*j).primeFactorsList.length = i.primeFactorsList.length+j.primeFactorsList.length := by
    simpa only [List.length_append] using (Nat.perm_primeFactorsList_mul hi hj).length_eq
  have pos (x : ℕ) : 0 < (x+2).primeFactorsList.length :=
    List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil _).mpr (by omega))
  have lengths := congrArg (fun n : ℕ => n.primeFactorsList.length) eqn
  rw [lens (by positivity) (by omega), lens (by omega) (by omega),
      lens hp.ne_zero hq.ne_zero, Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq] at lengths
  simp only [List.length_cons, List.length_nil] at lengths
  have := pos a
  have := pos b
  have := pos c
  omega

private def Clear : ℕ → ℕ → Prop
  | _, 0 => True
  | x, k+1 => ¬ IsSemiprime x ∧ Clear (x+1) k

private def Found (d : ℕ) : Prop := ∃ k : ℕ, 0 < k ∧ gap k = d

private theorem endpoints (lo d : ℕ) (hd : 0<d)
    (hlo : IsSemiprime lo) (hhi : IsSemiprime (lo+d))
    (interior : Clear (lo+1) (d-1)) : Found d := by
  classical
  have skip (x k : ℕ) (h : Clear x k) : Nat.count IsSemiprime (x+k) = Nat.count IsSemiprime x := by
    induction k generalizing x with
    | zero => simp
    | succ k ih =>
      change ¬ IsSemiprime x ∧ Clear (x+1) k at h
      rw [show x+(k+1)=(x+1)+k by omega, ih (x+1) h.2, Nat.count_succ, if_neg h.1, Nat.add_zero]
  have counts : Nat.count IsSemiprime (lo+d) = Nat.count IsSemiprime lo + 1 := by
    rw [show lo+d=(lo+1)+(d-1) by omega, skip _ _ interior, Nat.count_succ, if_pos hlo]
  let i := Nat.count IsSemiprime lo
  refine ⟨i+1, by omega, ?_⟩
  change Nat.nth IsSemiprime (i+1+1-1) - Nat.nth IsSemiprime (i+1-1) = d
  rw [show i+1+1-1=i+1 by omega, show i+1-1=i by omega]
  change Nat.nth IsSemiprime (Nat.count IsSemiprime lo+1) -
    Nat.nth IsSemiprime (Nat.count IsSemiprime lo) = d
  rw [← counts, Nat.nth_count hhi, Nat.nth_count hlo]
  omega

private theorem semi {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : IsSemiprime (p*q) :=
  ⟨p,q,hp,hq,rfl⟩



private theorem p2 : Nat.Prime 2 := by norm_num1
private theorem p3 : Nat.Prime 3 := by norm_num1
private theorem p5 : Nat.Prime 5 := by norm_num1
private theorem p7 : Nat.Prime 7 := by norm_num1
private theorem p11 : Nat.Prime 11 := by norm_num1
private theorem p13 : Nat.Prime 13 := by norm_num1
private theorem p17 : Nat.Prime 17 := by norm_num1
private theorem p19 : Nat.Prime 19 := by norm_num1
private theorem p23 : Nat.Prime 23 := by norm_num1
private theorem p29 : Nat.Prime 29 := by norm_num1
private theorem p31 : Nat.Prime 31 := by norm_num1
private theorem p37 : Nat.Prime 37 := by norm_num1
private theorem p41 : Nat.Prime 41 := by norm_num1
private theorem p43 : Nat.Prime 43 := by norm_num1
private theorem p47 : Nat.Prime 47 := by norm_num1
private theorem p53 : Nat.Prime 53 := by norm_num1
private theorem p59 : Nat.Prime 59 := by norm_num1
private theorem p61 : Nat.Prime 61 := by norm_num1
private theorem p67 : Nat.Prime 67 := by norm_num1
private theorem p71 : Nat.Prime 71 := by norm_num1
private theorem p73 : Nat.Prime 73 := by norm_num1
private theorem p79 : Nat.Prime 79 := by norm_num1
private theorem p83 : Nat.Prime 83 := by norm_num1
private theorem p89 : Nat.Prime 89 := by norm_num1
private theorem p97 : Nat.Prime 97 := by norm_num1
private theorem p101 : Nat.Prime 101 := by norm_num1
private theorem p103 : Nat.Prime 103 := by norm_num1
private theorem p107 : Nat.Prime 107 := by norm_num1
private theorem p109 : Nat.Prime 109 := by norm_num1
private theorem p113 : Nat.Prime 113 := by norm_num1
private theorem p127 : Nat.Prime 127 := by norm_num1
private theorem p131 : Nat.Prime 131 := by norm_num1
private theorem p137 : Nat.Prime 137 := by norm_num1
private theorem p139 : Nat.Prime 139 := by norm_num1
private theorem p149 : Nat.Prime 149 := by norm_num1
private theorem p151 : Nat.Prime 151 := by norm_num1
private theorem p157 : Nat.Prime 157 := by norm_num1
private theorem p163 : Nat.Prime 163 := by norm_num1
private theorem p167 : Nat.Prime 167 := by norm_num1
private theorem p173 : Nat.Prime 173 := by norm_num1
private theorem p179 : Nat.Prime 179 := by norm_num1
private theorem p181 : Nat.Prime 181 := by norm_num1
private theorem p191 : Nat.Prime 191 := by norm_num1
private theorem p193 : Nat.Prime 193 := by norm_num1
private theorem p197 : Nat.Prime 197 := by norm_num1
private theorem p199 : Nat.Prime 199 := by norm_num1
private theorem p211 : Nat.Prime 211 := by norm_num1
private theorem p223 : Nat.Prime 223 := by norm_num1
private theorem p227 : Nat.Prime 227 := by norm_num1
private theorem p229 : Nat.Prime 229 := by norm_num1
private theorem p233 : Nat.Prime 233 := by norm_num1
private theorem p239 : Nat.Prime 239 := by norm_num1
private theorem p241 : Nat.Prime 241 := by norm_num1
private theorem p251 : Nat.Prime 251 := by norm_num1
private theorem p257 : Nat.Prime 257 := by norm_num1
private theorem p263 : Nat.Prime 263 := by norm_num1
private theorem p269 : Nat.Prime 269 := by norm_num1
private theorem p271 : Nat.Prime 271 := by norm_num1
private theorem p277 : Nat.Prime 277 := by norm_num1
private theorem p281 : Nat.Prime 281 := by norm_num1
private theorem p283 : Nat.Prime 283 := by norm_num1
private theorem p293 : Nat.Prime 293 := by norm_num1
private theorem p307 : Nat.Prime 307 := by norm_num1
private theorem p311 : Nat.Prime 311 := by norm_num1
private theorem p313 : Nat.Prime 313 := by norm_num1
private theorem p317 : Nat.Prime 317 := by norm_num1
private theorem p331 : Nat.Prime 331 := by norm_num1
private theorem p337 : Nat.Prime 337 := by norm_num1
private theorem p347 : Nat.Prime 347 := by norm_num1
private theorem p349 : Nat.Prime 349 := by norm_num1
private theorem p353 : Nat.Prime 353 := by norm_num1
private theorem p359 : Nat.Prime 359 := by norm_num1
private theorem p367 : Nat.Prime 367 := by norm_num1
private theorem p373 : Nat.Prime 373 := by norm_num1
private theorem p379 : Nat.Prime 379 := by norm_num1
private theorem p383 : Nat.Prime 383 := by norm_num1
private theorem p389 : Nat.Prime 389 := by norm_num1
private theorem p397 : Nat.Prime 397 := by norm_num1
private theorem p401 : Nat.Prime 401 := by norm_num1
private theorem p409 : Nat.Prime 409 := by norm_num1
private theorem p419 : Nat.Prime 419 := by norm_num1
private theorem p421 : Nat.Prime 421 := by norm_num1
private theorem p431 : Nat.Prime 431 := by norm_num1
private theorem p433 : Nat.Prime 433 := by norm_num1
private theorem p439 : Nat.Prime 439 := by norm_num1
private theorem p443 : Nat.Prime 443 := by norm_num1
private theorem p449 : Nat.Prime 449 := by norm_num1
private theorem p457 : Nat.Prime 457 := by norm_num1
private theorem p461 : Nat.Prime 461 := by norm_num1
private theorem p463 : Nat.Prime 463 := by norm_num1
private theorem p467 : Nat.Prime 467 := by norm_num1
private theorem p479 : Nat.Prime 479 := by norm_num1
private theorem p487 : Nat.Prime 487 := by norm_num1
private theorem p491 : Nat.Prime 491 := by norm_num1
private theorem p499 : Nat.Prime 499 := by norm_num1
private theorem p503 : Nat.Prime 503 := by norm_num1
private theorem p509 : Nat.Prime 509 := by norm_num1
private theorem p521 : Nat.Prime 521 := by norm_num1
private theorem p523 : Nat.Prime 523 := by norm_num1
private theorem p541 : Nat.Prime 541 := by norm_num1
private theorem p547 : Nat.Prime 547 := by norm_num1
private theorem p557 : Nat.Prime 557 := by norm_num1
private theorem p563 : Nat.Prime 563 := by norm_num1
private theorem p569 : Nat.Prime 569 := by norm_num1
private theorem p571 : Nat.Prime 571 := by norm_num1
private theorem p577 : Nat.Prime 577 := by norm_num1
private theorem p587 : Nat.Prime 587 := by norm_num1
private theorem p593 : Nat.Prime 593 := by norm_num1
private theorem p599 : Nat.Prime 599 := by norm_num1
private theorem p601 : Nat.Prime 601 := by norm_num1
private theorem p607 : Nat.Prime 607 := by norm_num1
private theorem p613 : Nat.Prime 613 := by norm_num1
private theorem p617 : Nat.Prime 617 := by norm_num1
private theorem p619 : Nat.Prime 619 := by norm_num1
private theorem p631 : Nat.Prime 631 := by norm_num1
private theorem p641 : Nat.Prime 641 := by norm_num1
private theorem p647 : Nat.Prime 647 := by norm_num1
private theorem p653 : Nat.Prime 653 := by norm_num1
private theorem p659 : Nat.Prime 659 := by norm_num1
private theorem p661 : Nat.Prime 661 := by norm_num1
private theorem p673 : Nat.Prime 673 := by norm_num1
private theorem p677 : Nat.Prime 677 := by norm_num1
private theorem p683 : Nat.Prime 683 := by norm_num1
private theorem p691 : Nat.Prime 691 := by norm_num1
private theorem p701 : Nat.Prime 701 := by norm_num1
private theorem p709 : Nat.Prime 709 := by norm_num1
private theorem p719 : Nat.Prime 719 := by norm_num1
private theorem p727 : Nat.Prime 727 := by norm_num1
private theorem p739 : Nat.Prime 739 := by norm_num1
private theorem p743 : Nat.Prime 743 := by norm_num1
private theorem p751 : Nat.Prime 751 := by norm_num1
private theorem p757 : Nat.Prime 757 := by norm_num1
private theorem p761 : Nat.Prime 761 := by norm_num1
private theorem p769 : Nat.Prime 769 := by norm_num1
private theorem p773 : Nat.Prime 773 := by norm_num1
private theorem p809 : Nat.Prime 809 := by norm_num1
private theorem p811 : Nat.Prime 811 := by norm_num1
private theorem p821 : Nat.Prime 821 := by norm_num1
private theorem p823 : Nat.Prime 823 := by norm_num1
private theorem p827 : Nat.Prime 827 := by norm_num1
private theorem p829 : Nat.Prime 829 := by norm_num1
private theorem p839 : Nat.Prime 839 := by norm_num1
private theorem p853 : Nat.Prime 853 := by norm_num1
private theorem p857 : Nat.Prime 857 := by norm_num1
private theorem p859 : Nat.Prime 859 := by norm_num1
private theorem p863 : Nat.Prime 863 := by norm_num1
private theorem p877 : Nat.Prime 877 := by norm_num1
private theorem p881 : Nat.Prime 881 := by norm_num1
private theorem p907 : Nat.Prime 907 := by norm_num1
private theorem p911 : Nat.Prime 911 := by norm_num1
private theorem p919 : Nat.Prime 919 := by norm_num1
private theorem p929 : Nat.Prime 929 := by norm_num1
private theorem p937 : Nat.Prime 937 := by norm_num1
private theorem p941 : Nat.Prime 941 := by norm_num1
private theorem p947 : Nat.Prime 947 := by norm_num1
private theorem p953 : Nat.Prime 953 := by norm_num1
private theorem p967 : Nat.Prime 967 := by norm_num1
private theorem p977 : Nat.Prime 977 := by norm_num1
private theorem p997 : Nat.Prime 997 := by norm_num1
private theorem p1009 : Nat.Prime 1009 := cert 1009 11 [2,2,2,2,3,3,7] ⟨p2,p2,p2,p2,p3,p3,p7,trivial⟩ (by decide +kernel)
private theorem p1013 : Nat.Prime 1013 := cert 1013 3 [2,2,11,23] ⟨p2,p2,p11,p23,trivial⟩ (by decide +kernel)
private theorem p1019 : Nat.Prime 1019 := cert 1019 2 [2,509] ⟨p2,p509,trivial⟩ (by decide +kernel)
private theorem p1021 : Nat.Prime 1021 := cert 1021 10 [2,2,3,5,17] ⟨p2,p2,p3,p5,p17,trivial⟩ (by decide +kernel)
private theorem p1031 : Nat.Prime 1031 := cert 1031 14 [2,5,103] ⟨p2,p5,p103,trivial⟩ (by decide +kernel)
private theorem p1033 : Nat.Prime 1033 := cert 1033 5 [2,2,2,3,43] ⟨p2,p2,p2,p3,p43,trivial⟩ (by decide +kernel)
private theorem p1039 : Nat.Prime 1039 := cert 1039 3 [2,3,173] ⟨p2,p3,p173,trivial⟩ (by decide +kernel)
private theorem p1051 : Nat.Prime 1051 := cert 1051 7 [2,3,5,5,7] ⟨p2,p3,p5,p5,p7,trivial⟩ (by decide +kernel)
private theorem p1063 : Nat.Prime 1063 := cert 1063 3 [2,3,3,59] ⟨p2,p3,p3,p59,trivial⟩ (by decide +kernel)
private theorem p1087 : Nat.Prime 1087 := cert 1087 3 [2,3,181] ⟨p2,p3,p181,trivial⟩ (by decide +kernel)
private theorem p1091 : Nat.Prime 1091 := cert 1091 2 [2,5,109] ⟨p2,p5,p109,trivial⟩ (by decide +kernel)
private theorem p1093 : Nat.Prime 1093 := cert 1093 5 [2,2,3,7,13] ⟨p2,p2,p3,p7,p13,trivial⟩ (by decide +kernel)
private theorem p1097 : Nat.Prime 1097 := cert 1097 3 [2,2,2,137] ⟨p2,p2,p2,p137,trivial⟩ (by decide +kernel)
private theorem p1103 : Nat.Prime 1103 := cert 1103 5 [2,19,29] ⟨p2,p19,p29,trivial⟩ (by decide +kernel)
private theorem p1109 : Nat.Prime 1109 := cert 1109 2 [2,2,277] ⟨p2,p2,p277,trivial⟩ (by decide +kernel)
private theorem p1117 : Nat.Prime 1117 := cert 1117 2 [2,2,3,3,31] ⟨p2,p2,p3,p3,p31,trivial⟩ (by decide +kernel)
private theorem p1123 : Nat.Prime 1123 := cert 1123 2 [2,3,11,17] ⟨p2,p3,p11,p17,trivial⟩ (by decide +kernel)
private theorem p1129 : Nat.Prime 1129 := cert 1129 11 [2,2,2,3,47] ⟨p2,p2,p2,p3,p47,trivial⟩ (by decide +kernel)
private theorem p1151 : Nat.Prime 1151 := cert 1151 17 [2,5,5,23] ⟨p2,p5,p5,p23,trivial⟩ (by decide +kernel)
private theorem p1153 : Nat.Prime 1153 := cert 1153 5 [2,2,2,2,2,2,2,3,3] ⟨p2,p2,p2,p2,p2,p2,p2,p3,p3,trivial⟩ (by decide +kernel)
private theorem p1171 : Nat.Prime 1171 := cert 1171 2 [2,3,3,5,13] ⟨p2,p3,p3,p5,p13,trivial⟩ (by decide +kernel)
private theorem p1187 : Nat.Prime 1187 := cert 1187 2 [2,593] ⟨p2,p593,trivial⟩ (by decide +kernel)
private theorem p1193 : Nat.Prime 1193 := cert 1193 3 [2,2,2,149] ⟨p2,p2,p2,p149,trivial⟩ (by decide +kernel)
private theorem p1201 : Nat.Prime 1201 := cert 1201 11 [2,2,2,2,3,5,5] ⟨p2,p2,p2,p2,p3,p5,p5,trivial⟩ (by decide +kernel)
private theorem p1213 : Nat.Prime 1213 := cert 1213 2 [2,2,3,101] ⟨p2,p2,p3,p101,trivial⟩ (by decide +kernel)
private theorem p1217 : Nat.Prime 1217 := cert 1217 3 [2,2,2,2,2,2,19] ⟨p2,p2,p2,p2,p2,p2,p19,trivial⟩ (by decide +kernel)
private theorem p1223 : Nat.Prime 1223 := cert 1223 5 [2,13,47] ⟨p2,p13,p47,trivial⟩ (by decide +kernel)
private theorem p1229 : Nat.Prime 1229 := cert 1229 2 [2,2,307] ⟨p2,p2,p307,trivial⟩ (by decide +kernel)
private theorem p1231 : Nat.Prime 1231 := cert 1231 3 [2,3,5,41] ⟨p2,p3,p5,p41,trivial⟩ (by decide +kernel)
private theorem p1237 : Nat.Prime 1237 := cert 1237 2 [2,2,3,103] ⟨p2,p2,p3,p103,trivial⟩ (by decide +kernel)
private theorem p1249 : Nat.Prime 1249 := cert 1249 7 [2,2,2,2,2,3,13] ⟨p2,p2,p2,p2,p2,p3,p13,trivial⟩ (by decide +kernel)
private theorem p1259 : Nat.Prime 1259 := cert 1259 2 [2,17,37] ⟨p2,p17,p37,trivial⟩ (by decide +kernel)
private theorem p1289 : Nat.Prime 1289 := cert 1289 6 [2,2,2,7,23] ⟨p2,p2,p2,p7,p23,trivial⟩ (by decide +kernel)
private theorem p1297 : Nat.Prime 1297 := cert 1297 10 [2,2,2,2,3,3,3,3] ⟨p2,p2,p2,p2,p3,p3,p3,p3,trivial⟩ (by decide +kernel)
private theorem p1303 : Nat.Prime 1303 := cert 1303 6 [2,3,7,31] ⟨p2,p3,p7,p31,trivial⟩ (by decide +kernel)
private theorem p1319 : Nat.Prime 1319 := cert 1319 13 [2,659] ⟨p2,p659,trivial⟩ (by decide +kernel)
private theorem p1327 : Nat.Prime 1327 := cert 1327 3 [2,3,13,17] ⟨p2,p3,p13,p17,trivial⟩ (by decide +kernel)
private theorem p1361 : Nat.Prime 1361 := cert 1361 3 [2,2,2,2,5,17] ⟨p2,p2,p2,p2,p5,p17,trivial⟩ (by decide +kernel)
private theorem p1367 : Nat.Prime 1367 := cert 1367 5 [2,683] ⟨p2,p683,trivial⟩ (by decide +kernel)
private theorem p1373 : Nat.Prime 1373 := cert 1373 2 [2,2,7,7,7] ⟨p2,p2,p7,p7,p7,trivial⟩ (by decide +kernel)
private theorem p1381 : Nat.Prime 1381 := cert 1381 2 [2,2,3,5,23] ⟨p2,p2,p3,p5,p23,trivial⟩ (by decide +kernel)
private theorem p1423 : Nat.Prime 1423 := cert 1423 3 [2,3,3,79] ⟨p2,p3,p3,p79,trivial⟩ (by decide +kernel)
private theorem p1427 : Nat.Prime 1427 := cert 1427 2 [2,23,31] ⟨p2,p23,p31,trivial⟩ (by decide +kernel)
private theorem p1429 : Nat.Prime 1429 := cert 1429 6 [2,2,3,7,17] ⟨p2,p2,p3,p7,p17,trivial⟩ (by decide +kernel)
private theorem p1433 : Nat.Prime 1433 := cert 1433 3 [2,2,2,179] ⟨p2,p2,p2,p179,trivial⟩ (by decide +kernel)
private theorem p1439 : Nat.Prime 1439 := cert 1439 7 [2,719] ⟨p2,p719,trivial⟩ (by decide +kernel)
private theorem p1447 : Nat.Prime 1447 := cert 1447 3 [2,3,241] ⟨p2,p3,p241,trivial⟩ (by decide +kernel)
private theorem p1453 : Nat.Prime 1453 := cert 1453 2 [2,2,3,11,11] ⟨p2,p2,p3,p11,p11,trivial⟩ (by decide +kernel)
private theorem p1459 : Nat.Prime 1459 := cert 1459 3 [2,3,3,3,3,3,3] ⟨p2,p3,p3,p3,p3,p3,p3,trivial⟩ (by decide +kernel)
private theorem p1471 : Nat.Prime 1471 := cert 1471 6 [2,3,5,7,7] ⟨p2,p3,p5,p7,p7,trivial⟩ (by decide +kernel)
private theorem p1481 : Nat.Prime 1481 := cert 1481 3 [2,2,2,5,37] ⟨p2,p2,p2,p5,p37,trivial⟩ (by decide +kernel)
private theorem p1487 : Nat.Prime 1487 := cert 1487 5 [2,743] ⟨p2,p743,trivial⟩ (by decide +kernel)
private theorem p1489 : Nat.Prime 1489 := cert 1489 14 [2,2,2,2,3,31] ⟨p2,p2,p2,p2,p3,p31,trivial⟩ (by decide +kernel)
private theorem p1493 : Nat.Prime 1493 := cert 1493 2 [2,2,373] ⟨p2,p2,p373,trivial⟩ (by decide +kernel)
private theorem p1499 : Nat.Prime 1499 := cert 1499 2 [2,7,107] ⟨p2,p7,p107,trivial⟩ (by decide +kernel)
private theorem p1511 : Nat.Prime 1511 := cert 1511 11 [2,5,151] ⟨p2,p5,p151,trivial⟩ (by decide +kernel)
private theorem p1523 : Nat.Prime 1523 := cert 1523 2 [2,761] ⟨p2,p761,trivial⟩ (by decide +kernel)
private theorem p1531 : Nat.Prime 1531 := cert 1531 2 [2,3,3,5,17] ⟨p2,p3,p3,p5,p17,trivial⟩ (by decide +kernel)
private theorem p1549 : Nat.Prime 1549 := cert 1549 2 [2,2,3,3,43] ⟨p2,p2,p3,p3,p43,trivial⟩ (by decide +kernel)
private theorem p1553 : Nat.Prime 1553 := cert 1553 3 [2,2,2,2,97] ⟨p2,p2,p2,p2,p97,trivial⟩ (by decide +kernel)
private theorem p1567 : Nat.Prime 1567 := cert 1567 3 [2,3,3,3,29] ⟨p2,p3,p3,p3,p29,trivial⟩ (by decide +kernel)
private theorem p1571 : Nat.Prime 1571 := cert 1571 2 [2,5,157] ⟨p2,p5,p157,trivial⟩ (by decide +kernel)
private theorem p1579 : Nat.Prime 1579 := cert 1579 3 [2,3,263] ⟨p2,p3,p263,trivial⟩ (by decide +kernel)
private theorem p1607 : Nat.Prime 1607 := cert 1607 5 [2,11,73] ⟨p2,p11,p73,trivial⟩ (by decide +kernel)
private theorem p1609 : Nat.Prime 1609 := cert 1609 7 [2,2,2,3,67] ⟨p2,p2,p2,p3,p67,trivial⟩ (by decide +kernel)
private theorem p1613 : Nat.Prime 1613 := cert 1613 3 [2,2,13,31] ⟨p2,p2,p13,p31,trivial⟩ (by decide +kernel)
private theorem p1619 : Nat.Prime 1619 := cert 1619 2 [2,809] ⟨p2,p809,trivial⟩ (by decide +kernel)
private theorem p1621 : Nat.Prime 1621 := cert 1621 2 [2,2,3,3,3,3,5] ⟨p2,p2,p3,p3,p3,p3,p5,trivial⟩ (by decide +kernel)
private theorem p1637 : Nat.Prime 1637 := cert 1637 2 [2,2,409] ⟨p2,p2,p409,trivial⟩ (by decide +kernel)
private theorem p1663 : Nat.Prime 1663 := cert 1663 3 [2,3,277] ⟨p2,p3,p277,trivial⟩ (by decide +kernel)
private theorem p1667 : Nat.Prime 1667 := cert 1667 2 [2,7,7,17] ⟨p2,p7,p7,p17,trivial⟩ (by decide +kernel)
private theorem p1699 : Nat.Prime 1699 := cert 1699 3 [2,3,283] ⟨p2,p3,p283,trivial⟩ (by decide +kernel)
private theorem p1721 : Nat.Prime 1721 := cert 1721 3 [2,2,2,5,43] ⟨p2,p2,p2,p5,p43,trivial⟩ (by decide +kernel)
private theorem p1723 : Nat.Prime 1723 := cert 1723 3 [2,3,7,41] ⟨p2,p3,p7,p41,trivial⟩ (by decide +kernel)
private theorem p1733 : Nat.Prime 1733 := cert 1733 2 [2,2,433] ⟨p2,p2,p433,trivial⟩ (by decide +kernel)
private theorem p1741 : Nat.Prime 1741 := cert 1741 2 [2,2,3,5,29] ⟨p2,p2,p3,p5,p29,trivial⟩ (by decide +kernel)
private theorem p1747 : Nat.Prime 1747 := cert 1747 2 [2,3,3,97] ⟨p2,p3,p3,p97,trivial⟩ (by decide +kernel)
private theorem p1777 : Nat.Prime 1777 := cert 1777 5 [2,2,2,2,3,37] ⟨p2,p2,p2,p2,p3,p37,trivial⟩ (by decide +kernel)
private theorem p1787 : Nat.Prime 1787 := cert 1787 2 [2,19,47] ⟨p2,p19,p47,trivial⟩ (by decide +kernel)
private theorem p1789 : Nat.Prime 1789 := cert 1789 6 [2,2,3,149] ⟨p2,p2,p3,p149,trivial⟩ (by decide +kernel)
private theorem p1801 : Nat.Prime 1801 := cert 1801 11 [2,2,2,3,3,5,5] ⟨p2,p2,p2,p3,p3,p5,p5,trivial⟩ (by decide +kernel)
private theorem p1861 : Nat.Prime 1861 := cert 1861 2 [2,2,3,5,31] ⟨p2,p2,p3,p5,p31,trivial⟩ (by decide +kernel)
private theorem p1873 : Nat.Prime 1873 := cert 1873 10 [2,2,2,2,3,3,13] ⟨p2,p2,p2,p2,p3,p3,p13,trivial⟩ (by decide +kernel)
private theorem p1879 : Nat.Prime 1879 := cert 1879 6 [2,3,313] ⟨p2,p3,p313,trivial⟩ (by decide +kernel)
private theorem p1889 : Nat.Prime 1889 := cert 1889 3 [2,2,2,2,2,59] ⟨p2,p2,p2,p2,p2,p59,trivial⟩ (by decide +kernel)
private theorem p1901 : Nat.Prime 1901 := cert 1901 2 [2,2,5,5,19] ⟨p2,p2,p5,p5,p19,trivial⟩ (by decide +kernel)
private theorem p1931 : Nat.Prime 1931 := cert 1931 2 [2,5,193] ⟨p2,p5,p193,trivial⟩ (by decide +kernel)
private theorem p1933 : Nat.Prime 1933 := cert 1933 5 [2,2,3,7,23] ⟨p2,p2,p3,p7,p23,trivial⟩ (by decide +kernel)
private theorem p1951 : Nat.Prime 1951 := cert 1951 3 [2,3,5,5,13] ⟨p2,p3,p5,p5,p13,trivial⟩ (by decide +kernel)
private theorem p1973 : Nat.Prime 1973 := cert 1973 2 [2,2,17,29] ⟨p2,p2,p17,p29,trivial⟩ (by decide +kernel)
private theorem p1979 : Nat.Prime 1979 := cert 1979 2 [2,23,43] ⟨p2,p23,p43,trivial⟩ (by decide +kernel)
private theorem p1999 : Nat.Prime 1999 := cert 1999 3 [2,3,3,3,37] ⟨p2,p3,p3,p3,p37,trivial⟩ (by decide +kernel)
private theorem p2011 : Nat.Prime 2011 := cert 2011 3 [2,3,5,67] ⟨p2,p3,p5,p67,trivial⟩ (by decide +kernel)
private theorem p2017 : Nat.Prime 2017 := cert 2017 5 [2,2,2,2,2,3,3,7] ⟨p2,p2,p2,p2,p2,p3,p3,p7,trivial⟩ (by decide +kernel)
private theorem p2069 : Nat.Prime 2069 := cert 2069 2 [2,2,11,47] ⟨p2,p2,p11,p47,trivial⟩ (by decide +kernel)
private theorem p2081 : Nat.Prime 2081 := cert 2081 3 [2,2,2,2,2,5,13] ⟨p2,p2,p2,p2,p2,p5,p13,trivial⟩ (by decide +kernel)
private theorem p2083 : Nat.Prime 2083 := cert 2083 2 [2,3,347] ⟨p2,p3,p347,trivial⟩ (by decide +kernel)
private theorem p2087 : Nat.Prime 2087 := cert 2087 5 [2,7,149] ⟨p2,p7,p149,trivial⟩ (by decide +kernel)
private theorem p2089 : Nat.Prime 2089 := cert 2089 7 [2,2,2,3,3,29] ⟨p2,p2,p2,p3,p3,p29,trivial⟩ (by decide +kernel)
private theorem p2137 : Nat.Prime 2137 := cert 2137 10 [2,2,2,3,89] ⟨p2,p2,p2,p3,p89,trivial⟩ (by decide +kernel)
private theorem p2141 : Nat.Prime 2141 := cert 2141 2 [2,2,5,107] ⟨p2,p2,p5,p107,trivial⟩ (by decide +kernel)
private theorem p2179 : Nat.Prime 2179 := cert 2179 7 [2,3,3,11,11] ⟨p2,p3,p3,p11,p11,trivial⟩ (by decide +kernel)
private theorem p2221 : Nat.Prime 2221 := cert 2221 2 [2,2,3,5,37] ⟨p2,p2,p3,p5,p37,trivial⟩ (by decide +kernel)
private theorem p2237 : Nat.Prime 2237 := cert 2237 2 [2,2,13,43] ⟨p2,p2,p13,p43,trivial⟩ (by decide +kernel)
private theorem p2239 : Nat.Prime 2239 := cert 2239 3 [2,3,373] ⟨p2,p3,p373,trivial⟩ (by decide +kernel)
private theorem p2243 : Nat.Prime 2243 := cert 2243 2 [2,19,59] ⟨p2,p19,p59,trivial⟩ (by decide +kernel)
private theorem p2251 : Nat.Prime 2251 := cert 2251 7 [2,3,3,5,5,5] ⟨p2,p3,p3,p5,p5,p5,trivial⟩ (by decide +kernel)
private theorem p2273 : Nat.Prime 2273 := cert 2273 3 [2,2,2,2,2,71] ⟨p2,p2,p2,p2,p2,p71,trivial⟩ (by decide +kernel)
private theorem p2287 : Nat.Prime 2287 := cert 2287 19 [2,3,3,127] ⟨p2,p3,p3,p127,trivial⟩ (by decide +kernel)
private theorem p2293 : Nat.Prime 2293 := cert 2293 2 [2,2,3,191] ⟨p2,p2,p3,p191,trivial⟩ (by decide +kernel)
private theorem p2311 : Nat.Prime 2311 := cert 2311 3 [2,3,5,7,11] ⟨p2,p3,p5,p7,p11,trivial⟩ (by decide +kernel)
private theorem p2333 : Nat.Prime 2333 := cert 2333 2 [2,2,11,53] ⟨p2,p2,p11,p53,trivial⟩ (by decide +kernel)
private theorem p2339 : Nat.Prime 2339 := cert 2339 2 [2,7,167] ⟨p2,p7,p167,trivial⟩ (by decide +kernel)
private theorem p2351 : Nat.Prime 2351 := cert 2351 13 [2,5,5,47] ⟨p2,p5,p5,p47,trivial⟩ (by decide +kernel)
private theorem p2371 : Nat.Prime 2371 := cert 2371 2 [2,3,5,79] ⟨p2,p3,p5,p79,trivial⟩ (by decide +kernel)
private theorem p2411 : Nat.Prime 2411 := cert 2411 6 [2,5,241] ⟨p2,p5,p241,trivial⟩ (by decide +kernel)
private theorem p2423 : Nat.Prime 2423 := cert 2423 5 [2,7,173] ⟨p2,p7,p173,trivial⟩ (by decide +kernel)
private theorem p2447 : Nat.Prime 2447 := cert 2447 5 [2,1223] ⟨p2,p1223,trivial⟩ (by decide +kernel)
private theorem p2459 : Nat.Prime 2459 := cert 2459 2 [2,1229] ⟨p2,p1229,trivial⟩ (by decide +kernel)
private theorem p2477 : Nat.Prime 2477 := cert 2477 2 [2,2,619] ⟨p2,p2,p619,trivial⟩ (by decide +kernel)
private theorem p2539 : Nat.Prime 2539 := cert 2539 2 [2,3,3,3,47] ⟨p2,p3,p3,p3,p47,trivial⟩ (by decide +kernel)
private theorem p2543 : Nat.Prime 2543 := cert 2543 5 [2,31,41] ⟨p2,p31,p41,trivial⟩ (by decide +kernel)
private theorem p2549 : Nat.Prime 2549 := cert 2549 2 [2,2,7,7,13] ⟨p2,p2,p7,p7,p13,trivial⟩ (by decide +kernel)
private theorem p2579 : Nat.Prime 2579 := cert 2579 2 [2,1289] ⟨p2,p1289,trivial⟩ (by decide +kernel)
private theorem p2609 : Nat.Prime 2609 := cert 2609 3 [2,2,2,2,163] ⟨p2,p2,p2,p2,p163,trivial⟩ (by decide +kernel)
private theorem p2617 : Nat.Prime 2617 := cert 2617 5 [2,2,2,3,109] ⟨p2,p2,p2,p3,p109,trivial⟩ (by decide +kernel)
private theorem p2647 : Nat.Prime 2647 := cert 2647 3 [2,3,3,3,7,7] ⟨p2,p3,p3,p3,p7,p7,trivial⟩ (by decide +kernel)
private theorem p2657 : Nat.Prime 2657 := cert 2657 3 [2,2,2,2,2,83] ⟨p2,p2,p2,p2,p2,p83,trivial⟩ (by decide +kernel)
private theorem p2663 : Nat.Prime 2663 := cert 2663 5 [2,11,11,11] ⟨p2,p11,p11,p11,trivial⟩ (by decide +kernel)
private theorem p2671 : Nat.Prime 2671 := cert 2671 7 [2,3,5,89] ⟨p2,p3,p5,p89,trivial⟩ (by decide +kernel)
private theorem p2677 : Nat.Prime 2677 := cert 2677 2 [2,2,3,223] ⟨p2,p2,p3,p223,trivial⟩ (by decide +kernel)
private theorem p2683 : Nat.Prime 2683 := cert 2683 2 [2,3,3,149] ⟨p2,p3,p3,p149,trivial⟩ (by decide +kernel)
private theorem p2687 : Nat.Prime 2687 := cert 2687 5 [2,17,79] ⟨p2,p17,p79,trivial⟩ (by decide +kernel)
private theorem p2689 : Nat.Prime 2689 := cert 2689 19 [2,2,2,2,2,2,2,3,7] ⟨p2,p2,p2,p2,p2,p2,p2,p3,p7,trivial⟩ (by decide +kernel)
private theorem p2693 : Nat.Prime 2693 := cert 2693 2 [2,2,673] ⟨p2,p2,p673,trivial⟩ (by decide +kernel)
private theorem p2699 : Nat.Prime 2699 := cert 2699 2 [2,19,71] ⟨p2,p19,p71,trivial⟩ (by decide +kernel)
private theorem p2707 : Nat.Prime 2707 := cert 2707 2 [2,3,11,41] ⟨p2,p3,p11,p41,trivial⟩ (by decide +kernel)
private theorem p2711 : Nat.Prime 2711 := cert 2711 7 [2,5,271] ⟨p2,p5,p271,trivial⟩ (by decide +kernel)
private theorem p2713 : Nat.Prime 2713 := cert 2713 5 [2,2,2,3,113] ⟨p2,p2,p2,p3,p113,trivial⟩ (by decide +kernel)
private theorem p2719 : Nat.Prime 2719 := cert 2719 3 [2,3,3,151] ⟨p2,p3,p3,p151,trivial⟩ (by decide +kernel)
private theorem p2767 : Nat.Prime 2767 := cert 2767 3 [2,3,461] ⟨p2,p3,p461,trivial⟩ (by decide +kernel)
private theorem p2777 : Nat.Prime 2777 := cert 2777 3 [2,2,2,347] ⟨p2,p2,p2,p347,trivial⟩ (by decide +kernel)
private theorem p2789 : Nat.Prime 2789 := cert 2789 2 [2,2,17,41] ⟨p2,p2,p17,p41,trivial⟩ (by decide +kernel)
private theorem p2797 : Nat.Prime 2797 := cert 2797 2 [2,2,3,233] ⟨p2,p2,p3,p233,trivial⟩ (by decide +kernel)
private theorem p2801 : Nat.Prime 2801 := cert 2801 3 [2,2,2,2,5,5,7] ⟨p2,p2,p2,p2,p5,p5,p7,trivial⟩ (by decide +kernel)
private theorem p2803 : Nat.Prime 2803 := cert 2803 2 [2,3,467] ⟨p2,p3,p467,trivial⟩ (by decide +kernel)
private theorem p2837 : Nat.Prime 2837 := cert 2837 2 [2,2,709] ⟨p2,p2,p709,trivial⟩ (by decide +kernel)
private theorem p2843 : Nat.Prime 2843 := cert 2843 2 [2,7,7,29] ⟨p2,p7,p7,p29,trivial⟩ (by decide +kernel)
private theorem p2857 : Nat.Prime 2857 := cert 2857 11 [2,2,2,3,7,17] ⟨p2,p2,p2,p3,p7,p17,trivial⟩ (by decide +kernel)
private theorem p2861 : Nat.Prime 2861 := cert 2861 2 [2,2,5,11,13] ⟨p2,p2,p5,p11,p13,trivial⟩ (by decide +kernel)
private theorem p2909 : Nat.Prime 2909 := cert 2909 2 [2,2,727] ⟨p2,p2,p727,trivial⟩ (by decide +kernel)
private theorem p2917 : Nat.Prime 2917 := cert 2917 5 [2,2,3,3,3,3,3,3] ⟨p2,p2,p3,p3,p3,p3,p3,p3,trivial⟩ (by decide +kernel)
private theorem p2971 : Nat.Prime 2971 := cert 2971 10 [2,3,3,3,5,11] ⟨p2,p3,p3,p3,p5,p11,trivial⟩ (by decide +kernel)
private theorem p2999 : Nat.Prime 2999 := cert 2999 17 [2,1499] ⟨p2,p1499,trivial⟩ (by decide +kernel)
private theorem p3001 : Nat.Prime 3001 := cert 3001 14 [2,2,2,3,5,5,5] ⟨p2,p2,p2,p3,p5,p5,p5,trivial⟩ (by decide +kernel)
private theorem p3037 : Nat.Prime 3037 := cert 3037 2 [2,2,3,11,23] ⟨p2,p2,p3,p11,p23,trivial⟩ (by decide +kernel)
private theorem p3041 : Nat.Prime 3041 := cert 3041 3 [2,2,2,2,2,5,19] ⟨p2,p2,p2,p2,p2,p5,p19,trivial⟩ (by decide +kernel)
private theorem p3049 : Nat.Prime 3049 := cert 3049 11 [2,2,2,3,127] ⟨p2,p2,p2,p3,p127,trivial⟩ (by decide +kernel)
private theorem p3067 : Nat.Prime 3067 := cert 3067 2 [2,3,7,73] ⟨p2,p3,p7,p73,trivial⟩ (by decide +kernel)
private theorem p3079 : Nat.Prime 3079 := cert 3079 6 [2,3,3,3,3,19] ⟨p2,p3,p3,p3,p3,p19,trivial⟩ (by decide +kernel)
private theorem p3083 : Nat.Prime 3083 := cert 3083 2 [2,23,67] ⟨p2,p23,p67,trivial⟩ (by decide +kernel)
private theorem p3109 : Nat.Prime 3109 := cert 3109 6 [2,2,3,7,37] ⟨p2,p2,p3,p7,p37,trivial⟩ (by decide +kernel)
private theorem p3163 : Nat.Prime 3163 := cert 3163 3 [2,3,17,31] ⟨p2,p3,p17,p31,trivial⟩ (by decide +kernel)
private theorem p3181 : Nat.Prime 3181 := cert 3181 7 [2,2,3,5,53] ⟨p2,p2,p3,p5,p53,trivial⟩ (by decide +kernel)
private theorem p3187 : Nat.Prime 3187 := cert 3187 2 [2,3,3,3,59] ⟨p2,p3,p3,p3,p59,trivial⟩ (by decide +kernel)
private theorem p3251 : Nat.Prime 3251 := cert 3251 6 [2,5,5,5,13] ⟨p2,p5,p5,p5,p13,trivial⟩ (by decide +kernel)
private theorem p3259 : Nat.Prime 3259 := cert 3259 3 [2,3,3,181] ⟨p2,p3,p3,p181,trivial⟩ (by decide +kernel)
private theorem p3271 : Nat.Prime 3271 := cert 3271 3 [2,3,5,109] ⟨p2,p3,p5,p109,trivial⟩ (by decide +kernel)
private theorem p3301 : Nat.Prime 3301 := cert 3301 6 [2,2,3,5,5,11] ⟨p2,p2,p3,p5,p5,p11,trivial⟩ (by decide +kernel)
private theorem p3307 : Nat.Prime 3307 := cert 3307 2 [2,3,19,29] ⟨p2,p3,p19,p29,trivial⟩ (by decide +kernel)
private theorem p3313 : Nat.Prime 3313 := cert 3313 10 [2,2,2,2,3,3,23] ⟨p2,p2,p2,p2,p3,p3,p23,trivial⟩ (by decide +kernel)
private theorem p3319 : Nat.Prime 3319 := cert 3319 6 [2,3,7,79] ⟨p2,p3,p7,p79,trivial⟩ (by decide +kernel)
private theorem p3323 : Nat.Prime 3323 := cert 3323 2 [2,11,151] ⟨p2,p11,p151,trivial⟩ (by decide +kernel)
private theorem p3329 : Nat.Prime 3329 := cert 3329 3 [2,2,2,2,2,2,2,2,13] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p13,trivial⟩ (by decide +kernel)
private theorem p3361 : Nat.Prime 3361 := cert 3361 22 [2,2,2,2,2,3,5,7] ⟨p2,p2,p2,p2,p2,p3,p5,p7,trivial⟩ (by decide +kernel)
private theorem p3449 : Nat.Prime 3449 := cert 3449 3 [2,2,2,431] ⟨p2,p2,p2,p431,trivial⟩ (by decide +kernel)
private theorem p3461 : Nat.Prime 3461 := cert 3461 2 [2,2,5,173] ⟨p2,p2,p5,p173,trivial⟩ (by decide +kernel)
private theorem p3469 : Nat.Prime 3469 := cert 3469 2 [2,2,3,17,17] ⟨p2,p2,p3,p17,p17,trivial⟩ (by decide +kernel)
private theorem p3491 : Nat.Prime 3491 := cert 3491 2 [2,5,349] ⟨p2,p5,p349,trivial⟩ (by decide +kernel)
private theorem p3499 : Nat.Prime 3499 := cert 3499 2 [2,3,11,53] ⟨p2,p3,p11,p53,trivial⟩ (by decide +kernel)
private theorem p3511 : Nat.Prime 3511 := cert 3511 7 [2,3,3,3,5,13] ⟨p2,p3,p3,p3,p5,p13,trivial⟩ (by decide +kernel)
private theorem p3517 : Nat.Prime 3517 := cert 3517 2 [2,2,3,293] ⟨p2,p2,p3,p293,trivial⟩ (by decide +kernel)
private theorem p3527 : Nat.Prime 3527 := cert 3527 5 [2,41,43] ⟨p2,p41,p43,trivial⟩ (by decide +kernel)
private theorem p3539 : Nat.Prime 3539 := cert 3539 2 [2,29,61] ⟨p2,p29,p61,trivial⟩ (by decide +kernel)
private theorem p3581 : Nat.Prime 3581 := cert 3581 2 [2,2,5,179] ⟨p2,p2,p5,p179,trivial⟩ (by decide +kernel)
private theorem p3593 : Nat.Prime 3593 := cert 3593 3 [2,2,2,449] ⟨p2,p2,p2,p449,trivial⟩ (by decide +kernel)
private theorem p3613 : Nat.Prime 3613 := cert 3613 2 [2,2,3,7,43] ⟨p2,p2,p3,p7,p43,trivial⟩ (by decide +kernel)
private theorem p3637 : Nat.Prime 3637 := cert 3637 2 [2,2,3,3,101] ⟨p2,p2,p3,p3,p101,trivial⟩ (by decide +kernel)
private theorem p3643 : Nat.Prime 3643 := cert 3643 2 [2,3,607] ⟨p2,p3,p607,trivial⟩ (by decide +kernel)
private theorem p3659 : Nat.Prime 3659 := cert 3659 2 [2,31,59] ⟨p2,p31,p59,trivial⟩ (by decide +kernel)
private theorem p3671 : Nat.Prime 3671 := cert 3671 13 [2,5,367] ⟨p2,p5,p367,trivial⟩ (by decide +kernel)
private theorem p3673 : Nat.Prime 3673 := cert 3673 5 [2,2,2,3,3,3,17] ⟨p2,p2,p2,p3,p3,p3,p17,trivial⟩ (by decide +kernel)
private theorem p3677 : Nat.Prime 3677 := cert 3677 2 [2,2,919] ⟨p2,p2,p919,trivial⟩ (by decide +kernel)
private theorem p3697 : Nat.Prime 3697 := cert 3697 5 [2,2,2,2,3,7,11] ⟨p2,p2,p2,p2,p3,p7,p11,trivial⟩ (by decide +kernel)
private theorem p3727 : Nat.Prime 3727 := cert 3727 3 [2,3,3,3,3,23] ⟨p2,p3,p3,p3,p3,p23,trivial⟩ (by decide +kernel)
private theorem p3739 : Nat.Prime 3739 := cert 3739 7 [2,3,7,89] ⟨p2,p3,p7,p89,trivial⟩ (by decide +kernel)
private theorem p3761 : Nat.Prime 3761 := cert 3761 3 [2,2,2,2,5,47] ⟨p2,p2,p2,p2,p5,p47,trivial⟩ (by decide +kernel)
private theorem p3767 : Nat.Prime 3767 := cert 3767 5 [2,7,269] ⟨p2,p7,p269,trivial⟩ (by decide +kernel)
private theorem p3779 : Nat.Prime 3779 := cert 3779 2 [2,1889] ⟨p2,p1889,trivial⟩ (by decide +kernel)
private theorem p3797 : Nat.Prime 3797 := cert 3797 2 [2,2,13,73] ⟨p2,p2,p13,p73,trivial⟩ (by decide +kernel)
private theorem p3851 : Nat.Prime 3851 := cert 3851 2 [2,5,5,7,11] ⟨p2,p5,p5,p7,p11,trivial⟩ (by decide +kernel)
private theorem p3853 : Nat.Prime 3853 := cert 3853 2 [2,2,3,3,107] ⟨p2,p2,p3,p3,p107,trivial⟩ (by decide +kernel)
private theorem p3863 : Nat.Prime 3863 := cert 3863 5 [2,1931] ⟨p2,p1931,trivial⟩ (by decide +kernel)
private theorem p3889 : Nat.Prime 3889 := cert 3889 11 [2,2,2,2,3,3,3,3,3] ⟨p2,p2,p2,p2,p3,p3,p3,p3,p3,trivial⟩ (by decide +kernel)
private theorem p3919 : Nat.Prime 3919 := cert 3919 3 [2,3,653] ⟨p2,p3,p653,trivial⟩ (by decide +kernel)
private theorem p3947 : Nat.Prime 3947 := cert 3947 2 [2,1973] ⟨p2,p1973,trivial⟩ (by decide +kernel)
private theorem p4019 : Nat.Prime 4019 := cert 4019 2 [2,7,7,41] ⟨p2,p7,p7,p41,trivial⟩ (by decide +kernel)
private theorem p4049 : Nat.Prime 4049 := cert 4049 3 [2,2,2,2,11,23] ⟨p2,p2,p2,p2,p11,p23,trivial⟩ (by decide +kernel)
private theorem p4133 : Nat.Prime 4133 := cert 4133 2 [2,2,1033] ⟨p2,p2,p1033,trivial⟩ (by decide +kernel)
private theorem p4139 : Nat.Prime 4139 := cert 4139 2 [2,2069] ⟨p2,p2069,trivial⟩ (by decide +kernel)
private theorem p4261 : Nat.Prime 4261 := cert 4261 2 [2,2,3,5,71] ⟨p2,p2,p3,p5,p71,trivial⟩ (by decide +kernel)
private theorem p4327 : Nat.Prime 4327 := cert 4327 3 [2,3,7,103] ⟨p2,p3,p7,p103,trivial⟩ (by decide +kernel)
private theorem p4337 : Nat.Prime 4337 := cert 4337 3 [2,2,2,2,271] ⟨p2,p2,p2,p2,p271,trivial⟩ (by decide +kernel)
private theorem p4349 : Nat.Prime 4349 := cert 4349 2 [2,2,1087] ⟨p2,p2,p1087,trivial⟩ (by decide +kernel)
private theorem p4357 : Nat.Prime 4357 := cert 4357 2 [2,2,3,3,11,11] ⟨p2,p2,p3,p3,p11,p11,trivial⟩ (by decide +kernel)
private theorem p4373 : Nat.Prime 4373 := cert 4373 2 [2,2,1093] ⟨p2,p2,p1093,trivial⟩ (by decide +kernel)
private theorem p4391 : Nat.Prime 4391 := cert 4391 14 [2,5,439] ⟨p2,p5,p439,trivial⟩ (by decide +kernel)
private theorem p4457 : Nat.Prime 4457 := cert 4457 3 [2,2,2,557] ⟨p2,p2,p2,p557,trivial⟩ (by decide +kernel)
private theorem p4507 : Nat.Prime 4507 := cert 4507 2 [2,3,751] ⟨p2,p3,p751,trivial⟩ (by decide +kernel)
private theorem p4513 : Nat.Prime 4513 := cert 4513 7 [2,2,2,2,2,3,47] ⟨p2,p2,p2,p2,p2,p3,p47,trivial⟩ (by decide +kernel)
private theorem p4517 : Nat.Prime 4517 := cert 4517 2 [2,2,1129] ⟨p2,p2,p1129,trivial⟩ (by decide +kernel)
private theorem p4519 : Nat.Prime 4519 := cert 4519 3 [2,3,3,251] ⟨p2,p3,p3,p251,trivial⟩ (by decide +kernel)
private theorem p4523 : Nat.Prime 4523 := cert 4523 5 [2,7,17,19] ⟨p2,p7,p17,p19,trivial⟩ (by decide +kernel)
private theorem p4547 : Nat.Prime 4547 := cert 4547 2 [2,2273] ⟨p2,p2273,trivial⟩ (by decide +kernel)
private theorem p4597 : Nat.Prime 4597 := cert 4597 5 [2,2,3,383] ⟨p2,p2,p3,p383,trivial⟩ (by decide +kernel)
private theorem p4621 : Nat.Prime 4621 := cert 4621 2 [2,2,3,5,7,11] ⟨p2,p2,p3,p5,p7,p11,trivial⟩ (by decide +kernel)
private theorem p4651 : Nat.Prime 4651 := cert 4651 3 [2,3,5,5,31] ⟨p2,p3,p5,p5,p31,trivial⟩ (by decide +kernel)
private theorem p4657 : Nat.Prime 4657 := cert 4657 15 [2,2,2,2,3,97] ⟨p2,p2,p2,p2,p3,p97,trivial⟩ (by decide +kernel)
private theorem p4679 : Nat.Prime 4679 := cert 4679 11 [2,2339] ⟨p2,p2339,trivial⟩ (by decide +kernel)
private theorem p4691 : Nat.Prime 4691 := cert 4691 2 [2,5,7,67] ⟨p2,p5,p7,p67,trivial⟩ (by decide +kernel)
private theorem p4721 : Nat.Prime 4721 := cert 4721 6 [2,2,2,2,5,59] ⟨p2,p2,p2,p2,p5,p59,trivial⟩ (by decide +kernel)
private theorem p4729 : Nat.Prime 4729 := cert 4729 17 [2,2,2,3,197] ⟨p2,p2,p2,p3,p197,trivial⟩ (by decide +kernel)
private theorem p4751 : Nat.Prime 4751 := cert 4751 19 [2,5,5,5,19] ⟨p2,p5,p5,p5,p19,trivial⟩ (by decide +kernel)
private theorem p4759 : Nat.Prime 4759 := cert 4759 3 [2,3,13,61] ⟨p2,p3,p13,p61,trivial⟩ (by decide +kernel)
private theorem p4789 : Nat.Prime 4789 := cert 4789 2 [2,2,3,3,7,19] ⟨p2,p2,p3,p3,p7,p19,trivial⟩ (by decide +kernel)
private theorem p4793 : Nat.Prime 4793 := cert 4793 3 [2,2,2,599] ⟨p2,p2,p2,p599,trivial⟩ (by decide +kernel)
private theorem p4919 : Nat.Prime 4919 := cert 4919 13 [2,2459] ⟨p2,p2459,trivial⟩ (by decide +kernel)
private theorem p4943 : Nat.Prime 4943 := cert 4943 7 [2,7,353] ⟨p2,p7,p353,trivial⟩ (by decide +kernel)
private theorem p4957 : Nat.Prime 4957 := cert 4957 2 [2,2,3,7,59] ⟨p2,p2,p3,p7,p59,trivial⟩ (by decide +kernel)
private theorem p4973 : Nat.Prime 4973 := cert 4973 2 [2,2,11,113] ⟨p2,p2,p11,p113,trivial⟩ (by decide +kernel)
private theorem p4987 : Nat.Prime 4987 := cert 4987 2 [2,3,3,277] ⟨p2,p3,p3,p277,trivial⟩ (by decide +kernel)
private theorem p4999 : Nat.Prime 4999 := cert 4999 3 [2,3,7,7,17] ⟨p2,p3,p7,p7,p17,trivial⟩ (by decide +kernel)
private theorem p5011 : Nat.Prime 5011 := cert 5011 2 [2,3,5,167] ⟨p2,p3,p5,p167,trivial⟩ (by decide +kernel)
private theorem p5081 : Nat.Prime 5081 := cert 5081 3 [2,2,2,5,127] ⟨p2,p2,p2,p5,p127,trivial⟩ (by decide +kernel)
private theorem p5087 : Nat.Prime 5087 := cert 5087 5 [2,2543] ⟨p2,p2543,trivial⟩ (by decide +kernel)
private theorem p5101 : Nat.Prime 5101 := cert 5101 6 [2,2,3,5,5,17] ⟨p2,p2,p3,p5,p5,p17,trivial⟩ (by decide +kernel)
private theorem p5171 : Nat.Prime 5171 := cert 5171 2 [2,5,11,47] ⟨p2,p5,p11,p47,trivial⟩ (by decide +kernel)
private theorem p5179 : Nat.Prime 5179 := cert 5179 2 [2,3,863] ⟨p2,p3,p863,trivial⟩ (by decide +kernel)
private theorem p5347 : Nat.Prime 5347 := cert 5347 3 [2,3,3,3,3,3,11] ⟨p2,p3,p3,p3,p3,p3,p11,trivial⟩ (by decide +kernel)
private theorem p5351 : Nat.Prime 5351 := cert 5351 11 [2,5,5,107] ⟨p2,p5,p5,p107,trivial⟩ (by decide +kernel)
private theorem p5641 : Nat.Prime 5641 := cert 5641 14 [2,2,2,3,5,47] ⟨p2,p2,p2,p3,p5,p47,trivial⟩ (by decide +kernel)
private theorem p5657 : Nat.Prime 5657 := cert 5657 3 [2,2,2,7,101] ⟨p2,p2,p2,p7,p101,trivial⟩ (by decide +kernel)
private theorem p5743 : Nat.Prime 5743 := cert 5743 10 [2,3,3,11,29] ⟨p2,p3,p3,p11,p29,trivial⟩ (by decide +kernel)
private theorem p5851 : Nat.Prime 5851 := cert 5851 2 [2,3,3,5,5,13] ⟨p2,p3,p3,p5,p5,p13,trivial⟩ (by decide +kernel)
private theorem p5987 : Nat.Prime 5987 := cert 5987 2 [2,41,73] ⟨p2,p41,p73,trivial⟩ (by decide +kernel)
private theorem p6121 : Nat.Prime 6121 := cert 6121 7 [2,2,2,3,3,5,17] ⟨p2,p2,p2,p3,p3,p5,p17,trivial⟩ (by decide +kernel)
private theorem p6131 : Nat.Prime 6131 := cert 6131 2 [2,5,613] ⟨p2,p5,p613,trivial⟩ (by decide +kernel)
private theorem p6163 : Nat.Prime 6163 := cert 6163 3 [2,3,13,79] ⟨p2,p3,p13,p79,trivial⟩ (by decide +kernel)
private theorem p6197 : Nat.Prime 6197 := cert 6197 2 [2,2,1549] ⟨p2,p2,p1549,trivial⟩ (by decide +kernel)
private theorem p6203 : Nat.Prime 6203 := cert 6203 2 [2,7,443] ⟨p2,p7,p443,trivial⟩ (by decide +kernel)
private theorem p6323 : Nat.Prime 6323 := cert 6323 2 [2,29,109] ⟨p2,p29,p109,trivial⟩ (by decide +kernel)
private theorem p6473 : Nat.Prime 6473 := cert 6473 3 [2,2,2,809] ⟨p2,p2,p2,p809,trivial⟩ (by decide +kernel)
private theorem p6547 : Nat.Prime 6547 := cert 6547 2 [2,3,1091] ⟨p2,p3,p1091,trivial⟩ (by decide +kernel)
private theorem p6553 : Nat.Prime 6553 := cert 6553 10 [2,2,2,3,3,7,13] ⟨p2,p2,p2,p3,p3,p7,p13,trivial⟩ (by decide +kernel)
private theorem p6563 : Nat.Prime 6563 := cert 6563 5 [2,17,193] ⟨p2,p17,p193,trivial⟩ (by decide +kernel)
private theorem p6569 : Nat.Prime 6569 := cert 6569 3 [2,2,2,821] ⟨p2,p2,p2,p821,trivial⟩ (by decide +kernel)
private theorem p6571 : Nat.Prime 6571 := cert 6571 3 [2,3,3,5,73] ⟨p2,p3,p3,p5,p73,trivial⟩ (by decide +kernel)
private theorem p6577 : Nat.Prime 6577 := cert 6577 5 [2,2,2,2,3,137] ⟨p2,p2,p2,p2,p3,p137,trivial⟩ (by decide +kernel)
private theorem p6581 : Nat.Prime 6581 := cert 6581 14 [2,2,5,7,47] ⟨p2,p2,p5,p7,p47,trivial⟩ (by decide +kernel)
private theorem p6679 : Nat.Prime 6679 := cert 6679 7 [2,3,3,7,53] ⟨p2,p3,p3,p7,p53,trivial⟩ (by decide +kernel)
private theorem p6871 : Nat.Prime 6871 := cert 6871 3 [2,3,5,229] ⟨p2,p3,p5,p229,trivial⟩ (by decide +kernel)
private theorem p6899 : Nat.Prime 6899 := cert 6899 2 [2,3449] ⟨p2,p3449,trivial⟩ (by decide +kernel)
private theorem p6977 : Nat.Prime 6977 := cert 6977 3 [2,2,2,2,2,2,109] ⟨p2,p2,p2,p2,p2,p2,p109,trivial⟩ (by decide +kernel)
private theorem p7027 : Nat.Prime 7027 := cert 7027 2 [2,3,1171] ⟨p2,p3,p1171,trivial⟩ (by decide +kernel)
private theorem p7109 : Nat.Prime 7109 := cert 7109 2 [2,2,1777] ⟨p2,p2,p1777,trivial⟩ (by decide +kernel)
private theorem p7207 : Nat.Prime 7207 := cert 7207 3 [2,3,1201] ⟨p2,p3,p1201,trivial⟩ (by decide +kernel)
private theorem p7211 : Nat.Prime 7211 := cert 7211 2 [2,5,7,103] ⟨p2,p5,p7,p103,trivial⟩ (by decide +kernel)
private theorem p7213 : Nat.Prime 7213 := cert 7213 5 [2,2,3,601] ⟨p2,p2,p3,p601,trivial⟩ (by decide +kernel)
private theorem p7283 : Nat.Prime 7283 := cert 7283 2 [2,11,331] ⟨p2,p11,p331,trivial⟩ (by decide +kernel)
private theorem p7349 : Nat.Prime 7349 := cert 7349 2 [2,2,11,167] ⟨p2,p2,p11,p167,trivial⟩ (by decide +kernel)
private theorem p7369 : Nat.Prime 7369 := cert 7369 7 [2,2,2,3,307] ⟨p2,p2,p2,p3,p307,trivial⟩ (by decide +kernel)
private theorem p7561 : Nat.Prime 7561 := cert 7561 13 [2,2,2,3,3,3,5,7] ⟨p2,p2,p2,p3,p3,p3,p5,p7,trivial⟩ (by decide +kernel)
private theorem p7573 : Nat.Prime 7573 := cert 7573 2 [2,2,3,631] ⟨p2,p2,p3,p631,trivial⟩ (by decide +kernel)
private theorem p7589 : Nat.Prime 7589 := cert 7589 2 [2,2,7,271] ⟨p2,p2,p7,p271,trivial⟩ (by decide +kernel)
private theorem p7703 : Nat.Prime 7703 := cert 7703 5 [2,3851] ⟨p2,p3851,trivial⟩ (by decide +kernel)
private theorem p7753 : Nat.Prime 7753 := cert 7753 10 [2,2,2,3,17,19] ⟨p2,p2,p2,p3,p17,p19,trivial⟩ (by decide +kernel)
private theorem p7793 : Nat.Prime 7793 := cert 7793 3 [2,2,2,2,487] ⟨p2,p2,p2,p2,p487,trivial⟩ (by decide +kernel)
private theorem p7919 : Nat.Prime 7919 := cert 7919 7 [2,37,107] ⟨p2,p37,p107,trivial⟩ (by decide +kernel)
private theorem p7937 : Nat.Prime 7937 := cert 7937 3 [2,2,2,2,2,2,2,2,31] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p31,trivial⟩ (by decide +kernel)
private theorem p7963 : Nat.Prime 7963 := cert 7963 5 [2,3,1327] ⟨p2,p3,p1327,trivial⟩ (by decide +kernel)
private theorem p8039 : Nat.Prime 8039 := cert 8039 11 [2,4019] ⟨p2,p4019,trivial⟩ (by decide +kernel)
private theorem p8053 : Nat.Prime 8053 := cert 8053 2 [2,2,3,11,61] ⟨p2,p2,p3,p11,p61,trivial⟩ (by decide +kernel)
private theorem p8093 : Nat.Prime 8093 := cert 8093 2 [2,2,7,17,17] ⟨p2,p2,p7,p17,p17,trivial⟩ (by decide +kernel)
private theorem p8167 : Nat.Prime 8167 := cert 8167 3 [2,3,1361] ⟨p2,p3,p1361,trivial⟩ (by decide +kernel)
private theorem p8191 : Nat.Prime 8191 := cert 8191 17 [2,3,3,5,7,13] ⟨p2,p3,p3,p5,p7,p13,trivial⟩ (by decide +kernel)
private theorem p8269 : Nat.Prime 8269 := cert 8269 2 [2,2,3,13,53] ⟨p2,p2,p3,p13,p53,trivial⟩ (by decide +kernel)
private theorem p8443 : Nat.Prime 8443 := cert 8443 2 [2,3,3,7,67] ⟨p2,p3,p3,p7,p67,trivial⟩ (by decide +kernel)
private theorem p8461 : Nat.Prime 8461 := cert 8461 6 [2,2,3,3,5,47] ⟨p2,p2,p3,p3,p5,p47,trivial⟩ (by decide +kernel)
private theorem p8513 : Nat.Prime 8513 := cert 8513 5 [2,2,2,2,2,2,7,19] ⟨p2,p2,p2,p2,p2,p2,p7,p19,trivial⟩ (by decide +kernel)
private theorem p8581 : Nat.Prime 8581 := cert 8581 6 [2,2,3,5,11,13] ⟨p2,p2,p3,p5,p11,p13,trivial⟩ (by decide +kernel)
private theorem p8663 : Nat.Prime 8663 := cert 8663 5 [2,61,71] ⟨p2,p61,p71,trivial⟩ (by decide +kernel)
private theorem p8669 : Nat.Prime 8669 := cert 8669 2 [2,2,11,197] ⟨p2,p2,p11,p197,trivial⟩ (by decide +kernel)
private theorem p8779 : Nat.Prime 8779 := cert 8779 11 [2,3,7,11,19] ⟨p2,p3,p7,p11,p19,trivial⟩ (by decide +kernel)
private theorem p8861 : Nat.Prime 8861 := cert 8861 2 [2,2,5,443] ⟨p2,p2,p5,p443,trivial⟩ (by decide +kernel)
private theorem p8863 : Nat.Prime 8863 := cert 8863 3 [2,3,7,211] ⟨p2,p3,p7,p211,trivial⟩ (by decide +kernel)
private theorem p8923 : Nat.Prime 8923 := cert 8923 2 [2,3,1487] ⟨p2,p3,p1487,trivial⟩ (by decide +kernel)
private theorem p9013 : Nat.Prime 9013 := cert 9013 5 [2,2,3,751] ⟨p2,p2,p3,p751,trivial⟩ (by decide +kernel)
private theorem p9059 : Nat.Prime 9059 := cert 9059 2 [2,7,647] ⟨p2,p7,p647,trivial⟩ (by decide +kernel)
private theorem p9173 : Nat.Prime 9173 := cert 9173 2 [2,2,2293] ⟨p2,p2,p2293,trivial⟩ (by decide +kernel)
private theorem p9349 : Nat.Prime 9349 := cert 9349 2 [2,2,3,19,41] ⟨p2,p2,p3,p19,p41,trivial⟩ (by decide +kernel)
private theorem p9371 : Nat.Prime 9371 := cert 9371 2 [2,5,937] ⟨p2,p5,p937,trivial⟩ (by decide +kernel)
private theorem p9413 : Nat.Prime 9413 := cert 9413 3 [2,2,13,181] ⟨p2,p2,p13,p181,trivial⟩ (by decide +kernel)
private theorem p9419 : Nat.Prime 9419 := cert 9419 2 [2,17,277] ⟨p2,p17,p277,trivial⟩ (by decide +kernel)
private theorem p9491 : Nat.Prime 9491 := cert 9491 2 [2,5,13,73] ⟨p2,p5,p13,p73,trivial⟩ (by decide +kernel)
private theorem p9511 : Nat.Prime 9511 := cert 9511 3 [2,3,5,317] ⟨p2,p3,p5,p317,trivial⟩ (by decide +kernel)
private theorem p9539 : Nat.Prime 9539 := cert 9539 2 [2,19,251] ⟨p2,p19,p251,trivial⟩ (by decide +kernel)
private theorem p9587 : Nat.Prime 9587 := cert 9587 2 [2,4793] ⟨p2,p4793,trivial⟩ (by decide +kernel)
private theorem p9787 : Nat.Prime 9787 := cert 9787 3 [2,3,7,233] ⟨p2,p3,p7,p233,trivial⟩ (by decide +kernel)
private theorem p9817 : Nat.Prime 9817 := cert 9817 5 [2,2,2,3,409] ⟨p2,p2,p2,p3,p409,trivial⟩ (by decide +kernel)
private theorem p9829 : Nat.Prime 9829 := cert 9829 10 [2,2,3,3,3,7,13] ⟨p2,p2,p3,p3,p3,p7,p13,trivial⟩ (by decide +kernel)
private theorem p9839 : Nat.Prime 9839 := cert 9839 7 [2,4919] ⟨p2,p4919,trivial⟩ (by decide +kernel)
private theorem p9883 : Nat.Prime 9883 := cert 9883 2 [2,3,3,3,3,61] ⟨p2,p3,p3,p3,p3,p61,trivial⟩ (by decide +kernel)
private theorem p9887 : Nat.Prime 9887 := cert 9887 5 [2,4943] ⟨p2,p4943,trivial⟩ (by decide +kernel)
private theorem p9901 : Nat.Prime 9901 := cert 9901 2 [2,2,3,3,5,5,11] ⟨p2,p2,p3,p3,p5,p5,p11,trivial⟩ (by decide +kernel)
private theorem p9931 : Nat.Prime 9931 := cert 9931 10 [2,3,5,331] ⟨p2,p3,p5,p331,trivial⟩ (by decide +kernel)
private theorem p10061 : Nat.Prime 10061 := cert 10061 3 [2,2,5,503] ⟨p2,p2,p5,p503,trivial⟩ (by decide +kernel)
private theorem p10069 : Nat.Prime 10069 := cert 10069 2 [2,2,3,839] ⟨p2,p2,p3,p839,trivial⟩ (by decide +kernel)
private theorem p10133 : Nat.Prime 10133 := cert 10133 2 [2,2,17,149] ⟨p2,p2,p17,p149,trivial⟩ (by decide +kernel)
private theorem p10163 : Nat.Prime 10163 := cert 10163 2 [2,5081] ⟨p2,p5081,trivial⟩ (by decide +kernel)
private theorem p10253 : Nat.Prime 10253 := cert 10253 2 [2,2,11,233] ⟨p2,p2,p11,p233,trivial⟩ (by decide +kernel)
private theorem p10343 : Nat.Prime 10343 := cert 10343 5 [2,5171] ⟨p2,p5171,trivial⟩ (by decide +kernel)
private theorem p10427 : Nat.Prime 10427 := cert 10427 2 [2,13,401] ⟨p2,p13,p401,trivial⟩ (by decide +kernel)
private theorem p10429 : Nat.Prime 10429 := cert 10429 7 [2,2,3,11,79] ⟨p2,p2,p3,p11,p79,trivial⟩ (by decide +kernel)
private theorem p10601 : Nat.Prime 10601 := cert 10601 3 [2,2,2,5,5,53] ⟨p2,p2,p2,p5,p5,p53,trivial⟩ (by decide +kernel)
private theorem p10949 : Nat.Prime 10949 := cert 10949 2 [2,2,7,17,23] ⟨p2,p2,p7,p17,p23,trivial⟩ (by decide +kernel)
private theorem p11069 : Nat.Prime 11069 := cert 11069 2 [2,2,2767] ⟨p2,p2,p2767,trivial⟩ (by decide +kernel)
private theorem p11161 : Nat.Prime 11161 := cert 11161 7 [2,2,2,3,3,5,31] ⟨p2,p2,p2,p3,p3,p5,p31,trivial⟩ (by decide +kernel)
private theorem p11287 : Nat.Prime 11287 := cert 11287 3 [2,3,3,3,11,19] ⟨p2,p3,p3,p3,p11,p19,trivial⟩ (by decide +kernel)
private theorem p11593 : Nat.Prime 11593 := cert 11593 5 [2,2,2,3,3,7,23] ⟨p2,p2,p2,p3,p3,p7,p23,trivial⟩ (by decide +kernel)
private theorem p11689 : Nat.Prime 11689 := cert 11689 7 [2,2,2,3,487] ⟨p2,p2,p2,p3,p487,trivial⟩ (by decide +kernel)
private theorem p11701 : Nat.Prime 11701 := cert 11701 6 [2,2,3,3,5,5,13] ⟨p2,p2,p3,p3,p5,p5,p13,trivial⟩ (by decide +kernel)
private theorem p11971 : Nat.Prime 11971 := cert 11971 10 [2,3,3,5,7,19] ⟨p2,p3,p3,p5,p7,p19,trivial⟩ (by decide +kernel)
private theorem p12043 : Nat.Prime 12043 := cert 12043 2 [2,3,3,3,223] ⟨p2,p3,p3,p3,p223,trivial⟩ (by decide +kernel)
private theorem p12263 : Nat.Prime 12263 := cert 12263 5 [2,6131] ⟨p2,p6131,trivial⟩ (by decide +kernel)
private theorem p12437 : Nat.Prime 12437 := cert 12437 2 [2,2,3109] ⟨p2,p2,p3109,trivial⟩ (by decide +kernel)
private theorem p12517 : Nat.Prime 12517 := cert 12517 6 [2,2,3,7,149] ⟨p2,p2,p3,p7,p149,trivial⟩ (by decide +kernel)
private theorem p12601 : Nat.Prime 12601 := cert 12601 11 [2,2,2,3,3,5,5,7] ⟨p2,p2,p2,p3,p3,p5,p5,p7,trivial⟩ (by decide +kernel)
private theorem p12647 : Nat.Prime 12647 := cert 12647 5 [2,6323] ⟨p2,p6323,trivial⟩ (by decide +kernel)
private theorem p12713 : Nat.Prime 12713 := cert 12713 3 [2,2,2,7,227] ⟨p2,p2,p2,p7,p227,trivial⟩ (by decide +kernel)
private theorem p13007 : Nat.Prime 13007 := cert 13007 5 [2,7,929] ⟨p2,p7,p929,trivial⟩ (by decide +kernel)
private theorem p13037 : Nat.Prime 13037 := cert 13037 2 [2,2,3259] ⟨p2,p2,p3259,trivial⟩ (by decide +kernel)
private theorem p13177 : Nat.Prime 13177 := cert 13177 5 [2,2,2,3,3,3,61] ⟨p2,p2,p2,p3,p3,p3,p61,trivial⟩ (by decide +kernel)
private theorem p13291 : Nat.Prime 13291 := cert 13291 2 [2,3,5,443] ⟨p2,p3,p5,p443,trivial⟩ (by decide +kernel)
private theorem p13367 : Nat.Prime 13367 := cert 13367 5 [2,41,163] ⟨p2,p41,p163,trivial⟩ (by decide +kernel)
private theorem p13451 : Nat.Prime 13451 := cert 13451 2 [2,5,5,269] ⟨p2,p5,p5,p269,trivial⟩ (by decide +kernel)
private theorem p13463 : Nat.Prime 13463 := cert 13463 5 [2,53,127] ⟨p2,p53,p127,trivial⟩ (by decide +kernel)
private theorem p13721 : Nat.Prime 13721 := cert 13721 3 [2,2,2,5,7,7,7] ⟨p2,p2,p2,p5,p7,p7,p7,trivial⟩ (by decide +kernel)
private theorem p13729 : Nat.Prime 13729 := cert 13729 23 [2,2,2,2,2,3,11,13] ⟨p2,p2,p2,p2,p2,p3,p11,p13,trivial⟩ (by decide +kernel)
private theorem p13751 : Nat.Prime 13751 := cert 13751 11 [2,5,5,5,5,11] ⟨p2,p5,p5,p5,p5,p11,trivial⟩ (by decide +kernel)
private theorem p13873 : Nat.Prime 13873 := cert 13873 5 [2,2,2,2,3,17,17] ⟨p2,p2,p2,p2,p3,p17,p17,trivial⟩ (by decide +kernel)
private theorem p13877 : Nat.Prime 13877 := cert 13877 2 [2,2,3469] ⟨p2,p2,p3469,trivial⟩ (by decide +kernel)
private theorem p13879 : Nat.Prime 13879 := cert 13879 6 [2,3,3,3,257] ⟨p2,p3,p3,p3,p257,trivial⟩ (by decide +kernel)
private theorem p13883 : Nat.Prime 13883 := cert 13883 2 [2,11,631] ⟨p2,p11,p631,trivial⟩ (by decide +kernel)
private theorem p13901 : Nat.Prime 13901 := cert 13901 2 [2,2,5,5,139] ⟨p2,p2,p5,p5,p139,trivial⟩ (by decide +kernel)
private theorem p13933 : Nat.Prime 13933 := cert 13933 2 [2,2,3,3,3,3,43] ⟨p2,p2,p3,p3,p3,p3,p43,trivial⟩ (by decide +kernel)
private theorem p13997 : Nat.Prime 13997 := cert 13997 2 [2,2,3499] ⟨p2,p2,p3499,trivial⟩ (by decide +kernel)
private theorem p14057 : Nat.Prime 14057 := cert 14057 3 [2,2,2,7,251] ⟨p2,p2,p2,p7,p251,trivial⟩ (by decide +kernel)
private theorem p14081 : Nat.Prime 14081 := cert 14081 3 [2,2,2,2,2,2,2,2,5,11] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p5,p11,trivial⟩ (by decide +kernel)
private theorem p14281 : Nat.Prime 14281 := cert 14281 19 [2,2,2,3,5,7,17] ⟨p2,p2,p2,p3,p5,p7,p17,trivial⟩ (by decide +kernel)
private theorem p14431 : Nat.Prime 14431 := cert 14431 3 [2,3,5,13,37] ⟨p2,p3,p5,p13,p37,trivial⟩ (by decide +kernel)
private theorem p14519 : Nat.Prime 14519 := cert 14519 13 [2,7,17,61] ⟨p2,p7,p17,p61,trivial⟩ (by decide +kernel)
private theorem p14537 : Nat.Prime 14537 := cert 14537 3 [2,2,2,23,79] ⟨p2,p2,p2,p23,p79,trivial⟩ (by decide +kernel)
private theorem p14549 : Nat.Prime 14549 := cert 14549 2 [2,2,3637] ⟨p2,p2,p3637,trivial⟩ (by decide +kernel)
private theorem p14551 : Nat.Prime 14551 := cert 14551 3 [2,3,5,5,97] ⟨p2,p3,p5,p5,p97,trivial⟩ (by decide +kernel)
private theorem p14557 : Nat.Prime 14557 := cert 14557 2 [2,2,3,1213] ⟨p2,p2,p3,p1213,trivial⟩ (by decide +kernel)
private theorem p14561 : Nat.Prime 14561 := cert 14561 6 [2,2,2,2,2,5,7,13] ⟨p2,p2,p2,p2,p2,p5,p7,p13,trivial⟩ (by decide +kernel)
private theorem p14563 : Nat.Prime 14563 := cert 14563 3 [2,3,3,809] ⟨p2,p3,p3,p809,trivial⟩ (by decide +kernel)
private theorem p14741 : Nat.Prime 14741 := cert 14741 2 [2,2,5,11,67] ⟨p2,p2,p5,p11,p67,trivial⟩ (by decide +kernel)
private theorem p14759 : Nat.Prime 14759 := cert 14759 17 [2,47,157] ⟨p2,p47,p157,trivial⟩ (by decide +kernel)
private theorem p15227 : Nat.Prime 15227 := cert 15227 2 [2,23,331] ⟨p2,p23,p331,trivial⟩ (by decide +kernel)
private theorem p15313 : Nat.Prime 15313 := cert 15313 5 [2,2,2,2,3,11,29] ⟨p2,p2,p2,p2,p3,p11,p29,trivial⟩ (by decide +kernel)
private theorem p15451 : Nat.Prime 15451 := cert 15451 3 [2,3,5,5,103] ⟨p2,p3,p5,p5,p103,trivial⟩ (by decide +kernel)
private theorem p16057 : Nat.Prime 16057 := cert 16057 7 [2,2,2,3,3,223] ⟨p2,p2,p2,p3,p3,p223,trivial⟩ (by decide +kernel)
private theorem p16061 : Nat.Prime 16061 := cert 16061 12 [2,2,5,11,73] ⟨p2,p2,p5,p11,p73,trivial⟩ (by decide +kernel)
private theorem p16063 : Nat.Prime 16063 := cert 16063 5 [2,3,2677] ⟨p2,p3,p2677,trivial⟩ (by decide +kernel)
private theorem p16067 : Nat.Prime 16067 := cert 16067 2 [2,29,277] ⟨p2,p29,p277,trivial⟩ (by decide +kernel)
private theorem p16069 : Nat.Prime 16069 := cert 16069 2 [2,2,3,13,103] ⟨p2,p2,p3,p13,p103,trivial⟩ (by decide +kernel)
private theorem p16073 : Nat.Prime 16073 := cert 16073 3 [2,2,2,7,7,41] ⟨p2,p2,p2,p7,p7,p41,trivial⟩ (by decide +kernel)
private theorem p16451 : Nat.Prime 16451 := cert 16451 7 [2,5,5,7,47] ⟨p2,p5,p5,p7,p47,trivial⟩ (by decide +kernel)
private theorem p16649 : Nat.Prime 16649 := cert 16649 3 [2,2,2,2081] ⟨p2,p2,p2,p2081,trivial⟩ (by decide +kernel)
private theorem p16741 : Nat.Prime 16741 := cert 16741 6 [2,2,3,3,3,5,31] ⟨p2,p2,p3,p3,p3,p5,p31,trivial⟩ (by decide +kernel)
private theorem p16871 : Nat.Prime 16871 := cert 16871 17 [2,5,7,241] ⟨p2,p5,p7,p241,trivial⟩ (by decide +kernel)
private theorem p17047 : Nat.Prime 17047 := cert 17047 3 [2,3,3,947] ⟨p2,p3,p3,p947,trivial⟩ (by decide +kernel)
private theorem p17293 : Nat.Prime 17293 := cert 17293 7 [2,2,3,11,131] ⟨p2,p2,p3,p11,p131,trivial⟩ (by decide +kernel)
private theorem p17627 : Nat.Prime 17627 := cert 17627 2 [2,7,1259] ⟨p2,p7,p1259,trivial⟩ (by decide +kernel)
private theorem p17971 : Nat.Prime 17971 := cert 17971 3 [2,3,5,599] ⟨p2,p3,p5,p599,trivial⟩ (by decide +kernel)
private theorem p17977 : Nat.Prime 17977 := cert 17977 5 [2,2,2,3,7,107] ⟨p2,p2,p2,p3,p7,p107,trivial⟩ (by decide +kernel)
private theorem p17981 : Nat.Prime 17981 := cert 17981 2 [2,2,5,29,31] ⟨p2,p2,p5,p29,p31,trivial⟩ (by decide +kernel)
private theorem p17987 : Nat.Prime 17987 := cert 17987 5 [2,17,23,23] ⟨p2,p17,p23,p23,trivial⟩ (by decide +kernel)
private theorem p17989 : Nat.Prime 17989 := cert 17989 2 [2,2,3,1499] ⟨p2,p2,p3,p1499,trivial⟩ (by decide +kernel)
private theorem p18041 : Nat.Prime 18041 := cert 18041 3 [2,2,2,5,11,41] ⟨p2,p2,p2,p5,p11,p41,trivial⟩ (by decide +kernel)
private theorem p18169 : Nat.Prime 18169 := cert 18169 11 [2,2,2,3,757] ⟨p2,p2,p2,p3,p757,trivial⟩ (by decide +kernel)
private theorem p18223 : Nat.Prime 18223 := cert 18223 3 [2,3,3037] ⟨p2,p3,p3037,trivial⟩ (by decide +kernel)
private theorem p18439 : Nat.Prime 18439 := cert 18439 3 [2,3,7,439] ⟨p2,p3,p7,p439,trivial⟩ (by decide +kernel)
private theorem p18481 : Nat.Prime 18481 := cert 18481 13 [2,2,2,2,3,5,7,11] ⟨p2,p2,p2,p2,p3,p5,p7,p11,trivial⟩ (by decide +kernel)
private theorem p18583 : Nat.Prime 18583 := cert 18583 3 [2,3,19,163] ⟨p2,p3,p19,p163,trivial⟩ (by decide +kernel)
private theorem p18787 : Nat.Prime 18787 := cert 18787 2 [2,3,31,101] ⟨p2,p3,p31,p101,trivial⟩ (by decide +kernel)
private theorem p18859 : Nat.Prime 18859 := cert 18859 2 [2,3,7,449] ⟨p2,p3,p7,p449,trivial⟩ (by decide +kernel)
private theorem p19009 : Nat.Prime 19009 := cert 19009 23 [2,2,2,2,2,2,3,3,3,11] ⟨p2,p2,p2,p2,p2,p2,p3,p3,p3,p11,trivial⟩ (by decide +kernel)
private theorem p19079 : Nat.Prime 19079 := cert 19079 7 [2,9539] ⟨p2,p9539,trivial⟩ (by decide +kernel)
private theorem p19087 : Nat.Prime 19087 := cert 19087 19 [2,3,3181] ⟨p2,p3,p3181,trivial⟩ (by decide +kernel)
private theorem p19211 : Nat.Prime 19211 := cert 19211 6 [2,5,17,113] ⟨p2,p5,p17,p113,trivial⟩ (by decide +kernel)
private theorem p19391 : Nat.Prime 19391 := cert 19391 11 [2,5,7,277] ⟨p2,p5,p7,p277,trivial⟩ (by decide +kernel)
private theorem p19843 : Nat.Prime 19843 := cert 19843 19 [2,3,3307] ⟨p2,p3,p3307,trivial⟩ (by decide +kernel)
private theorem p19927 : Nat.Prime 19927 := cert 19927 6 [2,3,3,3,3,3,41] ⟨p2,p3,p3,p3,p3,p3,p41,trivial⟩ (by decide +kernel)
private theorem p20089 : Nat.Prime 20089 := cert 20089 7 [2,2,2,3,3,3,3,31] ⟨p2,p2,p2,p3,p3,p3,p3,p31,trivial⟩ (by decide +kernel)
private theorem p20101 : Nat.Prime 20101 := cert 20101 6 [2,2,3,5,5,67] ⟨p2,p2,p3,p5,p5,p67,trivial⟩ (by decide +kernel)
private theorem p20123 : Nat.Prime 20123 := cert 20123 2 [2,10061] ⟨p2,p10061,trivial⟩ (by decide +kernel)
private theorem p20327 : Nat.Prime 20327 := cert 20327 5 [2,10163] ⟨p2,p10163,trivial⟩ (by decide +kernel)
private theorem p20407 : Nat.Prime 20407 := cert 20407 5 [2,3,19,179] ⟨p2,p3,p19,p179,trivial⟩ (by decide +kernel)
private theorem p20507 : Nat.Prime 20507 := cert 20507 2 [2,10253] ⟨p2,p10253,trivial⟩ (by decide +kernel)
private theorem p20611 : Nat.Prime 20611 := cert 20611 2 [2,3,3,5,229] ⟨p2,p3,p3,p5,p229,trivial⟩ (by decide +kernel)
private theorem p21089 : Nat.Prime 21089 := cert 21089 3 [2,2,2,2,2,659] ⟨p2,p2,p2,p2,p2,p659,trivial⟩ (by decide +kernel)
private theorem p21319 : Nat.Prime 21319 := cert 21319 14 [2,3,11,17,19] ⟨p2,p3,p11,p17,p19,trivial⟩ (by decide +kernel)
private theorem p21503 : Nat.Prime 21503 := cert 21503 5 [2,13,827] ⟨p2,p13,p827,trivial⟩ (by decide +kernel)
private theorem p21613 : Nat.Prime 21613 := cert 21613 2 [2,2,3,1801] ⟨p2,p2,p3,p1801,trivial⟩ (by decide +kernel)
private theorem p21661 : Nat.Prime 21661 := cert 21661 2 [2,2,3,5,19,19] ⟨p2,p2,p3,p5,p19,p19,trivial⟩ (by decide +kernel)
private theorem p22067 : Nat.Prime 22067 := cert 22067 2 [2,11,17,59] ⟨p2,p11,p17,p59,trivial⟩ (by decide +kernel)
private theorem p22079 : Nat.Prime 22079 := cert 22079 7 [2,7,19,83] ⟨p2,p7,p19,p83,trivial⟩ (by decide +kernel)
private theorem p22777 : Nat.Prime 22777 := cert 22777 7 [2,2,2,3,13,73] ⟨p2,p2,p2,p3,p13,p73,trivial⟩ (by decide +kernel)
private theorem p22853 : Nat.Prime 22853 := cert 22853 2 [2,2,29,197] ⟨p2,p2,p29,p197,trivial⟩ (by decide +kernel)
private theorem p22993 : Nat.Prime 22993 := cert 22993 5 [2,2,2,2,3,479] ⟨p2,p2,p2,p2,p3,p479,trivial⟩ (by decide +kernel)
private theorem p23251 : Nat.Prime 23251 := cert 23251 2 [2,3,5,5,5,31] ⟨p2,p3,p5,p5,p5,p31,trivial⟩ (by decide +kernel)
private theorem p23269 : Nat.Prime 23269 := cert 23269 6 [2,2,3,7,277] ⟨p2,p2,p3,p7,p277,trivial⟩ (by decide +kernel)
private theorem p23369 : Nat.Prime 23369 := cert 23369 3 [2,2,2,23,127] ⟨p2,p2,p2,p23,p127,trivial⟩ (by decide +kernel)
private theorem p23677 : Nat.Prime 23677 := cert 23677 5 [2,2,3,1973] ⟨p2,p2,p3,p1973,trivial⟩ (by decide +kernel)
private theorem p23993 : Nat.Prime 23993 := cert 23993 3 [2,2,2,2999] ⟨p2,p2,p2,p2999,trivial⟩ (by decide +kernel)
private theorem p24527 : Nat.Prime 24527 := cert 24527 5 [2,12263] ⟨p2,p12263,trivial⟩ (by decide +kernel)
private theorem p24859 : Nat.Prime 24859 := cert 24859 2 [2,3,3,1381] ⟨p2,p3,p3,p1381,trivial⟩ (by decide +kernel)
private theorem p25121 : Nat.Prime 25121 := cert 25121 3 [2,2,2,2,2,5,157] ⟨p2,p2,p2,p2,p2,p5,p157,trivial⟩ (by decide +kernel)
private theorem p25453 : Nat.Prime 25453 := cert 25453 2 [2,2,3,3,7,101] ⟨p2,p2,p3,p3,p7,p101,trivial⟩ (by decide +kernel)
private theorem p25747 : Nat.Prime 25747 := cert 25747 2 [2,3,7,613] ⟨p2,p3,p7,p613,trivial⟩ (by decide +kernel)
private theorem p25867 : Nat.Prime 25867 := cert 25867 2 [2,3,3,3,479] ⟨p2,p3,p3,p3,p479,trivial⟩ (by decide +kernel)
private theorem p26029 : Nat.Prime 26029 := cert 26029 6 [2,2,3,3,3,241] ⟨p2,p2,p3,p3,p3,p241,trivial⟩ (by decide +kernel)
private theorem p26711 : Nat.Prime 26711 := cert 26711 11 [2,5,2671] ⟨p2,p5,p2671,trivial⟩ (by decide +kernel)
private theorem p26713 : Nat.Prime 26713 := cert 26713 10 [2,2,2,3,3,7,53] ⟨p2,p2,p2,p3,p3,p7,p53,trivial⟩ (by decide +kernel)
private theorem p26717 : Nat.Prime 26717 := cert 26717 2 [2,2,6679] ⟨p2,p2,p6679,trivial⟩ (by decide +kernel)
private theorem p26723 : Nat.Prime 26723 := cert 26723 2 [2,31,431] ⟨p2,p31,p431,trivial⟩ (by decide +kernel)
private theorem p26729 : Nat.Prime 26729 := cert 26729 3 [2,2,2,13,257] ⟨p2,p2,p2,p13,p257,trivial⟩ (by decide +kernel)
private theorem p26731 : Nat.Prime 26731 := cert 26731 3 [2,3,3,3,3,3,5,11] ⟨p2,p3,p3,p3,p3,p3,p5,p11,trivial⟩ (by decide +kernel)
private theorem p27043 : Nat.Prime 27043 := cert 27043 2 [2,3,4507] ⟨p2,p3,p4507,trivial⟩ (by decide +kernel)
private theorem p27197 : Nat.Prime 27197 := cert 27197 2 [2,2,13,523] ⟨p2,p2,p13,p523,trivial⟩ (by decide +kernel)
private theorem p27337 : Nat.Prime 27337 := cert 27337 5 [2,2,2,3,17,67] ⟨p2,p2,p2,p3,p17,p67,trivial⟩ (by decide +kernel)
private theorem p27701 : Nat.Prime 27701 := cert 27701 2 [2,2,5,5,277] ⟨p2,p2,p5,p5,p277,trivial⟩ (by decide +kernel)
private theorem p27803 : Nat.Prime 27803 := cert 27803 2 [2,13901] ⟨p2,p13901,trivial⟩ (by decide +kernel)
private theorem p28409 : Nat.Prime 28409 := cert 28409 3 [2,2,2,53,67] ⟨p2,p2,p2,p53,p67,trivial⟩ (by decide +kernel)
private theorem p28411 : Nat.Prime 28411 := cert 28411 2 [2,3,5,947] ⟨p2,p3,p5,p947,trivial⟩ (by decide +kernel)
private theorem p29209 : Nat.Prime 29209 := cert 29209 7 [2,2,2,3,1217] ⟨p2,p2,p2,p3,p1217,trivial⟩ (by decide +kernel)
private theorem p29221 : Nat.Prime 29221 := cert 29221 2 [2,2,3,5,487] ⟨p2,p2,p3,p5,p487,trivial⟩ (by decide +kernel)
private theorem p29443 : Nat.Prime 29443 := cert 29443 2 [2,3,7,701] ⟨p2,p3,p7,p701,trivial⟩ (by decide +kernel)
private theorem p29881 : Nat.Prime 29881 := cert 29881 7 [2,2,2,3,3,5,83] ⟨p2,p2,p2,p3,p3,p5,p83,trivial⟩ (by decide +kernel)
private theorem p30469 : Nat.Prime 30469 := cert 30469 2 [2,2,3,2539] ⟨p2,p2,p3,p2539,trivial⟩ (by decide +kernel)
private theorem p30713 : Nat.Prime 30713 := cert 30713 3 [2,2,2,11,349] ⟨p2,p2,p2,p11,p349,trivial⟩ (by decide +kernel)
private theorem p30911 : Nat.Prime 30911 := cert 30911 17 [2,5,11,281] ⟨p2,p5,p11,p281,trivial⟩ (by decide +kernel)
private theorem p31219 : Nat.Prime 31219 := cert 31219 10 [2,3,11,11,43] ⟨p2,p3,p11,p11,p43,trivial⟩ (by decide +kernel)
private theorem p31247 : Nat.Prime 31247 := cert 31247 5 [2,17,919] ⟨p2,p17,p919,trivial⟩ (by decide +kernel)
private theorem p31957 : Nat.Prime 31957 := cert 31957 2 [2,2,3,2663] ⟨p2,p2,p3,p2663,trivial⟩ (by decide +kernel)
private theorem p32491 : Nat.Prime 32491 := cert 32491 2 [2,3,3,5,19,19] ⟨p2,p3,p3,p5,p19,p19,trivial⟩ (by decide +kernel)
private theorem p32707 : Nat.Prime 32707 := cert 32707 3 [2,3,3,23,79] ⟨p2,p3,p3,p23,p79,trivial⟩ (by decide +kernel)
private theorem p32779 : Nat.Prime 32779 := cert 32779 3 [2,3,3,3,607] ⟨p2,p3,p3,p3,p607,trivial⟩ (by decide +kernel)
private theorem p32783 : Nat.Prime 32783 := cert 32783 7 [2,37,443] ⟨p2,p37,p443,trivial⟩ (by decide +kernel)
private theorem p32789 : Nat.Prime 32789 := cert 32789 2 [2,2,7,1171] ⟨p2,p2,p7,p1171,trivial⟩ (by decide +kernel)
private theorem p32797 : Nat.Prime 32797 := cert 32797 2 [2,2,3,3,911] ⟨p2,p2,p3,p3,p911,trivial⟩ (by decide +kernel)
private theorem p32801 : Nat.Prime 32801 := cert 32801 3 [2,2,2,2,2,5,5,41] ⟨p2,p2,p2,p2,p2,p5,p5,p41,trivial⟩ (by decide +kernel)
private theorem p32803 : Nat.Prime 32803 := cert 32803 5 [2,3,7,11,71] ⟨p2,p3,p7,p11,p71,trivial⟩ (by decide +kernel)
private theorem p33119 : Nat.Prime 33119 := cert 33119 7 [2,29,571] ⟨p2,p29,p571,trivial⟩ (by decide +kernel)
private theorem p33773 : Nat.Prime 33773 := cert 33773 2 [2,2,8443] ⟨p2,p2,p8443,trivial⟩ (by decide +kernel)
private theorem p34513 : Nat.Prime 34513 := cert 34513 11 [2,2,2,2,3,719] ⟨p2,p2,p2,p2,p3,p719,trivial⟩ (by decide +kernel)
private theorem p35099 : Nat.Prime 35099 := cert 35099 2 [2,7,23,109] ⟨p2,p7,p23,p109,trivial⟩ (by decide +kernel)
private theorem p35107 : Nat.Prime 35107 := cert 35107 2 [2,3,5851] ⟨p2,p3,p5851,trivial⟩ (by decide +kernel)
private theorem p35111 : Nat.Prime 35111 := cert 35111 13 [2,5,3511] ⟨p2,p5,p3511,trivial⟩ (by decide +kernel)
private theorem p35117 : Nat.Prime 35117 := cert 35117 2 [2,2,8779] ⟨p2,p2,p8779,trivial⟩ (by decide +kernel)
private theorem p35129 : Nat.Prime 35129 := cert 35129 3 [2,2,2,4391] ⟨p2,p2,p2,p4391,trivial⟩ (by decide +kernel)
private theorem p35171 : Nat.Prime 35171 := cert 35171 2 [2,5,3517] ⟨p2,p5,p3517,trivial⟩ (by decide +kernel)
private theorem p35353 : Nat.Prime 35353 := cert 35353 5 [2,2,2,3,3,491] ⟨p2,p2,p2,p3,p3,p491,trivial⟩ (by decide +kernel)
private theorem p35797 : Nat.Prime 35797 := cert 35797 2 [2,2,3,19,157] ⟨p2,p2,p3,p19,p157,trivial⟩ (by decide +kernel)
private theorem p35851 : Nat.Prime 35851 := cert 35851 2 [2,3,5,5,239] ⟨p2,p3,p5,p5,p239,trivial⟩ (by decide +kernel)
private theorem p35869 : Nat.Prime 35869 := cert 35869 10 [2,2,3,7,7,61] ⟨p2,p2,p3,p7,p7,p61,trivial⟩ (by decide +kernel)
private theorem p35983 : Nat.Prime 35983 := cert 35983 3 [2,3,3,1999] ⟨p2,p3,p3,p1999,trivial⟩ (by decide +kernel)
private theorem p35993 : Nat.Prime 35993 := cert 35993 3 [2,2,2,11,409] ⟨p2,p2,p2,p11,p409,trivial⟩ (by decide +kernel)
private theorem p35999 : Nat.Prime 35999 := cert 35999 13 [2,41,439] ⟨p2,p41,p439,trivial⟩ (by decide +kernel)
private theorem p36007 : Nat.Prime 36007 := cert 36007 3 [2,3,17,353] ⟨p2,p3,p17,p353,trivial⟩ (by decide +kernel)
private theorem p36011 : Nat.Prime 36011 := cert 36011 2 [2,5,13,277] ⟨p2,p5,p13,p277,trivial⟩ (by decide +kernel)
private theorem p36013 : Nat.Prime 36013 := cert 36013 2 [2,2,3,3001] ⟨p2,p2,p3,p3001,trivial⟩ (by decide +kernel)
private theorem p36017 : Nat.Prime 36017 := cert 36017 3 [2,2,2,2,2251] ⟨p2,p2,p2,p2,p2251,trivial⟩ (by decide +kernel)
private theorem p36479 : Nat.Prime 36479 := cert 36479 7 [2,13,23,61] ⟨p2,p13,p23,p61,trivial⟩ (by decide +kernel)
private theorem p36587 : Nat.Prime 36587 := cert 36587 2 [2,11,1663] ⟨p2,p11,p1663,trivial⟩ (by decide +kernel)
private theorem p37273 : Nat.Prime 37273 := cert 37273 5 [2,2,2,3,1553] ⟨p2,p2,p2,p3,p1553,trivial⟩ (by decide +kernel)
private theorem p37561 : Nat.Prime 37561 := cert 37561 11 [2,2,2,3,5,313] ⟨p2,p2,p2,p3,p5,p313,trivial⟩ (by decide +kernel)
private theorem p37567 : Nat.Prime 37567 := cert 37567 3 [2,3,3,2087] ⟨p2,p3,p3,p2087,trivial⟩ (by decide +kernel)
private theorem p37571 : Nat.Prime 37571 := cert 37571 2 [2,5,13,17,17] ⟨p2,p5,p13,p17,p17,trivial⟩ (by decide +kernel)
private theorem p37573 : Nat.Prime 37573 := cert 37573 5 [2,2,3,31,101] ⟨p2,p2,p3,p31,p101,trivial⟩ (by decide +kernel)
private theorem p38317 : Nat.Prime 38317 := cert 38317 2 [2,2,3,31,103] ⟨p2,p2,p3,p31,p103,trivial⟩ (by decide +kernel)
private theorem p38729 : Nat.Prime 38729 := cert 38729 3 [2,2,2,47,103] ⟨p2,p2,p2,p47,p103,trivial⟩ (by decide +kernel)
private theorem p38891 : Nat.Prime 38891 := cert 38891 2 [2,5,3889] ⟨p2,p5,p3889,trivial⟩ (by decide +kernel)
private theorem p39023 : Nat.Prime 39023 := cert 39023 5 [2,109,179] ⟨p2,p109,p179,trivial⟩ (by decide +kernel)
private theorem p39241 : Nat.Prime 39241 := cert 39241 7 [2,2,2,3,3,5,109] ⟨p2,p2,p2,p3,p3,p5,p109,trivial⟩ (by decide +kernel)
private theorem p39367 : Nat.Prime 39367 := cert 39367 3 [2,3,3,3,3,3,3,3,3,3] ⟨p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,trivial⟩ (by decide +kernel)
private theorem p39509 : Nat.Prime 39509 := cert 39509 3 [2,2,7,17,83] ⟨p2,p2,p7,p17,p83,trivial⟩ (by decide +kernel)
private theorem p39703 : Nat.Prime 39703 := cert 39703 5 [2,3,13,509] ⟨p2,p3,p13,p509,trivial⟩ (by decide +kernel)
private theorem p39877 : Nat.Prime 39877 := cert 39877 2 [2,2,3,3323] ⟨p2,p2,p3,p3323,trivial⟩ (by decide +kernel)
private theorem p39953 : Nat.Prime 39953 := cert 39953 3 [2,2,2,2,11,227] ⟨p2,p2,p2,p2,p11,p227,trivial⟩ (by decide +kernel)
private theorem p40483 : Nat.Prime 40483 := cert 40483 2 [2,3,3,13,173] ⟨p2,p3,p3,p13,p173,trivial⟩ (by decide +kernel)
private theorem p41227 : Nat.Prime 41227 := cert 41227 2 [2,3,6871] ⟨p2,p3,p6871,trivial⟩ (by decide +kernel)
private theorem p41231 : Nat.Prime 41231 := cert 41231 7 [2,5,7,19,31] ⟨p2,p5,p7,p19,p31,trivial⟩ (by decide +kernel)
private theorem p41233 : Nat.Prime 41233 := cert 41233 5 [2,2,2,2,3,859] ⟨p2,p2,p2,p2,p3,p859,trivial⟩ (by decide +kernel)
private theorem p41243 : Nat.Prime 41243 := cert 41243 2 [2,17,1213] ⟨p2,p17,p1213,trivial⟩ (by decide +kernel)
private theorem p41453 : Nat.Prime 41453 := cert 41453 2 [2,2,43,241] ⟨p2,p2,p43,p241,trivial⟩ (by decide +kernel)
private theorem p41593 : Nat.Prime 41593 := cert 41593 5 [2,2,2,3,1733] ⟨p2,p2,p2,p3,p1733,trivial⟩ (by decide +kernel)
private theorem p41893 : Nat.Prime 41893 := cert 41893 2 [2,2,3,3491] ⟨p2,p2,p3,p3491,trivial⟩ (by decide +kernel)
private theorem p42179 : Nat.Prime 42179 := cert 42179 2 [2,21089] ⟨p2,p21089,trivial⟩ (by decide +kernel)
private theorem p42433 : Nat.Prime 42433 := cert 42433 10 [2,2,2,2,2,2,3,13,17] ⟨p2,p2,p2,p2,p2,p2,p3,p13,p17,trivial⟩ (by decide +kernel)
private theorem p42571 : Nat.Prime 42571 := cert 42571 2 [2,3,3,5,11,43] ⟨p2,p3,p3,p5,p11,p43,trivial⟩ (by decide +kernel)
private theorem p42611 : Nat.Prime 42611 := cert 42611 2 [2,5,4261] ⟨p2,p5,p4261,trivial⟩ (by decide +kernel)
private theorem p43271 : Nat.Prime 43271 := cert 43271 13 [2,5,4327] ⟨p2,p5,p4327,trivial⟩ (by decide +kernel)
private theorem p43669 : Nat.Prime 43669 := cert 43669 2 [2,2,3,3,1213] ⟨p2,p2,p3,p3,p1213,trivial⟩ (by decide +kernel)
private theorem p44179 : Nat.Prime 44179 := cert 44179 2 [2,3,37,199] ⟨p2,p3,p37,p199,trivial⟩ (by decide +kernel)
private theorem p44587 : Nat.Prime 44587 := cert 44587 3 [2,3,3,2477] ⟨p2,p3,p3,p2477,trivial⟩ (by decide +kernel)
private theorem p46183 : Nat.Prime 46183 := cert 46183 3 [2,3,43,179] ⟨p2,p3,p43,p179,trivial⟩ (by decide +kernel)
private theorem p46681 : Nat.Prime 46681 := cert 46681 11 [2,2,2,3,5,389] ⟨p2,p2,p2,p3,p5,p389,trivial⟩ (by decide +kernel)
private theorem p47903 : Nat.Prime 47903 := cert 47903 7 [2,43,557] ⟨p2,p43,p557,trivial⟩ (by decide +kernel)
private theorem p48889 : Nat.Prime 48889 := cert 48889 34 [2,2,2,3,3,7,97] ⟨p2,p2,p2,p3,p3,p7,p97,trivial⟩ (by decide +kernel)
private theorem p49199 : Nat.Prime 49199 := cert 49199 13 [2,17,1447] ⟨p2,p17,p1447,trivial⟩ (by decide +kernel)
private theorem p51241 : Nat.Prime 51241 := cert 51241 17 [2,2,2,3,5,7,61] ⟨p2,p2,p2,p3,p5,p7,p61,trivial⟩ (by decide +kernel)
private theorem p51263 : Nat.Prime 51263 := cert 51263 5 [2,19,19,71] ⟨p2,p19,p19,p71,trivial⟩ (by decide +kernel)
private theorem p51487 : Nat.Prime 51487 := cert 51487 3 [2,3,8581] ⟨p2,p3,p8581,trivial⟩ (by decide +kernel)
private theorem p52259 : Nat.Prime 52259 := cert 52259 2 [2,17,29,53] ⟨p2,p17,p29,p53,trivial⟩ (by decide +kernel)
private theorem p52889 : Nat.Prime 52889 := cert 52889 3 [2,2,2,11,601] ⟨p2,p2,p2,p11,p601,trivial⟩ (by decide +kernel)
private theorem p53657 : Nat.Prime 53657 := cert 53657 3 [2,2,2,19,353] ⟨p2,p2,p2,p19,p353,trivial⟩ (by decide +kernel)
private theorem p54347 : Nat.Prime 54347 := cert 54347 2 [2,29,937] ⟨p2,p29,p937,trivial⟩ (by decide +kernel)
private theorem p54917 : Nat.Prime 54917 := cert 54917 2 [2,2,13729] ⟨p2,p2,p13729,trivial⟩ (by decide +kernel)
private theorem p55807 : Nat.Prime 55807 := cert 55807 3 [2,3,71,131] ⟨p2,p3,p71,p131,trivial⟩ (by decide +kernel)
private theorem p55813 : Nat.Prime 55813 := cert 55813 2 [2,2,3,4651] ⟨p2,p2,p3,p4651,trivial⟩ (by decide +kernel)
private theorem p55817 : Nat.Prime 55817 := cert 55817 3 [2,2,2,6977] ⟨p2,p2,p2,p6977,trivial⟩ (by decide +kernel)
private theorem p55819 : Nat.Prime 55819 := cert 55819 2 [2,3,3,7,443] ⟨p2,p3,p3,p7,p443,trivial⟩ (by decide +kernel)
private theorem p55823 : Nat.Prime 55823 := cert 55823 5 [2,13,19,113] ⟨p2,p13,p19,p113,trivial⟩ (by decide +kernel)
private theorem p55829 : Nat.Prime 55829 := cert 55829 2 [2,2,17,821] ⟨p2,p2,p17,p821,trivial⟩ (by decide +kernel)
private theorem p56737 : Nat.Prime 56737 := cert 56737 10 [2,2,2,2,2,3,3,197] ⟨p2,p2,p2,p2,p2,p3,p3,p197,trivial⟩ (by decide +kernel)
private theorem p56821 : Nat.Prime 56821 := cert 56821 6 [2,2,3,5,947] ⟨p2,p2,p3,p5,p947,trivial⟩ (by decide +kernel)
private theorem p56963 : Nat.Prime 56963 := cert 56963 2 [2,19,1499] ⟨p2,p19,p1499,trivial⟩ (by decide +kernel)
private theorem p57347 : Nat.Prime 57347 := cert 57347 2 [2,53,541] ⟨p2,p53,p541,trivial⟩ (by decide +kernel)
private theorem p57689 : Nat.Prime 57689 := cert 57689 3 [2,2,2,7211] ⟨p2,p2,p2,p7211,trivial⟩ (by decide +kernel)
private theorem p58193 : Nat.Prime 58193 := cert 58193 3 [2,2,2,2,3637] ⟨p2,p2,p2,p2,p3637,trivial⟩ (by decide +kernel)
private theorem p59419 : Nat.Prime 59419 := cert 59419 2 [2,3,3,3301] ⟨p2,p3,p3,p3301,trivial⟩ (by decide +kernel)
private theorem p61253 : Nat.Prime 61253 := cert 61253 2 [2,2,15313] ⟨p2,p2,p15313,trivial⟩ (by decide +kernel)
private theorem p62213 : Nat.Prime 62213 := cert 62213 2 [2,2,103,151] ⟨p2,p2,p103,p151,trivial⟩ (by decide +kernel)
private theorem p64373 : Nat.Prime 64373 := cert 64373 2 [2,2,7,11,11,19] ⟨p2,p2,p7,p11,p11,p19,trivial⟩ (by decide +kernel)
private theorem p65563 : Nat.Prime 65563 := cert 65563 3 [2,3,7,7,223] ⟨p2,p3,p7,p7,p223,trivial⟩ (by decide +kernel)
private theorem p66463 : Nat.Prime 66463 := cert 66463 10 [2,3,11,19,53] ⟨p2,p3,p11,p19,p53,trivial⟩ (by decide +kernel)
private theorem p67261 : Nat.Prime 67261 := cert 67261 2 [2,2,3,5,19,59] ⟨p2,p2,p3,p5,p19,p59,trivial⟩ (by decide +kernel)
private theorem p67273 : Nat.Prime 67273 := cert 67273 7 [2,2,2,3,2803] ⟨p2,p2,p2,p3,p2803,trivial⟩ (by decide +kernel)
private theorem p67489 : Nat.Prime 67489 := cert 67489 23 [2,2,2,2,2,3,19,37] ⟨p2,p2,p2,p2,p2,p3,p19,p37,trivial⟩ (by decide +kernel)
private theorem p68791 : Nat.Prime 68791 := cert 68791 3 [2,3,5,2293] ⟨p2,p3,p5,p2293,trivial⟩ (by decide +kernel)
private theorem p69221 : Nat.Prime 69221 := cert 69221 2 [2,2,5,3461] ⟨p2,p2,p5,p3461,trivial⟩ (by decide +kernel)
private theorem p70381 : Nat.Prime 70381 := cert 70381 10 [2,2,3,3,5,17,23] ⟨p2,p2,p3,p3,p5,p17,p23,trivial⟩ (by decide +kernel)
private theorem p72959 : Nat.Prime 72959 := cert 72959 17 [2,36479] ⟨p2,p36479,trivial⟩ (by decide +kernel)
private theorem p73181 : Nat.Prime 73181 := cert 73181 2 [2,2,5,3659] ⟨p2,p2,p5,p3659,trivial⟩ (by decide +kernel)
private theorem p74441 : Nat.Prime 74441 := cert 74441 3 [2,2,2,5,1861] ⟨p2,p2,p2,p5,p1861,trivial⟩ (by decide +kernel)
private theorem p74449 : Nat.Prime 74449 := cert 74449 13 [2,2,2,2,3,3,11,47] ⟨p2,p2,p2,p2,p3,p3,p11,p47,trivial⟩ (by decide +kernel)
private theorem p75391 : Nat.Prime 75391 := cert 75391 3 [2,3,5,7,359] ⟨p2,p3,p5,p7,p359,trivial⟩ (by decide +kernel)
private theorem p75731 : Nat.Prime 75731 := cert 75731 2 [2,5,7573] ⟨p2,p5,p7573,trivial⟩ (by decide +kernel)
private theorem p76649 : Nat.Prime 76649 := cert 76649 6 [2,2,2,11,13,67] ⟨p2,p2,p2,p11,p13,p67,trivial⟩ (by decide +kernel)
private theorem p77783 : Nat.Prime 77783 := cert 77783 5 [2,38891] ⟨p2,p38891,trivial⟩ (by decide +kernel)
private theorem p78713 : Nat.Prime 78713 := cert 78713 3 [2,2,2,9839] ⟨p2,p2,p2,p9839,trivial⟩ (by decide +kernel)
private theorem p78941 : Nat.Prime 78941 := cert 78941 2 [2,2,5,3947] ⟨p2,p2,p5,p3947,trivial⟩ (by decide +kernel)
private theorem p79907 : Nat.Prime 79907 := cert 79907 2 [2,39953] ⟨p2,p39953,trivial⟩ (by decide +kernel)
private theorem p79997 : Nat.Prime 79997 := cert 79997 2 [2,2,7,2857] ⟨p2,p2,p7,p2857,trivial⟩ (by decide +kernel)
private theorem p80747 : Nat.Prime 80747 := cert 80747 2 [2,47,859] ⟨p2,p47,p859,trivial⟩ (by decide +kernel)
private theorem p81041 : Nat.Prime 81041 := cert 81041 6 [2,2,2,2,5,1013] ⟨p2,p2,p2,p2,p5,p1013,trivial⟩ (by decide +kernel)
private theorem p81629 : Nat.Prime 81629 := cert 81629 2 [2,2,20407] ⟨p2,p2,p20407,trivial⟩ (by decide +kernel)
private theorem p82241 : Nat.Prime 82241 := cert 82241 3 [2,2,2,2,2,2,5,257] ⟨p2,p2,p2,p2,p2,p2,p5,p257,trivial⟩ (by decide +kernel)
private theorem p85223 : Nat.Prime 85223 := cert 85223 5 [2,42611] ⟨p2,p42611,trivial⟩ (by decide +kernel)
private theorem p86179 : Nat.Prime 86179 := cert 86179 2 [2,3,53,271] ⟨p2,p3,p53,p271,trivial⟩ (by decide +kernel)
private theorem p86257 : Nat.Prime 86257 := cert 86257 5 [2,2,2,2,3,3,599] ⟨p2,p2,p2,p2,p3,p3,p599,trivial⟩ (by decide +kernel)
private theorem p87041 : Nat.Prime 87041 := cert 87041 3 [2,2,2,2,2,2,2,2,2,2,5,17] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p5,p17,trivial⟩ (by decide +kernel)
private theorem p87629 : Nat.Prime 87629 := cert 87629 2 [2,2,19,1153] ⟨p2,p2,p19,p1153,trivial⟩ (by decide +kernel)
private theorem p87631 : Nat.Prime 87631 := cert 87631 6 [2,3,5,23,127] ⟨p2,p3,p5,p23,p127,trivial⟩ (by decide +kernel)
private theorem p87641 : Nat.Prime 87641 := cert 87641 3 [2,2,2,5,7,313] ⟨p2,p2,p2,p5,p7,p313,trivial⟩ (by decide +kernel)
private theorem p87643 : Nat.Prime 87643 := cert 87643 3 [2,3,3,3,3,541] ⟨p2,p3,p3,p3,p3,p541,trivial⟩ (by decide +kernel)
private theorem p87649 : Nat.Prime 87649 := cert 87649 17 [2,2,2,2,2,3,11,83] ⟨p2,p2,p2,p2,p2,p3,p11,p83,trivial⟩ (by decide +kernel)
private theorem p87701 : Nat.Prime 87701 := cert 87701 2 [2,2,5,5,877] ⟨p2,p2,p5,p5,p877,trivial⟩ (by decide +kernel)
private theorem p89393 : Nat.Prime 89393 := cert 89393 3 [2,2,2,2,37,151] ⟨p2,p2,p2,p2,p37,p151,trivial⟩ (by decide +kernel)
private theorem p91097 : Nat.Prime 91097 := cert 91097 3 [2,2,2,59,193] ⟨p2,p2,p2,p59,p193,trivial⟩ (by decide +kernel)
private theorem p92941 : Nat.Prime 92941 := cert 92941 2 [2,2,3,5,1549] ⟨p2,p2,p3,p5,p1549,trivial⟩ (by decide +kernel)
private theorem p93581 : Nat.Prime 93581 := cert 93581 3 [2,2,5,4679] ⟨p2,p2,p5,p4679,trivial⟩ (by decide +kernel)
private theorem p94709 : Nat.Prime 94709 := cert 94709 2 [2,2,23677] ⟨p2,p2,p23677,trivial⟩ (by decide +kernel)
private theorem p95107 : Nat.Prime 95107 := cert 95107 5 [2,3,11,11,131] ⟨p2,p3,p11,p11,p131,trivial⟩ (by decide +kernel)
private theorem p95581 : Nat.Prime 95581 := cert 95581 2 [2,2,3,3,3,3,5,59] ⟨p2,p2,p3,p3,p3,p3,p5,p59,trivial⟩ (by decide +kernel)
private theorem p95603 : Nat.Prime 95603 := cert 95603 5 [2,13,3677] ⟨p2,p13,p3677,trivial⟩ (by decide +kernel)
private theorem p95747 : Nat.Prime 95747 := cert 95747 5 [2,7,7,977] ⟨p2,p7,p7,p977,trivial⟩ (by decide +kernel)
private theorem p97231 : Nat.Prime 97231 := cert 97231 6 [2,3,5,7,463] ⟨p2,p3,p5,p7,p463,trivial⟩ (by decide +kernel)
private theorem p97859 : Nat.Prime 97859 := cert 97859 2 [2,113,433] ⟨p2,p113,p433,trivial⟩ (by decide +kernel)
private theorem p100447 : Nat.Prime 100447 := cert 100447 3 [2,3,16741] ⟨p2,p3,p16741,trivial⟩ (by decide +kernel)
private theorem p101051 : Nat.Prime 101051 := cert 101051 2 [2,5,5,43,47] ⟨p2,p5,p5,p43,p47,trivial⟩ (by decide +kernel)
private theorem p101141 : Nat.Prime 101141 := cert 101141 3 [2,2,5,13,389] ⟨p2,p2,p5,p13,p389,trivial⟩ (by decide +kernel)
private theorem p103843 : Nat.Prime 103843 := cert 103843 2 [2,3,3,3,3,641] ⟨p2,p3,p3,p3,p3,p641,trivial⟩ (by decide +kernel)
private theorem p105199 : Nat.Prime 105199 := cert 105199 6 [2,3,89,197] ⟨p2,p3,p89,p197,trivial⟩ (by decide +kernel)
private theorem p105653 : Nat.Prime 105653 := cert 105653 2 [2,2,61,433] ⟨p2,p2,p61,p433,trivial⟩ (by decide +kernel)
private theorem p105983 : Nat.Prime 105983 := cert 105983 5 [2,19,2789] ⟨p2,p19,p2789,trivial⟩ (by decide +kernel)
private theorem p106957 : Nat.Prime 106957 := cert 106957 5 [2,2,3,3,2971] ⟨p2,p2,p3,p3,p2971,trivial⟩ (by decide +kernel)
private theorem p111253 : Nat.Prime 111253 := cert 111253 2 [2,2,3,73,127] ⟨p2,p2,p3,p73,p127,trivial⟩ (by decide +kernel)
private theorem p113153 : Nat.Prime 113153 := cert 113153 3 [2,2,2,2,2,2,2,2,2,13,17] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p13,p17,trivial⟩ (by decide +kernel)
private theorem p113647 : Nat.Prime 113647 := cert 113647 5 [2,3,13,31,47] ⟨p2,p3,p13,p31,p47,trivial⟩ (by decide +kernel)
private theorem p117773 : Nat.Prime 117773 := cert 117773 2 [2,2,29443] ⟨p2,p2,p29443,trivial⟩ (by decide +kernel)
private theorem p119237 : Nat.Prime 119237 := cert 119237 2 [2,2,13,2293] ⟨p2,p2,p13,p2293,trivial⟩ (by decide +kernel)
private theorem p124427 : Nat.Prime 124427 := cert 124427 2 [2,62213] ⟨p2,p62213,trivial⟩ (by decide +kernel)
private theorem p125617 : Nat.Prime 125617 := cert 125617 5 [2,2,2,2,3,2617] ⟨p2,p2,p2,p2,p3,p2617,trivial⟩ (by decide +kernel)
private theorem p126317 : Nat.Prime 126317 := cert 126317 2 [2,2,23,1373] ⟨p2,p2,p23,p1373,trivial⟩ (by decide +kernel)
private theorem p127033 : Nat.Prime 127033 := cert 127033 5 [2,2,2,3,67,79] ⟨p2,p2,p2,p3,p67,p79,trivial⟩ (by decide +kernel)
private theorem p128473 : Nat.Prime 128473 := cert 128473 5 [2,2,2,3,53,101] ⟨p2,p2,p2,p3,p53,p101,trivial⟩ (by decide +kernel)
private theorem p128747 : Nat.Prime 128747 := cert 128747 2 [2,64373] ⟨p2,p64373,trivial⟩ (by decide +kernel)
private theorem p133121 : Nat.Prime 133121 := cert 133121 3 [2,2,2,2,2,2,2,2,2,2,2,5,13] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p5,p13,trivial⟩ (by decide +kernel)
private theorem p133697 : Nat.Prime 133697 := cert 133697 3 [2,2,2,2,2,2,2089] ⟨p2,p2,p2,p2,p2,p2,p2089,trivial⟩ (by decide +kernel)
private theorem p134443 : Nat.Prime 134443 := cert 134443 5 [2,3,3,7,11,97] ⟨p2,p3,p3,p7,p11,p97,trivial⟩ (by decide +kernel)
private theorem p136099 : Nat.Prime 136099 := cert 136099 3 [2,3,3,7561] ⟨p2,p3,p3,p7561,trivial⟩ (by decide +kernel)
private theorem p137363 : Nat.Prime 137363 := cert 137363 2 [2,173,397] ⟨p2,p173,p397,trivial⟩ (by decide +kernel)
private theorem p137957 : Nat.Prime 137957 := cert 137957 2 [2,2,7,13,379] ⟨p2,p2,p7,p13,p379,trivial⟩ (by decide +kernel)
private theorem p139169 : Nat.Prime 139169 := cert 139169 3 [2,2,2,2,2,4349] ⟨p2,p2,p2,p2,p2,p4349,trivial⟩ (by decide +kernel)
private theorem p139753 : Nat.Prime 139753 := cert 139753 5 [2,2,2,3,3,3,647] ⟨p2,p2,p2,p3,p3,p3,p647,trivial⟩ (by decide +kernel)
private theorem p152531 : Nat.Prime 152531 := cert 152531 2 [2,5,7,2179] ⟨p2,p5,p7,p2179,trivial⟩ (by decide +kernel)
private theorem p152657 : Nat.Prime 152657 := cert 152657 3 [2,2,2,2,7,29,47] ⟨p2,p2,p2,p2,p7,p29,p47,trivial⟩ (by decide +kernel)
private theorem p153269 : Nat.Prime 153269 := cert 153269 2 [2,2,38317] ⟨p2,p2,p38317,trivial⟩ (by decide +kernel)
private theorem p153271 : Nat.Prime 153271 := cert 153271 19 [2,3,3,5,13,131] ⟨p2,p3,p3,p5,p13,p131,trivial⟩ (by decide +kernel)
private theorem p153277 : Nat.Prime 153277 := cert 153277 2 [2,2,3,53,241] ⟨p2,p2,p3,p53,p241,trivial⟩ (by decide +kernel)
private theorem p153281 : Nat.Prime 153281 := cert 153281 3 [2,2,2,2,2,2,5,479] ⟨p2,p2,p2,p2,p2,p2,p5,p479,trivial⟩ (by decide +kernel)
private theorem p153287 : Nat.Prime 153287 := cert 153287 5 [2,7,10949] ⟨p2,p7,p10949,trivial⟩ (by decide +kernel)
private theorem p154459 : Nat.Prime 154459 := cert 154459 2 [2,3,3,8581] ⟨p2,p3,p3,p8581,trivial⟩ (by decide +kernel)
private theorem p155717 : Nat.Prime 155717 := cert 155717 2 [2,2,11,3539] ⟨p2,p2,p11,p3539,trivial⟩ (by decide +kernel)
private theorem p156157 : Nat.Prime 156157 := cert 156157 6 [2,2,3,7,11,13,13] ⟨p2,p2,p3,p7,p11,p13,p13,trivial⟩ (by decide +kernel)
private theorem p156971 : Nat.Prime 156971 := cert 156971 2 [2,5,11,1427] ⟨p2,p5,p11,p1427,trivial⟩ (by decide +kernel)
private theorem p157141 : Nat.Prime 157141 := cert 157141 2 [2,2,3,3,3,3,5,97] ⟨p2,p2,p3,p3,p3,p3,p5,p97,trivial⟩ (by decide +kernel)
private theorem p158113 : Nat.Prime 158113 := cert 158113 5 [2,2,2,2,2,3,3,3,3,61] ⟨p2,p2,p2,p2,p2,p3,p3,p3,p3,p61,trivial⟩ (by decide +kernel)
private theorem p159233 : Nat.Prime 159233 := cert 159233 3 [2,2,2,2,2,2,2,2,2,311] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p311,trivial⟩ (by decide +kernel)
private theorem p159739 : Nat.Prime 159739 := cert 159739 22 [2,3,79,337] ⟨p2,p3,p79,p337,trivial⟩ (by decide +kernel)
private theorem p161543 : Nat.Prime 161543 := cert 161543 5 [2,37,37,59] ⟨p2,p37,p37,p59,trivial⟩ (by decide +kernel)
private theorem p162011 : Nat.Prime 162011 := cert 162011 2 [2,5,17,953] ⟨p2,p5,p17,p953,trivial⟩ (by decide +kernel)
private theorem p163909 : Nat.Prime 163909 := cert 163909 10 [2,2,3,3,29,157] ⟨p2,p2,p3,p3,p29,p157,trivial⟩ (by decide +kernel)
private theorem p164023 : Nat.Prime 164023 := cert 164023 3 [2,3,27337] ⟨p2,p3,p27337,trivial⟩ (by decide +kernel)
private theorem p167309 : Nat.Prime 167309 := cert 167309 2 [2,2,151,277] ⟨p2,p2,p151,p277,trivial⟩ (by decide +kernel)
private theorem p170447 : Nat.Prime 170447 := cert 170447 5 [2,85223] ⟨p2,p85223,trivial⟩ (by decide +kernel)
private theorem p174259 : Nat.Prime 174259 := cert 174259 2 [2,3,3,3,7,461] ⟨p2,p3,p3,p3,p7,p461,trivial⟩ (by decide +kernel)
private theorem p175261 : Nat.Prime 175261 := cert 175261 10 [2,2,3,5,23,127] ⟨p2,p2,p3,p5,p23,p127,trivial⟩ (by decide +kernel)
private theorem p175403 : Nat.Prime 175403 := cert 175403 2 [2,87701] ⟨p2,p87701,trivial⟩ (by decide +kernel)
private theorem p175939 : Nat.Prime 175939 := cert 175939 2 [2,3,7,59,71] ⟨p2,p3,p7,p59,p71,trivial⟩ (by decide +kernel)
private theorem p177301 : Nat.Prime 177301 := cert 177301 2 [2,2,3,3,5,5,197] ⟨p2,p2,p3,p3,p5,p5,p197,trivial⟩ (by decide +kernel)
private theorem p178903 : Nat.Prime 178903 := cert 178903 3 [2,3,3,3,3313] ⟨p2,p3,p3,p3,p3313,trivial⟩ (by decide +kernel)
private theorem p181243 : Nat.Prime 181243 := cert 181243 5 [2,3,3,10069] ⟨p2,p3,p3,p10069,trivial⟩ (by decide +kernel)
private theorem p185441 : Nat.Prime 185441 := cert 185441 3 [2,2,2,2,2,5,19,61] ⟨p2,p2,p2,p2,p2,p5,p19,p61,trivial⟩ (by decide +kernel)
private theorem p185467 : Nat.Prime 185467 := cert 185467 7 [2,3,30911] ⟨p2,p3,p30911,trivial⟩ (by decide +kernel)
private theorem p186689 : Nat.Prime 186689 := cert 186689 3 [2,2,2,2,2,2,2917] ⟨p2,p2,p2,p2,p2,p2,p2917,trivial⟩ (by decide +kernel)
private theorem p190997 : Nat.Prime 190997 := cert 190997 2 [2,2,13,3673] ⟨p2,p2,p13,p3673,trivial⟩ (by decide +kernel)
private theorem p195253 : Nat.Prime 195253 := cert 195253 2 [2,2,3,53,307] ⟨p2,p2,p3,p53,p307,trivial⟩ (by decide +kernel)
private theorem p195967 : Nat.Prime 195967 := cert 195967 5 [2,3,3,3,19,191] ⟨p2,p3,p3,p3,p19,p191,trivial⟩ (by decide +kernel)
private theorem p196799 : Nat.Prime 196799 := cert 196799 7 [2,7,14057] ⟨p2,p7,p14057,trivial⟩ (by decide +kernel)
private theorem p200891 : Nat.Prime 200891 := cert 200891 2 [2,5,20089] ⟨p2,p5,p20089,trivial⟩ (by decide +kernel)
private theorem p201791 : Nat.Prime 201791 := cert 201791 7 [2,5,17,1187] ⟨p2,p5,p17,p1187,trivial⟩ (by decide +kernel)
private theorem p202661 : Nat.Prime 202661 := cert 202661 2 [2,2,5,10133] ⟨p2,p2,p5,p10133,trivial⟩ (by decide +kernel)
private theorem p212633 : Nat.Prime 212633 := cert 212633 3 [2,2,2,7,3797] ⟨p2,p2,p2,p7,p3797,trivial⟩ (by decide +kernel)
private theorem p213919 : Nat.Prime 213919 := cert 213919 3 [2,3,101,353] ⟨p2,p3,p101,p353,trivial⟩ (by decide +kernel)
private theorem p214783 : Nat.Prime 214783 := cert 214783 5 [2,3,35797] ⟨p2,p3,p35797,trivial⟩ (by decide +kernel)
private theorem p218843 : Nat.Prime 218843 := cert 218843 2 [2,13,19,443] ⟨p2,p13,p19,p443,trivial⟩ (by decide +kernel)
private theorem p219517 : Nat.Prime 219517 := cert 219517 2 [2,2,3,11,1663] ⟨p2,p2,p3,p11,p1663,trivial⟩ (by decide +kernel)
private theorem p219523 : Nat.Prime 219523 := cert 219523 2 [2,3,36587] ⟨p2,p3,p36587,trivial⟩ (by decide +kernel)
private theorem p219529 : Nat.Prime 219529 := cert 219529 11 [2,2,2,3,3,3049] ⟨p2,p2,p2,p3,p3,p3049,trivial⟩ (by decide +kernel)
private theorem p219533 : Nat.Prime 219533 := cert 219533 2 [2,2,71,773] ⟨p2,p2,p71,p773,trivial⟩ (by decide +kernel)
private theorem p223507 : Nat.Prime 223507 := cert 223507 11 [2,3,3,3,4139] ⟨p2,p3,p3,p3,p4139,trivial⟩ (by decide +kernel)
private theorem p227569 : Nat.Prime 227569 := cert 227569 7 [2,2,2,2,3,11,431] ⟨p2,p2,p2,p2,p3,p11,p431,trivial⟩ (by decide +kernel)
private theorem p228469 : Nat.Prime 228469 := cert 228469 6 [2,2,3,79,241] ⟨p2,p2,p3,p79,p241,trivial⟩ (by decide +kernel)
private theorem p229093 : Nat.Prime 229093 := cert 229093 2 [2,2,3,17,1123] ⟨p2,p2,p3,p17,p1123,trivial⟩ (by decide +kernel)
private theorem p233251 : Nat.Prime 233251 := cert 233251 2 [2,3,5,5,5,311] ⟨p2,p3,p5,p5,p5,p311,trivial⟩ (by decide +kernel)
private theorem p234139 : Nat.Prime 234139 := cert 234139 2 [2,3,39023] ⟨p2,p3,p39023,trivial⟩ (by decide +kernel)
private theorem p237571 : Nat.Prime 237571 := cert 237571 2 [2,3,5,7919] ⟨p2,p3,p5,p7919,trivial⟩ (by decide +kernel)
private theorem p242257 : Nat.Prime 242257 := cert 242257 5 [2,2,2,2,3,7,7,103] ⟨p2,p2,p2,p2,p3,p7,p7,p103,trivial⟩ (by decide +kernel)
private theorem p247781 : Nat.Prime 247781 := cert 247781 2 [2,2,5,13,953] ⟨p2,p2,p5,p13,p953,trivial⟩ (by decide +kernel)
private theorem p248719 : Nat.Prime 248719 := cert 248719 3 [2,3,41453] ⟨p2,p3,p41453,trivial⟩ (by decide +kernel)
private theorem p260527 : Nat.Prime 260527 := cert 260527 5 [2,3,7,6203] ⟨p2,p3,p7,p6203,trivial⟩ (by decide +kernel)
private theorem p262253 : Nat.Prime 262253 := cert 262253 2 [2,2,65563] ⟨p2,p2,p65563,trivial⟩ (by decide +kernel)
private theorem p263803 : Nat.Prime 263803 := cert 263803 2 [2,3,7,11,571] ⟨p2,p3,p7,p11,p571,trivial⟩ (by decide +kernel)
private theorem p265861 : Nat.Prime 265861 := cert 265861 6 [2,2,3,3,5,7,211] ⟨p2,p2,p3,p3,p5,p7,p211,trivial⟩ (by decide +kernel)
private theorem p267749 : Nat.Prime 267749 := cert 267749 2 [2,2,13,19,271] ⟨p2,p2,p13,p19,p271,trivial⟩ (by decide +kernel)
private theorem p275911 : Nat.Prime 275911 := cert 275911 23 [2,3,5,17,541] ⟨p2,p3,p5,p17,p541,trivial⟩ (by decide +kernel)
private theorem p278543 : Nat.Prime 278543 := cert 278543 5 [2,11,11,1151] ⟨p2,p11,p11,p1151,trivial⟩ (by decide +kernel)
private theorem p278623 : Nat.Prime 278623 := cert 278623 3 [2,3,3,23,673] ⟨p2,p3,p3,p23,p673,trivial⟩ (by decide +kernel)
private theorem p284023 : Nat.Prime 284023 := cert 284023 5 [2,3,3,31,509] ⟨p2,p3,p3,p31,p509,trivial⟩ (by decide +kernel)
private theorem p284747 : Nat.Prime 284747 := cert 284747 2 [2,7,11,43,43] ⟨p2,p7,p11,p43,p43,trivial⟩ (by decide +kernel)
private theorem p299147 : Nat.Prime 299147 := cert 299147 2 [2,373,401] ⟨p2,p373,p401,trivial⟩ (by decide +kernel)
private theorem p303299 : Nat.Prime 303299 := cert 303299 2 [2,139,1091] ⟨p2,p139,p1091,trivial⟩ (by decide +kernel)
private theorem p308923 : Nat.Prime 308923 := cert 308923 2 [2,3,51487] ⟨p2,p3,p51487,trivial⟩ (by decide +kernel)
private theorem p308927 : Nat.Prime 308927 := cert 308927 5 [2,83,1861] ⟨p2,p83,p1861,trivial⟩ (by decide +kernel)
private theorem p308929 : Nat.Prime 308929 := cert 308929 7 [2,2,2,2,2,2,3,1609] ⟨p2,p2,p2,p2,p2,p2,p3,p1609,trivial⟩ (by decide +kernel)
private theorem p308933 : Nat.Prime 308933 := cert 308933 2 [2,2,13,13,457] ⟨p2,p2,p13,p13,p457,trivial⟩ (by decide +kernel)
private theorem p308939 : Nat.Prime 308939 := cert 308939 2 [2,7,22067] ⟨p2,p7,p22067,trivial⟩ (by decide +kernel)
private theorem p317489 : Nat.Prime 317489 := cert 317489 3 [2,2,2,2,19843] ⟨p2,p2,p2,p2,p19843,trivial⟩ (by decide +kernel)
private theorem p318467 : Nat.Prime 318467 := cert 318467 2 [2,159233] ⟨p2,p159233,trivial⟩ (by decide +kernel)
private theorem p318793 : Nat.Prime 318793 := cert 318793 7 [2,2,2,3,37,359] ⟨p2,p2,p2,p3,p37,p359,trivial⟩ (by decide +kernel)
private theorem p323087 : Nat.Prime 323087 := cert 323087 5 [2,161543] ⟨p2,p161543,trivial⟩ (by decide +kernel)
private theorem p323647 : Nat.Prime 323647 := cert 323647 3 [2,3,17,19,167] ⟨p2,p3,p17,p19,p167,trivial⟩ (by decide +kernel)
private theorem p326083 : Nat.Prime 326083 := cert 326083 2 [2,3,54347] ⟨p2,p3,p54347,trivial⟩ (by decide +kernel)
private theorem p330433 : Nat.Prime 330433 := cert 330433 7 [2,2,2,2,2,2,3,1721] ⟨p2,p2,p2,p2,p2,p2,p3,p1721,trivial⟩ (by decide +kernel)
private theorem p340897 : Nat.Prime 340897 := cert 340897 5 [2,2,2,2,2,3,53,67] ⟨p2,p2,p2,p2,p2,p3,p53,p67,trivial⟩ (by decide +kernel)
private theorem p340903 : Nat.Prime 340903 := cert 340903 5 [2,3,3,3,59,107] ⟨p2,p3,p3,p3,p59,p107,trivial⟩ (by decide +kernel)
private theorem p340909 : Nat.Prime 340909 := cert 340909 2 [2,2,3,28409] ⟨p2,p2,p3,p28409,trivial⟩ (by decide +kernel)
private theorem p340913 : Nat.Prime 340913 := cert 340913 3 [2,2,2,2,11,13,149] ⟨p2,p2,p2,p2,p11,p13,p149,trivial⟩ (by decide +kernel)
private theorem p340919 : Nat.Prime 340919 := cert 340919 13 [2,17,37,271] ⟨p2,p17,p37,p271,trivial⟩ (by decide +kernel)
private theorem p340927 : Nat.Prime 340927 := cert 340927 3 [2,3,56821] ⟨p2,p3,p56821,trivial⟩ (by decide +kernel)
private theorem p340931 : Nat.Prime 340931 := cert 340931 2 [2,5,103,331] ⟨p2,p5,p103,p331,trivial⟩ (by decide +kernel)
private theorem p340933 : Nat.Prime 340933 := cert 340933 11 [2,2,3,28411] ⟨p2,p2,p3,p28411,trivial⟩ (by decide +kernel)
private theorem p340937 : Nat.Prime 340937 := cert 340937 5 [2,2,2,19,2243] ⟨p2,p2,p2,p19,p2243,trivial⟩ (by decide +kernel)
private theorem p340939 : Nat.Prime 340939 := cert 340939 11 [2,3,3,13,31,47] ⟨p2,p3,p3,p13,p31,p47,trivial⟩ (by decide +kernel)
private theorem p348889 : Nat.Prime 348889 := cert 348889 11 [2,2,2,3,14537] ⟨p2,p2,p2,p3,p14537,trivial⟩ (by decide +kernel)
private theorem p352753 : Nat.Prime 352753 := cert 352753 10 [2,2,2,2,3,7349] ⟨p2,p2,p2,p2,p3,p7349,trivial⟩ (by decide +kernel)
private theorem p353429 : Nat.Prime 353429 := cert 353429 2 [2,2,149,593] ⟨p2,p2,p149,p593,trivial⟩ (by decide +kernel)
private theorem p359129 : Nat.Prime 359129 := cert 359129 6 [2,2,2,7,11,11,53] ⟨p2,p2,p2,p7,p11,p11,p53,trivial⟩ (by decide +kernel)
private theorem p367309 : Nat.Prime 367309 := cert 367309 6 [2,2,3,3,3,19,179] ⟨p2,p2,p3,p3,p3,p19,p179,trivial⟩ (by decide +kernel)
private theorem p371083 : Nat.Prime 371083 := cert 371083 5 [2,3,23,2689] ⟨p2,p3,p23,p2689,trivial⟩ (by decide +kernel)
private theorem p377653 : Nat.Prime 377653 := cert 377653 2 [2,2,3,11,2861] ⟨p2,p2,p3,p11,p2861,trivial⟩ (by decide +kernel)
private theorem p386621 : Nat.Prime 386621 := cert 386621 2 [2,2,5,13,1487] ⟨p2,p2,p5,p13,p1487,trivial⟩ (by decide +kernel)
private theorem p393571 : Nat.Prime 393571 := cert 393571 2 [2,3,3,5,4373] ⟨p2,p3,p3,p5,p4373,trivial⟩ (by decide +kernel)
private theorem p393577 : Nat.Prime 393577 := cert 393577 5 [2,2,2,3,23,23,31] ⟨p2,p2,p2,p3,p23,p23,p31,trivial⟩ (by decide +kernel)
private theorem p393581 : Nat.Prime 393581 := cert 393581 2 [2,2,5,11,1789] ⟨p2,p2,p5,p11,p1789,trivial⟩ (by decide +kernel)
private theorem p393583 : Nat.Prime 393583 := cert 393583 3 [2,3,7,9371] ⟨p2,p3,p7,p9371,trivial⟩ (by decide +kernel)
private theorem p393587 : Nat.Prime 393587 := cert 393587 2 [2,83,2371] ⟨p2,p83,p2371,trivial⟩ (by decide +kernel)
private theorem p393593 : Nat.Prime 393593 := cert 393593 3 [2,2,2,49199] ⟨p2,p2,p2,p49199,trivial⟩ (by decide +kernel)
private theorem p398771 : Nat.Prime 398771 := cert 398771 2 [2,5,39877] ⟨p2,p5,p39877,trivial⟩ (by decide +kernel)
private theorem p409289 : Nat.Prime 409289 := cert 409289 3 [2,2,2,11,4651] ⟨p2,p2,p2,p11,p4651,trivial⟩ (by decide +kernel)
private theorem p409753 : Nat.Prime 409753 := cert 409753 10 [2,2,2,3,3,3,7,271] ⟨p2,p2,p2,p3,p3,p3,p7,p271,trivial⟩ (by decide +kernel)
private theorem p415189 : Nat.Prime 415189 := cert 415189 2 [2,2,3,3,19,607] ⟨p2,p2,p3,p3,p19,p607,trivial⟩ (by decide +kernel)
private theorem p424709 : Nat.Prime 424709 := cert 424709 2 [2,2,89,1193] ⟨p2,p2,p89,p1193,trivial⟩ (by decide +kernel)
private theorem p435317 : Nat.Prime 435317 := cert 435317 2 [2,2,7,7,2221] ⟨p2,p2,p7,p7,p2221,trivial⟩ (by decide +kernel)
private theorem p454387 : Nat.Prime 454387 := cert 454387 2 [2,3,75731] ⟨p2,p3,p75731,trivial⟩ (by decide +kernel)
private theorem p495563 : Nat.Prime 495563 := cert 495563 2 [2,247781] ⟨p2,p247781,trivial⟩ (by decide +kernel)
private theorem p532639 : Nat.Prime 532639 := cert 532639 3 [2,3,3,127,233] ⟨p2,p3,p3,p127,p233,trivial⟩ (by decide +kernel)
private theorem p545641 : Nat.Prime 545641 := cert 545641 13 [2,2,2,3,5,4547] ⟨p2,p2,p2,p3,p5,p4547,trivial⟩ (by decide +kernel)
private theorem p548897 : Nat.Prime 548897 := cert 548897 5 [2,2,2,2,2,17,1009] ⟨p2,p2,p2,p2,p2,p17,p1009,trivial⟩ (by decide +kernel)
private theorem p561943 : Nat.Prime 561943 := cert 561943 3 [2,3,3,31219] ⟨p2,p3,p3,p31219,trivial⟩ (by decide +kernel)
private theorem p578839 : Nat.Prime 578839 := cert 578839 3 [2,3,13,41,181] ⟨p2,p3,p13,p41,p181,trivial⟩ (by decide +kernel)
private theorem p592237 : Nat.Prime 592237 := cert 592237 5 [2,2,3,3,16451] ⟨p2,p2,p3,p3,p16451,trivial⟩ (by decide +kernel)
private theorem p606857 : Nat.Prime 606857 := cert 606857 3 [2,2,2,31,2447] ⟨p2,p2,p2,p31,p2447,trivial⟩ (by decide +kernel)
private theorem p607307 : Nat.Prime 607307 := cert 607307 2 [2,7,7,6197] ⟨p2,p7,p7,p6197,trivial⟩ (by decide +kernel)
private theorem p630193 : Nat.Prime 630193 := cert 630193 5 [2,2,2,2,3,19,691] ⟨p2,p2,p2,p2,p3,p19,p691,trivial⟩ (by decide +kernel)
private theorem p634573 : Nat.Prime 634573 := cert 634573 5 [2,2,3,3,17627] ⟨p2,p2,p3,p3,p17627,trivial⟩ (by decide +kernel)
private theorem p650329 : Nat.Prime 650329 := cert 650329 17 [2,2,2,3,7,7,7,79] ⟨p2,p2,p2,p3,p7,p7,p7,p79,trivial⟩ (by decide +kernel)
private theorem p665761 : Nat.Prime 665761 := cert 665761 7 [2,2,2,2,2,3,5,19,73] ⟨p2,p2,p2,p2,p2,p3,p5,p19,p73,trivial⟩ (by decide +kernel)
private theorem p669241 : Nat.Prime 669241 := cert 669241 28 [2,2,2,3,3,5,11,13,13] ⟨p2,p2,p2,p3,p3,p5,p11,p13,p13,trivial⟩ (by decide +kernel)
private theorem p676903 : Nat.Prime 676903 := cert 676903 3 [2,3,101,1117] ⟨p2,p3,p101,p1117,trivial⟩ (by decide +kernel)
private theorem p677959 : Nat.Prime 677959 := cert 677959 6 [2,3,19,19,313] ⟨p2,p3,p19,p19,p313,trivial⟩ (by decide +kernel)
private theorem p697211 : Nat.Prime 697211 := cert 697211 6 [2,5,113,617] ⟨p2,p5,p113,p617,trivial⟩ (by decide +kernel)
private theorem p706369 : Nat.Prime 706369 := cert 706369 7 [2,2,2,2,2,2,3,13,283] ⟨p2,p2,p2,p2,p2,p2,p3,p13,p283,trivial⟩ (by decide +kernel)
private theorem p734113 : Nat.Prime 734113 := cert 734113 5 [2,2,2,2,2,3,3,2549] ⟨p2,p2,p2,p2,p2,p3,p3,p2549,trivial⟩ (by decide +kernel)
private theorem p741847 : Nat.Prime 741847 := cert 741847 5 [2,3,7,17,1039] ⟨p2,p3,p7,p17,p1039,trivial⟩ (by decide +kernel)
private theorem p741857 : Nat.Prime 741857 := cert 741857 3 [2,2,2,2,2,97,239] ⟨p2,p2,p2,p2,p2,p97,p239,trivial⟩ (by decide +kernel)
private theorem p741859 : Nat.Prime 741859 := cert 741859 2 [2,3,13,9511] ⟨p2,p3,p13,p9511,trivial⟩ (by decide +kernel)
private theorem p741869 : Nat.Prime 741869 := cert 741869 2 [2,2,185467] ⟨p2,p2,p185467,trivial⟩ (by decide +kernel)
private theorem p741877 : Nat.Prime 741877 := cert 741877 2 [2,2,3,211,293] ⟨p2,p2,p3,p211,p293,trivial⟩ (by decide +kernel)
private theorem p754207 : Nat.Prime 754207 := cert 754207 6 [2,3,337,373] ⟨p2,p3,p337,p373,trivial⟩ (by decide +kernel)
private theorem p761441 : Nat.Prime 761441 := cert 761441 3 [2,2,2,2,2,5,4759] ⟨p2,p2,p2,p2,p2,p5,p4759,trivial⟩ (by decide +kernel)
private theorem p770839 : Nat.Prime 770839 := cert 770839 3 [2,3,128473] ⟨p2,p3,p128473,trivial⟩ (by decide +kernel)
private theorem p770927 : Nat.Prime 770927 := cert 770927 5 [2,13,149,199] ⟨p2,p13,p149,p199,trivial⟩ (by decide +kernel)
private theorem p771877 : Nat.Prime 771877 := cert 771877 5 [2,2,3,3,3,7,1021] ⟨p2,p2,p3,p3,p3,p7,p1021,trivial⟩ (by decide +kernel)
private theorem p781997 : Nat.Prime 781997 := cert 781997 2 [2,2,137,1427] ⟨p2,p2,p137,p1427,trivial⟩ (by decide +kernel)
private theorem p794831 : Nat.Prime 794831 := cert 794831 7 [2,5,61,1303] ⟨p2,p5,p61,p1303,trivial⟩ (by decide +kernel)
private theorem p797549 : Nat.Prime 797549 := cert 797549 3 [2,2,23,8669] ⟨p2,p2,p23,p8669,trivial⟩ (by decide +kernel)
private theorem p797551 : Nat.Prime 797551 := cert 797551 3 [2,3,5,5,13,409] ⟨p2,p3,p5,p5,p13,p409,trivial⟩ (by decide +kernel)
private theorem p797557 : Nat.Prime 797557 := cert 797557 5 [2,2,3,66463] ⟨p2,p2,p3,p66463,trivial⟩ (by decide +kernel)
private theorem p797561 : Nat.Prime 797561 := cert 797561 6 [2,2,2,5,127,157] ⟨p2,p2,p2,p5,p127,p157,trivial⟩ (by decide +kernel)
private theorem p797567 : Nat.Prime 797567 := cert 797567 5 [2,7,11,5179] ⟨p2,p7,p11,p5179,trivial⟩ (by decide +kernel)
private theorem p797569 : Nat.Prime 797569 := cert 797569 7 [2,2,2,2,2,2,2,3,31,67] ⟨p2,p2,p2,p2,p2,p2,p2,p3,p31,p67,trivial⟩ (by decide +kernel)
private theorem p797579 : Nat.Prime 797579 := cert 797579 6 [2,107,3727] ⟨p2,p107,p3727,trivial⟩ (by decide +kernel)
private theorem p797581 : Nat.Prime 797581 := cert 797581 6 [2,2,3,3,3,5,7,211] ⟨p2,p2,p3,p3,p3,p5,p7,p211,trivial⟩ (by decide +kernel)
private theorem p807509 : Nat.Prime 807509 := cert 807509 2 [2,2,13,53,293] ⟨p2,p2,p13,p53,p293,trivial⟩ (by decide +kernel)
private theorem p814717 : Nat.Prime 814717 := cert 814717 13 [2,2,3,3,7,53,61] ⟨p2,p2,p3,p3,p7,p53,p61,trivial⟩ (by decide +kernel)
private theorem p823447 : Nat.Prime 823447 := cert 823447 3 [2,3,3,3,3,13,17,23] ⟨p2,p3,p3,p3,p3,p13,p17,p23,trivial⟩ (by decide +kernel)
private theorem p824179 : Nat.Prime 824179 := cert 824179 2 [2,3,137363] ⟨p2,p3,p137363,trivial⟩ (by decide +kernel)
private theorem p837847 : Nat.Prime 837847 := cert 837847 3 [2,3,3,89,523] ⟨p2,p3,p3,p89,p523,trivial⟩ (by decide +kernel)
private theorem p838421 : Nat.Prime 838421 := cert 838421 2 [2,2,5,11,37,103] ⟨p2,p2,p5,p11,p37,p103,trivial⟩ (by decide +kernel)
private theorem p838667 : Nat.Prime 838667 := cert 838667 2 [2,107,3919] ⟨p2,p107,p3919,trivial⟩ (by decide +kernel)
private theorem p882961 : Nat.Prime 882961 := cert 882961 11 [2,2,2,2,3,5,13,283] ⟨p2,p2,p2,p2,p3,p5,p13,p283,trivial⟩ (by decide +kernel)
private theorem p885791 : Nat.Prime 885791 := cert 885791 14 [2,5,283,313] ⟨p2,p5,p283,p313,trivial⟩ (by decide +kernel)
private theorem p894689 : Nat.Prime 894689 := cert 894689 3 [2,2,2,2,2,73,383] ⟨p2,p2,p2,p2,p2,p73,p383,trivial⟩ (by decide +kernel)
private theorem p936557 : Nat.Prime 936557 := cert 936557 2 [2,2,234139] ⟨p2,p2,p234139,trivial⟩ (by decide +kernel)
private theorem p954599 : Nat.Prime 954599 := cert 954599 7 [2,19,25121] ⟨p2,p19,p25121,trivial⟩ (by decide +kernel)
private theorem p1042109 : Nat.Prime 1042109 := cert 1042109 2 [2,2,260527] ⟨p2,p2,p260527,trivial⟩ (by decide +kernel)
private theorem p1048583 : Nat.Prime 1048583 := cert 1048583 5 [2,29,101,179] ⟨p2,p29,p101,p179,trivial⟩ (by decide +kernel)
private theorem p1059067 : Nat.Prime 1059067 := cert 1059067 3 [2,3,3,17,3461] ⟨p2,p3,p3,p17,p3461,trivial⟩ (by decide +kernel)
private theorem p1069543 : Nat.Prime 1069543 := cert 1069543 3 [2,3,3,59419] ⟨p2,p3,p3,p59419,trivial⟩ (by decide +kernel)
private theorem p1069547 : Nat.Prime 1069547 := cert 1069547 2 [2,23,23251] ⟨p2,p23,p23251,trivial⟩ (by decide +kernel)
private theorem p1069553 : Nat.Prime 1069553 := cert 1069553 3 [2,2,2,2,11,59,103] ⟨p2,p2,p2,p2,p11,p59,p103,trivial⟩ (by decide +kernel)
private theorem p1069561 : Nat.Prime 1069561 := cert 1069561 7 [2,2,2,3,3,5,2971] ⟨p2,p2,p2,p3,p3,p5,p2971,trivial⟩ (by decide +kernel)
private theorem p1069571 : Nat.Prime 1069571 := cert 1069571 2 [2,5,106957] ⟨p2,p5,p106957,trivial⟩ (by decide +kernel)
private theorem p1069573 : Nat.Prime 1069573 := cert 1069573 5 [2,2,3,7,7,17,107] ⟨p2,p2,p3,p7,p7,p17,p107,trivial⟩ (by decide +kernel)
private theorem p1069577 : Nat.Prime 1069577 := cert 1069577 3 [2,2,2,133697] ⟨p2,p2,p2,p133697,trivial⟩ (by decide +kernel)
private theorem p1069583 : Nat.Prime 1069583 := cert 1069583 5 [2,43,12437] ⟨p2,p43,p12437,trivial⟩ (by decide +kernel)
private theorem p1069591 : Nat.Prime 1069591 := cert 1069591 12 [2,3,5,101,353] ⟨p2,p3,p5,p101,p353,trivial⟩ (by decide +kernel)
private theorem p1105823 : Nat.Prime 1105823 := cert 1105823 5 [2,719,769] ⟨p2,p719,p769,trivial⟩ (by decide +kernel)
private theorem p1114681 : Nat.Prime 1114681 := cert 1114681 22 [2,2,2,3,5,7,1327] ⟨p2,p2,p2,p3,p5,p7,p1327,trivial⟩ (by decide +kernel)
private theorem p1131547 : Nat.Prime 1131547 := cert 1131547 5 [2,3,13,89,163] ⟨p2,p3,p13,p89,p163,trivial⟩ (by decide +kernel)
private theorem p1197359 : Nat.Prime 1197359 := cert 1197359 7 [2,83,7213] ⟨p2,p83,p7213,trivial⟩ (by decide +kernel)
private theorem p1209281 : Nat.Prime 1209281 := cert 1209281 3 [2,2,2,2,2,2,5,3779] ⟨p2,p2,p2,p2,p2,p2,p5,p3779,trivial⟩ (by decide +kernel)
private theorem p1224703 : Nat.Prime 1224703 := cert 1224703 3 [2,3,3,19,3581] ⟨p2,p3,p3,p19,p3581,trivial⟩ (by decide +kernel)
private theorem p1226779 : Nat.Prime 1226779 := cert 1226779 2 [2,3,7,29209] ⟨p2,p3,p7,p29209,trivial⟩ (by decide +kernel)
private theorem p1226783 : Nat.Prime 1226783 := cert 1226783 5 [2,167,3673] ⟨p2,p167,p3673,trivial⟩ (by decide +kernel)
private theorem p1226789 : Nat.Prime 1226789 := cert 1226789 2 [2,2,17,18041] ⟨p2,p2,p17,p18041,trivial⟩ (by decide +kernel)
private theorem p1226801 : Nat.Prime 1226801 := cert 1226801 3 [2,2,2,2,5,5,3067] ⟨p2,p2,p2,p2,p5,p5,p3067,trivial⟩ (by decide +kernel)
private theorem p1226803 : Nat.Prime 1226803 := cert 1226803 2 [2,3,41,4987] ⟨p2,p3,p41,p4987,trivial⟩ (by decide +kernel)
private theorem p1226807 : Nat.Prime 1226807 := cert 1226807 5 [2,7,87629] ⟨p2,p7,p87629,trivial⟩ (by decide +kernel)
private theorem p1226821 : Nat.Prime 1226821 := cert 1226821 2 [2,2,3,5,7,23,127] ⟨p2,p2,p3,p5,p7,p23,p127,trivial⟩ (by decide +kernel)
private theorem p1269167 : Nat.Prime 1269167 := cert 1269167 5 [2,61,101,103] ⟨p2,p61,p101,p103,trivial⟩ (by decide +kernel)
private theorem p1281809 : Nat.Prime 1281809 := cert 1281809 3 [2,2,2,2,11,7283] ⟨p2,p2,p2,p2,p11,p7283,trivial⟩ (by decide +kernel)
private theorem p1288699 : Nat.Prime 1288699 := cert 1288699 2 [2,3,214783] ⟨p2,p3,p214783,trivial⟩ (by decide +kernel)
private theorem p1307069 : Nat.Prime 1307069 := cert 1307069 2 [2,2,7,46681] ⟨p2,p2,p7,p46681,trivial⟩ (by decide +kernel)
private theorem p1336273 : Nat.Prime 1336273 := cert 1336273 5 [2,2,2,2,3,7,41,97] ⟨p2,p2,p2,p2,p3,p7,p41,p97,trivial⟩ (by decide +kernel)
private theorem p1338443 : Nat.Prime 1338443 := cert 1338443 2 [2,7,95603] ⟨p2,p7,p95603,trivial⟩ (by decide +kernel)
private theorem p1338451 : Nat.Prime 1338451 := cert 1338451 3 [2,3,5,5,8923] ⟨p2,p3,p5,p5,p8923,trivial⟩ (by decide +kernel)
private theorem p1338457 : Nat.Prime 1338457 := cert 1338457 10 [2,2,2,3,7,31,257] ⟨p2,p2,p2,p3,p7,p31,p257,trivial⟩ (by decide +kernel)
private theorem p1338473 : Nat.Prime 1338473 := cert 1338473 3 [2,2,2,167309] ⟨p2,p2,p2,p167309,trivial⟩ (by decide +kernel)
private theorem p1338479 : Nat.Prime 1338479 := cert 1338479 7 [2,17,39367] ⟨p2,p17,p39367,trivial⟩ (by decide +kernel)
private theorem p1338481 : Nat.Prime 1338481 := cert 1338481 17 [2,2,2,2,3,3,5,11,13,13] ⟨p2,p2,p2,p2,p3,p3,p5,p11,p13,p13,trivial⟩ (by decide +kernel)
private theorem p1339187 : Nat.Prime 1339187 := cert 1339187 2 [2,661,1013] ⟨p2,p661,p1013,trivial⟩ (by decide +kernel)
private theorem p1412753 : Nat.Prime 1412753 := cert 1412753 3 [2,2,2,2,11,23,349] ⟨p2,p2,p2,p2,p11,p23,p349,trivial⟩ (by decide +kernel)
private theorem p1499857 : Nat.Prime 1499857 := cert 1499857 5 [2,2,2,2,3,31247] ⟨p2,p2,p2,p2,p3,p31247,trivial⟩ (by decide +kernel)
private theorem p1512253 : Nat.Prime 1512253 := cert 1512253 2 [2,2,3,3,7,17,353] ⟨p2,p2,p3,p3,p7,p17,p353,trivial⟩ (by decide +kernel)
private theorem p1555661 : Nat.Prime 1555661 := cert 1555661 2 [2,2,5,77783] ⟨p2,p2,p5,p77783,trivial⟩ (by decide +kernel)
private theorem p1589663 : Nat.Prime 1589663 := cert 1589663 5 [2,794831] ⟨p2,p794831,trivial⟩ (by decide +kernel)
private theorem p1589669 : Nat.Prime 1589669 := cert 1589669 2 [2,2,23,37,467] ⟨p2,p2,p23,p37,p467,trivial⟩ (by decide +kernel)
private theorem p1589671 : Nat.Prime 1589671 := cert 1589671 3 [2,3,3,5,17,1039] ⟨p2,p3,p3,p5,p17,p1039,trivial⟩ (by decide +kernel)
private theorem p1589677 : Nat.Prime 1589677 := cert 1589677 2 [2,2,3,11,12043] ⟨p2,p2,p3,p11,p12043,trivial⟩ (by decide +kernel)
private theorem p1589683 : Nat.Prime 1589683 := cert 1589683 2 [2,3,53,4999] ⟨p2,p3,p53,p4999,trivial⟩ (by decide +kernel)
private theorem p1589689 : Nat.Prime 1589689 := cert 1589689 7 [2,2,2,3,3,22079] ⟨p2,p2,p2,p3,p3,p22079,trivial⟩ (by decide +kernel)
private theorem p1589701 : Nat.Prime 1589701 := cert 1589701 2 [2,2,3,5,5,7,757] ⟨p2,p2,p3,p5,p5,p7,p757,trivial⟩ (by decide +kernel)
private theorem p1589713 : Nat.Prime 1589713 := cert 1589713 7 [2,2,2,2,3,33119] ⟨p2,p2,p2,p2,p3,p33119,trivial⟩ (by decide +kernel)
private theorem p1597391 : Nat.Prime 1597391 := cert 1597391 11 [2,5,159739] ⟨p2,p5,p159739,trivial⟩ (by decide +kernel)
private theorem p1610561 : Nat.Prime 1610561 := cert 1610561 3 [2,2,2,2,2,2,5,7,719] ⟨p2,p2,p2,p2,p2,p2,p5,p7,p719,trivial⟩ (by decide +kernel)
private theorem p1669097 : Nat.Prime 1669097 := cert 1669097 3 [2,2,2,11,13,1459] ⟨p2,p2,p2,p11,p13,p1459,trivial⟩ (by decide +kernel)
private theorem p1674667 : Nat.Prime 1674667 := cert 1674667 5 [2,3,3,7,13291] ⟨p2,p3,p3,p7,p13291,trivial⟩ (by decide +kernel)
private theorem p1693511 : Nat.Prime 1693511 := cert 1693511 14 [2,5,7,13,1861] ⟨p2,p5,p7,p13,p1861,trivial⟩ (by decide +kernel)
private theorem p1753069 : Nat.Prime 1753069 := cert 1753069 2 [2,2,3,139,1051] ⟨p2,p2,p3,p139,p1051,trivial⟩ (by decide +kernel)
private theorem p1789343 : Nat.Prime 1789343 := cert 1789343 5 [2,71,12601] ⟨p2,p71,p12601,trivial⟩ (by decide +kernel)
private theorem p1789349 : Nat.Prime 1789349 := cert 1789349 2 [2,2,11,11,3697] ⟨p2,p2,p11,p11,p3697,trivial⟩ (by decide +kernel)
private theorem p1789367 : Nat.Prime 1789367 := cert 1789367 5 [2,181,4943] ⟨p2,p181,p4943,trivial⟩ (by decide +kernel)
private theorem p1789373 : Nat.Prime 1789373 := cert 1789373 2 [2,2,13,13,2647] ⟨p2,p2,p13,p13,p2647,trivial⟩ (by decide +kernel)
private theorem p1845827 : Nat.Prime 1845827 := cert 1845827 2 [2,17,233,233] ⟨p2,p17,p233,p233,trivial⟩ (by decide +kernel)
private theorem p1851019 : Nat.Prime 1851019 := cert 1851019 12 [2,3,13,19,1249] ⟨p2,p3,p13,p19,p1249,trivial⟩ (by decide +kernel)
private theorem p1870859 : Nat.Prime 1870859 := cert 1870859 2 [2,11,277,307] ⟨p2,p11,p277,p307,trivial⟩ (by decide +kernel)
private theorem p1925881 : Nat.Prime 1925881 := cert 1925881 14 [2,2,2,3,5,11,1459] ⟨p2,p2,p2,p3,p5,p11,p1459,trivial⟩ (by decide +kernel)
private theorem p1934657 : Nat.Prime 1934657 := cert 1934657 3 [2,2,2,2,2,2,19,37,43] ⟨p2,p2,p2,p2,p2,p2,p19,p37,p43,trivial⟩ (by decide +kernel)
private theorem p1966681 : Nat.Prime 1966681 := cert 1966681 11 [2,2,2,3,3,3,3,5,607] ⟨p2,p2,p2,p3,p3,p3,p3,p5,p607,trivial⟩ (by decide +kernel)
private theorem p1967587 : Nat.Prime 1967587 := cert 1967587 2 [2,3,37,8863] ⟨p2,p3,p37,p8863,trivial⟩ (by decide +kernel)
private theorem p1968019 : Nat.Prime 1968019 := cert 1968019 2 [2,3,13,23,1097] ⟨p2,p3,p13,p23,p1097,trivial⟩ (by decide +kernel)
private theorem p2009857 : Nat.Prime 2009857 := cert 2009857 5 [2,2,2,2,2,2,2,2,3,2617] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p3,p2617,trivial⟩ (by decide +kernel)
private theorem p2009867 : Nat.Prime 2009867 := cert 2009867 2 [2,53,67,283] ⟨p2,p53,p67,p283,trivial⟩ (by decide +kernel)
private theorem p2009869 : Nat.Prime 2009869 := cert 2009869 2 [2,2,3,7,71,337] ⟨p2,p2,p3,p7,p71,p337,trivial⟩ (by decide +kernel)
private theorem p2009873 : Nat.Prime 2009873 := cert 2009873 3 [2,2,2,2,125617] ⟨p2,p2,p2,p2,p125617,trivial⟩ (by decide +kernel)
private theorem p2009879 : Nat.Prime 2009879 := cert 2009879 7 [2,13,23,3361] ⟨p2,p13,p23,p3361,trivial⟩ (by decide +kernel)
private theorem p2009881 : Nat.Prime 2009881 := cert 2009881 7 [2,2,2,3,3,3,5,1861] ⟨p2,p2,p2,p3,p3,p3,p5,p1861,trivial⟩ (by decide +kernel)
private theorem p2009897 : Nat.Prime 2009897 := cert 2009897 3 [2,2,2,7,19,1889] ⟨p2,p2,p2,p7,p19,p1889,trivial⟩ (by decide +kernel)
private theorem p2068817 : Nat.Prime 2068817 := cert 2068817 3 [2,2,2,2,31,43,97] ⟨p2,p2,p2,p2,p31,p43,p97,trivial⟩ (by decide +kernel)
private theorem p2084219 : Nat.Prime 2084219 := cert 2084219 2 [2,1042109] ⟨p2,p1042109,trivial⟩ (by decide +kernel)
private theorem p2105567 : Nat.Prime 2105567 := cert 2105567 5 [2,223,4721] ⟨p2,p223,p4721,trivial⟩ (by decide +kernel)
private theorem p2145401 : Nat.Prime 2145401 := cert 2145401 7 [2,2,2,5,5,17,631] ⟨p2,p2,p2,p5,p5,p17,p631,trivial⟩ (by decide +kernel)
private theorem p2177083 : Nat.Prime 2177083 := cert 2177083 2 [2,3,3,79,1531] ⟨p2,p3,p3,p79,p1531,trivial⟩ (by decide +kernel)
private theorem p2263061 : Nat.Prime 2263061 := cert 2263061 2 [2,2,5,113153] ⟨p2,p2,p5,p113153,trivial⟩ (by decide +kernel)
private theorem p2263067 : Nat.Prime 2263067 := cert 2263067 2 [2,13,87041] ⟨p2,p13,p87041,trivial⟩ (by decide +kernel)
private theorem p2263069 : Nat.Prime 2263069 := cert 2263069 2 [2,2,3,3,37,1699] ⟨p2,p2,p3,p3,p37,p1699,trivial⟩ (by decide +kernel)
private theorem p2263081 : Nat.Prime 2263081 := cert 2263081 11 [2,2,2,3,5,18859] ⟨p2,p2,p2,p3,p5,p18859,trivial⟩ (by decide +kernel)
private theorem p2263087 : Nat.Prime 2263087 := cert 2263087 5 [2,3,3,3,7,5987] ⟨p2,p3,p3,p3,p7,p5987,trivial⟩ (by decide +kernel)
private theorem p2284391 : Nat.Prime 2284391 := cert 2284391 7 [2,5,31,7369] ⟨p2,p5,p31,p7369,trivial⟩ (by decide +kernel)
private theorem p2319727 : Nat.Prime 2319727 := cert 2319727 3 [2,3,386621] ⟨p2,p3,p386621,trivial⟩ (by decide +kernel)
private theorem p2368577 : Nat.Prime 2368577 := cert 2368577 3 [2,2,2,2,2,2,7,17,311] ⟨p2,p2,p2,p2,p2,p2,p7,p17,p311,trivial⟩ (by decide +kernel)
private theorem p2369183 : Nat.Prime 2369183 := cert 2369183 5 [2,919,1289] ⟨p2,p919,p1289,trivial⟩ (by decide +kernel)
private theorem p2410693 : Nat.Prime 2410693 := cert 2410693 5 [2,2,3,200891] ⟨p2,p2,p3,p200891,trivial⟩ (by decide +kernel)
private theorem p2410697 : Nat.Prime 2410697 := cert 2410697 3 [2,2,2,541,557] ⟨p2,p2,p2,p541,p557,trivial⟩ (by decide +kernel)
private theorem p2410703 : Nat.Prime 2410703 := cert 2410703 5 [2,7,7,17,1447] ⟨p2,p7,p7,p17,p1447,trivial⟩ (by decide +kernel)
private theorem p2410711 : Nat.Prime 2410711 := cert 2410711 3 [2,3,5,107,751] ⟨p2,p3,p5,p107,p751,trivial⟩ (by decide +kernel)
private theorem p2410717 : Nat.Prime 2410717 := cert 2410717 6 [2,2,3,7,11,2609] ⟨p2,p2,p3,p7,p11,p2609,trivial⟩ (by decide +kernel)
private theorem p2410721 : Nat.Prime 2410721 := cert 2410721 3 [2,2,2,2,2,5,13,19,61] ⟨p2,p2,p2,p2,p2,p5,p13,p19,p61,trivial⟩ (by decide +kernel)
private theorem p2410729 : Nat.Prime 2410729 := cert 2410729 11 [2,2,2,3,100447] ⟨p2,p2,p2,p3,p100447,trivial⟩ (by decide +kernel)
private theorem p2437993 : Nat.Prime 2437993 := cert 2437993 5 [2,2,2,3,3,3,11287] ⟨p2,p2,p2,p3,p3,p3,p11287,trivial⟩ (by decide +kernel)
private theorem p2510803 : Nat.Prime 2510803 := cert 2510803 5 [2,3,3,7,19927] ⟨p2,p3,p3,p7,p19927,trivial⟩ (by decide +kernel)
private theorem p2525959 : Nat.Prime 2525959 := cert 2525959 3 [2,3,3,3,29,1613] ⟨p2,p3,p3,p3,p29,p1613,trivial⟩ (by decide +kernel)
private theorem p2538293 : Nat.Prime 2538293 := cert 2538293 2 [2,2,634573] ⟨p2,p2,p634573,trivial⟩ (by decide +kernel)
private theorem p2538299 : Nat.Prime 2538299 := cert 2538299 2 [2,7,7,59,439] ⟨p2,p7,p7,p59,p439,trivial⟩ (by decide +kernel)
private theorem p2538301 : Nat.Prime 2538301 := cert 2538301 6 [2,2,3,5,5,8461] ⟨p2,p2,p3,p5,p5,p8461,trivial⟩ (by decide +kernel)
private theorem p2538307 : Nat.Prime 2538307 := cert 2538307 2 [2,3,3,83,1699] ⟨p2,p3,p3,p83,p1699,trivial⟩ (by decide +kernel)
private theorem p2538313 : Nat.Prime 2538313 := cert 2538313 5 [2,2,2,3,7,29,521] ⟨p2,p2,p2,p3,p7,p29,p521,trivial⟩ (by decide +kernel)
private theorem p2538317 : Nat.Prime 2538317 := cert 2538317 2 [2,2,11,57689] ⟨p2,p2,p11,p57689,trivial⟩ (by decide +kernel)
private theorem p2538323 : Nat.Prime 2538323 := cert 2538323 2 [2,1031,1231] ⟨p2,p1031,p1231,trivial⟩ (by decide +kernel)
private theorem p2538331 : Nat.Prime 2538331 := cert 2538331 2 [2,3,5,211,401] ⟨p2,p3,p5,p211,p401,trivial⟩ (by decide +kernel)
private theorem p2659201 : Nat.Prime 2659201 := cert 2659201 17 [2,2,2,2,2,2,2,3,5,5,277] ⟨p2,p2,p2,p2,p2,p2,p2,p3,p5,p5,p277,trivial⟩ (by decide +kernel)
private theorem p2712713 : Nat.Prime 2712713 := cert 2712713 3 [2,2,2,23,23,641] ⟨p2,p2,p2,p23,p23,p641,trivial⟩ (by decide +kernel)
private theorem p2809291 : Nat.Prime 2809291 := cert 2809291 2 [2,3,5,11,8513] ⟨p2,p3,p5,p11,p8513,trivial⟩ (by decide +kernel)
private theorem p2809673 : Nat.Prime 2809673 := cert 2809673 3 [2,2,2,157,2237] ⟨p2,p2,p2,p157,p2237,trivial⟩ (by decide +kernel)
private theorem p2809679 : Nat.Prime 2809679 := cert 2809679 11 [2,739,1901] ⟨p2,p739,p1901,trivial⟩ (by decide +kernel)
private theorem p2809687 : Nat.Prime 2809687 := cert 2809687 3 [2,3,11,42571] ⟨p2,p3,p11,p42571,trivial⟩ (by decide +kernel)
private theorem p2809691 : Nat.Prime 2809691 := cert 2809691 2 [2,5,13,21613] ⟨p2,p5,p13,p21613,trivial⟩ (by decide +kernel)
private theorem p2809699 : Nat.Prime 2809699 := cert 2809699 2 [2,3,59,7937] ⟨p2,p3,p59,p7937,trivial⟩ (by decide +kernel)
private theorem p2809711 : Nat.Prime 2809711 := cert 2809711 3 [2,3,3,5,31219] ⟨p2,p3,p3,p5,p31219,trivial⟩ (by decide +kernel)
private theorem p2825461 : Nat.Prime 2825461 := cert 2825461 2 [2,2,3,3,5,11,1427] ⟨p2,p2,p3,p3,p5,p11,p1427,trivial⟩ (by decide +kernel)
private theorem p2825467 : Nat.Prime 2825467 := cert 2825467 2 [2,3,7,67273] ⟨p2,p3,p7,p67273,trivial⟩ (by decide +kernel)
private theorem p2825477 : Nat.Prime 2825477 := cert 2825477 2 [2,2,706369] ⟨p2,p2,p706369,trivial⟩ (by decide +kernel)
private theorem p2825479 : Nat.Prime 2825479 := cert 2825479 3 [2,3,3,156971] ⟨p2,p3,p3,p156971,trivial⟩ (by decide +kernel)
private theorem p2825489 : Nat.Prime 2825489 := cert 2825489 3 [2,2,2,2,137,1289] ⟨p2,p2,p2,p2,p137,p1289,trivial⟩ (by decide +kernel)
private theorem p2825491 : Nat.Prime 2825491 := cert 2825491 3 [2,3,5,19,4957] ⟨p2,p3,p5,p19,p4957,trivial⟩ (by decide +kernel)
private theorem p2825497 : Nat.Prime 2825497 := cert 2825497 5 [2,2,2,3,3,3,103,127] ⟨p2,p2,p2,p3,p3,p3,p103,p127,trivial⟩ (by decide +kernel)
private theorem p2825503 : Nat.Prime 2825503 := cert 2825503 6 [2,3,17,27701] ⟨p2,p3,p17,p27701,trivial⟩ (by decide +kernel)
private theorem p2973379 : Nat.Prime 2973379 := cert 2973379 10 [2,3,495563] ⟨p2,p3,p495563,trivial⟩ (by decide +kernel)
private theorem p3030119 : Nat.Prime 3030119 := cert 3030119 7 [2,7,13,16649] ⟨p2,p7,p13,p16649,trivial⟩ (by decide +kernel)
private theorem p3075581 : Nat.Prime 3075581 := cert 3075581 2 [2,2,5,103,1493] ⟨p2,p2,p5,p103,p1493,trivial⟩ (by decide +kernel)
private theorem p3194153 : Nat.Prime 3194153 := cert 3194153 5 [2,2,2,13,30713] ⟨p2,p2,p2,p13,p30713,trivial⟩ (by decide +kernel)
private theorem p3243637 : Nat.Prime 3243637 := cert 3243637 5 [2,2,3,3,11,8191] ⟨p2,p2,p3,p3,p11,p8191,trivial⟩ (by decide +kernel)
private theorem p3258869 : Nat.Prime 3258869 := cert 3258869 2 [2,2,814717] ⟨p2,p2,p814717,trivial⟩ (by decide +kernel)
private theorem p3273593 : Nat.Prime 3273593 := cert 3273593 3 [2,2,2,7,7,7,1193] ⟨p2,p2,p2,p7,p7,p7,p1193,trivial⟩ (by decide +kernel)
private theorem p3586853 : Nat.Prime 3586853 := cert 3586853 2 [2,2,47,19079] ⟨p2,p2,p47,p19079,trivial⟩ (by decide +kernel)
private theorem p3586859 : Nat.Prime 3586859 := cert 3586859 2 [2,11,19,8581] ⟨p2,p11,p19,p8581,trivial⟩ (by decide +kernel)
private theorem p3586867 : Nat.Prime 3586867 := cert 3586867 2 [2,3,97,6163] ⟨p2,p3,p97,p6163,trivial⟩ (by decide +kernel)
private theorem p3586871 : Nat.Prime 3586871 := cert 3586871 17 [2,5,7,51241] ⟨p2,p5,p7,p51241,trivial⟩ (by decide +kernel)
private theorem p3586879 : Nat.Prime 3586879 := cert 3586879 3 [2,3,3,89,2239] ⟨p2,p3,p3,p89,p2239,trivial⟩ (by decide +kernel)
private theorem p3586883 : Nat.Prime 3586883 := cert 3586883 2 [2,13,137957] ⟨p2,p13,p137957,trivial⟩ (by decide +kernel)
private theorem p3586889 : Nat.Prime 3586889 := cert 3586889 3 [2,2,2,43,10427] ⟨p2,p2,p2,p43,p10427,trivial⟩ (by decide +kernel)
private theorem p3586897 : Nat.Prime 3586897 := cert 3586897 5 [2,2,2,2,3,3,3,19,19,23] ⟨p2,p2,p2,p2,p3,p3,p3,p19,p19,p23,trivial⟩ (by decide +kernel)
private theorem p3586901 : Nat.Prime 3586901 := cert 3586901 2 [2,2,5,5,35869] ⟨p2,p2,p5,p5,p35869,trivial⟩ (by decide +kernel)
private theorem p3586903 : Nat.Prime 3586903 := cert 3586903 13 [2,3,11,54347] ⟨p2,p3,p11,p54347,trivial⟩ (by decide +kernel)
private theorem p3586907 : Nat.Prime 3586907 := cert 3586907 2 [2,293,6121] ⟨p2,p293,p6121,trivial⟩ (by decide +kernel)
private theorem p3586909 : Nat.Prime 3586909 := cert 3586909 2 [2,2,3,13,22993] ⟨p2,p2,p3,p13,p22993,trivial⟩ (by decide +kernel)
private theorem p3721051 : Nat.Prime 3721051 := cert 3721051 2 [2,3,3,5,5,8269] ⟨p2,p3,p3,p5,p5,p8269,trivial⟩ (by decide +kernel)
private theorem p3723001 : Nat.Prime 3723001 := cert 3723001 29 [2,2,2,3,5,5,5,17,73] ⟨p2,p2,p2,p3,p5,p5,p5,p17,p73,trivial⟩ (by decide +kernel)
private theorem p3741719 : Nat.Prime 3741719 := cert 3741719 7 [2,1870859] ⟨p2,p1870859,trivial⟩ (by decide +kernel)
private theorem p3760577 : Nat.Prime 3760577 := cert 3760577 3 [2,2,2,2,2,2,67,877] ⟨p2,p2,p2,p2,p2,p2,p67,p877,trivial⟩ (by decide +kernel)
private theorem p3793463 : Nat.Prime 3793463 := cert 3793463 5 [2,37,51263] ⟨p2,p37,p51263,trivial⟩ (by decide +kernel)
private theorem p3969289 : Nat.Prime 3969289 := cert 3969289 17 [2,2,2,3,3,29,1901] ⟨p2,p2,p2,p3,p3,p29,p1901,trivial⟩ (by decide +kernel)
private theorem p4297621 : Nat.Prime 4297621 := cert 4297621 18 [2,2,3,5,41,1747] ⟨p2,p2,p3,p5,p41,p1747,trivial⟩ (by decide +kernel)
private theorem p4565137 : Nat.Prime 4565137 := cert 4565137 15 [2,2,2,2,3,95107] ⟨p2,p2,p2,p2,p3,p95107,trivial⟩ (by decide +kernel)
private theorem p4567273 : Nat.Prime 4567273 := cert 4567273 5 [2,2,2,3,47,4049] ⟨p2,p2,p2,p3,p47,p4049,trivial⟩ (by decide +kernel)
private theorem p4623491 : Nat.Prime 4623491 := cert 4623491 2 [2,5,17,27197] ⟨p2,p5,p17,p27197,trivial⟩ (by decide +kernel)
private theorem p4762213 : Nat.Prime 4762213 := cert 4762213 2 [2,2,3,7,7,7,13,89] ⟨p2,p2,p3,p7,p7,p7,p13,p89,trivial⟩ (by decide +kernel)
private theorem p4808003 : Nat.Prime 4808003 := cert 4808003 2 [2,37,43,1511] ⟨p2,p37,p43,p1511,trivial⟩ (by decide +kernel)
private theorem p5340571 : Nat.Prime 5340571 := cert 5340571 3 [2,3,5,67,2657] ⟨p2,p3,p5,p67,p2657,trivial⟩ (by decide +kernel)
private theorem p5572907 : Nat.Prime 5572907 := cert 5572907 5 [2,17,163909] ⟨p2,p17,p163909,trivial⟩ (by decide +kernel)
private theorem p5789857 : Nat.Prime 5789857 := cert 5789857 5 [2,2,2,2,2,3,41,1471] ⟨p2,p2,p2,p2,p2,p3,p41,p1471,trivial⟩ (by decide +kernel)
private theorem p5881111 : Nat.Prime 5881111 := cert 5881111 3 [2,3,5,43,47,97] ⟨p2,p3,p5,p43,p47,p97,trivial⟩ (by decide +kernel)
private theorem p6162263 : Nat.Prime 6162263 := cert 6162263 5 [2,17,181243] ⟨p2,p17,p181243,trivial⟩ (by decide +kernel)
private theorem p6269521 : Nat.Prime 6269521 := cert 6269521 7 [2,2,2,2,3,5,151,173] ⟨p2,p2,p2,p2,p3,p5,p151,p173,trivial⟩ (by decide +kernel)
private theorem p6325129 : Nat.Prime 6325129 := cert 6325129 7 [2,2,2,3,3,3,3,43,227] ⟨p2,p2,p2,p3,p3,p3,p3,p43,p227,trivial⟩ (by decide +kernel)
private theorem p6804463 : Nat.Prime 6804463 := cert 6804463 6 [2,3,7,162011] ⟨p2,p3,p7,p162011,trivial⟩ (by decide +kernel)
private theorem p6868879 : Nat.Prime 6868879 := cert 6868879 3 [2,3,773,1481] ⟨p2,p3,p773,p1481,trivial⟩ (by decide +kernel)
private theorem p7269527 : Nat.Prime 7269527 := cert 7269527 5 [2,11,330433] ⟨p2,p11,p330433,trivial⟩ (by decide +kernel)
private theorem p7556069 : Nat.Prime 7556069 := cert 7556069 2 [2,2,13,331,439] ⟨p2,p2,p13,p331,p439,trivial⟩ (by decide +kernel)
private theorem p7718771 : Nat.Prime 7718771 := cert 7718771 2 [2,5,771877] ⟨p2,p5,p771877,trivial⟩ (by decide +kernel)
private theorem p8291483 : Nat.Prime 8291483 := cert 8291483 2 [2,1777,2333] ⟨p2,p1777,p2333,trivial⟩ (by decide +kernel)
private theorem p8495999 : Nat.Prime 8495999 := cert 8495999 7 [2,7,606857] ⟨p2,p7,p606857,trivial⟩ (by decide +kernel)
private theorem p8684783 : Nat.Prime 8684783 := cert 8684783 5 [2,239,18169] ⟨p2,p239,p18169,trivial⟩ (by decide +kernel)
private theorem p8999143 : Nat.Prime 8999143 := cert 8999143 5 [2,3,1499857] ⟨p2,p3,p1499857,trivial⟩ (by decide +kernel)
private theorem p9023909 : Nat.Prime 9023909 := cert 9023909 2 [2,2,193,11689] ⟨p2,p2,p193,p11689,trivial⟩ (by decide +kernel)
private theorem p9245309 : Nat.Prime 9245309 := cert 9245309 2 [2,2,137,16871] ⟨p2,p2,p137,p16871,trivial⟩ (by decide +kernel)
private theorem p9434521 : Nat.Prime 9434521 := cert 9434521 19 [2,2,2,3,3,5,73,359] ⟨p2,p2,p2,p3,p3,p5,p73,p359,trivial⟩ (by decide +kernel)
private theorem p9616007 : Nat.Prime 9616007 := cert 9616007 5 [2,4808003] ⟨p2,p4808003,trivial⟩ (by decide +kernel)
private theorem p9616813 : Nat.Prime 9616813 := cert 9616813 2 [2,2,3,19,42179] ⟨p2,p2,p3,p19,p42179,trivial⟩ (by decide +kernel)
private theorem p10014583 : Nat.Prime 10014583 := cert 10014583 5 [2,3,1669097] ⟨p2,p3,p1669097,trivial⟩ (by decide +kernel)
private theorem p10254473 : Nat.Prime 10254473 := cert 10254473 3 [2,2,2,1281809] ⟨p2,p2,p2,p1281809,trivial⟩ (by decide +kernel)
private theorem p10267157 : Nat.Prime 10267157 := cert 10267157 2 [2,2,79,32491] ⟨p2,p2,p79,p32491,trivial⟩ (by decide +kernel)
private theorem p10976311 : Nat.Prime 10976311 := cert 10976311 11 [2,3,3,3,3,3,5,4517] ⟨p2,p3,p3,p3,p3,p3,p5,p4517,trivial⟩ (by decide +kernel)
private theorem p12064583 : Nat.Prime 12064583 := cert 12064583 5 [2,19,317489] ⟨p2,p19,p317489,trivial⟩ (by decide +kernel)
private theorem p12527819 : Nat.Prime 12527819 := cert 12527819 2 [2,89,70381] ⟨p2,p89,p70381,trivial⟩ (by decide +kernel)
private theorem p12719141 : Nat.Prime 12719141 := cert 12719141 2 [2,2,5,7,47,1933] ⟨p2,p2,p5,p7,p47,p1933,trivial⟩ (by decide +kernel)
private theorem p13023677 : Nat.Prime 13023677 := cert 13023677 2 [2,2,503,6473] ⟨p2,p2,p503,p6473,trivial⟩ (by decide +kernel)
private theorem p13706347 : Nat.Prime 13706347 := cert 13706347 2 [2,3,2284391] ⟨p2,p3,p2284391,trivial⟩ (by decide +kernel)
private theorem p14263217 : Nat.Prime 14263217 := cert 14263217 3 [2,2,2,2,11,81041] ⟨p2,p2,p2,p2,p11,p81041,trivial⟩ (by decide +kernel)
private theorem p14492899 : Nat.Prime 14492899 := cert 14492899 2 [2,3,3,3,7,23,1667] ⟨p2,p3,p3,p3,p7,p23,p1667,trivial⟩ (by decide +kernel)
private theorem p15467623 : Nat.Prime 15467623 := cert 15467623 3 [2,3,457,5641] ⟨p2,p3,p457,p5641,trivial⟩ (by decide +kernel)
private theorem p15649421 : Nat.Prime 15649421 := cert 15649421 2 [2,2,5,31,43,587] ⟨p2,p2,p5,p31,p43,p587,trivial⟩ (by decide +kernel)
private theorem p15859097 : Nat.Prime 15859097 := cert 15859097 5 [2,2,2,11,17,10601] ⟨p2,p2,p2,p11,p17,p10601,trivial⟩ (by decide +kernel)
private theorem p15944239 : Nat.Prime 15944239 := cert 15944239 3 [2,3,3,885791] ⟨p2,p3,p3,p885791,trivial⟩ (by decide +kernel)
private theorem p16746671 : Nat.Prime 16746671 := cert 16746671 7 [2,5,1674667] ⟨p2,p5,p1674667,trivial⟩ (by decide +kernel)
private theorem p16962227 : Nat.Prime 16962227 := cert 16962227 2 [2,17,53,9413] ⟨p2,p17,p53,p9413,trivial⟩ (by decide +kernel)
private theorem p17414779 : Nat.Prime 17414779 := cert 17414779 2 [2,3,1439,2017] ⟨p2,p3,p1439,p2017,trivial⟩ (by decide +kernel)
private theorem p17532569 : Nat.Prime 17532569 := cert 17532569 3 [2,2,2,503,4357] ⟨p2,p2,p2,p503,p4357,trivial⟩ (by decide +kernel)
private theorem p17630827 : Nat.Prime 17630827 := cert 17630827 2 [2,3,223,13177] ⟨p2,p3,p223,p13177,trivial⟩ (by decide +kernel)
private theorem p18041921 : Nat.Prime 18041921 := cert 18041921 3 [2,2,2,2,2,2,5,13,4337] ⟨p2,p2,p2,p2,p2,p2,p5,p13,p4337,trivial⟩ (by decide +kernel)
private theorem p18260549 : Nat.Prime 18260549 := cert 18260549 2 [2,2,4565137] ⟨p2,p2,p4565137,trivial⟩ (by decide +kernel)
private theorem p18779941 : Nat.Prime 18779941 := cert 18779941 2 [2,2,3,3,5,101,1033] ⟨p2,p2,p3,p3,p5,p101,p1033,trivial⟩ (by decide +kernel)
private theorem p20029157 : Nat.Prime 20029157 := cert 20029157 2 [2,2,7,41,73,239] ⟨p2,p2,p7,p41,p73,p239,trivial⟩ (by decide +kernel)
private theorem p20858087 : Nat.Prime 20858087 := cert 20858087 5 [2,19,548897] ⟨p2,p19,p548897,trivial⟩ (by decide +kernel)
private theorem p21380369 : Nat.Prime 21380369 := cert 21380369 3 [2,2,2,2,1336273] ⟨p2,p2,p2,p2,p1336273,trivial⟩ (by decide +kernel)
private theorem p21506941 : Nat.Prime 21506941 := cert 21506941 6 [2,2,3,3,5,7,13,13,101] ⟨p2,p2,p3,p3,p5,p7,p13,p13,p101,trivial⟩ (by decide +kernel)
private theorem p21650297 : Nat.Prime 21650297 := cert 21650297 3 [2,2,2,41,149,443] ⟨p2,p2,p2,p41,p149,p443,trivial⟩ (by decide +kernel)
private theorem p21779851 : Nat.Prime 21779851 := cert 21779851 2 [2,3,5,5,23,59,107] ⟨p2,p3,p5,p5,p23,p59,p107,trivial⟩ (by decide +kernel)
private theorem p24043003 : Nat.Prime 24043003 := cert 24043003 2 [2,3,97,109,379] ⟨p2,p3,p97,p109,p379,trivial⟩ (by decide +kernel)
private theorem p25078087 : Nat.Prime 25078087 := cert 25078087 5 [2,3,3,3,3,3,11,4691] ⟨p2,p3,p3,p3,p3,p3,p11,p4691,trivial⟩ (by decide +kernel)
private theorem p25141777 : Nat.Prime 25141777 := cert 25141777 7 [2,2,2,2,3,11,17,2801] ⟨p2,p2,p2,p2,p3,p11,p17,p2801,trivial⟩ (by decide +kernel)
private theorem p26070953 : Nat.Prime 26070953 := cert 26070953 3 [2,2,2,3258869] ⟨p2,p2,p2,p3258869,trivial⟩ (by decide +kernel)
private theorem p26446249 : Nat.Prime 26446249 := cert 26446249 13 [2,2,2,3,3,367309] ⟨p2,p2,p2,p3,p3,p367309,trivial⟩ (by decide +kernel)
private theorem p29477939 : Nat.Prime 29477939 := cert 29477939 2 [2,7,2105567] ⟨p2,p7,p2105567,trivial⟩ (by decide +kernel)
private theorem p30020591 : Nat.Prime 30020591 := cert 30020591 23 [2,5,89,89,379] ⟨p2,p5,p89,p89,p379,trivial⟩ (by decide +kernel)
private theorem p30579049 : Nat.Prime 30579049 := cert 30579049 11 [2,2,2,3,3,424709] ⟨p2,p2,p2,p3,p3,p424709,trivial⟩ (by decide +kernel)
private theorem p32075369 : Nat.Prime 32075369 := cert 32075369 3 [2,2,2,13,179,1723] ⟨p2,p2,p2,p13,p179,p1723,trivial⟩ (by decide +kernel)
private theorem p32763271 : Nat.Prime 32763271 := cert 32763271 13 [2,3,5,23,103,461] ⟨p2,p3,p5,p23,p103,p461,trivial⟩ (by decide +kernel)
private theorem p33437441 : Nat.Prime 33437441 := cert 33437441 3 [2,2,2,2,2,2,2,2,5,151,173] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p5,p151,p173,trivial⟩ (by decide +kernel)
private theorem p34729811 : Nat.Prime 34729811 := cert 34729811 2 [2,5,17,43,4751] ⟨p2,p5,p17,p43,p4751,trivial⟩ (by decide +kernel)
private theorem p35198957 : Nat.Prime 35198957 := cert 35198957 2 [2,2,13,676903] ⟨p2,p2,p13,p676903,trivial⟩ (by decide +kernel)
private theorem p35364971 : Nat.Prime 35364971 := cert 35364971 2 [2,5,37,95581] ⟨p2,p5,p37,p95581,trivial⟩ (by decide +kernel)
private theorem p35513809 : Nat.Prime 35513809 := cert 35513809 13 [2,2,2,2,3,11,67261] ⟨p2,p2,p2,p2,p3,p11,p67261,trivial⟩ (by decide +kernel)
private theorem p36083851 : Nat.Prime 36083851 := cert 36083851 10 [2,3,5,5,11,19,1151] ⟨p2,p3,p5,p5,p11,p19,p1151,trivial⟩ (by decide +kernel)
private theorem p38923627 : Nat.Prime 38923627 := cert 38923627 2 [2,3,7,29,31957] ⟨p2,p3,p7,p29,p31957,trivial⟩ (by decide +kernel)
private theorem p39256271 : Nat.Prime 39256271 := cert 39256271 13 [2,5,41,95747] ⟨p2,p5,p41,p95747,trivial⟩ (by decide +kernel)
private theorem p40930321 : Nat.Prime 40930321 := cert 40930321 7 [2,2,2,2,3,5,199,857] ⟨p2,p2,p2,p2,p3,p5,p199,p857,trivial⟩ (by decide +kernel)
private theorem p49748899 : Nat.Prime 49748899 := cert 49748899 3 [2,3,8291483] ⟨p2,p3,p8291483,trivial⟩ (by decide +kernel)
private theorem p50072917 : Nat.Prime 50072917 := cert 50072917 5 [2,2,3,53,131,601] ⟨p2,p2,p3,p53,p131,p601,trivial⟩ (by decide +kernel)
private theorem p50886707 : Nat.Prime 50886707 := cert 50886707 2 [2,13,29,67489] ⟨p2,p13,p29,p67489,trivial⟩ (by decide +kernel)
private theorem p52108687 : Nat.Prime 52108687 := cert 52108687 3 [2,3,3,7,277,1493] ⟨p2,p3,p3,p7,p277,p1493,trivial⟩ (by decide +kernel)
private theorem p52122001 : Nat.Prime 52122001 := cert 52122001 31 [2,2,2,2,3,5,5,5,7,17,73] ⟨p2,p2,p2,p2,p3,p5,p5,p5,p7,p17,p73,trivial⟩ (by decide +kernel)
private theorem p52487359 : Nat.Prime 52487359 := cert 52487359 7 [2,3,7,11,103,1103] ⟨p2,p3,p7,p11,p103,p1103,trivial⟩ (by decide +kernel)
private theorem p56339851 : Nat.Prime 56339851 := cert 56339851 3 [2,3,5,5,7,53657] ⟨p2,p3,p5,p5,p7,p53657,trivial⟩ (by decide +kernel)
private theorem p63678683 : Nat.Prime 63678683 := cert 63678683 2 [2,101,239,1319] ⟨p2,p101,p239,p1319,trivial⟩ (by decide +kernel)
private theorem p64032349 : Nat.Prime 64032349 := cert 64032349 6 [2,2,3,29,37,4973] ⟨p2,p2,p3,p29,p37,p4973,trivial⟩ (by decide +kernel)
private theorem p65414339 : Nat.Prime 65414339 := cert 65414339 2 [2,11,2973379] ⟨p2,p11,p2973379,trivial⟩ (by decide +kernel)
private theorem p67571941 : Nat.Prime 67571941 := cert 67571941 6 [2,2,3,5,17,31,2137] ⟨p2,p2,p3,p5,p17,p31,p2137,trivial⟩ (by decide +kernel)
private theorem p70581727 : Nat.Prime 70581727 := cert 70581727 3 [2,3,3,3,1307069] ⟨p2,p3,p3,p3,p1307069,trivial⟩ (by decide +kernel)
private theorem p74344691 : Nat.Prime 74344691 := cert 74344691 2 [2,5,7,29,53,691] ⟨p2,p5,p7,p29,p53,p691,trivial⟩ (by decide +kernel)
private theorem p76103681 : Nat.Prime 76103681 := cert 76103681 3 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,5,929] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p5,p929,trivial⟩ (by decide +kernel)
private theorem p77437097 : Nat.Prime 77437097 := cert 77437097 3 [2,2,2,11,11,79997] ⟨p2,p2,p2,p11,p11,p79997,trivial⟩ (by decide +kernel)
private theorem p86267219 : Nat.Prime 86267219 := cert 86267219 2 [2,277,155717] ⟨p2,p277,p155717,trivial⟩ (by decide +kernel)
private theorem p86987651 : Nat.Prime 86987651 := cert 86987651 2 [2,5,5,41,42433] ⟨p2,p5,p5,p41,p42433,trivial⟩ (by decide +kernel)
private theorem p100145797 : Nat.Prime 100145797 := cert 100145797 6 [2,2,3,43,421,461] ⟨p2,p2,p3,p43,p421,p461,trivial⟩ (by decide +kernel)
private theorem p100145803 : Nat.Prime 100145803 := cert 100145803 2 [2,3,1741,9587] ⟨p2,p3,p1741,p9587,trivial⟩ (by decide +kernel)
private theorem p100145809 : Nat.Prime 100145809 := cert 100145809 23 [2,2,2,2,3,3,3,3,7,7,19,83] ⟨p2,p2,p2,p2,p3,p3,p3,p3,p7,p7,p19,p83,trivial⟩ (by decide +kernel)
private theorem p100145813 : Nat.Prime 100145813 := cert 100145813 2 [2,2,13,1925881] ⟨p2,p2,p13,p1925881,trivial⟩ (by decide +kernel)
private theorem p100145819 : Nat.Prime 100145819 := cert 100145819 2 [2,23,2177083] ⟨p2,p23,p2177083,trivial⟩ (by decide +kernel)
private theorem p100145831 : Nat.Prime 100145831 := cert 100145831 7 [2,5,10014583] ⟨p2,p5,p10014583,trivial⟩ (by decide +kernel)
private theorem p100312327 : Nat.Prime 100312327 := cert 100312327 3 [2,3,3,5572907] ⟨p2,p3,p3,p5572907,trivial⟩ (by decide +kernel)
private theorem p100312337 : Nat.Prime 100312337 := cert 100312337 3 [2,2,2,2,6269521] ⟨p2,p2,p2,p2,p6269521,trivial⟩ (by decide +kernel)
private theorem p100312339 : Nat.Prime 100312339 := cert 100312339 2 [2,3,7,23,103843] ⟨p2,p3,p7,p23,p103843,trivial⟩ (by decide +kernel)
private theorem p100312349 : Nat.Prime 100312349 := cert 100312349 2 [2,2,25078087] ⟨p2,p2,p25078087,trivial⟩ (by decide +kernel)
private theorem p100312351 : Nat.Prime 100312351 := cert 100312351 37 [2,3,5,5,71,9419] ⟨p2,p3,p5,p5,p71,p9419,trivial⟩ (by decide +kernel)
private theorem p100312357 : Nat.Prime 100312357 := cert 100312357 5 [2,2,3,97,86179] ⟨p2,p2,p3,p97,p86179,trivial⟩ (by decide +kernel)
private theorem p100312367 : Nat.Prime 100312367 := cert 100312367 5 [2,7,11,73,8923] ⟨p2,p7,p11,p73,p8923,trivial⟩ (by decide +kernel)
private theorem p100370327 : Nat.Prime 100370327 := cert 100370327 7 [2,7,7,439,2333] ⟨p2,p7,p7,p439,p2333,trivial⟩ (by decide +kernel)
private theorem p100370339 : Nat.Prime 100370339 := cert 100370339 2 [2,6473,7753] ⟨p2,p6473,p7753,trivial⟩ (by decide +kernel)
private theorem p100370341 : Nat.Prime 100370341 := cert 100370341 10 [2,2,3,3,3,3,5,7,53,167] ⟨p2,p2,p3,p3,p3,p3,p5,p7,p53,p167,trivial⟩ (by decide +kernel)
private theorem p100370351 : Nat.Prime 100370351 := cert 100370351 7 [2,5,5,19,105653] ⟨p2,p5,p5,p19,p105653,trivial⟩ (by decide +kernel)
private theorem p100370353 : Nat.Prime 100370353 := cert 100370353 5 [2,2,2,2,3,863,2423] ⟨p2,p2,p2,p2,p3,p863,p2423,trivial⟩ (by decide +kernel)
private theorem p100370359 : Nat.Prime 100370359 := cert 100370359 3 [2,3,3,11,449,1129] ⟨p2,p3,p3,p11,p449,p1129,trivial⟩ (by decide +kernel)
private theorem p100370377 : Nat.Prime 100370377 := cert 100370377 5 [2,2,2,3,3,61,22853] ⟨p2,p2,p2,p3,p3,p61,p22853,trivial⟩ (by decide +kernel)
private theorem p100480001 : Nat.Prime 100480001 := cert 100480001 6 [2,2,2,2,2,2,2,2,2,2,5,5,5,5,157] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p5,p5,p5,p5,p157,trivial⟩ (by decide +kernel)
private theorem p100480007 : Nat.Prime 100480007 := cert 100480007 5 [2,11,4567273] ⟨p2,p11,p4567273,trivial⟩ (by decide +kernel)
private theorem p100480019 : Nat.Prime 100480019 := cert 100480019 2 [2,19,19,139169] ⟨p2,p19,p19,p139169,trivial⟩ (by decide +kernel)
private theorem p100480027 : Nat.Prime 100480027 := cert 100480027 2 [2,3,16746671] ⟨p2,p3,p16746671,trivial⟩ (by decide +kernel)
private theorem p100480033 : Nat.Prime 100480033 := cert 100480033 5 [2,2,2,2,2,3,3,348889] ⟨p2,p2,p2,p2,p2,p3,p3,p348889,trivial⟩ (by decide +kernel)
private theorem p100480043 : Nat.Prime 100480043 := cert 100480043 2 [2,13,139,27803] ⟨p2,p13,p139,p27803,trivial⟩ (by decide +kernel)
private theorem p100578133 : Nat.Prime 100578133 := cert 100578133 2 [2,2,3,3,3,131,7109] ⟨p2,p2,p3,p3,p3,p131,p7109,trivial⟩ (by decide +kernel)
private theorem p100578143 : Nat.Prime 100578143 := cert 100578143 5 [2,7,61,117773] ⟨p2,p7,p61,p117773,trivial⟩ (by decide +kernel)
private theorem p100578151 : Nat.Prime 100578151 := cert 100578151 6 [2,3,3,5,5,223507] ⟨p2,p3,p3,p5,p5,p223507,trivial⟩ (by decide +kernel)
private theorem p100578157 : Nat.Prime 100578157 := cert 100578157 2 [2,2,3,7,1197359] ⟨p2,p2,p3,p7,p1197359,trivial⟩ (by decide +kernel)
private theorem p100697789 : Nat.Prime 100697789 := cert 100697789 2 [2,2,1931,13037] ⟨p2,p2,p1931,p13037,trivial⟩ (by decide +kernel)
private theorem p101773361 : Nat.Prime 101773361 := cert 101773361 3 [2,2,2,2,5,13,97859] ⟨p2,p2,p2,p2,p5,p13,p97859,trivial⟩ (by decide +kernel)
private theorem p101773363 : Nat.Prime 101773363 := cert 101773363 5 [2,3,16962227] ⟨p2,p3,p16962227,trivial⟩ (by decide +kernel)
private theorem p101773379 : Nat.Prime 101773379 := cert 101773379 2 [2,7,7269527] ⟨p2,p7,p7269527,trivial⟩ (by decide +kernel)
private theorem p101773381 : Nat.Prime 101773381 := cert 101773381 2 [2,2,3,5,1187,1429] ⟨p2,p2,p3,p5,p1187,p1429,trivial⟩ (by decide +kernel)
private theorem p101773387 : Nat.Prime 101773387 := cert 101773387 3 [2,3,3,11,13,19,2081] ⟨p2,p3,p3,p11,p13,p19,p2081,trivial⟩ (by decide +kernel)
private theorem p101773391 : Nat.Prime 101773391 := cert 101773391 19 [2,5,17,23,26029] ⟨p2,p5,p17,p23,p26029,trivial⟩ (by decide +kernel)
private theorem p101773393 : Nat.Prime 101773393 := cert 101773393 5 [2,2,2,2,3,7,7,43271] ⟨p2,p2,p2,p2,p3,p7,p7,p43271,trivial⟩ (by decide +kernel)
private theorem p101773411 : Nat.Prime 101773411 := cert 101773411 2 [2,3,5,677,5011] ⟨p2,p3,p5,p677,p5011,trivial⟩ (by decide +kernel)
private theorem p104189383 : Nat.Prime 104189383 := cert 104189383 3 [2,3,3,3,11,175403] ⟨p2,p3,p3,p3,p11,p175403,trivial⟩ (by decide +kernel)
private theorem p104189389 : Nat.Prime 104189389 := cert 104189389 2 [2,2,3,19,31,14741] ⟨p2,p2,p3,p19,p31,p14741,trivial⟩ (by decide +kernel)
private theorem p104189399 : Nat.Prime 104189399 := cert 104189399 13 [2,59,882961] ⟨p2,p59,p882961,trivial⟩ (by decide +kernel)
private theorem p104189401 : Nat.Prime 104189401 := cert 104189401 11 [2,2,2,3,3,5,5,7,8269] ⟨p2,p2,p2,p3,p3,p5,p5,p7,p8269,trivial⟩ (by decide +kernel)
private theorem p104189411 : Nat.Prime 104189411 := cert 104189411 2 [2,5,13,37,21661] ⟨p2,p5,p13,p37,p21661,trivial⟩ (by decide +kernel)
private theorem p104189417 : Nat.Prime 104189417 := cert 104189417 3 [2,2,2,13023677] ⟨p2,p2,p2,p13023677,trivial⟩ (by decide +kernel)
private theorem p104189429 : Nat.Prime 104189429 := cert 104189429 2 [2,2,7,3721051] ⟨p2,p2,p7,p3721051,trivial⟩ (by decide +kernel)
private theorem p104217383 : Nat.Prime 104217383 := cert 104217383 5 [2,37,97,14519] ⟨p2,p37,p97,p14519,trivial⟩ (by decide +kernel)
private theorem p104217389 : Nat.Prime 104217389 := cert 104217389 2 [2,2,11,2368577] ⟨p2,p2,p11,p2368577,trivial⟩ (by decide +kernel)
private theorem p104217391 : Nat.Prime 104217391 := cert 104217391 3 [2,3,3,5,449,2579] ⟨p2,p3,p3,p5,p449,p2579,trivial⟩ (by decide +kernel)
private theorem p104217397 : Nat.Prime 104217397 := cert 104217397 2 [2,2,3,8684783] ⟨p2,p2,p3,p8684783,trivial⟩ (by decide +kernel)
private theorem p104217401 : Nat.Prime 104217401 := cert 104217401 3 [2,2,2,5,5,7,74441] ⟨p2,p2,p2,p5,p5,p7,p74441,trivial⟩ (by decide +kernel)
private theorem p104217403 : Nat.Prime 104217403 := cert 104217403 2 [2,3,61,284747] ⟨p2,p3,p61,p284747,trivial⟩ (by decide +kernel)
private theorem p104217409 : Nat.Prime 104217409 := cert 104217409 11 [2,2,2,2,2,2,3,3,3,41,1471] ⟨p2,p2,p2,p2,p2,p2,p3,p3,p3,p41,p1471,trivial⟩ (by decide +kernel)
private theorem p104217427 : Nat.Prime 104217427 := cert 104217427 2 [2,3,3,5789857] ⟨p2,p3,p3,p5789857,trivial⟩ (by decide +kernel)
private theorem p104244011 : Nat.Prime 104244011 := cert 104244011 2 [2,5,13,31,25867] ⟨p2,p5,p13,p31,p25867,trivial⟩ (by decide +kernel)
private theorem p104244029 : Nat.Prime 104244029 := cert 104244029 3 [2,2,7,3723001] ⟨p2,p2,p7,p3723001,trivial⟩ (by decide +kernel)
private theorem p104244031 : Nat.Prime 104244031 := cert 104244031 6 [2,3,3,3,5,11,35099] ⟨p2,p3,p3,p3,p5,p11,p35099,trivial⟩ (by decide +kernel)
private theorem p104244037 : Nat.Prime 104244037 := cert 104244037 2 [2,2,3,13,131,5101] ⟨p2,p2,p3,p13,p131,p5101,trivial⟩ (by decide +kernel)
private theorem p104244043 : Nat.Prime 104244043 := cert 104244043 19 [2,3,7,163,15227] ⟨p2,p3,p7,p163,p15227,trivial⟩ (by decide +kernel)
private theorem p104244047 : Nat.Prime 104244047 := cert 104244047 5 [2,71,734113] ⟨p2,p71,p734113,trivial⟩ (by decide +kernel)
private theorem p104244053 : Nat.Prime 104244053 := cert 104244053 3 [2,2,11,2369183] ⟨p2,p2,p11,p2369183,trivial⟩ (by decide +kernel)
private theorem p104974721 : Nat.Prime 104974721 := cert 104974721 3 [2,2,2,2,2,2,2,5,164023] ⟨p2,p2,p2,p2,p2,p2,p2,p5,p164023,trivial⟩ (by decide +kernel)
private theorem p104974733 : Nat.Prime 104974733 := cert 104974733 2 [2,2,661,39703] ⟨p2,p2,p661,p39703,trivial⟩ (by decide +kernel)
private theorem p104974741 : Nat.Prime 104974741 := cert 104974741 6 [2,2,3,3,5,13,113,397] ⟨p2,p2,p3,p3,p5,p13,p113,p397,trivial⟩ (by decide +kernel)
private theorem p104974757 : Nat.Prime 104974757 := cert 104974757 2 [2,2,1231,21319] ⟨p2,p2,p1231,p21319,trivial⟩ (by decide +kernel)
private theorem p104974759 : Nat.Prime 104974759 := cert 104974759 3 [2,3,3,3,7,7,97,409] ⟨p2,p3,p3,p3,p7,p7,p97,p409,trivial⟩ (by decide +kernel)
private theorem p104974763 : Nat.Prime 104974763 := cert 104974763 2 [2,17,389,7937] ⟨p2,p17,p389,p7937,trivial⟩ (by decide +kernel)
private theorem p105784949 : Nat.Prime 105784949 := cert 105784949 2 [2,2,17,1555661] ⟨p2,p2,p17,p1555661,trivial⟩ (by decide +kernel)
private theorem p105784963 : Nat.Prime 105784963 := cert 105784963 3 [2,3,17630827] ⟨p2,p3,p17630827,trivial⟩ (by decide +kernel)
private theorem p105784967 : Nat.Prime 105784967 := cert 105784967 7 [2,7,7556069] ⟨p2,p7,p7556069,trivial⟩ (by decide +kernel)
private theorem p105784969 : Nat.Prime 105784969 := cert 105784969 7 [2,2,2,3,47,191,491] ⟨p2,p2,p2,p3,p47,p191,p491,trivial⟩ (by decide +kernel)
private theorem p105784993 : Nat.Prime 105784993 := cert 105784993 7 [2,2,2,2,2,3,3,367309] ⟨p2,p2,p2,p2,p2,p3,p3,p367309,trivial⟩ (by decide +kernel)
private theorem p105784997 : Nat.Prime 105784997 := cert 105784997 2 [2,2,26446249] ⟨p2,p2,p26446249,trivial⟩ (by decide +kernel)
private theorem p108250717 : Nat.Prime 108250717 := cert 108250717 2 [2,2,3,7,1288699] ⟨p2,p2,p3,p7,p1288699,trivial⟩ (by decide +kernel)
private theorem p108251491 : Nat.Prime 108251491 := cert 108251491 3 [2,3,5,29,124427] ⟨p2,p3,p5,p29,p124427,trivial⟩ (by decide +kernel)
private theorem p108251513 : Nat.Prime 108251513 := cert 108251513 3 [2,2,2,17,19,41893] ⟨p2,p2,p2,p17,p19,p41893,trivial⟩ (by decide +kernel)
private theorem p108251527 : Nat.Prime 108251527 := cert 108251527 3 [2,3,18041921] ⟨p2,p3,p18041921,trivial⟩ (by decide +kernel)
private theorem p108251537 : Nat.Prime 108251537 := cert 108251537 3 [2,2,2,2,1637,4133] ⟨p2,p2,p2,p2,p1637,p4133,trivial⟩ (by decide +kernel)
private theorem p108251543 : Nat.Prime 108251543 := cert 108251543 5 [2,7,191,40483] ⟨p2,p7,p191,p40483,trivial⟩ (by decide +kernel)
private theorem p108251551 : Nat.Prime 108251551 := cert 108251551 3 [2,3,3,5,5,11,19,1151] ⟨p2,p3,p3,p5,p5,p11,p19,p1151,trivial⟩ (by decide +kernel)
private theorem p109027181 : Nat.Prime 109027181 := cert 109027181 2 [2,2,5,557,9787] ⟨p2,p2,p5,p557,p9787,trivial⟩ (by decide +kernel)
private theorem p109027183 : Nat.Prime 109027183 := cert 109027183 13 [2,3,11,29,56963] ⟨p2,p3,p11,p29,p56963,trivial⟩ (by decide +kernel)
private theorem p109027207 : Nat.Prime 109027207 := cert 109027207 6 [2,3,3,19,318793] ⟨p2,p3,p3,p19,p318793,trivial⟩ (by decide +kernel)
private theorem p109027213 : Nat.Prime 109027213 := cert 109027213 5 [2,2,3,7,421,3083] ⟨p2,p2,p3,p7,p421,p3083,trivial⟩ (by decide +kernel)
private theorem p109027229 : Nat.Prime 109027229 := cert 109027229 2 [2,2,569,47903] ⟨p2,p2,p569,p47903,trivial⟩ (by decide +kernel)
private theorem p109052633 : Nat.Prime 109052633 := cert 109052633 5 [2,2,2,13,1048583] ⟨p2,p2,p2,p13,p1048583,trivial⟩ (by decide +kernel)
private theorem p111436243 : Nat.Prime 111436243 := cert 111436243 2 [2,3,23,807509] ⟨p2,p3,p23,p807509,trivial⟩ (by decide +kernel)
private theorem p112679647 : Nat.Prime 112679647 := cert 112679647 3 [2,3,18779941] ⟨p2,p3,p18779941,trivial⟩ (by decide +kernel)
private theorem p112679653 : Nat.Prime 112679653 := cert 112679653 6 [2,2,3,19,19,19,37,37] ⟨p2,p2,p3,p19,p19,p19,p37,p37,trivial⟩ (by decide +kernel)
private theorem p112679659 : Nat.Prime 112679659 := cert 112679659 3 [2,3,3,7,13,68791] ⟨p2,p3,p3,p7,p13,p68791,trivial⟩ (by decide +kernel)
private theorem p112679663 : Nat.Prime 112679663 := cert 112679663 5 [2,67,97,8669] ⟨p2,p67,p97,p8669,trivial⟩ (by decide +kernel)
private theorem p112679669 : Nat.Prime 112679669 := cert 112679669 2 [2,2,23,31,39509] ⟨p2,p2,p23,p31,p39509,trivial⟩ (by decide +kernel)
private theorem p112679681 : Nat.Prime 112679681 := cert 112679681 3 [2,2,2,2,2,2,2,2,5,47,1873] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p5,p47,p1873,trivial⟩ (by decide +kernel)
private theorem p112679683 : Nat.Prime 112679683 := cert 112679683 2 [2,3,331,56737] ⟨p2,p3,p331,p56737,trivial⟩ (by decide +kernel)
private theorem p112679701 : Nat.Prime 112679701 := cert 112679701 2 [2,2,3,5,5,7,53657] ⟨p2,p2,p3,p5,p5,p7,p53657,trivial⟩ (by decide +kernel)
private theorem p116770891 : Nat.Prime 116770891 := cert 116770891 3 [2,3,5,37,105199] ⟨p2,p3,p5,p37,p105199,trivial⟩ (by decide +kernel)
private theorem p116770921 : Nat.Prime 116770921 := cert 116770921 17 [2,2,2,3,5,7,7,7,2837] ⟨p2,p2,p2,p3,p5,p7,p7,p7,p2837,trivial⟩ (by decide +kernel)
private theorem p116770933 : Nat.Prime 116770933 := cert 116770933 2 [2,2,3,3,3243637] ⟨p2,p2,p3,p3,p3243637,trivial⟩ (by decide +kernel)
private theorem p116770939 : Nat.Prime 116770939 := cert 116770939 3 [2,3,661,29443] ⟨p2,p3,p661,p29443,trivial⟩ (by decide +kernel)
private theorem p122316197 : Nat.Prime 122316197 := cert 122316197 2 [2,2,30579049] ⟨p2,p2,p30579049,trivial⟩ (by decide +kernel)
private theorem p132526627 : Nat.Prime 132526627 := cert 132526627 2 [2,3,59,113,3313] ⟨p2,p3,p59,p113,p3313,trivial⟩ (by decide +kernel)
private theorem p144928991 : Nat.Prime 144928991 := cert 144928991 11 [2,5,14492899] ⟨p2,p5,p14492899,trivial⟩ (by decide +kernel)
private theorem p147887111 : Nat.Prime 147887111 := cert 147887111 7 [2,5,7,599,3527] ⟨p2,p5,p7,p599,p3527,trivial⟩ (by decide +kernel)
private theorem p156425719 : Nat.Prime 156425719 := cert 156425719 3 [2,3,26070953] ⟨p2,p3,p26070953,trivial⟩ (by decide +kernel)
private theorem p156741917 : Nat.Prime 156741917 := cert 156741917 2 [2,2,37,1059067] ⟨p2,p2,p37,p1059067,trivial⟩ (by decide +kernel)
private theorem p163307113 : Nat.Prime 163307113 := cert 163307113 5 [2,2,2,3,6804463] ⟨p2,p2,p2,p3,p6804463,trivial⟩ (by decide +kernel)
private theorem p173977057 : Nat.Prime 173977057 := cert 173977057 5 [2,2,2,2,2,3,3,11,54917] ⟨p2,p2,p2,p2,p2,p3,p3,p11,p54917,trivial⟩ (by decide +kernel)
private theorem p190331627 : Nat.Prime 190331627 := cert 190331627 2 [2,17,19,37,7963] ⟨p2,p17,p19,p37,p7963,trivial⟩ (by decide +kernel)
private theorem p208346819 : Nat.Prime 208346819 := cert 208346819 2 [2,19,19,59,67,73] ⟨p2,p19,p19,p59,p67,p73,trivial⟩ (by decide +kernel)
private theorem p208841071 : Nat.Prime 208841071 := cert 208841071 23 [2,3,5,359,19391] ⟨p2,p3,p5,p359,p19391,trivial⟩ (by decide +kernel)
private theorem p213185173 : Nat.Prime 213185173 := cert 213185173 6 [2,2,3,59,353,853] ⟨p2,p2,p3,p59,p353,p853,trivial⟩ (by decide +kernel)
private theorem p218830903 : Nat.Prime 218830903 := cert 218830903 3 [2,3,17,2145401] ⟨p2,p3,p17,p2145401,trivial⟩ (by decide +kernel)
private theorem p224503141 : Nat.Prime 224503141 := cert 224503141 13 [2,2,3,5,3741719] ⟨p2,p2,p3,p5,p3741719,trivial⟩ (by decide +kernel)
private theorem p224519807 : Nat.Prime 224519807 := cert 224519807 5 [2,7,863,18583] ⟨p2,p7,p863,p18583,trivial⟩ (by decide +kernel)
private theorem p243340817 : Nat.Prime 243340817 := cert 243340817 3 [2,2,2,2,569,26729] ⟨p2,p2,p2,p2,p569,p26729,trivial⟩ (by decide +kernel)
private theorem p255170939 : Nat.Prime 255170939 := cert 255170939 2 [2,11,53,218843] ⟨p2,p11,p53,p218843,trivial⟩ (by decide +kernel)
private theorem p284591467 : Nat.Prime 284591467 := cert 284591467 2 [2,3,3,23,449,1531] ⟨p2,p3,p3,p23,p449,p1531,trivial⟩ (by decide +kernel)
private theorem p294339769 : Nat.Prime 294339769 := cert 294339769 19 [2,2,2,3,17,757,953] ⟨p2,p2,p2,p3,p17,p757,p953,trivial⟩ (by decide +kernel)
private theorem p300391081 : Nat.Prime 300391081 := cert 300391081 17 [2,2,2,3,5,11,227569] ⟨p2,p2,p2,p3,p5,p11,p227569,trivial⟩ (by decide +kernel)
private theorem p305817773 : Nat.Prime 305817773 := cert 305817773 2 [2,2,13,5881111] ⟨p2,p2,p13,p5881111,trivial⟩ (by decide +kernel)
private theorem p345556171 : Nat.Prime 345556171 := cert 345556171 2 [2,3,3,5,29,43,3079] ⟨p2,p3,p3,p5,p29,p43,p3079,trivial⟩ (by decide +kernel)
private theorem p425361173 : Nat.Prime 425361173 := cert 425361173 2 [2,2,23,4623491] ⟨p2,p2,p23,p4623491,trivial⟩ (by decide +kernel)
private theorem p463023499 : Nat.Prime 463023499 := cert 463023499 2 [2,3,7,109,101141] ⟨p2,p3,p7,p109,p101141,trivial⟩ (by decide +kernel)
private theorem p519761239 : Nat.Prime 519761239 := cert 519761239 3 [2,3,311,278543] ⟨p2,p3,p311,p278543,trivial⟩ (by decide +kernel)
private theorem p521925907 : Nat.Prime 521925907 := cert 521925907 2 [2,3,86987651] ⟨p2,p3,p86987651,trivial⟩ (by decide +kernel)
private theorem p524687521 : Nat.Prime 524687521 := cert 524687521 11 [2,2,2,2,2,3,5,7,156157] ⟨p2,p2,p2,p2,p2,p3,p5,p7,p156157,trivial⟩ (by decide +kernel)
private theorem p553741543 : Nat.Prime 553741543 := cert 553741543 3 [2,3,3,3,10254473] ⟨p2,p3,p3,p3,p10254473,trivial⟩ (by decide +kernel)
private theorem p714822509 : Nat.Prime 714822509 := cert 714822509 2 [2,2,29,6162263] ⟨p2,p2,p29,p6162263,trivial⟩ (by decide +kernel)
private theorem p731550653 : Nat.Prime 731550653 := cert 731550653 2 [2,2,7,1051,24859] ⟨p2,p2,p7,p1051,p24859,trivial⟩ (by decide +kernel)
private theorem p763423757 : Nat.Prime 763423757 := cert 763423757 3 [2,2,97,1967587] ⟨p2,p2,p97,p1967587,trivial⟩ (by decide +kernel)
private theorem p1055987459 : Nat.Prime 1055987459 := cert 1055987459 2 [2,20507,25747] ⟨p2,p20507,p25747,trivial⟩ (by decide +kernel)
private theorem p1251035857 : Nat.Prime 1251035857 := cert 1251035857 5 [2,2,2,2,3,3,7,7,177301] ⟨p2,p2,p2,p2,p3,p3,p7,p7,p177301,trivial⟩ (by decide +kernel)
private theorem p1436816261 : Nat.Prime 1436816261 := cert 1436816261 2 [2,2,5,11,811,8053] ⟨p2,p2,p5,p11,p811,p8053,trivial⟩ (by decide +kernel)
private theorem p1479306539 : Nat.Prime 1479306539 := cert 1479306539 2 [2,1091,677959] ⟨p2,p1091,p677959,trivial⟩ (by decide +kernel)
private theorem p1531416401 : Nat.Prime 1531416401 := cert 1531416401 6 [2,2,2,2,5,5,83,193,239] ⟨p2,p2,p2,p2,p5,p5,p83,p193,p239,trivial⟩ (by decide +kernel)
private theorem p1640947081 : Nat.Prime 1640947081 := cert 1640947081 29 [2,2,2,3,5,43,163,1951] ⟨p2,p2,p2,p3,p5,p43,p163,p1951,trivial⟩ (by decide +kernel)
private theorem p1751408783 : Nat.Prime 1751408783 := cert 1751408783 5 [2,17,17,3030119] ⟨p2,p17,p17,p3030119,trivial⟩ (by decide +kernel)
private theorem p1754386943 : Nat.Prime 1754386943 := cert 1754386943 5 [2,7,11,593,19211] ⟨p2,p7,p11,p593,p19211,trivial⟩ (by decide +kernel)
private theorem p1785754769 : Nat.Prime 1785754769 := cert 1785754769 3 [2,2,2,2,7,15944239] ⟨p2,p2,p2,p2,p7,p15944239,trivial⟩ (by decide +kernel)
private theorem p1838236319 : Nat.Prime 1838236319 := cert 1838236319 17 [2,1097,837847] ⟨p2,p1097,p837847,trivial⟩ (by decide +kernel)
private theorem p1976288357 : Nat.Prime 1976288357 := cert 1976288357 2 [2,2,7,70581727] ⟨p2,p2,p7,p70581727,trivial⟩ (by decide +kernel)
private theorem p1984185997 : Nat.Prime 1984185997 := cert 1984185997 2 [2,2,3,13,12719141] ⟨p2,p2,p3,p13,p12719141,trivial⟩ (by decide +kernel)
private theorem p2001503029 : Nat.Prime 2001503029 := cert 2001503029 2 [2,2,3,7,389,61253] ⟨p2,p2,p3,p7,p389,p61253,trivial⟩ (by decide +kernel)
private theorem p2001510431 : Nat.Prime 2001510431 := cert 2001510431 17 [2,5,67,67,44587] ⟨p2,p5,p67,p67,p44587,trivial⟩ (by decide +kernel)
private theorem p2003940611 : Nat.Prime 2003940611 := cert 2003940611 6 [2,5,7,43,665761] ⟨p2,p5,p7,p43,p665761,trivial⟩ (by decide +kernel)
private theorem p2169241049 : Nat.Prime 2169241049 := cert 2169241049 3 [2,2,2,13,20858087] ⟨p2,p2,p2,p13,p20858087,trivial⟩ (by decide +kernel)
private theorem p2325603727 : Nat.Prime 2325603727 := cert 2325603727 3 [2,3,3,83,109,14281] ⟨p2,p3,p3,p83,p109,p14281,trivial⟩ (by decide +kernel)
private theorem p2500161809 : Nat.Prime 2500161809 := cert 2500161809 3 [2,2,2,2,97,163,9883] ⟨p2,p2,p2,p2,p97,p163,p9883,trivial⟩ (by decide +kernel)
private theorem p2702757091 : Nat.Prime 2702757091 := cert 2702757091 2 [2,3,5,11,47,174259] ⟨p2,p3,p5,p11,p47,p174259,trivial⟩ (by decide +kernel)
private theorem p2747402239 : Nat.Prime 2747402239 := cert 2747402239 15 [2,3,7,65414339] ⟨p2,p3,p7,p65414339,trivial⟩ (by decide +kernel)
private theorem p2976234851 : Nat.Prime 2976234851 := cert 2976234851 2 [2,5,5,131,454387] ⟨p2,p5,p5,p131,p454387,trivial⟩ (by decide +kernel)
private theorem p2980883249 : Nat.Prime 2980883249 := cert 2980883249 3 [2,2,2,2,7,7,19,83,2411] ⟨p2,p2,p2,p2,p7,p7,p19,p83,p2411,trivial⟩ (by decide +kernel)
private theorem p3125032621 : Nat.Prime 3125032621 := cert 3125032621 2 [2,2,3,5,257,202661] ⟨p2,p2,p3,p5,p257,p202661,trivial⟩ (by decide +kernel)
private theorem p3194960609 : Nat.Prime 3194960609 := cert 3194960609 3 [2,2,2,2,2,7,14263217] ⟨p2,p2,p2,p2,p2,p7,p14263217,trivial⟩ (by decide +kernel)
private theorem p3195184537 : Nat.Prime 3195184537 := cert 3195184537 5 [2,2,2,3,3,3,547,27043] ⟨p2,p2,p2,p3,p3,p3,p547,p27043,trivial⟩ (by decide +kernel)
private theorem p3343087277 : Nat.Prime 3343087277 := cert 3343087277 2 [2,2,401,2084219] ⟨p2,p2,p401,p2084219,trivial⟩ (by decide +kernel)
private theorem p3703787669 : Nat.Prime 3703787669 := cert 3703787669 3 [2,2,7,3761,35171] ⟨p2,p2,p7,p3761,p35171,trivial⟩ (by decide +kernel)
private theorem p4201737103 : Nat.Prime 4201737103 := cert 4201737103 6 [2,3,3,17,19,277,2609] ⟨p2,p3,p3,p17,p19,p277,p2609,trivial⟩ (by decide +kernel)
private theorem p4201782007 : Nat.Prime 4201782007 := cert 4201782007 5 [2,3,79,1567,5657] ⟨p2,p3,p79,p1567,p5657,trivial⟩ (by decide +kernel)
private theorem p5000323619 : Nat.Prime 5000323619 := cert 5000323619 2 [2,2500161809] ⟨p2,p2500161809,trivial⟩ (by decide +kernel)
private theorem p5000323667 : Nat.Prime 5000323667 := cert 5000323667 2 [2,13,13,13,29,39241] ⟨p2,p13,p13,p13,p29,p39241,trivial⟩ (by decide +kernel)
private theorem p5004143429 : Nat.Prime 5004143429 := cert 5004143429 2 [2,2,1251035857] ⟨p2,p2,p1251035857,trivial⟩ (by decide +kernel)
private theorem p5005623031 : Nat.Prime 5005623031 := cert 5005623031 13 [2,3,5,1093,152657] ⟨p2,p3,p5,p1093,p152657,trivial⟩ (by decide +kernel)
private theorem p5014630949 : Nat.Prime 5014630949 := cert 5014630949 2 [2,2,829,1512253] ⟨p2,p2,p829,p1512253,trivial⟩ (by decide +kernel)
private theorem p5050572881 : Nat.Prime 5050572881 := cert 5050572881 6 [2,2,2,2,5,1367,46183] ⟨p2,p2,p2,p2,p5,p1367,p46183,trivial⟩ (by decide +kernel)
private theorem p5076432623 : Nat.Prime 5076432623 := cert 5076432623 5 [2,139,18260549] ⟨p2,p139,p18260549,trivial⟩ (by decide +kernel)
private theorem p5076852229 : Nat.Prime 5076852229 := cert 5076852229 2 [2,2,3,3,3,3,3,3,7,248719] ⟨p2,p2,p3,p3,p3,p3,p3,p3,p7,p248719,trivial⟩ (by decide +kernel)
private theorem p5155360253 : Nat.Prime 5155360253 := cert 5155360253 2 [2,2,7,47,269,14563] ⟨p2,p2,p7,p47,p269,p14563,trivial⟩ (by decide +kernel)
private theorem p7300224511 : Nat.Prime 7300224511 := cert 7300224511 13 [2,3,5,243340817] ⟨p2,p3,p5,p243340817,trivial⟩ (by decide +kernel)
private theorem p7937244127 : Nat.Prime 7937244127 := cert 7937244127 6 [2,3,3,7,7,8999143] ⟨p2,p3,p3,p7,p7,p8999143,trivial⟩ (by decide +kernel)
private theorem p8334422983 : Nat.Prime 8334422983 := cert 8334422983 3 [2,3,3,463023499] ⟨p2,p3,p3,p463023499,trivial⟩ (by decide +kernel)
private theorem p8772141383 : Nat.Prime 8772141383 := cert 8772141383 5 [2,47,2137,43669] ⟨p2,p47,p2137,p43669,trivial⟩ (by decide +kernel)
private theorem p8928594811 : Nat.Prime 8928594811 := cert 8928594811 10 [2,3,3,5,89,1114681] ⟨p2,p3,p3,p5,p89,p1114681,trivial⟩ (by decide +kernel)
private theorem p9341273269 : Nat.Prime 9341273269 := cert 9341273269 7 [2,2,3,3,3,23,3760577] ⟨p2,p2,p3,p3,p3,p23,p3760577,trivial⟩ (by decide +kernel)
private theorem p10000647253 : Nat.Prime 10000647253 := cert 10000647253 2 [2,2,3,3,151,281,6547] ⟨p2,p2,p3,p3,p151,p281,p6547,trivial⟩ (by decide +kernel)
private theorem p10000647259 : Nat.Prime 10000647259 := cert 10000647259 2 [2,3,7,7,7,83,127,461] ⟨p2,p3,p7,p7,p7,p83,p127,p461,trivial⟩ (by decide +kernel)
private theorem p10000647269 : Nat.Prime 10000647269 := cert 10000647269 2 [2,2,37,67571941] ⟨p2,p2,p37,p67571941,trivial⟩ (by decide +kernel)
private theorem p10000647271 : Nat.Prime 10000647271 := cert 10000647271 3 [2,3,3,5,401,487,569] ⟨p2,p3,p3,p5,p401,p487,p569,trivial⟩ (by decide +kernel)
private theorem p10000647281 : Nat.Prime 10000647281 := cert 10000647281 3 [2,2,2,2,5,13,9616007] ⟨p2,p2,p2,p2,p5,p13,p9616007,trivial⟩ (by decide +kernel)
private theorem p10000647287 : Nat.Prime 10000647287 := cert 10000647287 5 [2,7,293,2437993] ⟨p2,p7,p293,p2437993,trivial⟩ (by decide +kernel)
private theorem p10000647301 : Nat.Prime 10000647301 := cert 10000647301 11 [2,2,3,5,5,7,4762213] ⟨p2,p2,p3,p5,p5,p7,p4762213,trivial⟩ (by decide +kernel)
private theorem p10000647311 : Nat.Prime 10000647311 := cert 10000647311 7 [2,5,47,101,191,1103] ⟨p2,p5,p47,p101,p191,p1103,trivial⟩ (by decide +kernel)
private theorem p10000647313 : Nat.Prime 10000647313 := cert 10000647313 5 [2,2,2,2,3,208346819] ⟨p2,p2,p2,p2,p3,p208346819,trivial⟩ (by decide +kernel)
private theorem p10007515109 : Nat.Prime 10007515109 := cert 10007515109 2 [2,2,31,101,881,907] ⟨p2,p2,p31,p101,p881,p907,trivial⟩ (by decide +kernel)
private theorem p10007515117 : Nat.Prime 10007515117 := cert 10007515117 2 [2,2,3,3,3,997,92941] ⟨p2,p2,p3,p3,p3,p997,p92941,trivial⟩ (by decide +kernel)
private theorem p10007515121 : Nat.Prime 10007515121 := cert 10007515121 3 [2,2,2,2,5,17,17,53,8167] ⟨p2,p2,p2,p2,p5,p17,p17,p53,p8167,trivial⟩ (by decide +kernel)
private theorem p10007515127 : Nat.Prime 10007515127 := cert 10007515127 5 [2,7,714822509] ⟨p2,p7,p714822509,trivial⟩ (by decide +kernel)
private theorem p10007515129 : Nat.Prime 10007515129 := cert 10007515129 14 [2,2,2,3,13,32075369] ⟨p2,p2,p2,p3,p13,p32075369,trivial⟩ (by decide +kernel)
private theorem p10007552123 : Nat.Prime 10007552123 := cert 10007552123 2 [2,31,2141,75391] ⟨p2,p31,p2141,p75391,trivial⟩ (by decide +kernel)
private theorem p10007552141 : Nat.Prime 10007552141 := cert 10007552141 3 [2,2,5,5347,93581] ⟨p2,p2,p5,p5347,p93581,trivial⟩ (by decide +kernel)
private theorem p10007552143 : Nat.Prime 10007552143 := cert 10007552143 3 [2,3,3,7,7,139,81629] ⟨p2,p3,p3,p7,p7,p139,p81629,trivial⟩ (by decide +kernel)
private theorem p10007552147 : Nat.Prime 10007552147 := cert 10007552147 2 [2,17,294339769] ⟨p2,p17,p294339769,trivial⟩ (by decide +kernel)
private theorem p10008286811 : Nat.Prime 10008286811 := cert 10008286811 2 [2,5,1879,532639] ⟨p2,p5,p1879,p532639,trivial⟩ (by decide +kernel)
private theorem p10008286819 : Nat.Prime 10008286819 := cert 10008286819 2 [2,3,17,2843,34513] ⟨p2,p3,p17,p2843,p34513,trivial⟩ (by decide +kernel)
private theorem p10008286823 : Nat.Prime 10008286823 := cert 10008286823 5 [2,19,31,8495999] ⟨p2,p19,p31,p8495999,trivial⟩ (by decide +kernel)
private theorem p10011245999 : Nat.Prime 10011245999 := cert 10011245999 23 [2,13,13,47,630193] ⟨p2,p13,p13,p47,p630193,trivial⟩ (by decide +kernel)
private theorem p10011246017 : Nat.Prime 10011246017 := cert 10011246017 3 [2,2,2,2,2,2,156425719] ⟨p2,p2,p2,p2,p2,p2,p156425719,trivial⟩ (by decide +kernel)
private theorem p10011246023 : Nat.Prime 10011246023 := cert 10011246023 5 [2,19087,262253] ⟨p2,p19087,p262253,trivial⟩ (by decide +kernel)
private theorem p10019703059 : Nat.Prime 10019703059 := cert 10019703059 2 [2,29,11971,14431] ⟨p2,p29,p11971,p14431,trivial⟩ (by decide +kernel)
private theorem p10019703077 : Nat.Prime 10019703077 := cert 10019703077 2 [2,2,97,2333,11069] ⟨p2,p2,p97,p2333,p11069,trivial⟩ (by decide +kernel)
private theorem p10019703079 : Nat.Prime 10019703079 := cert 10019703079 6 [2,3,3,3,3,3,7,11,267749] ⟨p2,p3,p3,p3,p3,p3,p7,p11,p267749,trivial⟩ (by decide +kernel)
private theorem p10019703091 : Nat.Prime 10019703091 := cert 10019703091 2 [2,3,5,577,578839] ⟨p2,p3,p5,p577,p578839,trivial⟩ (by decide +kernel)
private theorem p10019703097 : Nat.Prime 10019703097 := cert 10019703097 7 [2,2,2,3,3,13,13,823447] ⟨p2,p2,p2,p3,p3,p13,p13,p823447,trivial⟩ (by decide +kernel)
private theorem p10019703121 : Nat.Prime 10019703121 := cert 10019703121 11 [2,2,2,2,3,5,7,443,13463] ⟨p2,p2,p2,p2,p3,p5,p7,p443,p13463,trivial⟩ (by decide +kernel)
private theorem p10029261841 : Nat.Prime 10029261841 := cert 10029261841 46 [2,2,2,2,3,5,13,83,38729] ⟨p2,p2,p2,p2,p3,p5,p13,p83,p38729,trivial⟩ (by decide +kernel)
private theorem p10029261871 : Nat.Prime 10029261871 := cert 10029261871 3 [2,3,3,5,111436243] ⟨p2,p3,p3,p5,p111436243,trivial⟩ (by decide +kernel)
private theorem p10029261883 : Nat.Prime 10029261883 := cert 10029261883 3 [2,3,127,163,80747] ⟨p2,p3,p127,p163,p80747,trivial⟩ (by decide +kernel)
private theorem p10029261889 : Nat.Prime 10029261889 := cert 10029261889 7 [2,2,2,2,2,2,3,3,3,3,1934657] ⟨p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p1934657,trivial⟩ (by decide +kernel)
private theorem p11905115983 : Nat.Prime 11905115983 := cert 11905115983 3 [2,3,1984185997] ⟨p2,p3,p1984185997,trivial⟩ (by decide +kernel)
private theorem p13889526769 : Nat.Prime 13889526769 := cert 13889526769 7 [2,2,2,2,3,3,13,83,89393] ⟨p2,p2,p2,p2,p3,p3,p13,p83,p89393,trivial⟩ (by decide +kernel)
private theorem p14084540399 : Nat.Prime 14084540399 := cert 14084540399 13 [2,37,190331627] ⟨p2,p37,p190331627,trivial⟩ (by decide +kernel)
private theorem p14286038153 : Nat.Prime 14286038153 := cert 14286038153 3 [2,2,2,1785754769] ⟨p2,p2,p2,p1785754769,trivial⟩ (by decide +kernel)
private theorem p14706029969 : Nat.Prime 14706029969 := cert 14706029969 3 [2,2,2,2,7,179,593,1237] ⟨p2,p2,p2,p2,p7,p179,p593,p1237,trivial⟩ (by decide +kernel)
private theorem p16393473911 : Nat.Prime 16393473911 := cert 16393473911 11 [2,5,11,59,2525959] ⟨p2,p5,p11,p59,p2525959,trivial⟩ (by decide +kernel)
private theorem p41666723783 : Nat.Prime 41666723783 := cert 41666723783 5 [2,29881,697211] ⟨p2,p29881,p697211,trivial⟩ (by decide +kernel)
private theorem p55556089037 : Nat.Prime 55556089037 := cert 55556089037 2 [2,2,7,23,86267219] ⟨p2,p2,p7,p23,p86267219,trivial⟩ (by decide +kernel)
private theorem p71432659049 : Nat.Prime 71432659049 := cert 71432659049 3 [2,2,2,73,122316197] ⟨p2,p2,p2,p73,p122316197,trivial⟩ (by decide +kernel)
private theorem p83344229831 : Nat.Prime 83344229831 := cert 83344229831 7 [2,5,8334422983] ⟨p2,p5,p8334422983,trivial⟩ (by decide +kernel)
private theorem p90913266121 : Nat.Prime 90913266121 := cert 90913266121 7 [2,2,2,3,5,3307,229093] ⟨p2,p2,p2,p3,p5,p3307,p229093,trivial⟩ (by decide +kernel)
private theorem p100002012361 : Nat.Prime 100002012361 := cert 100002012361 7 [2,2,2,3,5,10429,79907] ⟨p2,p2,p2,p3,p5,p10429,p79907,trivial⟩ (by decide +kernel)
private theorem p100002267067 : Nat.Prime 100002267067 := cert 100002267067 2 [2,3,13,17,19,3969289] ⟨p2,p3,p13,p17,p19,p3969289,trivial⟩ (by decide +kernel)
private theorem p125000069687 : Nat.Prime 125000069687 := cert 125000069687 5 [2,152531,409753] ⟨p2,p152531,p409753,trivial⟩ (by decide +kernel)
private theorem p125016344741 : Nat.Prime 125016344741 := cert 125016344741 3 [2,2,5,7,41,21779851] ⟨p2,p2,p5,p7,p41,p21779851,trivial⟩ (by decide +kernel)
private theorem p142857516983 : Nat.Prime 142857516983 := cert 142857516983 5 [2,67,113,9434521] ⟨p2,p67,p113,p9434521,trivial⟩ (by decide +kernel)
private theorem p142858514657 : Nat.Prime 142858514657 := cert 142858514657 3 [2,2,2,2,2,11,13,41,761441] ⟨p2,p2,p2,p2,p2,p11,p13,p41,p761441,trivial⟩ (by decide +kernel)
private theorem p142859061503 : Nat.Prime 142859061503 := cert 142859061503 5 [2,17,4201737103] ⟨p2,p17,p4201737103,trivial⟩ (by decide +kernel)
private theorem p142864916429 : Nat.Prime 142864916429 := cert 142864916429 3 [2,2,13,2747402239] ⟨p2,p2,p13,p2747402239,trivial⟩ (by decide +kernel)
private theorem p200000111491 : Nat.Prime 200000111491 := cert 200000111491 2 [2,3,3,5,9173,242257] ⟨p2,p3,p3,p5,p9173,p242257,trivial⟩ (by decide +kernel)
private theorem p200001920537 : Nat.Prime 200001920537 := cert 200001920537 3 [2,2,2,11,31,8093,9059] ⟨p2,p2,p2,p11,p31,p8093,p9059,trivial⟩ (by decide +kernel)
private theorem p200004534143 : Nat.Prime 200004534143 := cert 200004534143 7 [2,7,14286038153] ⟨p2,p7,p14286038153,trivial⟩ (by decide +kernel)
private theorem p250000139377 : Nat.Prime 250000139377 := cert 250000139377 29 [2,2,2,2,3,3,13,83,1019,1579] ⟨p2,p2,p2,p2,p3,p3,p13,p83,p1019,p1579,trivial⟩ (by decide +kernel)
private theorem p250014306667 : Nat.Prime 250014306667 := cert 250014306667 2 [2,3,195967,212633] ⟨p2,p3,p195967,p212633,trivial⟩ (by decide +kernel)
private theorem p333336679301 : Nat.Prime 333336679301 := cert 333336679301 2 [2,2,5,5,23,144928991] ⟨p2,p2,p5,p5,p23,p144928991,trivial⟩ (by decide +kernel)
private theorem p333337073479 : Nat.Prime 333337073479 := cert 333337073479 6 [2,3,37,37,113,359129] ⟨p2,p3,p37,p37,p113,p359129,trivial⟩ (by decide +kernel)
private theorem p333337548211 : Nat.Prime 333337548211 := cert 333337548211 12 [2,3,5,709,2011,7793] ⟨p2,p3,p5,p709,p2011,p7793,trivial⟩ (by decide +kernel)
private theorem p333337810147 : Nat.Prime 333337810147 := cert 333337810147 2 [2,3,11,5050572881] ⟨p2,p3,p11,p5050572881,trivial⟩ (by decide +kernel)
private theorem p392312579053 : Nat.Prime 392312579053 := cert 392312579053 5 [2,2,3,157,2797,74449] ⟨p2,p2,p3,p157,p2797,p74449,trivial⟩ (by decide +kernel)
private theorem p500000278769 : Nat.Prime 500000278769 := cert 500000278769 3 [2,2,2,2,17,1838236319] ⟨p2,p2,p2,p2,p17,p1838236319,trivial⟩ (by decide +kernel)
private theorem p500000685421 : Nat.Prime 500000685421 := cert 500000685421 6 [2,2,3,5,223,3613,10343] ⟨p2,p2,p3,p5,p223,p3613,p10343,trivial⟩ (by decide +kernel)
private theorem p500001184201 : Nat.Prime 500001184201 := cert 500001184201 33 [2,2,2,3,5,5,7,7,7,19,71,1801] ⟨p2,p2,p2,p3,p5,p5,p7,p7,p7,p19,p71,p1801,trivial⟩ (by decide +kernel)
private theorem p500005018907 : Nat.Prime 500005018907 := cert 500005018907 2 [2,479,521925907] ⟨p2,p479,p521925907,trivial⟩ (by decide +kernel)
private theorem p500005219361 : Nat.Prime 500005219361 := cert 500005219361 13 [2,2,2,2,2,5,3125032621] ⟨p2,p2,p2,p2,p2,p5,p3125032621,trivial⟩ (by decide +kernel)
private theorem p500005610183 : Nat.Prime 500005610183 := cert 500005610183 5 [2,13,13,1479306539] ⟨p2,p13,p13,p1479306539,trivial⟩ (by decide +kernel)
private theorem p500006322271 : Nat.Prime 500006322271 := cert 500006322271 12 [2,3,3,5,7,13,347,175939] ⟨p2,p3,p3,p5,p7,p13,p347,p175939,trivial⟩ (by decide +kernel)
private theorem p500010311929 : Nat.Prime 500010311929 := cert 500010311929 11 [2,2,2,3,1663,12527819] ⟨p2,p2,p2,p3,p1663,p12527819,trivial⟩ (by decide +kernel)
private theorem p500012058823 : Nat.Prime 500012058823 := cert 500012058823 3 [2,3,59,4657,303299] ⟨p2,p3,p59,p4657,p303299,trivial⟩ (by decide +kernel)
private theorem p500022963709 : Nat.Prime 500022963709 := cert 500022963709 2 [2,2,3,128747,323647] ⟨p2,p2,p3,p128747,p323647,trivial⟩ (by decide +kernel)
private theorem p500028613319 : Nat.Prime 500028613319 := cert 500028613319 7 [2,13,44179,435317] ⟨p2,p13,p44179,p435317,trivial⟩ (by decide +kernel)
private theorem p500042560837 : Nat.Prime 500042560837 := cert 500042560837 2 [2,2,3,7,13,163,2809291] ⟨p2,p2,p3,p7,p13,p163,p2809291,trivial⟩ (by decide +kernel)
private theorem p500046379993 : Nat.Prime 500046379993 := cert 500046379993 5 [2,2,2,3,3,3,1367,1693511] ⟨p2,p2,p2,p3,p3,p3,p1367,p1693511,trivial⟩ (by decide +kernel)
private theorem p500065378961 : Nat.Prime 500065378961 := cert 500065378961 3 [2,2,2,2,5,7,41,21779851] ⟨p2,p2,p2,p2,p5,p7,p41,p21779851,trivial⟩ (by decide +kernel)
private theorem p1000000557463 : Nat.Prime 1000000557463 := cert 1000000557463 3 [2,3,5087,32763271] ⟨p2,p3,p5087,p32763271,trivial⟩ (by decide +kernel)
private theorem p1000000557467 : Nat.Prime 1000000557467 := cert 1000000557467 2 [2,251,373,5340571] ⟨p2,p251,p373,p5340571,trivial⟩ (by decide +kernel)
private theorem p1000000557473 : Nat.Prime 1000000557473 := cert 1000000557473 3 [2,2,2,2,2,7,19,2857,82241] ⟨p2,p2,p2,p2,p2,p7,p19,p2857,p82241,trivial⟩ (by decide +kernel)
private theorem p1000000557481 : Nat.Prime 1000000557481 := cert 1000000557481 31 [2,2,2,3,5,89,313,299147] ⟨p2,p2,p2,p3,p5,p89,p313,p299147,trivial⟩ (by decide +kernel)
private theorem p1000000557487 : Nat.Prime 1000000557487 := cert 1000000557487 3 [2,3,3,7,773,10267157] ⟨p2,p3,p3,p7,p773,p10267157,trivial⟩ (by decide +kernel)
private theorem p1000000557497 : Nat.Prime 1000000557497 := cert 1000000557497 3 [2,2,2,125000069687] ⟨p2,p2,p2,p125000069687,trivial⟩ (by decide +kernel)
private theorem p1000000557503 : Nat.Prime 1000000557503 := cert 1000000557503 5 [2,17,73,131,3075581] ⟨p2,p17,p73,p131,p3075581,trivial⟩ (by decide +kernel)
private theorem p1000000557509 : Nat.Prime 1000000557509 := cert 1000000557509 2 [2,2,250000139377] ⟨p2,p2,p250000139377,trivial⟩ (by decide +kernel)
private theorem p1000000557511 : Nat.Prime 1000000557511 := cert 1000000557511 6 [2,3,5,19,1754386943] ⟨p2,p3,p5,p19,p1754386943,trivial⟩ (by decide +kernel)
private theorem p1000001370791 : Nat.Prime 1000001370791 := cert 1000001370791 11 [2,5,119237,838667] ⟨p2,p5,p119237,p838667,trivial⟩ (by decide +kernel)
private theorem p1000001370793 : Nat.Prime 1000001370793 := cert 1000001370793 5 [2,2,2,3,41666723783] ⟨p2,p2,p2,p3,p41666723783,trivial⟩ (by decide +kernel)
private theorem p1000001370811 : Nat.Prime 1000001370811 := cert 1000001370811 2 [2,3,5,13,23,29,1571,2447] ⟨p2,p3,p5,p13,p23,p29,p1571,p2447,trivial⟩ (by decide +kernel)
private theorem p1000001908579 : Nat.Prime 1000001908579 := cert 1000001908579 2 [2,3,83,7207,278623] ⟨p2,p3,p83,p7207,p278623,trivial⟩ (by decide +kernel)
private theorem p1000001908597 : Nat.Prime 1000001908597 := cert 1000001908597 2 [2,2,3,23,101,151,237571] ⟨p2,p2,p3,p23,p101,p151,p237571,trivial⟩ (by decide +kernel)
private theorem p1000001908603 : Nat.Prime 1000001908603 := cert 1000001908603 2 [2,3,3,3,11593,1597391] ⟨p2,p3,p3,p3,p11593,p1597391,trivial⟩ (by decide +kernel)
private theorem p1000001908613 : Nat.Prime 1000001908613 := cert 1000001908613 2 [2,2,7,101051,353429] ⟨p2,p2,p7,p101051,p353429,trivial⟩ (by decide +kernel)
private theorem p1000001908621 : Nat.Prime 1000001908621 := cert 1000001908621 10 [2,2,3,3,5,11,13,43,53,17047] ⟨p2,p2,p3,p3,p5,p11,p13,p43,p53,p17047,trivial⟩ (by decide +kernel)
private theorem p1000001908637 : Nat.Prime 1000001908637 := cert 1000001908637 2 [2,2,131,1031,1851019] ⟨p2,p2,p131,p1031,p1851019,trivial⟩ (by decide +kernel)
private theorem p1000001908643 : Nat.Prime 1000001908643 := cert 1000001908643 2 [2,11,23,1976288357] ⟨p2,p11,p23,p1976288357,trivial⟩ (by decide +kernel)
private theorem p1000002368341 : Nat.Prime 1000002368341 := cert 1000002368341 2 [2,2,3,3,5,73,76103681] ⟨p2,p2,p3,p3,p5,p73,p76103681,trivial⟩ (by decide +kernel)
private theorem p1000002368357 : Nat.Prime 1000002368357 := cert 1000002368357 3 [2,2,59,1117,3793463] ⟨p2,p2,p59,p1117,p3793463,trivial⟩ (by decide +kernel)
private theorem p1000002368371 : Nat.Prime 1000002368371 := cert 1000002368371 3 [2,3,5,947,35198957] ⟨p2,p3,p5,p947,p35198957,trivial⟩ (by decide +kernel)
private theorem p1000002368401 : Nat.Prime 1000002368401 := cert 1000002368401 74 [2,2,2,2,3,5,5,7,7,7,19,71,1801] ⟨p2,p2,p2,p2,p3,p5,p5,p7,p7,p7,p19,p71,p1801,trivial⟩ (by decide +kernel)
private theorem p1000002618829 : Nat.Prime 1000002618829 := cert 1000002618829 2 [2,2,3,3,101,149,1845827] ⟨p2,p2,p3,p3,p101,p149,p1845827,trivial⟩ (by decide +kernel)
private theorem p1000002618833 : Nat.Prime 1000002618833 := cert 1000002618833 3 [2,2,2,2,7,8928594811] ⟨p2,p2,p2,p2,p7,p8928594811,trivial⟩ (by decide +kernel)
private theorem p1000002618841 : Nat.Prime 1000002618841 := cert 1000002618841 11 [2,2,2,3,5,3319,2510803] ⟨p2,p2,p2,p3,p5,p3319,p2510803,trivial⟩ (by decide +kernel)
private theorem p1000002618869 : Nat.Prime 1000002618869 := cert 1000002618869 2 [2,2,11,1063,21380369] ⟨p2,p2,p11,p1063,p21380369,trivial⟩ (by decide +kernel)
private theorem p1000009602611 : Nat.Prime 1000009602611 := cert 1000009602611 2 [2,5,43,2325603727] ⟨p2,p5,p43,p2325603727,trivial⟩ (by decide +kernel)
private theorem p1000009602617 : Nat.Prime 1000009602617 := cert 1000009602617 3 [2,2,2,109,3251,352753] ⟨p2,p2,p2,p109,p3251,p352753,trivial⟩ (by decide +kernel)
private theorem p1000009602637 : Nat.Prime 1000009602637 := cert 1000009602637 2 [2,2,3,11,257,29477939] ⟨p2,p2,p3,p11,p257,p29477939,trivial⟩ (by decide +kernel)
private theorem p1000009602643 : Nat.Prime 1000009602643 := cert 1000009602643 5 [2,3,227,1129,650329] ⟨p2,p3,p227,p1129,p650329,trivial⟩ (by decide +kernel)
private theorem p1000009602667 : Nat.Prime 1000009602667 := cert 1000009602667 2 [2,3,3,55556089037] ⟨p2,p3,p3,p55556089037,trivial⟩ (by decide +kernel)
private theorem p1000009602673 : Nat.Prime 1000009602673 := cert 1000009602673 5 [2,2,2,2,3,509,40930321] ⟨p2,p2,p2,p2,p3,p509,p40930321,trivial⟩ (by decide +kernel)
private theorem p1000009602677 : Nat.Prime 1000009602677 := cert 1000009602677 2 [2,2,7,3863,9245309] ⟨p2,p2,p7,p3863,p9245309,trivial⟩ (by decide +kernel)
private theorem p1000010037821 : Nat.Prime 1000010037821 := cert 1000010037821 2 [2,2,5,71,653,683,1579] ⟨p2,p2,p5,p71,p653,p683,p1579,trivial⟩ (by decide +kernel)
private theorem p1000010037833 : Nat.Prime 1000010037833 := cert 1000010037833 3 [2,2,2,13,151,63678683] ⟨p2,p2,p2,p13,p151,p63678683,trivial⟩ (by decide +kernel)
private theorem p1000010037869 : Nat.Prime 1000010037869 := cert 1000010037869 2 [2,2,499,9587,52259] ⟨p2,p2,p499,p9587,p52259,trivial⟩ (by decide +kernel)
private theorem p1000010037881 : Nat.Prime 1000010037881 := cert 1000010037881 3 [2,2,2,5,7,7,7,193,377653] ⟨p2,p2,p2,p5,p7,p7,p7,p193,p377653,trivial⟩ (by decide +kernel)
private theorem p1000010037893 : Nat.Prime 1000010037893 := cert 1000010037893 2 [2,2,17,14706029969] ⟨p2,p2,p17,p14706029969,trivial⟩ (by decide +kernel)
private theorem p1000010438699 : Nat.Prime 1000010438699 := cert 1000010438699 2 [2,23,37,3739,157141] ⟨p2,p23,p37,p3739,p157141,trivial⟩ (by decide +kernel)
private theorem p1000010438711 : Nat.Prime 1000010438711 := cert 1000010438711 7 [2,5,569,10163,17293] ⟨p2,p5,p569,p10163,p17293,trivial⟩ (by decide +kernel)
private theorem p1000011220379 : Nat.Prime 1000011220379 := cert 1000011220379 2 [2,17,131,224519807] ⟨p2,p17,p131,p224519807,trivial⟩ (by decide +kernel)
private theorem p1000011220381 : Nat.Prime 1000011220381 := cert 1000011220381 2 [2,2,3,3,5,167,941,35353] ⟨p2,p2,p3,p3,p5,p167,p941,p35353,trivial⟩ (by decide +kernel)
private theorem p1000011220423 : Nat.Prime 1000011220423 := cert 1000011220423 5 [2,3,23,6553,1105823] ⟨p2,p3,p23,p6553,p1105823,trivial⟩ (by decide +kernel)
private theorem p1000011220427 : Nat.Prime 1000011220427 := cert 1000011220427 2 [2,977,1607,318467] ⟨p2,p977,p1607,p318467,trivial⟩ (by decide +kernel)
private theorem p1000011220433 : Nat.Prime 1000011220433 := cert 1000011220433 3 [2,2,2,2,7,563,15859097] ⟨p2,p2,p2,p2,p7,p563,p15859097,trivial⟩ (by decide +kernel)
private theorem p1000012644551 : Nat.Prime 1000012644551 := cert 1000012644551 7 [2,5,5,19,73,601,23993] ⟨p2,p5,p5,p19,p73,p601,p23993,trivial⟩ (by decide +kernel)
private theorem p1000012644577 : Nat.Prime 1000012644577 := cert 1000012644577 10 [2,2,2,2,2,3,3,11,383,824179] ⟨p2,p2,p2,p2,p2,p3,p3,p11,p383,p824179,trivial⟩ (by decide +kernel)
private theorem p1000012644583 : Nat.Prime 1000012644583 := cert 1000012644583 3 [2,3,7,7,23,147887111] ⟨p2,p3,p7,p7,p23,p147887111,trivial⟩ (by decide +kernel)
private theorem p1000012644611 : Nat.Prime 1000012644611 := cert 1000012644611 2 [2,5,7,131,109052633] ⟨p2,p5,p7,p131,p109052633,trivial⟩ (by decide +kernel)
private theorem p1000012644629 : Nat.Prime 1000012644629 := cert 1000012644629 2 [2,2,23,41,83,3194153] ⟨p2,p2,p23,p41,p83,p3194153,trivial⟩ (by decide +kernel)
private theorem p1000013430461 : Nat.Prime 1000013430461 := cert 1000013430461 2 [2,2,5,11,29,156741917] ⟨p2,p2,p5,p11,p29,p156741917,trivial⟩ (by decide +kernel)
private theorem p1000013430487 : Nat.Prime 1000013430487 := cert 1000013430487 3 [2,3,7,57347,415189] ⟨p2,p3,p7,p57347,p415189,trivial⟩ (by decide +kernel)
private theorem p1000013430491 : Nat.Prime 1000013430491 := cert 1000013430491 6 [2,5,23269,4297621] ⟨p2,p5,p23269,p4297621,trivial⟩ (by decide +kernel)
private theorem p1000013430509 : Nat.Prime 1000013430509 := cert 1000013430509 2 [2,2,127033,1968019] ⟨p2,p2,p127033,p1968019,trivial⟩ (by decide +kernel)
private theorem p1000013430511 : Nat.Prime 1000013430511 := cert 1000013430511 6 [2,3,3,5,6899,1610561] ⟨p2,p3,p3,p5,p6899,p1610561,trivial⟩ (by decide +kernel)
private theorem p1000014909857 : Nat.Prime 1000014909857 := cert 1000014909857 3 [2,2,2,2,2,37273,838421] ⟨p2,p2,p2,p2,p2,p37273,p838421,trivial⟩ (by decide +kernel)
private theorem p1000014909869 : Nat.Prime 1000014909869 := cert 1000014909869 2 [2,2,13,59,359,397,2287] ⟨p2,p2,p13,p59,p359,p397,p2287,trivial⟩ (by decide +kernel)
private theorem p1000014909877 : Nat.Prime 1000014909877 := cert 1000014909877 2 [2,2,3,3,1979,3643,3853] ⟨p2,p2,p3,p3,p1979,p3643,p3853,trivial⟩ (by decide +kernel)
private theorem p1000014909913 : Nat.Prime 1000014909913 := cert 1000014909913 5 [2,2,2,3,3,3,569,593,13721] ⟨p2,p2,p2,p3,p3,p3,p569,p593,p13721,trivial⟩ (by decide +kernel)
private theorem p1000014909937 : Nat.Prime 1000014909937 := cert 1000014909937 10 [2,2,2,2,3,7,2976234851] ⟨p2,p2,p2,p2,p3,p7,p2976234851,trivial⟩ (by decide +kernel)
private theorem p1000020123611 : Nat.Prime 1000020123611 := cert 1000020123611 2 [2,5,100002012361] ⟨p2,p5,p100002012361,trivial⟩ (by decide +kernel)
private theorem p1000020123637 : Nat.Prime 1000020123637 := cert 1000020123637 11 [2,2,3,479,173977057] ⟨p2,p2,p3,p479,p173977057,trivial⟩ (by decide +kernel)
private theorem p1000020123647 : Nat.Prime 1000020123647 := cert 1000020123647 5 [2,31,149,108250717] ⟨p2,p31,p149,p108250717,trivial⟩ (by decide +kernel)
private theorem p1000020123671 : Nat.Prime 1000020123671 := cert 1000020123671 7 [2,5,37,2702757091] ⟨p2,p5,p37,p2702757091,trivial⟩ (by decide +kernel)
private theorem p1000020623783 : Nat.Prime 1000020623783 := cert 1000020623783 5 [2,59,181,4729,9901] ⟨p2,p59,p181,p4729,p9901,trivial⟩ (by decide +kernel)
private theorem p1000020623801 : Nat.Prime 1000020623801 := cert 1000020623801 3 [2,2,2,5,5,11,31,409,35851] ⟨p2,p2,p2,p5,p5,p11,p31,p409,p35851,trivial⟩ (by decide +kernel)
private theorem p1000020623807 : Nat.Prime 1000020623807 := cert 1000020623807 5 [2,2447,12713,16073] ⟨p2,p2447,p12713,p16073,trivial⟩ (by decide +kernel)
private theorem p1000020623827 : Nat.Prime 1000020623827 := cert 1000020623827 2 [2,3,7,17,677,2068817] ⟨p2,p3,p7,p17,p677,p2068817,trivial⟩ (by decide +kernel)
private theorem p1000020623837 : Nat.Prime 1000020623837 := cert 1000020623837 2 [2,2,13,37,519761239] ⟨p2,p2,p13,p37,p519761239,trivial⟩ (by decide +kernel)
private theorem p1000022670623 : Nat.Prime 1000022670623 := cert 1000022670623 5 [2,19,19,79,17532569] ⟨p2,p19,p19,p79,p17532569,trivial⟩ (by decide +kernel)
private theorem p1000022670631 : Nat.Prime 1000022670631 := cert 1000022670631 6 [2,3,3,3,5,3703787669] ⟨p2,p3,p3,p3,p5,p3703787669,trivial⟩ (by decide +kernel)
private theorem p1000022670659 : Nat.Prime 1000022670659 := cert 1000022670659 2 [2,11,587,77437097] ⟨p2,p11,p587,p77437097,trivial⟩ (by decide +kernel)
private theorem p1000022670671 : Nat.Prime 1000022670671 := cert 1000022670671 13 [2,5,100002267067] ⟨p2,p5,p100002267067,trivial⟩ (by decide +kernel)
private theorem p1000022670683 : Nat.Prime 1000022670683 := cert 1000022670683 2 [2,7,94709,754207] ⟨p2,p7,p94709,p754207,trivial⟩ (by decide +kernel)
private theorem p1000022670709 : Nat.Prime 1000022670709 := cert 1000022670709 2 [2,2,3,71,3163,371083] ⟨p2,p2,p3,p71,p3163,p371083,trivial⟩ (by decide +kernel)
private theorem p1000024117657 : Nat.Prime 1000024117657 := cert 1000024117657 7 [2,2,2,3,29,1436816261] ⟨p2,p2,p2,p3,p29,p1436816261,trivial⟩ (by decide +kernel)
private theorem p1000024117663 : Nat.Prime 1000024117663 := cert 1000024117663 5 [2,3,19,8772141383] ⟨p2,p3,p19,p8772141383,trivial⟩ (by decide +kernel)
private theorem p1000024117667 : Nat.Prime 1000024117667 := cert 1000024117667 2 [2,7,17,4201782007] ⟨p2,p7,p17,p4201782007,trivial⟩ (by decide +kernel)
private theorem p1000024117669 : Nat.Prime 1000024117669 := cert 1000024117669 2 [2,2,3,3,3,73,709,178903] ⟨p2,p2,p3,p3,p3,p73,p709,p178903,trivial⟩ (by decide +kernel)
private theorem p1000024117691 : Nat.Prime 1000024117691 := cert 1000024117691 2 [2,5,13,43,9817,18223] ⟨p2,p5,p13,p43,p9817,p18223,trivial⟩ (by decide +kernel)
private theorem p1000024117711 : Nat.Prime 1000024117711 := cert 1000024117711 11 [2,3,5,109,305817773] ⟨p2,p3,p5,p109,p305817773,trivial⟩ (by decide +kernel)
private theorem p1000029742567 : Nat.Prime 1000029742567 := cert 1000029742567 3 [2,3,61,283,449,21503] ⟨p2,p3,p61,p283,p449,p21503,trivial⟩ (by decide +kernel)
private theorem p1000029742573 : Nat.Prime 1000029742573 := cert 1000029742573 2 [2,2,3,7,11905115983] ⟨p2,p2,p3,p7,p11905115983,trivial⟩ (by decide +kernel)
private theorem p1000029742589 : Nat.Prime 1000029742589 := cert 1000029742589 2 [2,2,22777,10976311] ⟨p2,p2,p22777,p10976311,trivial⟩ (by decide +kernel)
private theorem p1000029742619 : Nat.Prime 1000029742619 := cert 1000029742619 2 [2,67,347,21506941] ⟨p2,p67,p347,p21506941,trivial⟩ (by decide +kernel)
private theorem p1000029742637 : Nat.Prime 1000029742637 := cert 1000029742637 2 [2,2,31,31,7703,33773] ⟨p2,p2,p31,p31,p7703,p33773,trivial⟩ (by decide +kernel)
private theorem p1000045927343 : Nat.Prime 1000045927343 := cert 1000045927343 5 [2,7,7,7,11,132526627] ⟨p2,p7,p7,p7,p11,p132526627,trivial⟩ (by decide +kernel)
private theorem p1000045927351 : Nat.Prime 1000045927351 := cert 1000045927351 3 [2,3,3,3,5,5,3671,201791] ⟨p2,p3,p3,p3,p5,p5,p3671,p201791,trivial⟩ (by decide +kernel)
private theorem p1000045927369 : Nat.Prime 1000045927369 := cert 1000045927369 7 [2,2,2,3,3,13889526769] ⟨p2,p2,p2,p3,p3,p13889526769,trivial⟩ (by decide +kernel)
private theorem p1000045927373 : Nat.Prime 1000045927373 := cert 1000045927373 2 [2,2,186689,1339187] ⟨p2,p2,p186689,p1339187,trivial⟩ (by decide +kernel)
private theorem p1000045927393 : Nat.Prime 1000045927393 := cert 1000045927393 10 [2,2,2,2,2,3,347,30020591] ⟨p2,p2,p2,p2,p2,p3,p347,p30020591,trivial⟩ (by decide +kernel)
private theorem p1000045927417 : Nat.Prime 1000045927417 := cert 1000045927417 5 [2,2,2,3,128747,323647] ⟨p2,p2,p2,p3,p128747,p323647,trivial⟩ (by decide +kernel)
private theorem p1000054415027 : Nat.Prime 1000054415027 := cert 1000054415027 2 [2,953,524687521] ⟨p2,p953,p524687521,trivial⟩ (by decide +kernel)
private theorem p1000054415039 : Nat.Prime 1000054415039 := cert 1000054415039 7 [2,7,251,284591467] ⟨p2,p7,p251,p284591467,trivial⟩ (by decide +kernel)
private theorem p1000054415069 : Nat.Prime 1000054415069 := cert 1000054415069 2 [2,2,547,9349,48889] ⟨p2,p2,p547,p9349,p48889,trivial⟩ (by decide +kernel)
private theorem p1000057226657 : Nat.Prime 1000057226657 := cert 1000057226657 3 [2,2,2,2,2,419,3041,24527] ⟨p2,p2,p2,p2,p2,p419,p3041,p24527,trivial⟩ (by decide +kernel)
private theorem p1000057226659 : Nat.Prime 1000057226659 := cert 1000057226659 2 [2,3,7,43,553741543] ⟨p2,p3,p7,p43,p553741543,trivial⟩ (by decide +kernel)
private theorem p1000057226669 : Nat.Prime 1000057226669 := cert 1000057226669 2 [2,2,250014306667] ⟨p2,p2,p250014306667,trivial⟩ (by decide +kernel)
private theorem p1000057226683 : Nat.Prime 1000057226683 := cert 1000057226683 2 [2,3,19,137,64032349] ⟨p2,p3,p19,p137,p64032349,trivial⟩ (by decide +kernel)
private theorem p1000057226687 : Nat.Prime 1000057226687 := cert 1000057226687 7 [2,7,71432659049] ⟨p2,p7,p71432659049,trivial⟩ (by decide +kernel)
private theorem p1000057226711 : Nat.Prime 1000057226711 := cert 1000057226711 7 [2,5,457,218830903] ⟨p2,p5,p457,p218830903,trivial⟩ (by decide +kernel)
private theorem p1000057226719 : Nat.Prime 1000057226719 := cert 1000057226719 6 [2,3,11,11,1787,770839] ⟨p2,p3,p11,p11,p1787,p770839,trivial⟩ (by decide +kernel)
private theorem p1000085121583 : Nat.Prime 1000085121583 := cert 1000085121583 3 [2,3,136099,1224703] ⟨p2,p3,p136099,p1224703,trivial⟩ (by decide +kernel)
private theorem p1000085121593 : Nat.Prime 1000085121593 := cert 1000085121593 3 [2,2,2,29,18481,233251] ⟨p2,p2,p2,p29,p18481,p233251,trivial⟩ (by decide +kernel)
private theorem p1000085121611 : Nat.Prime 1000085121611 := cert 1000085121611 2 [2,5,139,3767,190997] ⟨p2,p5,p139,p3767,p190997,trivial⟩ (by decide +kernel)
private theorem p1000085121647 : Nat.Prime 1000085121647 := cert 1000085121647 5 [2,13,19,8861,228469] ⟨p2,p13,p19,p8861,p228469,trivial⟩ (by decide +kernel)
private theorem p1000085121649 : Nat.Prime 1000085121649 := cert 1000085121649 7 [2,2,2,2,3,3,937,1663,4457] ⟨p2,p2,p2,p2,p3,p3,p937,p1663,p4457,trivial⟩ (by decide +kernel)
private theorem p1000085121671 : Nat.Prime 1000085121671 := cert 1000085121671 11 [2,5,131,763423757] ⟨p2,p5,p131,p763423757,trivial⟩ (by decide +kernel)
private theorem p1000092759997 : Nat.Prime 1000092759997 := cert 1000092759997 2 [2,2,3,11,193,39256271] ⟨p2,p2,p3,p11,p193,p39256271,trivial⟩ (by decide +kernel)
private theorem p1000092760003 : Nat.Prime 1000092760003 := cert 1000092760003 2 [2,3,3,7,7937244127] ⟨p2,p3,p3,p7,p7937244127,trivial⟩ (by decide +kernel)
private theorem p1000092760013 : Nat.Prime 1000092760013 := cert 1000092760013 2 [2,2,1531,163307113] ⟨p2,p2,p1531,p163307113,trivial⟩ (by decide +kernel)
private theorem p1000092760021 : Nat.Prime 1000092760021 := cert 1000092760021 6 [2,2,3,3,5,7207,770927] ⟨p2,p2,p3,p3,p5,p7207,p770927,trivial⟩ (by decide +kernel)
private theorem p1000092760033 : Nat.Prime 1000092760033 := cert 1000092760033 5 [2,2,2,2,2,3,25453,409289] ⟨p2,p2,p2,p2,p2,p3,p25453,p409289,trivial⟩ (by decide +kernel)
private theorem p1000092760039 : Nat.Prime 1000092760039 := cert 1000092760039 3 [2,3,3,3,3,3,173,509,23369] ⟨p2,p3,p3,p3,p3,p3,p173,p509,p23369,trivial⟩ (by decide +kernel)
private theorem p1000130757929 : Nat.Prime 1000130757929 := cert 1000130757929 3 [2,2,2,125016344741] ⟨p2,p2,p2,p125016344741,trivial⟩ (by decide +kernel)
private theorem p1000130757947 : Nat.Prime 1000130757947 := cert 1000130757947 2 [2,383,4597,284023] ⟨p2,p383,p4597,p284023,trivial⟩ (by decide +kernel)
private theorem p1000130757949 : Nat.Prime 1000130757949 := cert 1000130757949 2 [2,2,3,3,3,3,3,7,43,79,43271] ⟨p2,p2,p3,p3,p3,p3,p3,p7,p43,p79,p43271,trivial⟩ (by decide +kernel)
private theorem p1000130757959 : Nat.Prime 1000130757959 := cert 1000130757959 7 [2,827,1021,592237] ⟨p2,p827,p1021,p592237,trivial⟩ (by decide +kernel)
private theorem p1000130757971 : Nat.Prime 1000130757971 := cert 1000130757971 2 [2,5,5743,17414779] ⟨p2,p5,p5743,p17414779,trivial⟩ (by decide +kernel)
private theorem p1000130757973 : Nat.Prime 1000130757973 := cert 1000130757973 2 [2,2,3,83344229831] ⟨p2,p2,p3,p83344229831,trivial⟩ (by decide +kernel)
private theorem p1000139889053 : Nat.Prime 1000139889053 := cert 1000139889053 2 [2,2,193,739,1753069] ⟨p2,p2,p193,p739,p1753069,trivial⟩ (by decide +kernel)
private theorem p1000139889059 : Nat.Prime 1000139889059 := cert 1000139889059 2 [2,14081,35513809] ⟨p2,p14081,p35513809,trivial⟩ (by decide +kernel)
private theorem p1000139889061 : Nat.Prime 1000139889061 := cert 1000139889061 2 [2,2,3,3,5,13,17,25141777] ⟨p2,p2,p3,p3,p5,p13,p17,p25141777,trivial⟩ (by decide +kernel)
private theorem p1000139889079 : Nat.Prime 1000139889079 := cert 1000139889079 6 [2,3,3,3,3,11,11,29,179,9829] ⟨p2,p3,p3,p3,p3,p11,p11,p29,p179,p9829,trivial⟩ (by decide +kernel)
private theorem p1000139889083 : Nat.Prime 1000139889083 := cert 1000139889083 2 [2,97,5155360253] ⟨p2,p97,p5155360253,trivial⟩ (by decide +kernel)
private theorem p1000139889103 : Nat.Prime 1000139889103 := cert 1000139889103 5 [2,3,131,647,1966681] ⟨p2,p3,p131,p647,p1966681,trivial⟩ (by decide +kernel)
private theorem p1000139889109 : Nat.Prime 1000139889109 := cert 1000139889109 2 [2,2,3,19,31,233,607307] ⟨p2,p2,p3,p19,p31,p233,p607307,trivial⟩ (by decide +kernel)
private theorem p2714307118459 : Nat.Prime 2714307118459 := cert 2714307118459 10 [2,3,13,1523,2311,9887] ⟨p2,p3,p13,p1523,p2311,p9887,trivial⟩ (by decide +kernel)
private theorem p5100063527731 : Nat.Prime 5100063527731 := cert 5100063527731 3 [2,3,5,23,52889,139753] ⟨p2,p3,p5,p23,p52889,p139753,trivial⟩ (by decide +kernel)
private theorem p5100063527749 : Nat.Prime 5100063527749 := cert 5100063527749 2 [2,2,3,7,37,1640947081] ⟨p2,p2,p3,p7,p37,p1640947081,trivial⟩ (by decide +kernel)
private theorem p5100063527773 : Nat.Prime 5100063527773 := cert 5100063527773 5 [2,2,3,3,59,19009,126317] ⟨p2,p2,p3,p3,p59,p19009,p126317,trivial⟩ (by decide +kernel)
private theorem p5100063527777 : Nat.Prime 5100063527777 := cert 5100063527777 3 [2,2,2,2,2,7,17,23,61,954599] ⟨p2,p2,p2,p2,p2,p7,p17,p23,p61,p954599,trivial⟩ (by decide +kernel)
private theorem p9500074914557 : Nat.Prime 9500074914557 := cert 9500074914557 2 [2,2,71,149,224503141] ⟨p2,p2,p71,p149,p224503141,trivial⟩ (by decide +kernel)
private theorem p19000149829121 : Nat.Prime 19000149829121 := cert 19000149829121 3 [2,2,2,2,2,2,2,2,2,5,9491,781997] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p5,p9491,p781997,trivial⟩ (by decide +kernel)
private theorem p19000149829123 : Nat.Prime 19000149829123 := cert 19000149829123 2 [2,3,7,7,11,271,863,25121] ⟨p2,p3,p7,p7,p11,p271,p863,p25121,trivial⟩ (by decide +kernel)
private theorem p19000149829127 : Nat.Prime 19000149829127 := cert 19000149829127 5 [2,3187,2980883249] ⟨p2,p3187,p2980883249,trivial⟩ (by decide +kernel)
private theorem p19000149829139 : Nat.Prime 19000149829139 := cert 19000149829139 2 [2,59,101,487,3273593] ⟨p2,p59,p101,p487,p3273593,trivial⟩ (by decide +kernel)
private theorem p19000149829147 : Nat.Prime 19000149829147 := cert 19000149829147 2 [2,3,3,113,9341273269] ⟨p2,p3,p3,p113,p9341273269,trivial⟩ (by decide +kernel)
private theorem p19000149829153 : Nat.Prime 19000149829153 := cert 19000149829153 10 [2,2,2,2,2,3,12647,15649421] ⟨p2,p2,p2,p2,p2,p3,p12647,p15649421,trivial⟩ (by decide +kernel)
private theorem p19000149829169 : Nat.Prime 19000149829169 := cert 19000149829169 3 [2,2,2,2,17,1621,2789,15451] ⟨p2,p2,p2,p2,p17,p1621,p2789,p15451,trivial⟩ (by decide +kernel)
private theorem p19000149829181 : Nat.Prime 19000149829181 := cert 19000149829181 2 [2,2,5,13,173,5351,78941] ⟨p2,p2,p5,p13,p173,p5351,p78941,trivial⟩ (by decide +kernel)
private theorem p19000149829207 : Nat.Prime 19000149829207 := cert 19000149829207 3 [2,3,7,13,1523,2311,9887] ⟨p2,p3,p7,p13,p1523,p2311,p9887,trivial⟩ (by decide +kernel)
private theorem p19000149829211 : Nat.Prime 19000149829211 := cert 19000149829211 2 [2,5,11,103,139,12064583] ⟨p2,p5,p11,p103,p139,p12064583,trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem g1 : Found 1 :=
  endpoints 9 1 (by decide) (semi p3 p3) (semi p2 p5)
    trivial

set_option maxRecDepth 4096 in
private theorem g2 : Found 2 :=
  endpoints 4 2 (by decide) (semi p2 p2) (semi p2 p3)
    ⟨primeOnly p5, trivial⟩

set_option maxRecDepth 4096 in
private theorem g3 : Found 3 :=
  endpoints 6 3 (by decide) (semi p2 p3) (semi p3 p3)
    ⟨primeOnly p7, triple 0 0 0, trivial⟩

set_option maxRecDepth 4096 in
private theorem g4 : Found 4 :=
  endpoints 10 4 (by decide) (semi p2 p5) (semi p2 p7)
    ⟨primeOnly p11, triple 0 0 1, primeOnly p13, trivial⟩

set_option maxRecDepth 4096 in
private theorem g5 : Found 5 :=
  endpoints 69 5 (by decide) (semi p3 p23) (semi p2 p37)
    ⟨triple 0 3 5, primeOnly p71, triple 0 0 16, primeOnly p73,
     trivial⟩

set_option maxRecDepth 4096 in
private theorem g6 : Found 6 :=
  endpoints 15 6 (by decide) (semi p3 p5) (semi p3 p7)
    ⟨triple 0 0 2, primeOnly p17, triple 0 1 1, primeOnly p19,
     triple 0 0 3, trivial⟩

set_option maxRecDepth 4096 in
private theorem g7 : Found 7 :=
  endpoints 26 7 (by decide) (semi p2 p13) (semi p3 p11)
    ⟨triple 1 1 1, triple 0 0 5, primeOnly p29, triple 0 1 3,
     primeOnly p31, triple 0 0 6, trivial⟩

set_option maxRecDepth 4096 in
private theorem g8 : Found 8 :=
  endpoints 169 8 (by decide) (semi p13 p13) (semi p3 p59)
    ⟨triple 0 3 15, triple 1 1 17, triple 0 0 41, primeOnly p173,
     triple 0 1 27, triple 3 3 5, triple 0 0 42, trivial⟩

set_option maxRecDepth 4096 in
private theorem g9 : Found 9 :=
  endpoints 146 9 (by decide) (semi p2 p73) (semi p5 p31)
    ⟨triple 1 5 5, triple 0 0 35, primeOnly p149, triple 0 1 23,
     primeOnly p151, triple 0 0 36, triple 1 1 15, triple 0 5 9,
     trivial⟩

set_option maxRecDepth 4096 in
private theorem g10 : Found 10 :=
  endpoints 237 10 (by decide) (semi p3 p79) (semi p13 p19)
    ⟨triple 0 5 15, primeOnly p239, triple 0 0 58, primeOnly p241,
     triple 0 9 9, triple 1 1 25, triple 0 0 59, triple 3 5 5,
     triple 0 1 39, trivial⟩

set_option maxRecDepth 4096 in
private theorem g11 : Found 11 :=
  endpoints 95 11 (by decide) (semi p5 p19) (semi p2 p53)
    ⟨triple 0 0 22, primeOnly p97, triple 0 5 5, triple 1 1 9,
     triple 0 0 23, primeOnly p101, triple 0 1 15, primeOnly p103,
     triple 0 0 24, triple 1 3 5, trivial⟩

set_option maxRecDepth 4096 in
private theorem g12 : Found 12 :=
  endpoints 1082 12 (by decide) (semi p2 p541) (semi p2 p547)
    ⟨triple 1 17 17, triple 0 0 269, triple 3 5 29, triple 0 1 179,
     primeOnly p1087, triple 0 0 270, triple 1 1 119, triple 0 3 107,
     primeOnly p1091, triple 0 0 271, primeOnly p1093, trivial⟩

set_option maxRecDepth 4096 in
private theorem g13 : Found 13 :=
  endpoints 818 13 (by decide) (semi p2 p409) (semi p3 p277)
    ⟨triple 1 1 89, triple 0 0 203, primeOnly p821, triple 0 1 135,
     primeOnly p823, triple 0 0 204, triple 1 3 53, triple 0 5 57,
     primeOnly p827, triple 0 0 205, primeOnly p829, triple 0 3 81,
     trivial⟩

set_option maxRecDepth 4096 in
private theorem g14 : Found 14 :=
  endpoints 597 14 (by decide) (semi p3 p199) (semi p13 p47)
    ⟨triple 0 11 21, primeOnly p599, triple 0 0 148, primeOnly p601,
     triple 0 5 41, triple 1 1 65, triple 0 0 149, triple 3 9 9,
     triple 0 1 99, primeOnly p607, triple 0 0 150, triple 1 5 27,
     triple 0 3 59, trivial⟩

set_option maxRecDepth 4096 in
private theorem g15 : Found 15 :=
  endpoints 1603 15 (by decide) (semi p7 p229) (semi p2 p809)
    ⟨triple 0 0 399, triple 1 3 105, triple 0 9 71, primeOnly p1607,
     triple 0 0 400, primeOnly p1609, triple 0 3 159, triple 1 1 177,
     triple 0 0 401, primeOnly p1613, triple 0 1 267, triple 3 15 17,
     triple 0 0 402, triple 1 5 75, trivial⟩

set_option maxRecDepth 4096 in
private theorem g16 : Found 16 :=
  endpoints 2705 16 (by decide) (semi p5 p541) (semi p3 p907)
    ⟨triple 0 1 449, primeOnly p2707, triple 0 0 675, triple 1 1 299,
     triple 0 3 269, primeOnly p2711, triple 0 0 676, primeOnly p2713,
     triple 0 21 57, triple 1 3 179, triple 0 0 677, triple 9 11 17,
     triple 0 1 451, primeOnly p2719, triple 0 0 678, trivial⟩

set_option maxRecDepth 4096 in
private theorem g17 : Found 17 :=
  endpoints 2078 17 (by decide) (semi p2 p1039) (semi p5 p419)
    ⟨triple 1 1 229, triple 0 0 518, primeOnly p2081, triple 0 1 345,
     primeOnly p2083, triple 0 0 519, triple 1 3 137, triple 0 5 147,
     primeOnly p2087, triple 0 0 520, primeOnly p2089, triple 0 3 207,
     triple 1 15 39, triple 0 0 521, triple 5 11 21, triple 0 1 347,
     trivial⟩

set_option maxRecDepth 4096 in
private theorem g18 : Found 18 :=
  endpoints 4511 18 (by decide) (semi p13 p347) (semi p7 p647)
    ⟨triple 0 0 1126, primeOnly p4513, triple 0 35 59, triple 1 3 299,
     triple 0 0 1127, primeOnly p4517, triple 0 1 751, primeOnly p4519,
     triple 0 0 1128, triple 1 9 135, triple 0 5 321, primeOnly p4523,
     triple 0 0 1129, triple 3 3 179, triple 0 29 71, triple 1 1 501,
     triple 0 0 1130, trivial⟩

set_option maxRecDepth 4096 in
private theorem g19 : Found 19 :=
  endpoints 1418 19 (by decide) (semi p2 p709) (semi p3 p479)
    ⟨triple 1 9 41, triple 0 0 353, triple 5 5 27, triple 0 1 235,
     primeOnly p1423, triple 0 0 354, triple 1 3 93, triple 0 21 29,
     primeOnly p1427, triple 0 0 355, primeOnly p1429, triple 0 3 141,
     triple 1 1 157, triple 0 0 356, primeOnly p1433, triple 0 1 237,
     triple 3 5 39, triple 0 0 357, trivial⟩

set_option maxRecDepth 4096 in
private theorem g20 : Found 20 :=
  endpoints 2681 20 (by decide) (semi p7 p383) (semi p37 p73)
    ⟨triple 0 1 445, primeOnly p2683, triple 0 0 669, triple 1 3 177,
     triple 0 15 77, primeOnly p2687, triple 0 0 670, primeOnly p2689,
     triple 0 3 267, triple 1 1 297, triple 0 0 671, primeOnly p2693,
     triple 0 1 447, triple 3 5 75, triple 0 0 672, triple 1 27 29,
     triple 0 17 69, primeOnly p2699, triple 0 0 673, trivial⟩

set_option maxRecDepth 4096 in
private theorem g21 : Found 21 :=
  endpoints 14545 21 (by decide) (semi p5 p2909) (semi p2 p7283)
    ⟨triple 0 5 1037, triple 1 11 371, triple 0 0 3635, primeOnly p14549,
     triple 0 1 2423, primeOnly p14551, triple 0 0 3636, triple 1 1 1615,
     triple 0 17 381, triple 3 39 69, triple 0 0 3637, primeOnly p14557,
     triple 0 27 249, triple 1 21 209, triple 0 0 3638, primeOnly p14561,
     triple 0 1 2425, primeOnly p14563, triple 0 0 3639, triple 1 3 969,
     trivial⟩

set_option maxRecDepth 4096 in
private theorem g22 : Found 22 :=
  endpoints 13863 22 (by decide) (semi p3 p4621) (semi p5 p2777)
    ⟨triple 0 0 3464, triple 3 45 57, triple 0 1 2309, triple 5 5 281,
     triple 0 0 3465, triple 1 1 1539, triple 0 3 1385, triple 9 11 95,
     triple 0 0 3466, primeOnly p13873, triple 0 5 989, triple 1 3 923,
     triple 0 0 3467, primeOnly p13877, triple 0 1 2311, primeOnly p13879,
     triple 0 0 3468, triple 1 5 659, triple 0 9 629, primeOnly p13883,
     triple 0 0 3469, trivial⟩

set_option maxRecDepth 4096 in
private theorem g23 : Found 23 :=
  endpoints 37551 23 (by decide) (semi p3 p12517) (semi p2 p18787)
    ⟨triple 0 0 9386, triple 15 45 45, triple 0 1 6257, triple 3 5 1071,
     triple 0 0 9387, triple 1 1 4171, triple 0 87 209, triple 21 21 69,
     triple 0 0 9388, primeOnly p37561, triple 0 5 2681, triple 1 17 657,
     triple 0 0 9389, triple 3 9 681, triple 0 1 6259, primeOnly p37567,
     triple 0 0 9390, triple 1 5 1787, triple 0 3 3755, primeOnly p37571,
     triple 0 0 9391, primeOnly p37573, trivial⟩

set_option maxRecDepth 4096 in
private theorem g24 : Found 24 :=
  endpoints 6559 24 (by decide) (semi p7 p937) (semi p29 p227)
    ⟨triple 0 0 1638, triple 1 1 727, triple 0 15 191, primeOnly p6563,
     triple 0 0 1639, triple 3 11 99, triple 0 5 467, triple 1 9 197,
     triple 0 0 1640, primeOnly p6569, triple 0 1 1093, primeOnly p6571,
     triple 0 0 1641, triple 1 5 311, triple 0 17 171, triple 3 3 261,
     triple 0 0 1642, primeOnly p6577, triple 0 9 297, triple 1 1 729,
     triple 0 0 1643, primeOnly p6581, triple 0 1 1095, trivial⟩

set_option maxRecDepth 4096 in
private theorem g25 : Found 25 :=
  endpoints 16053 25 (by decide) (semi p3 p5351) (semi p2 p8039)
    ⟨triple 0 21 347, triple 3 11 245, triple 0 0 4012, primeOnly p16057,
     triple 0 5 1145, triple 1 51 99, triple 0 0 4013, primeOnly p16061,
     triple 0 1 2675, primeOnly p16063, triple 0 0 4014, triple 1 1 1783,
     triple 0 27 275, primeOnly p16067, triple 0 0 4015, primeOnly p16069,
     triple 0 3 1605, triple 1 9 485, triple 0 0 4016, primeOnly p16073,
     triple 0 1 2677, triple 3 3 641, triple 0 0 4017, triple 1 21 231,
     trivial⟩

set_option maxRecDepth 4096 in
private theorem g26 : Found 26 :=
  endpoints 55805 26 (by decide) (semi p5 p11161) (semi p31 p1801)
    ⟨triple 0 1 9299, primeOnly p55807, triple 0 0 13950, triple 1 1 6199,
     triple 0 3 5579, triple 5 5 1137, triple 0 0 13951, primeOnly p55813,
     triple 0 9 2535, triple 1 3 3719, triple 0 0 13952, primeOnly p55817,
     triple 0 1 9301, primeOnly p55819, triple 0 0 13953, triple 1 21 807,
     triple 0 11 2145, primeOnly p55823, triple 0 0 13954, triple 3 3 2231,
     triple 0 101 269, triple 1 1 6201, triple 0 0 13955, primeOnly p55829,
     triple 0 1 9303, trivial⟩

set_option maxRecDepth 4096 in
private theorem g27 : Found 27 :=
  endpoints 26707 27 (by decide) (semi p17 p1571) (semi p2 p13367)
    ⟨triple 0 0 6675, triple 1 27 305, triple 0 3 2669, primeOnly p26711,
     triple 0 0 6676, primeOnly p26713, triple 0 17 701, triple 1 3 1779,
     triple 0 0 6677, primeOnly p26717, triple 0 1 4451, triple 5 9 345,
     triple 0 0 6678, triple 1 1 2967, triple 0 29 429, primeOnly p26723,
     triple 0 0 6679, triple 3 3 1067, triple 0 5 1907, triple 1 57 149,
     triple 0 0 6680, primeOnly p26729, triple 0 1 4453, primeOnly p26731,
     triple 0 0 6681, triple 1 5 1271, trivial⟩

set_option maxRecDepth 4096 in
private theorem g28 : Found 28 :=
  endpoints 17965 28 (by decide) (semi p5 p3593) (semi p19 p947)
    ⟨triple 0 11 689, triple 1 51 111, triple 0 0 4490, triple 5 15 149,
     triple 0 1 2993, primeOnly p17971, triple 0 0 4491, triple 1 1 1995,
     triple 0 9 815, triple 3 3 717, triple 0 0 4492, primeOnly p17977,
     triple 0 87 99, triple 1 11 459, triple 0 0 4493, primeOnly p17981,
     triple 0 1 2995, triple 5 5 365, triple 0 0 4494, triple 1 3 1197,
     triple 0 15 527, primeOnly p17987, triple 0 0 4495, primeOnly p17989,
     triple 0 3 1797, triple 1 1 1997, triple 0 0 4496, trivial⟩

set_option maxRecDepth 4096 in
private theorem g29 : Found 29 :=
  endpoints 308918 29 (by decide) (semi p2 p154459) (semi p227 p1361)
    ⟨triple 1 11 7919, triple 0 0 77228, triple 17 69 227, triple 0 1 51485,
     primeOnly p308923, triple 0 0 77229, triple 1 1 34323, triple 0 81 1859,
     primeOnly p308927, triple 0 0 77230, primeOnly p308929, triple 0 3 30891,
     triple 1 5 14709, triple 0 0 77231, primeOnly p308933, triple 0 1 51487,
     triple 3 9 5615, triple 0 0 77232, triple 1 27 3549, triple 0 5 22065,
     primeOnly p308939, triple 0 0 77233, triple 15 15 1067, triple 0 111 1365,
     triple 1 1 34325, triple 0 0 77234, triple 3 5 8825, triple 0 1 51489,
     trivial⟩

set_option maxRecDepth 4096 in
private theorem g30 : Found 30 :=
  endpoints 32777 30 (by decide) (semi p73 p449) (semi p53 p619)
    ⟨triple 0 1 5461, primeOnly p32779, triple 0 0 8193, triple 1 5 1559,
     triple 0 35 441, primeOnly p32783, triple 0 0 8194, triple 3 77 81,
     triple 0 11 1259, triple 1 1 3641, triple 0 0 8195, primeOnly p32789,
     triple 0 1 5463, triple 9 9 269, triple 0 0 8196, triple 1 15 641,
     triple 0 17 861, triple 3 5 935, triple 0 0 8197, primeOnly p32797,
     triple 0 21 711, triple 1 11 839, triple 0 0 8198, primeOnly p32801,
     triple 0 1 5465, primeOnly p32803, triple 0 0 8199, triple 1 1 3643,
     triple 0 45 347, trivial⟩

set_option maxRecDepth 4096 in
private theorem g31 : Found 31 :=
  endpoints 41222 31 (by decide) (semi p2 p20611) (semi p3 p13751)
    ⟨triple 1 5 1961, triple 0 0 10304, triple 3 3 1647, triple 0 1 6869,
     primeOnly p41227, triple 0 0 10305, triple 1 1 4579, triple 0 3 4121,
     primeOnly p41231, triple 0 0 10306, primeOnly p41233, triple 0 51 387,
     triple 1 3 2747, triple 0 0 10307, triple 5 41 135, triple 0 1 6871,
     triple 9 21 161, triple 0 0 10308, triple 1 57 231, triple 0 15 1211,
     primeOnly p41243, triple 0 0 10309, triple 3 71 111, triple 0 39 501,
     triple 1 1 4581, triple 0 0 10310, triple 11 17 165, triple 0 1 6873,
     triple 5 69 81, triple 0 0 10311, trivial⟩

set_option maxRecDepth 4096 in
private theorem g32 : Found 32 :=
  endpoints 35103 32 (by decide) (semi p3 p11701) (semi p5 p7027)
    ⟨triple 0 0 8774, triple 3 5 1001, triple 0 1 5849, primeOnly p35107,
     triple 0 0 8775, triple 1 1 3899, triple 0 3 3509, primeOnly p35111,
     triple 0 0 8776, triple 11 35 71, triple 0 95 179, triple 1 3 2339,
     triple 0 0 8777, primeOnly p35117, triple 0 1 5851, triple 5 27 171,
     triple 0 0 8778, triple 1 21 507, triple 0 15 1031, triple 9 29 101,
     triple 0 0 8779, triple 3 3 1403, triple 0 5 2507, triple 1 1 3901,
     triple 0 0 8780, primeOnly p35129, triple 0 1 5853, triple 17 41 41,
     triple 0 0 8781, triple 1 5 1671, triple 0 9 1595, trivial⟩

set_option maxRecDepth 4096 in
private theorem g33 : Found 33 :=
  endpoints 393565 33 (by decide) (semi p5 p78713) (semi p2 p196799)
    ⟨triple 0 17 10355, triple 1 15 7715, triple 0 0 98390, triple 9 35 965,
     triple 0 1 65593, primeOnly p393571, triple 0 0 98391, triple 1 125 1031,
     triple 0 305 639, triple 3 3 15741, triple 0 0 98392, primeOnly p393577,
     triple 0 45 4185, triple 1 1 43729, triple 0 0 98393, primeOnly p393581,
     triple 0 1 65595, primeOnly p393583, triple 0 0 98394, triple 1 3 26237,
     triple 0 81 2369, primeOnly p393587, triple 0 0 98395, triple 5 57 951,
     triple 0 3 39357, triple 1 9 11925, triple 0 0 98396, primeOnly p393593,
     triple 0 1 65597, triple 3 221 351, triple 0 0 98397, triple 1 1 43731,
     trivial⟩

set_option maxRecDepth 4096 in
private theorem g34 : Found 34 :=
  endpoints 219509 34 (by decide) (semi p227 p967) (semi p3 p73181)
    ⟨triple 0 1 36583, triple 29 71 95, triple 0 0 54876, triple 1 5 10451,
     triple 0 39 2675, triple 3 41 1019, triple 0 0 54877, primeOnly p219517,
     triple 0 11 8441, triple 1 1 24389, triple 0 0 54878, triple 15 35 347,
     triple 0 1 36585, primeOnly p219523, triple 0 0 54879, triple 1 3 14633,
     triple 0 17 5775, triple 5 9 2849, triple 0 0 54880, primeOnly p219529,
     triple 0 3 21951, triple 1 11 5627, triple 0 0 54881, primeOnly p219533,
     triple 0 1 36587, triple 3 21 1907, triple 0 0 54882, triple 1 1 24391,
     triple 0 9 9977, triple 57 59 59, triple 0 0 54883, triple 5 77 395,
     triple 0 29 3539, trivial⟩

set_option maxRecDepth 4096 in
private theorem g35 : Found 35 :=
  endpoints 153263 35 (by decide) (semi p11 p13933) (semi p2 p76649)
    ⟨triple 0 0 38314, triple 3 5 4377, triple 0 195 387, triple 1 45 1085,
     triple 0 0 38315, primeOnly p153269, triple 0 1 25543, primeOnly p153271,
     triple 0 0 38316, triple 1 17 2687, triple 0 9 6965, triple 3 3 6129,
     triple 0 0 38317, primeOnly p153277, triple 0 171 441, triple 1 1 17029,
     triple 0 0 38318, primeOnly p153281, triple 0 1 25545, triple 11 11 905,
     triple 0 0 38319, triple 1 3 10217, triple 0 5 10947, primeOnly p153287,
     triple 0 0 38320, triple 15 69 125, triple 0 3 15327, triple 1 35 1379,
     triple 0 0 38321, triple 5 59 357, triple 0 1 25547, triple 3 21 1331,
     triple 0 0 38322, triple 1 1 17031, trivial⟩

set_option maxRecDepth 4096 in
private theorem g36 : Found 36 :=
  endpoints 87627 36 (by decide) (semi p3 p29209) (semi p3 p29221)
    ⟨triple 0 0 21905, primeOnly p87629, triple 0 1 14603, primeOnly p87631,
     triple 0 0 21906, triple 1 1 9735, triple 0 41 1017, triple 3 15 1029,
     triple 0 0 21907, triple 9 29 255, triple 0 27 1509, triple 1 129 221,
     triple 0 0 21908, primeOnly p87641, triple 0 1 14605, primeOnly p87643,
     triple 0 0 21909, triple 1 3 5841, triple 0 11 3369, triple 5 17 657,
     triple 0 0 21910, primeOnly p87649, triple 0 3 8763, triple 1 1 9737,
     triple 0 0 21911, triple 21 35 101, triple 0 1 14607, triple 3 45 371,
     triple 0 0 21912, triple 1 59 477, triple 0 39 1067, triple 9 11 611,
     triple 0 0 21913, triple 5 5 1787, triple 0 51 825, trivial⟩

set_option maxRecDepth 4096 in
private theorem g37 : Found 37 :=
  endpoints 2263057 37 (by decide) (semi p17 p133121) (semi p2 p1131547)
    ⟨triple 0 5 161645, triple 1 1 251449, triple 0 0 565763, primeOnly p2263061,
     triple 0 1 377175, triple 9 9 18701, triple 0 0 565764, triple 1 3 150869,
     triple 0 11 87039, primeOnly p2263067, triple 0 0 565765, primeOnly p2263069,
     triple 0 3 226305, triple 1 17 39701, triple 0 0 565766, triple 27 71 1067,
     triple 0 1 377177, triple 3 3 90521, triple 0 0 565767, triple 1 1 251451,
     triple 0 81 13631, triple 5 11 24867, triple 0 0 565768, primeOnly p2263081,
     triple 0 465 2421, triple 1 351 2135, triple 0 0 565769, triple 3 9 41145,
     triple 0 1 377179, primeOnly p2263087, triple 0 0 565770, triple 1 485 1547,
     triple 0 3 226307, triple 15 237 555, triple 0 0 565771, triple 5 29 10427,
     trivial⟩

set_option maxRecDepth 4096 in
private theorem g38 : Found 38 :=
  endpoints 35981 38 (by decide) (semi p11 p3271) (semi p181 p199)
    ⟨triple 0 1 5995, primeOnly p35983, triple 0 0 8994, triple 1 3 2397,
     triple 0 17 945, triple 5 51 95, triple 0 0 8995, triple 15 27 71,
     triple 0 3 3597, triple 1 1 3997, triple 0 0 8996, primeOnly p35993,
     triple 0 1 5997, triple 3 21 311, triple 0 0 8997, triple 1 11 921,
     triple 0 39 437, primeOnly p35999, triple 0 0 8998, triple 5 35 137,
     triple 0 45 381, triple 1 9 1089, triple 0 0 8999, triple 3 17 377,
     triple 0 1 5999, primeOnly p36007, triple 0 0 9000, triple 1 1 3999,
     triple 0 3 3599, primeOnly p36011, triple 0 0 9001, primeOnly p36013,
     triple 0 9 1635, triple 1 3 2399, triple 0 0 9002, primeOnly p36017,
     triple 0 1 6001, trivial⟩

set_option maxRecDepth 4096 in
private theorem g39 : Found 39 :=
  endpoints 1789339 39 (by decide) (semi p173 p10343) (semi p2 p894689)
    ⟨triple 0 0 447333, triple 1 147 4001, triple 0 69 12599, primeOnly p1789343,
     triple 0 0 447334, triple 3 87 4019, triple 0 11 68819, triple 1 5 85205,
     triple 0 0 447335, primeOnly p1789349, triple 0 1 298223, triple 29 195 291,
     triple 0 0 447336, triple 1 1 198815, triple 0 5 127809, triple 3 111 3165,
     triple 0 0 447337, triple 35 135 351, triple 0 27 30849, triple 1 9 54221,
     triple 0 0 447338, triple 5 105 2387, triple 0 1 298225, triple 17 39 2295,
     triple 0 0 447339, triple 1 3 119289, triple 0 179 4941, primeOnly p1789367,
     triple 0 0 447340, triple 15 65 1569, triple 0 3 178935, triple 1 1 198817,
     triple 0 0 447341, primeOnly p1789373, triple 0 1 298227, triple 3 3 71573,
     triple 0 0 447342, triple 1 21 25931, trivial⟩

set_option maxRecDepth 4096 in
private theorem g40 : Found 40 :=
  endpoints 741841 40 (by decide) (semi p53 p13997) (semi p7 p105983)
    ⟨triple 0 21 16125, triple 1 1 82425, triple 0 0 185459, triple 3 11 11411,
     triple 0 1 123639, primeOnly p741847, triple 0 0 185460, triple 1 27 8525,
     triple 0 3 74183, triple 9 9 6129, triple 0 0 185461, triple 5 129 807,
     triple 0 39 9045, triple 1 3 49455, triple 0 0 185462, primeOnly p741857,
     triple 0 1 123641, primeOnly p741859, triple 0 0 185463, triple 1 1 82427,
     triple 0 9 33719, triple 15 15 2565, triple 0 0 185464, triple 3 21 6449,
     triple 0 57 6285, triple 1 5 35325, triple 0 0 185465, primeOnly p741869,
     triple 0 1 123643, triple 11 147 381, triple 0 0 185466, triple 1 9 22479,
     triple 0 5 52989, triple 3 3 29673, triple 0 0 185467, primeOnly p741877,
     triple 0 27 12789, triple 1 1 82429, triple 0 0 185468, trivial⟩

set_option maxRecDepth 4096 in
private theorem g41 : Found 41 :=
  endpoints 797542 41 (by decide) (semi p2 p398771) (semi p3 p265861)
    ⟨triple 45 69 237, triple 0 0 199384, triple 3 5 22785, triple 0 291 1359,
     triple 1 81 3201, triple 0 0 199385, primeOnly p797549, triple 0 1 132923,
     primeOnly p797551, triple 0 0 199386, triple 1 1 88615, triple 0 111 3527,
     triple 3 9 14499, triple 0 0 199387, primeOnly p797557, triple 0 27 13749,
     triple 1 5 37977, triple 0 0 199388, primeOnly p797561, triple 0 1 132925,
     triple 11 17 3227, triple 0 0 199389, triple 1 3 53169, triple 0 5 56967,
     primeOnly p797567, triple 0 0 199390, primeOnly p797569, triple 0 3 79755,
     triple 1 1 88617, triple 0 0 199391, triple 5 5 16275, triple 0 1 132927,
     triple 3 3 31901, triple 0 0 199392, triple 1 9 24167, triple 0 105 3725,
     primeOnly p797579, triple 0 0 199393, primeOnly p797581, triple 0 17 20987,
     trivial⟩

set_option maxRecDepth 4096 in
private theorem g42 : Found 42 :=
  endpoints 2410691 42 (by decide) (semi p1489 p1619) (semi p13 p185441)
    ⟨triple 0 0 602671, primeOnly p2410693, triple 0 9 109575, triple 1 1 267853,
     triple 0 0 602672, primeOnly p2410697, triple 0 1 401781, triple 21 279 371,
     triple 0 0 602673, triple 1 17 42291, triple 0 5 172191, primeOnly p2410703,
     triple 0 0 602674, triple 3 9 43829, triple 0 575 2087, triple 1 11 61811,
     triple 0 0 602675, triple 5 41 8007, triple 0 1 401783, primeOnly p2410711,
     triple 0 0 602676, triple 1 1 267855, triple 0 125 9489, triple 3 29 15551,
     triple 0 0 602677, primeOnly p2410717, triple 0 39 29397, triple 1 15 47267,
     triple 0 0 602678, primeOnly p2410721, triple 0 1 401785, triple 5 239 1427,
     triple 0 0 602679, triple 1 3 160713, triple 0 311 3849, triple 9 65 3269,
     triple 0 0 602680, primeOnly p2410729, triple 0 3 241071, triple 1 1 267857,
     triple 0 0 602681, trivial⟩

set_option maxRecDepth 4096 in
private theorem g43 : Found 43 :=
  endpoints 1338439 43 (by decide) (semi p23 p58193) (semi p2 p669241)
    ⟨triple 0 0 334608, triple 1 11 34317, triple 0 5 95601, primeOnly p1338443,
     triple 0 0 334609, triple 3 39 6527, triple 0 221 2999, triple 1 9 40557,
     triple 0 0 334610, triple 5 365 519, triple 0 1 223073, primeOnly p1338451,
     triple 0 0 334611, triple 1 1 148715, triple 0 11 51477, triple 3 17 14087,
     triple 0 0 334612, primeOnly p1338457, triple 0 9 60837, triple 1 65 6657,
     triple 0 0 334613, triple 15 41 1829, triple 0 1 223075, triple 5 105 1785,
     triple 0 0 334614, triple 1 3 89229, triple 0 27 23075, triple 11 147 689,
     triple 0 0 334615, triple 9 269 447, triple 0 3 133845, triple 1 1 148717,
     triple 0 0 334616, primeOnly p1338473, triple 0 1 223077, triple 3 3 53537,
     triple 0 0 334617, triple 1 5 63735, triple 0 15 39365, primeOnly p1338479,
     triple 0 0 334618, primeOnly p1338481, trivial⟩

set_option maxRecDepth 4096 in
private theorem g44 : Found 44 :=
  endpoints 2809671 44 (by decide) (semi p3 p936557) (semi p5 p561943)
    ⟨triple 0 0 702416, primeOnly p2809673, triple 0 1 468277, triple 3 3 112385,
     triple 0 0 702417, triple 1 11 72041, triple 0 737 1899, primeOnly p2809679,
     triple 0 0 702418, triple 5 197 2015, triple 0 17 73937, triple 1 1 312185,
     triple 0 0 702419, triple 3 29 18125, triple 0 1 468279, primeOnly p2809687,
     triple 0 0 702420, triple 1 39 22841, triple 0 3 280967, primeOnly p2809691,
     triple 0 0 702421, triple 107 147 171, triple 0 27 48441, triple 1 3 187311,
     triple 0 0 702422, triple 9 71 3497, triple 0 1 468281, primeOnly p2809699,
     triple 0 0 702423, triple 1 1 312187, triple 0 5 200691, triple 11 21 9395,
     triple 0 0 702424, triple 3 267 2087, triple 0 35 37967, triple 1 45 19925,
     triple 0 0 702425, triple 5 5 57339, triple 0 1 468283, primeOnly p2809711,
     triple 0 0 702426, triple 1 105 8751, triple 0 77 17781, trivial⟩

set_option maxRecDepth 4096 in
private theorem g45 : Found 45 :=
  endpoints 2538289 45 (by decide) (semi p13 p195253) (semi p2 p1269167)
    ⟨triple 0 3 253827, triple 1 5 120869, triple 0 0 634571, primeOnly p2538293,
     triple 0 1 423047, triple 3 65 7575, triple 0 0 634572, triple 1 1 282031,
     triple 0 5 181305, primeOnly p2538299, triple 0 0 634573, primeOnly p2538301,
     triple 0 11 97625, triple 1 21 36785, triple 0 0 634574, triple 3 5 72521,
     triple 0 1 423049, primeOnly p2538307, triple 0 0 634575, triple 1 567 1485,
     triple 0 3 253829, triple 29 35 2211, triple 0 0 634576, primeOnly p2538313,
     triple 0 225 5589, triple 1 1 282033, triple 0 0 634577, primeOnly p2538317,
     triple 0 1 423051, triple 5 111 3207, triple 0 0 634578, triple 1 15 49769,
     triple 0 1029 1229, primeOnly p2538323, triple 0 0 634579, triple 3 3 101531,
     triple 0 5 181307, triple 1 9 76917, triple 0 0 634580, triple 45 51 1017,
     triple 0 1 423053, primeOnly p2538331, triple 0 0 634581, triple 1 1 282035,
     trivial⟩

set_option maxRecDepth 4096 in
private theorem g46 : Found 46 :=
  endpoints 100312323 46 (by decide) (semi p3 p33437441) (semi p3067 p32707)
    ⟨triple 0 0 25078079, triple 3 3 4012491, triple 0 1 16718719, primeOnly p100312327,
     triple 0 0 25078080, triple 1 11 2572109, triple 0 3 10031231, triple 5 57 242885,
     triple 0 0 25078081, triple 9 65 136107, triple 0 27 1729521, triple 1 1 11145813,
     triple 0 0 25078082, primeOnly p100312337, triple 0 1 16718721, primeOnly p100312339,
     triple 0 0 25078083, triple 1 755 44169, triple 0 11 3858165, triple 17 1619 3255,
     triple 0 0 25078084, triple 3 5 2866065, triple 0 1407 35595, triple 1 125 263285,
     triple 0 0 25078085, primeOnly p100312349, triple 0 1 16718723, primeOnly p100312351,
     triple 0 0 25078086, triple 1 1 11145815, triple 0 209 237705, triple 3 9 1823859,
     triple 0 0 25078087, primeOnly p100312357, triple 0 51 946341, triple 1 5 4776777,
     triple 0 0 25078088, triple 21 1595 2729, triple 0 1 16718725, triple 27 39 84365,
     triple 0 0 25078089, triple 1 3 6687489, triple 0 5 7165167, primeOnly p100312367,
     triple 0 0 25078090, trivial⟩

set_option maxRecDepth 4096 in
private theorem g47 : Found 47 :=
  endpoints 340894 47 (by decide) (semi p2 p170447) (semi p3 p113647)
    ⟨triple 3 27 2349, triple 0 0 85222, primeOnly p340897, triple 0 17 8969,
     triple 1 11 8739, triple 0 0 85223, triple 9 15 1821, triple 0 1 56815,
     primeOnly p340903, triple 0 0 85224, triple 1 3 22725, triple 0 21 7409,
     triple 5 29 1569, triple 0 0 85225, primeOnly p340909, triple 0 3 34089,
     triple 1 1 37877, triple 0 0 85226, primeOnly p340913, triple 0 1 56817,
     triple 3 39 1661, triple 0 0 85227, triple 1 17 5979, triple 0 15 10025,
     primeOnly p340919, triple 0 0 85228, triple 5 111 429, triple 0 371 455,
     triple 1 9 10329, triple 0 0 85229, triple 3 3 13635, triple 0 1 56819,
     primeOnly p340927, triple 0 0 85230, triple 1 1 37879, triple 0 3 34091,
     primeOnly p340931, triple 0 0 85231, primeOnly p340933, triple 0 9 15495,
     triple 1 3 22727, triple 0 0 85232, primeOnly p340937, triple 0 1 56821,
     primeOnly p340939, triple 0 0 85233, trivial⟩

set_option maxRecDepth 4096 in
private theorem g48 : Found 48 :=
  endpoints 2009851 48 (by decide) (semi p109 p18439) (semi p223 p9013)
    ⟨triple 0 0 502461, triple 1 1 223315, triple 0 5 143559, triple 3 21 17475,
     triple 0 0 502462, primeOnly p2009857, triple 0 17 52889, triple 1 15 39407,
     triple 0 0 502463, triple 5 39 7001, triple 0 1 334975, triple 41 41 1085,
     triple 0 0 502464, triple 1 3 133989, triple 0 51 18959, primeOnly p2009867,
     triple 0 0 502465, primeOnly p2009869, triple 0 3 200985, triple 1 1 223317,
     triple 0 0 502466, primeOnly p2009873, triple 0 1 334977, triple 3 3 80393,
     triple 0 0 502467, triple 1 17 35259, triple 0 11 77301, primeOnly p2009879,
     triple 0 0 502468, primeOnly p2009881, triple 0 5 143561, triple 1 461 1445,
     triple 0 0 502469, triple 3 29 12965, triple 0 1 334979, triple 9 87 2051,
     triple 0 0 502470, triple 1 1 223319, triple 0 3 200987, triple 11 347 441,
     triple 0 0 502471, triple 15 189 617, triple 0 57 17031, triple 1 3 133991,
     triple 0 0 502472, primeOnly p2009897, triple 0 1 334981, trivial⟩

set_option maxRecDepth 4096 in
private theorem g49 : Found 49 :=
  endpoints 100145785 49 (by decide) (semi p5 p20029157) (semi p2 p50072917)
    ⟨triple 0 11 3851759, triple 1 5 4768845, triple 0 0 25036445, triple 17 2009 2619,
     triple 0 1 16690963, triple 35 501 5379, triple 0 0 25036446, triple 1 9 3034719,
     triple 0 5 7153269, triple 3 21 870831, triple 0 0 25036447, primeOnly p100145797,
     triple 0 111 443121, triple 1 1 11127309, triple 0 0 25036448, triple 5 755 18897,
     triple 0 1 16690965, primeOnly p100145803, triple 0 0 25036449, triple 1 3 6676385,
     triple 0 1019 49041, triple 95 497 2067, triple 0 0 25036450, primeOnly p100145809,
     triple 0 3 10014579, triple 1 3257 10241, triple 0 0 25036451, primeOnly p100145813,
     triple 0 1 16690967, triple 3 5 2861307, triple 0 0 25036452, triple 1 1 11127311,
     triple 0 21 2177081, primeOnly p100145819, triple 0 0 25036453, triple 39 107 22407,
     triple 0 5 7153271, triple 1 377 88077, triple 0 0 25036454, triple 3 3 4005831,
     triple 0 1 16690969, triple 15 17 310047, triple 0 0 25036455, triple 1 5 4768847,
     triple 0 3 10014581, primeOnly p100145831, triple 0 0 25036456, triple 57 489 3455,
     trivial⟩

set_option maxRecDepth 4096 in
private theorem g50 : Found 50 :=
  endpoints 1226777 50 (by decide) (semi p563 p2179) (semi p7 p175261)
    ⟨triple 0 1 204461, primeOnly p1226779, triple 0 0 306693, triple 1 1 136307,
     triple 0 165 3671, primeOnly p1226783, triple 0 0 306694, triple 3 5 35049,
     triple 0 9 55761, triple 1 27 14099, triple 0 0 306695, primeOnly p1226789,
     triple 0 1 204463, triple 51 77 291, triple 0 0 306696, triple 1 189 2139,
     triple 0 29 19785, triple 3 107 2249, triple 0 0 306697, triple 9 11 8577,
     triple 0 155 3905, triple 1 1 136309, triple 0 0 306698, primeOnly p1226801,
     triple 0 1 204465, primeOnly p1226803, triple 0 0 306699, triple 1 3 81785,
     triple 0 5 87627, primeOnly p1226807, triple 0 0 306700, triple 35 69 465,
     triple 0 3 122679, triple 1 17 21521, triple 0 0 306701, triple 5 5 25035,
     triple 0 1 204467, triple 3 129 1871, triple 0 0 306702, triple 1 1 136311,
     triple 0 179 3387, triple 9 9 10137, triple 0 0 306703, primeOnly p1226821,
     triple 0 15 36081, triple 1 11 31455, triple 0 0 306704, triple 3 3 49071,
     triple 0 1 204469, trivial⟩

set_option maxRecDepth 4096 in
private theorem g51 : Found 51 :=
  endpoints 104974718 51 (by decide) (semi p2 p52487359) (semi p1217 p86257)
    ⟨triple 1 39 853451, triple 0 0 26243678, primeOnly p104974721, triple 0 1 17495785,
     triple 5 1695 8835, triple 0 0 26243679, triple 1 3 6998313, triple 0 77 664395,
     triple 9 11 734087, triple 0 0 26243680, triple 65 177 8751, triple 0 3 10497471,
     triple 1 1 11663857, triple 0 0 26243681, primeOnly p104974733, triple 0 1 17495787,
     triple 3 35 567429, triple 0 0 26243682, triple 1 5 4998795, triple 0 9 4771577,
     triple 41 107 22395, triple 0 0 26243683, primeOnly p104974741, triple 0 29 1693139,
     triple 1 135 255411, triple 0 0 26243684, triple 3 15 1234995, triple 0 1 17495789,
     triple 57 149 11781, triple 0 0 26243685, triple 1 1 11663859, triple 0 3 10497473,
     triple 5 27 517115, triple 0 0 26243686, triple 11 17 424997, triple 0 99 519675,
     triple 1 3 6998315, triple 0 0 26243687, primeOnly p104974757, triple 0 1 17495791,
     primeOnly p104974759, triple 0 0 26243688, triple 1 1479 23625, triple 0 15 3087491,
     primeOnly p104974763, triple 0 0 26243689, triple 3 5 2999277, triple 0 11 4037489,
     triple 1 1 11663861, triple 0 0 26243690, trivial⟩

set_option maxRecDepth 4096 in
private theorem g52 : Found 52 :=
  endpoints 104189381 52 (by decide) (semi p7589 p13729) (semi p3 p34729811)
    ⟨triple 0 1 17364895, primeOnly p104189383, triple 0 0 26047344, triple 1 3 6945957,
     triple 0 5 7442097, triple 41 77 30669, triple 0 0 26047345, primeOnly p104189389,
     triple 0 3 10418937, triple 1 1 11576597, triple 0 0 26047346, triple 5 9 1353107,
     triple 0 1 17364897, triple 3 275 75225, triple 0 0 26047347, triple 1 11 2671521,
     triple 0 57 882959, primeOnly p104189399, triple 0 0 26047348, primeOnly p104189401,
     triple 0 21 2264985, triple 1 59 569339, triple 0 0 26047349, triple 3 39 508239,
     triple 0 1 17364899, triple 5 17 783377, triple 0 0 26047350, triple 1 1 11576599,
     triple 0 3 10418939, primeOnly p104189411, triple 0 0 26047351, triple 15 15 360515,
     triple 0 5 7442099, triple 1 3 6945959, triple 0 0 26047352, primeOnly p104189417,
     triple 0 1 17364901, triple 29 795 4215, triple 0 0 26047353, triple 1 5 4961399,
     triple 0 65 777531, triple 11 171 46325, triple 0 0 26047354, triple 3 3 4167575,
     triple 0 9 4735881, triple 1 1 11576601, triple 0 0 26047355, primeOnly p104189429,
     triple 0 1 17364903, triple 27 105 33575, triple 0 0 26047356, trivial⟩

set_option maxRecDepth 4096 in
private theorem g53 : Found 53 :=
  endpoints 2825453 53 (by decide) (semi p139 p20327) (semi p2 p1412753)
    ⟨triple 0 1 470907, triple 3 279 2009, triple 0 0 706362, triple 1 65 14055,
     triple 0 21 61421, triple 5 11 31047, triple 0 0 706363, primeOnly p2825461,
     triple 0 861 1635, triple 1 189 4929, triple 0 0 706364, triple 3 71 7739,
     triple 0 1 470909, primeOnly p2825467, triple 0 0 706365, triple 1 1 313939,
     triple 0 3 282545, triple 9 9 23349, triple 0 0 706366, triple 5 165 2415,
     triple 0 39 34455, triple 1 3 188363, triple 0 0 706367, primeOnly p2825477,
     triple 0 1 470911, primeOnly p2825479, triple 0 0 706368, triple 1 21 40947,
     triple 0 9 128429, triple 51 87 597, triple 0 0 706369, triple 3 11 43467,
     triple 0 81 17019, triple 1 1 313941, triple 0 0 706370, primeOnly p2825489,
     triple 0 1 470913, primeOnly p2825491, triple 0 0 706371, triple 1 9 85619,
     triple 0 5 201819, triple 3 29 18227, triple 0 0 706372, primeOnly p2825497,
     triple 0 11 108671, triple 1 27 32475, triple 0 0 706373, triple 5 209 1911,
     triple 0 1 470915, primeOnly p2825503, triple 0 0 706374, triple 1 1 313943,
     trivial⟩

set_option maxRecDepth 4096 in
private theorem g54 : Found 54 :=
  endpoints 1069541 54 (by decide) (semi p11 p97231) (semi p5 p213919)
    ⟨triple 0 1 178255, primeOnly p1069543, triple 0 0 267384, triple 1 3 71301,
     triple 0 21 23249, primeOnly p1069547, triple 0 0 267385, triple 11 27 2835,
     triple 0 3 106953, triple 1 1 118837, triple 0 0 267386, primeOnly p1069553,
     triple 0 1 178257, triple 3 15 12581, triple 0 0 267387, triple 1 539 657,
     triple 0 5 76395, triple 35 135 209, triple 0 0 267388, primeOnly p1069561,
     triple 0 11 41135, triple 1 9 32409, triple 0 0 267389, triple 3 5 30557,
     triple 0 1 178259, triple 17 39 1371, triple 0 0 267390, triple 1 1 118839,
     triple 0 3 106955, primeOnly p1069571, triple 0 0 267391, primeOnly p1069573,
     triple 0 9 48615, triple 1 3 71303, triple 0 0 267392, primeOnly p1069577,
     triple 0 1 178261, triple 5 45 3249, triple 0 0 267393, triple 1 77 4511,
     triple 0 41 12435, primeOnly p1069583, triple 0 0 267394, triple 3 9 19445,
     triple 0 5 76397, triple 1 1 118841, triple 0 0 267395, triple 15 15 3699,
     triple 0 1 178263, primeOnly p1069591, triple 0 0 267396, triple 1 5 50931,
     triple 0 125 4209, trivial⟩

set_option maxRecDepth 4096 in
private theorem g55 : Found 55 :=
  endpoints 1589662 55 (by decide) (semi p2 p794831) (semi p79 p20123)
    ⟨primeOnly p1589663, triple 0 0 397414, triple 3 5 45417, triple 0 11 61139,
     triple 1 41 12321, triple 0 0 397415, primeOnly p1589669, triple 0 1 264943,
     primeOnly p1589671, triple 0 0 397416, triple 1 17 27887, triple 0 209 3765,
     triple 3 3 63585, triple 0 0 397417, primeOnly p1589677, triple 0 555 1425,
     triple 1 1 176629, triple 0 0 397418, triple 45 147 225, triple 0 1 264945,
     primeOnly p1589683, triple 0 0 397419, triple 1 3 105977, triple 0 5 113547,
     triple 9 15 8499, triple 0 0 397420, primeOnly p1589689, triple 0 3 158967,
     triple 1 21 23037, triple 0 0 397421, triple 5 27 7829, triple 0 1 264947,
     triple 3 347 909, triple 0 0 397422, triple 1 1 176631, triple 0 9 72257,
     triple 81 105 177, triple 0 0 397423, primeOnly p1589701, triple 0 101 7715,
     triple 1 275 1911, triple 0 0 397424, triple 3 11 24455, triple 0 1 264949,
     triple 5 5 32441, triple 0 0 397425, triple 1 9 48171, triple 0 3 158969,
     triple 17 29 2697, triple 0 0 397426, primeOnly p1589713, triple 0 5 113549,
     triple 1 1 176633, triple 0 0 397427, trivial⟩

set_option maxRecDepth 4096 in
private theorem g56 : Found 56 :=
  endpoints 100578113 56 (by decide) (semi p1453 p69221) (semi p3301 p30469)
    ⟨triple 0 1 16763017, triple 3 9 1828691, triple 0 0 25144527, triple 1 189 175527,
     triple 0 41 1169511, triple 27 1547 2237, triple 0 0 25144528, triple 5 1731 8289,
     triple 0 65 750581, triple 1 1 11175345, triple 0 0 25144529, triple 3 3 4023123,
     triple 0 1 16763019, triple 11 269 28547, triple 0 0 25144530, triple 1 147 225005,
     triple 0 3 10057811, triple 177 237 2349, triple 0 0 25144531, primeOnly p100578133,
     triple 0 17 2646791, triple 1 3 6705207, triple 0 0 25144532, triple 9 15 537849,
     triple 0 1 16763021, triple 77 135 9291, triple 0 0 25144533, triple 1 1 11175347,
     triple 0 5 7184151, primeOnly p100578143, triple 0 0 25144534, triple 3 1947 10319,
     triple 0 275 181547, triple 1 567 58919, triple 0 0 25144535, triple 5 21 624707,
     triple 0 1 16763023, primeOnly p100578151, triple 0 0 25144536, triple 1 11 2578925,
     triple 0 15 2958179, triple 3 81 242355, triple 0 0 25144537, primeOnly p100578157,
     triple 0 125 395975, triple 1 1 11175349, triple 0 0 25144538, triple 41 101 22707,
     triple 0 1 16763025, triple 5 419 34127, triple 0 0 25144539, triple 1 3 6705209,
     triple 0 11 3868389, triple 29 45 69029, triple 0 0 25144540, trivial⟩

set_option maxRecDepth 4096 in
private theorem g57 : Found 57 :=
  endpoints 104217374 57 (by decide) (semi p2 p52108687) (semi p191 p545641)
    ⟨triple 1 3 6947823, triple 0 0 26054342, triple 9 45 201579, triple 0 1 17369561,
     triple 5 387 38271, triple 0 0 26054343, triple 1 1 11579707, triple 0 35 1408341,
     primeOnly p104217383, triple 0 0 26054344, triple 3 155 132759, triple 0 5 7444097,
     triple 1 27 1197899, triple 0 0 26054345, primeOnly p104217389, triple 0 1 17369563,
     primeOnly p104217391, triple 0 0 26054346, triple 1 5 4962731, triple 0 17 2742561,
     triple 3 15 1226085, triple 0 0 26054347, primeOnly p104217397, triple 0 51 983181,
     triple 1 1 11579709, triple 0 0 26054348, primeOnly p104217401, triple 0 1 17369565,
     primeOnly p104217403, triple 0 0 26054349, triple 1 3 6947825, triple 0 771 67409,
     triple 5 107 136587, triple 0 0 26054350, primeOnly p104217409, triple 0 3 10421739,
     triple 1 2501 13877, triple 0 0 26054351, triple 17 1185 4619, triple 0 1 17369567,
     triple 3 671 30969, triple 0 0 26054352, triple 1 1 11579711, triple 0 875 59415,
     triple 35 311 8997, triple 0 0 26054353, triple 5 9 1353471, triple 0 3887 13397,
     triple 1 41 807885, triple 0 0 26054354, triple 3 3 4168695, triple 0 1 17369569,
     primeOnly p104217427, triple 0 0 26054355, triple 1 15 2043477, triple 0 3 10421741,
     trivial⟩

set_option maxRecDepth 4096 in
private theorem g58 : Found 58 :=
  endpoints 100370323 58 (by decide) (semi p83 p1209281) (semi p37 p2712713)
    ⟨triple 0 0 25092579, triple 1 3 6691353, triple 0 5 7169307, primeOnly p100370327,
     triple 0 0 25092580, triple 15 111 52247, triple 0 3 10037031, triple 1 1 11152257,
     triple 0 0 25092581, triple 5 45 305075, triple 0 1 16728387, triple 3 11 1544157,
     triple 0 0 25092582, triple 1 39 816017, triple 0 6471 7751, primeOnly p100370339,
     triple 0 0 25092583, primeOnly p100370341, triple 0 41 1167095, triple 1 29 1079249,
     triple 0 0 25092584, triple 3 2795 7175, triple 0 1 16728389, triple 5 9 1303509,
     triple 0 0 25092585, triple 1 1 11152259, triple 0 3 10037033, primeOnly p100370351,
     triple 0 0 25092586, primeOnly p100370353, triple 0 5 7169309, triple 1 3 6691355,
     triple 0 0 25092587, triple 69 497 2831, triple 0 1 16728391, primeOnly p100370359,
     triple 0 0 25092588, triple 1 5 4779539, triple 0 95 517371, triple 15 27 203589,
     triple 0 0 25092589, triple 3 1661 12069, triple 0 99 496881, triple 1 1 11152261,
     triple 0 0 25092590, triple 9 17 480239, triple 0 1 16728393, triple 137 641 1121,
     triple 0 0 25092591, triple 1 87 375917, triple 0 11 3860397, triple 3 3 4014813,
     triple 0 0 25092592, primeOnly p100370377, triple 0 39 1224027, triple 1 209 158561,
     triple 0 0 25092593, trivial⟩

set_option maxRecDepth 4096 in
private theorem g59 : Found 59 :=
  endpoints 104244002 59 (by decide) (semi p2 p52122001) (semi p937 p111253)
    ⟨triple 1 1 11582665, triple 0 0 26060999, triple 3 345 60081, triple 0 1 17373999,
     triple 5 1211 12275, triple 0 0 26061000, triple 1 27 1198205, triple 0 3 10424399,
     primeOnly p104244011, triple 0 0 26061001, triple 17 125 43199, triple 0 5 7445999,
     triple 1 3 6949599, triple 0 0 26061002, triple 15 39 149559, triple 0 1 17374001,
     triple 9 99 93827, triple 0 0 26061003, triple 1 1 11582667, triple 0 35 1408701,
     triple 11 137 57687, triple 0 0 26061004, triple 3 3 4169759, triple 0 45 1108977,
     triple 1 21 1510781, triple 0 0 26061005, primeOnly p104244029, triple 0 1 17374003,
     primeOnly p104244031, triple 0 0 26061006, triple 1 3801 9135, triple 0 15 3065999,
     triple 3 5 2978399, triple 0 0 26061007, primeOnly p104244037, triple 0 27 1797309,
     triple 1 1 11582669, triple 0 0 26061008, triple 9 9 861519, triple 0 1 17374005,
     primeOnly p104244043, triple 0 0 26061009, triple 1 3 6949601, triple 0 69 734111,
     primeOnly p104244047, triple 0 0 26061010, triple 5 11 1145537, triple 0 3 10424403,
     triple 1 15 2043999, triple 0 0 26061011, primeOnly p104244053, triple 0 1 17374007,
     triple 3 77 263907, triple 0 0 26061012, triple 1 1 11582671, triple 0 39 1271267,
     triple 35 59 46185, triple 0 0 26061013, trivial⟩

set_option maxRecDepth 4096 in
private theorem g60 : Found 60 :=
  endpoints 105784943 60 (by decide) (semi p11 p9616813) (semi p401 p263803)
    ⟨triple 0 0 26446234, triple 3 5 3022425, triple 0 1227 43035, triple 1 1 11753881,
     triple 0 0 26446235, primeOnly p105784949, triple 0 1 17630823, triple 17 225 24525,
     triple 0 0 26446236, triple 1 27 1215917, triple 0 9 4808405, triple 3 87 237717,
     triple 0 0 26446237, triple 71 1149 1257, triple 0 21 2299671, triple 1 5 5037377,
     triple 0 0 26446238, triple 35 39 69731, triple 0 1 17630825, primeOnly p105784963,
     triple 0 0 26446239, triple 1 1 11753883, triple 0 5 7556067, primeOnly p105784967,
     triple 0 0 26446240, primeOnly p105784969, triple 0 3 10578495, triple 1 2129 16545,
     triple 0 0 26446241, triple 5 5 2158875, triple 0 1 17630827, triple 3 3 4231397,
     triple 0 0 26446242, triple 1 137 253679, triple 0 11 4068651, triple 51 279 7101,
     triple 0 0 26446243, triple 21 165 27539, triple 0 15 3111321, triple 1 1 11753885,
     triple 0 0 26446244, triple 3 237 88521, triple 0 1 17630829, triple 5 9 1373829,
     triple 0 0 26446245, triple 1 17 1855875, triple 0 3 10578497, triple 11 857 9471,
     triple 0 0 26446246, primeOnly p105784993, triple 0 5 7556069, triple 1 3 7052331,
     triple 0 0 26446247, primeOnly p105784997, triple 0 1 17630831, triple 15 95 64149,
     triple 0 0 26446248, triple 1 1 11753887, triple 0 39 1290059, trivial⟩

set_option maxRecDepth 4096 in
private theorem g61 : Found 61 :=
  endpoints 112679641 61 (by decide) (semi p8663 p13007) (semi p2 p56339851)
    ⟨triple 0 4155 13551, triple 1 51 708675, triple 0 0 28169909, triple 3 11 1733531,
     triple 0 1 18779939, primeOnly p112679647, triple 0 0 28169910, triple 1 1 12519959,
     triple 0 3 11267963, triple 5 41 374349, triple 0 0 28169911, primeOnly p112679653,
     triple 0 309 181155, triple 1 3 7511975, triple 0 0 28169912, triple 237 335 1397,
     triple 0 1 18779941, primeOnly p112679659, triple 0 0 28169913, triple 1 71 514517,
     triple 0 65 840891, primeOnly p112679663, triple 0 0 28169914, triple 3 5 3219417,
     triple 0 9 5121801, triple 1 1 12519961, triple 0 0 28169915, primeOnly p112679669,
     triple 0 1 18779943, triple 11 17 456191, triple 0 0 28169916, triple 1 149 248739,
     triple 0 27 1942751, triple 3 3 4507185, triple 0 0 28169917, triple 9 9 931235,
     triple 0 4677 12039, triple 1 5 5365697, triple 0 0 28169918, primeOnly p112679681,
     triple 0 1 18779945, primeOnly p112679683, triple 0 0 28169919, triple 1 1 12519963,
     triple 0 5 8048547, triple 311 597 599, triple 0 0 28169920, triple 15 35 179139,
     triple 0 3 11267967, triple 1 21 1633037, triple 0 0 28169921, triple 5 447 35849,
     triple 0 1 18779947, triple 3 969 23207, triple 0 0 28169922, triple 1 11 2889221,
     triple 0 69 793517, triple 9 29 330437, triple 0 0 28169923, primeOnly p112679701,
     trivial⟩

set_option maxRecDepth 4096 in
private theorem g62 : Found 62 :=
  endpoints 116770881 62 (by decide) (semi p3 p38923627) (semi p17 p6868879)
    ⟨triple 0 707 82347, triple 65 179 9627, triple 0 0 29192719, triple 3 5 3336309,
     triple 0 41 1357799, triple 1 1 12974541, triple 0 0 29192720, triple 45 885 2799,
     triple 0 1 19461813, primeOnly p116770891, triple 0 0 29192721, triple 1 29 1255599,
     triple 0 101 566847, triple 3 1977 11799, triple 0 0 29192722, triple 59 917 2081,
     triple 0 5735 10175, triple 1 5 5560517, triple 0 0 29192723, triple 11 1529 5865,
     triple 0 1 19461815, triple 17 2265 2709, triple 0 0 29192724, triple 1 1 12974543,
     triple 0 5 8340777, triple 9 27 366051, triple 0 0 29192725, triple 15 165 41129,
     triple 0 3 11677089, triple 1 39 949355, triple 0 0 29192726, triple 5 3219 5177,
     triple 0 1 19461817, triple 3 461 50439, triple 0 0 29192727, triple 1 2631 14781,
     triple 0 9 5307767, triple 105 269 4025, triple 0 0 29192728, primeOnly p116770921,
     triple 0 17 3072917, triple 1 1 12974545, triple 0 0 29192729, triple 3 3 4670835,
     triple 0 1 19461819, triple 5 11 1283195, triple 0 0 29192730, triple 1 9 3538511,
     triple 0 3 11677091, triple 21 21 220737, triple 0 0 29192731, primeOnly p116770933,
     triple 0 5 8340779, triple 1 3 7784727, triple 0 0 29192732, triple 87 107 12035,
     triple 0 1 19461821, primeOnly p116770939, triple 0 0 29192733, triple 1 1 12974547,
     triple 0 4859 12009, trivial⟩

set_option maxRecDepth 4096 in
private theorem g63 : Found 63 :=
  endpoints 101773351 63 (by decide) (semi p757 p134443) (semi p2 p50886707)
    ⟨triple 0 0 25443336, triple 1 9 3084039, triple 0 27 1754711, triple 3 81 245235,
     triple 0 0 25443337, triple 5 39 354609, triple 0 3251 15641, triple 1 1 11308149,
     triple 0 0 25443338, primeOnly p101773361, triple 0 1 16962225, primeOnly p101773363,
     triple 0 0 25443339, triple 1 3 6784889, triple 0 155 324117, triple 17 21 232889,
     triple 0 0 25443340, triple 87 555 2051, triple 0 3 10177335, triple 1 5 4846349,
     triple 0 0 25443341, triple 11 15 460511, triple 0 1 16962227, triple 3 3 4070933,
     triple 0 0 25443342, triple 1 1 11308151, triple 0 5 7269525, primeOnly p101773379,
     triple 0 0 25443343, primeOnly p101773381, triple 0 419 120869, triple 1 27 1169807,
     triple 0 0 25443344, triple 3 5 2907809, triple 0 1 16962229, primeOnly p101773387,
     triple 0 0 25443345, triple 1 41 788939, triple 0 3 10177337, primeOnly p101773391,
     triple 0 0 25443346, primeOnly p101773393, triple 0 1845 27549, triple 1 1 11308153,
     triple 0 0 25443347, triple 9 641 14387, triple 0 1 16962231, triple 5 11 1118387,
     triple 0 0 25443348, triple 1 275 122469, triple 0 65 759501, triple 29 1289 2541,
     triple 0 0 25443349, triple 3 17 1071297, triple 0 5 7269527, triple 1 15 1995555,
     triple 0 0 25443350, triple 51 77 24305, triple 0 1 16962233, primeOnly p101773411,
     triple 0 0 25443351, triple 1 1 11308155, trivial⟩

set_option maxRecDepth 4096 in
private theorem g64 : Found 64 :=
  endpoints 10007515081 64 (by decide) (semi p1109 p9023909) (semi p5 p2001503029)
    ⟨triple 0 39017 128237, triple 1 27 115028907, triple 0 0 2501878769, triple 3 107 18362411,
     triple 0 1 1667919179, triple 41 377 614069, triple 0 0 2501878770, triple 1 1 1111946119,
     triple 0 3 1000751507, triple 5 45 30417977, triple 0 0 2501878771, triple 81 195 612041,
     triple 0 39 122042865, triple 1 3 667167671, triple 0 0 2501878772, triple 35 189 1416089,
     triple 0 1 1667919181, triple 17 65 7861361, triple 0 0 2501878773, triple 1 14547 229281,
     triple 0 11 384904425, triple 15 3699 159057, triple 0 0 2501878774, triple 3 5 285929001,
     triple 0 4127 1211855, triple 1 1 1111946121, triple 0 0 2501878775, primeOnly p10007515109,
     triple 0 1 1667919183, triple 9 25671 35435, triple 0 0 2501878776, triple 1 2309 1443459,
     triple 0 5349 935105, triple 3 11 153961769, triple 0 0 2501878777, primeOnly p10007515117,
     triple 0 17 263355659, triple 1 5 476548337, triple 0 0 2501878778, primeOnly p10007515121,
     triple 0 1 1667919185, triple 95 101 1001651, triple 0 0 2501878779, triple 1 1 1111946123,
     triple 0 5 714822507, primeOnly p10007515127, triple 0 0 2501878780, primeOnly p10007515129,
     triple 0 3 1000751511, triple 1 1011 3293027, triple 0 0 2501878781, triple 5 9 129967727,
     triple 0 1 1667919187, triple 3 39 48817145, triple 0 0 2501878782, triple 1 15 196225785,
     triple 0 45 106462925, triple 29 7755 41615, triple 0 0 2501878783, triple 11 27 26545131,
     triple 0 21 217554675, triple 1 1 1111946125, triple 0 0 2501878784, trivial⟩

set_option maxRecDepth 4096 in
private theorem g65 : Found 65 :=
  endpoints 10008286793 65 (by decide) (semi p283 p35364971) (semi p2 p5004143429)
    ⟨triple 0 1 1668047797, triple 3 11 153973641, triple 0 0 2502071697, triple 1 3039 1097037,
     triple 0 1509 3311807, triple 5 5 204250749, triple 0 0 2502071698, triple 15 239 2442831,
     triple 0 27 172556667, triple 1 1 1112031865, triple 0 0 2502071699, triple 3 9 181968849,
     triple 0 1 1668047799, triple 465 2519 8499, triple 0 0 2502071700, triple 1 12999 256601,
     triple 0 3 1000828679, primeOnly p10008286811, triple 0 0 2502071701, triple 5 497 2865239,
     triple 0 507 9831321, triple 1 3 667219119, triple 0 0 2502071702, triple 855 1365 8541,
     triple 0 1 1668047801, primeOnly p10008286819, triple 0 0 2502071703, triple 1 1 1112031867,
     triple 0 17 263375967, primeOnly p10008286823, triple 0 0 2502071704, triple 3 3 400331471,
     triple 0 38669 129401, triple 1 5 476585085, triple 0 0 2502071705, triple 87 209 532949,
     triple 0 1 1668047803, triple 27 45 7342835, triple 0 0 2502071706, triple 1 477 6964707,
     triple 0 5 714877629, triple 3 15 117744549, triple 0 0 2502071707, triple 39 105 2281349,
     triple 0 9 454922127, triple 1 1 1112031869, triple 0 0 2502071708, triple 5 17 75250275,
     triple 0 1 1668047805, triple 35 177 1511139, triple 0 0 2502071709, triple 1 3 667219121,
     triple 0 539 9249801, triple 11 1149 668867, triple 0 0 2502071710, triple 9 99 9008357,
     triple 0 3 1000828683, triple 1 41 77583617, triple 0 0 2502071711, triple 29 51 6091469,
     triple 0 1 1668047807, triple 3 5 285951051, triple 0 0 2502071712, triple 1 1 1112031871,
     trivial⟩

set_option maxRecDepth 4096 in
private theorem g66 : Found 66 :=
  endpoints 100479991 66 (by decide) (semi p1103 p91097) (semi p311 p323087)
    ⟨triple 0 0 25119996, triple 1 59 549069, triple 0 6969 7205, triple 3 5 2870855,
     triple 0 0 25119997, triple 51 1169 1617, triple 0 1149 43647, triple 1 17 1762805,
     triple 0 0 25119998, primeOnly p100480001, triple 0 1 16746665, triple 11 965 7991,
     triple 0 0 25119999, triple 1 1 11164443, triple 0 9 4567271, primeOnly p100480007,
     triple 0 0 25120000, triple 5 57 243291, triple 0 3 10047999, triple 1 3795 8819,
     triple 0 0 25120001, triple 15 129 45117, triple 0 1 16746667, triple 3 107 184365,
     triple 0 0 25120002, triple 1 9 3044847, triple 0 17 2644209, primeOnly p100480019,
     triple 0 0 25120003, triple 29 77 41027, triple 0 3227 15557, triple 1 1 11164445,
     triple 0 0 25120004, triple 3 3 4019199, triple 0 1 16746669, primeOnly p100480027,
     triple 0 0 25120005, triple 1 11 2576409, triple 0 3 10048001, triple 21 45 92949,
     triple 0 0 25120006, primeOnly p100480033, triple 0 65 749849, triple 1 3 6698667,
     triple 0 0 25120007, triple 5 5 2050611, triple 0 1 16746671, triple 9 177 51029,
     triple 0 0 25120008, triple 1 1 11164447, triple 0 11 3864615, primeOnly p100480043,
     triple 0 0 25120009, triple 3 749 26757, triple 0 161 308219, triple 1 15 1970195,
     triple 0 0 25120010, triple 35 81 32717, triple 0 1 16746673, triple 5 969 14781,
     triple 0 0 25120011, triple 1 39 816909, triple 0 21 2184347, triple 3 11 1545845,
     triple 0 0 25120012, trivial⟩

set_option maxRecDepth 4096 in
private theorem g67 : Found 67 :=
  endpoints 10029261831 67 (by decide) (semi p3 p3343087277) (semi p2 p5014630949)
    ⟨triple 0 0 2507315456, triple 105 1775 52745, triple 0 1 1671543637, triple 3 27 69167321,
     triple 0 0 2507315457, triple 1 5 477583895, triple 0 2375 2109645, triple 69 1491 94611,
     triple 0 0 2507315458, primeOnly p10029261841, triple 0 12719 394199, triple 1 1 1114362425,
     triple 0 0 2507315459, triple 3 1821 1100301, triple 0 1 1671543639, triple 9 35 24641919,
     triple 0 0 2507315460, triple 1 21 145351619, triple 0 3 1002926183, triple 5 57 24283925,
     triple 0 0 2507315461, triple 11 17 40604297, triple 0 1319 3796085, triple 1 3 668617455,
     triple 0 0 2507315462, triple 137 767 93825, triple 0 1 1671543641, triple 909 1809 6077,
     triple 0 0 2507315463, triple 1 1 1114362427, triple 0 2139 2342189, triple 39 365 666527,
     triple 0 0 2507315464, triple 3 5 286550337, triple 0 11 385740839, triple 1 135 24402095,
     triple 0 0 2507315465, triple 9 59 14946737, triple 0 1 1671543643, primeOnly p10029261871,
     triple 0 0 2507315466, triple 1 1277 2613827, triple 0 1227 4080251, triple 3 3 401170473,
     triple 0 0 2507315467, triple 15 71 8081595, triple 0 77 63476339, triple 1 1 1114362429,
     triple 0 0 2507315468, triple 129 8691 8805, triple 0 1 1671543645, primeOnly p10029261883,
     triple 0 0 2507315469, triple 1 3 668617457, triple 0 5 716375847, triple 29 969 333185,
     triple 0 0 2507315470, primeOnly p10029261889, triple 0 3 1002926187, triple 1 9 303917025,
     triple 0 0 2507315471, triple 5 27 49405229, triple 0 1 1671543647, triple 3 21 87210971,
     triple 0 0 2507315472, triple 1 1 1114362431, trivial⟩

set_option maxRecDepth 4096 in
private theorem g68 : Found 68 :=
  endpoints 108251485 68 (by decide) (semi p5 p21650297) (semi p3 p36083851)
    ⟨triple 0 5 7732247, triple 1 1 12027941, triple 0 0 27062870, triple 57 759 2409,
     triple 0 1 18041913, primeOnly p108251491, triple 0 0 27062871, triple 1 5 5154831,
     triple 0 11 4163517, triple 3 9 1968207, triple 0 0 27062872, triple 99 107 9831,
     triple 0 65 807845, triple 1 69 508221, triple 0 0 27062873, triple 21 87 52881,
     triple 0 1 18041915, triple 177 381 1577, triple 0 0 27062874, triple 1 1 12027943,
     triple 0 9 4920521, triple 5 11 1189575, triple 0 0 27062875, triple 135 611 1287,
     triple 0 3 10825149, triple 1 41 839157, triple 0 0 27062876, primeOnly p108251513,
     triple 0 1 18041917, triple 3 59 354921, triple 0 0 27062877, triple 1 9 3280347,
     triple 0 267 201209, triple 27 599 6209, triple 0 0 27062878, triple 5 39 377181,
     triple 0 6947 7787, triple 1 1 12027945, triple 0 0 27062879, triple 3 3 4330059,
     triple 0 1 18041919, primeOnly p108251527, triple 0 0 27062880, triple 1 15 2122577,
     triple 0 3 10825151, triple 17 249 22697, triple 0 0 27062881, triple 11 225 36681,
     triple 0 465 115899, triple 1 3 7216767, triple 0 0 27062882, primeOnly p108251537,
     triple 0 1 18041921, triple 9 2079 4727, triple 0 0 27062883, triple 1 1 12027947,
     triple 0 5 7732251, primeOnly p108251543, triple 0 0 27062884, triple 3 4641 4661,
     triple 0 11 4163519, triple 1 21 1568861, triple 0 0 27062885, triple 5 1227 12581,
     triple 0 1 18041923, primeOnly p108251551, triple 0 0 27062886, trivial⟩

set_option maxRecDepth 4096 in
private theorem g69 : Found 69 :=
  endpoints 1000001370773 69 (by decide) (semi p72959 p13706347) (semi p2 p500000685421)
    ⟨triple 0 1 166666895127, triple 3 3 40000054829, triple 0 0 250000342692, triple 1 227 1455606069,
     triple 0 51971 9620391, triple 69 699 20092047, triple 0 0 250000342693, triple 5 27 4926115125,
     triple 0 15 29411805021, triple 1 14819 22490639, triple 0 0 250000342694, triple 3 29 6451621745,
     triple 0 1 166666895129, triple 21 53771 808551, triple 0 0 250000342695, triple 1 1 111111263419,
     triple 0 3 100000137077, primeOnly p1000001370791, triple 0 0 250000342696, primeOnly p1000001370793,
     triple 0 995 501505199, triple 1 3 66666758051, triple 0 0 250000342697, triple 9 11 6993016577,
     triple 0 1 166666895131, triple 15 455 128716869, triple 0 0 250000342698, triple 1 11285 29532539,
     triple 0 5 71428669341, triple 261 17255 220331, triple 0 0 250000342699, triple 3 17 10526330217,
     triple 0 237 2092053075, triple 1 1 111111263421, triple 0 0 250000342700, triple 5 5 20408191239,
     triple 0 1 166666895133, primeOnly p1000001370811, triple 0 0 250000342701, triple 1 27281 12217635,
     triple 0 1751 285225717, triple 3 9717 20578275, triple 0 0 250000342702, triple 39 45 518942069,
     triple 0 2177 229463369, triple 1 9 30303071841, triple 0 0 250000342703, triple 81 707 16993241,
     triple 0 1 166666895135, triple 5 11 10989026051, triple 0 0 250000342704, triple 1 1 111111263423,
     triple 0 222509 2247081, triple 107 965 9487407, triple 0 0 250000342705, triple 51 191 97761399,
     triple 0 3 100000137081, triple 1 155 2123145159, triple 0 0 250000342706, triple 15 21 2557548261,
     triple 0 1 166666895137, triple 3 267 743495441, triple 0 0 250000342707, triple 1 5 47619112895,
     triple 0 597611 836661, triple 27 23061 1495155, triple 0 0 250000342708, triple 9 231 390168305,
     trivial⟩

set_option maxRecDepth 4096 in
private theorem g70 : Found 70 :=
  endpoints 3586843 70 (by decide) (semi p13 p275911) (semi p11 p326083)
    ⟨triple 0 0 896709, triple 1 3 239121, triple 0 57 30395, triple 9 15 19179,
     triple 0 0 896710, triple 5 5 73199, triple 0 3 358683, triple 1 1 398537,
     triple 0 0 896711, primeOnly p3586853, triple 0 1 597807, triple 3 29 23139,
     triple 0 0 896712, triple 1 917 1299, triple 0 9 163037, primeOnly p3586859,
     triple 0 0 896713, triple 59 125 461, triple 0 1121 1595, triple 1 5 170801,
     triple 0 0 896714, triple 3 27 24735, triple 0 1 597809, primeOnly p3586867,
     triple 0 0 896715, triple 1 1 398539, triple 0 3 358685, primeOnly p3586871,
     triple 0 0 896716, triple 21 275 561, triple 0 969 1845, triple 1 3 239123,
     triple 0 0 896717, triple 5 17 26967, triple 0 1 597811, primeOnly p3586879,
     triple 0 0 896718, triple 1 15 70329, triple 0 11 137955, primeOnly p3586883,
     triple 0 0 896719, triple 3 39 17495, triple 0 29 57851, triple 1 1 398541,
     triple 0 0 896720, primeOnly p3586889, triple 0 1 597813, triple 5 9 46581,
     triple 0 0 896721, triple 1 501 2375, triple 0 27 61841, triple 3 11 55181,
     triple 0 0 896722, primeOnly p3586897, triple 0 5 256205, triple 1 45 25437,
     triple 0 0 896723, primeOnly p3586901, triple 0 1 597815, primeOnly p3586903,
     triple 0 0 896724, triple 1 1 398543, triple 0 291 6119, primeOnly p3586907,
     triple 0 0 896725, primeOnly p3586909, triple 0 3 358689, triple 1 129 9125,
     triple 0 0 896726, trivial⟩

set_option maxRecDepth 4096 in
private theorem g71 : Found 71 :=
  endpoints 1000011220366 71 (by decide) (semi p2 p500005610183) (semi p3 p333337073479)
    ⟨triple 17 399 131252291, triple 0 0 250002805090, triple 5 2067 69047241, triple 0 3 100001122035,
     triple 1 1 111112357817, triple 0 0 250002805091, triple 9 195971 463889, triple 0 1 166668536727,
     triple 3 3 40000448813, triple 0 0 250002805092, triple 1 11 25641313341, triple 0 15 29412094715,
     primeOnly p1000011220379, triple 0 0 250002805093, primeOnly p1000011220381, triple 0 309 1607735079,
     triple 1 5 47619581921, triple 0 0 250002805094, triple 3 65405 3057809, triple 0 1 166668536729,
     triple 347 639 4470141, triple 0 0 250002805095, triple 1 1 111112357819, triple 0 3 100001122037,
     triple 191 239 21499605, triple 0 0 250002805096, triple 71 437 31204517, triple 0 107 4587207431,
     triple 1 3 66667414691, triple 0 0 250002805097, triple 5 5 20408392251, triple 0 1 166668536731,
     triple 21 27 1499267195, triple 0 0 250002805098, triple 1 65 4975180199, triple 0 51 9434068115,
     triple 11 651 117800825, triple 0 0 250002805099, triple 3 17 10526433897, triple 0 9 45455055471,
     triple 1 1 111112357821, triple 0 0 250002805100, triple 1031 6371 151899, triple 0 1 166668536733,
     triple 5 39 3484359651, triple 0 0 250002805101, triple 1 167049 1995419, triple 0 58227 8586881,
     triple 3 29 6451685291, triple 0 0 250002805102, triple 9 371 243726837, triple 0 5 71429372885,
     triple 1 45 7092278157, triple 0 0 250002805103, triple 57 26589 637407, triple 0 1 166668536735,
     primeOnly p1000011220423, triple 0 0 250002805104, triple 1 1 111112357823, triple 0 975 511776467,
     primeOnly p1000011220427, triple 0 0 250002805105, triple 11 15 4524937647, triple 0 3 100001122041,
     triple 1 81 4016109317, triple 0 0 250002805106, primeOnly p1000011220433, triple 0 1 166668536737,
     triple 3 107745 1856219, triple 0 0 250002805107, trivial⟩

set_option maxRecDepth 4096 in
private theorem g72 : Found 72 :=
  endpoints 109027169 72 (by decide) (semi p47 p2319727) (semi p41 p2659201)
    ⟨triple 0 1 18171193, triple 9 9 901049, triple 0 0 27256791, triple 1 441 82035,
     triple 0 69 767795, triple 3 3 4361085, triple 0 0 27256792, triple 5 99 154209,
     triple 0 11 4193351, triple 1 1 12114129, triple 0 0 27256793, primeOnly p109027181,
     triple 0 1 18171195, primeOnly p109027183, triple 0 0 27256794, triple 1 3 7268477,
     triple 0 29 1758501, triple 17 1085 5277, triple 0 0 27256795, triple 77 539 2549,
     triple 0 3 10902717, triple 1 5 5191769, triple 0 0 27256796, triple 9 189 51891,
     triple 0 1 18171197, triple 3 171 126041, triple 0 0 27256797, triple 1 1 12114131,
     triple 0 5 7787655, triple 21 1865 2537, triple 0 0 27256798, triple 51 591 3467,
     triple 0 561 96825, triple 1 135 265271, triple 0 0 27256799, triple 3 5 3115061,
     triple 0 1 18171199, primeOnly p109027207, triple 0 0 27256800, triple 1 795 45597,
     triple 0 3 10902719, triple 27 837 4479, triple 0 0 27256801, primeOnly p109027213,
     triple 0 125 429239, triple 1 1 12114133, triple 0 0 27256802, triple 11 29 270537,
     triple 0 1 18171201, triple 5 1029 15105, triple 0 0 27256803, triple 1 57 615971,
     triple 0 15 3206681, triple 81 357 3657, triple 0 0 27256804, triple 3 3 4361087,
     triple 0 5 7787657, triple 1 351 102951, triple 0 0 27256805, primeOnly p109027229,
     triple 0 1 18171203, triple 41 699 3615, triple 0 0 27256806, triple 1 1 12114135,
     triple 0 35 1473339, triple 3 431 50357, triple 0 0 27256807, triple 9 155 63129,
     triple 0 2279 23897, triple 1 15 2137787, triple 0 0 27256808, trivial⟩

set_option maxRecDepth 4096 in
private theorem g73 : Found 73 :=
  endpoints 1000002368329 73 (by decide) (semi p71 p14084540399) (semi p2 p500001184201)
    ⟨triple 0 3 100000236831, triple 1 1 111111374257, triple 0 0 250000592081, triple 41 77 294378087,
     triple 0 1 166667061387, triple 3 651 306279437, triple 0 0 250000592082, triple 1 5 47619160395,
     triple 0 195 2538077075, triple 11 77685 990167, triple 0 0 250000592083, primeOnly p1000002368341,
     triple 0 15 29411834361, triple 1 9 30303102069, triple 0 0 250000592084, triple 3 45 4255329225,
     triple 0 1 166667061389, triple 39 351 69094337, triple 0 0 250000592085, triple 1 1 111111374259,
     triple 0 3 100000236833, triple 5 5 20408211597, triple 0 0 250000592086, triple 111 8511 1039535,
     triple 0 9 45454653105, triple 1 3 66666824555, triple 0 0 250000592087, primeOnly p1000002368357,
     triple 0 1 166667061391, triple 15 147 394789721, triple 0 0 250000592088, triple 1 65 4975136159,
     triple 0 17 26315851797, triple 87 1485 7556139, triple 0 0 250000592089, triple 3 5 28571496237,
     triple 0 21 21739181919, triple 1 1 111111374261, triple 0 0 250000592090, triple 35 12599 2144835,
     triple 0 1 166667061393, primeOnly p1000002368371, triple 0 0 250000592091, triple 1 809 411016179,
     triple 0 101 4854380427, triple 3 3 40000094733, triple 0 0 250000592092, triple 137 3725 1930307,
     triple 0 11 38461629551, triple 1 5 47619160397, triple 0 0 250000592093, triple 17 27 1814886329,
     triple 0 1 166667061395, triple 447 561 3955907, triple 0 0 250000592094, triple 1 1 111111374263,
     triple 0 5 71428740597, triple 9 14625 6215169, triple 0 0 250000592095, triple 21 59 712760061,
     triple 0 3 100000236837, triple 1 11 25641086367, triple 0 0 250000592096, triple 5 15 8403381245,
     triple 0 1 166667061397, triple 3 51 3773593841, triple 0 0 250000592097, triple 1 437 759303239,
     triple 0 9 45454653107, triple 95 759 13547045, triple 0 0 250000592098, primeOnly p1000002368401,
     trivial⟩

set_option maxRecDepth 4096 in
private theorem g74 : Found 74 :=
  endpoints 10007552081 74 (by decide) (semi p647 p15467623) (semi p5 p2001510431)
    ⟨triple 0 1 1667925345, triple 65 179 825227, triple 0 0 2501888019, triple 1 3 667170137,
     triple 0 5 714825147, triple 11 27 26545229, triple 0 0 2501888020, triple 399 2309 10797,
     triple 0 3 1000755207, triple 1 29 107608085, triple 0 0 2501888021, triple 5 5 204235755,
     triple 0 1 1667925347, triple 3 15 117735905, triple 0 0 2501888022, triple 1 1 1111950231,
     triple 0 69 70475717, triple 629 851 18591, triple 0 0 2501888023, triple 599 3207 5187,
     triple 0 2159 2315489, triple 1 21 145036985, triple 0 0 2501888024, triple 3 315 6313911,
     triple 0 1 1667925349, triple 5 14549 98249, triple 0 0 2501888025, triple 1 11925 279687,
     triple 0 3 1000755209, triple 17 17 27721749, triple 0 0 2501888026, triple 11 3699 207999,
     triple 0 5 714825149, triple 1 1 1111950233, triple 0 0 2501888027, triple 39 237 1021281,
     triple 0 1 1667925351, triple 275 4227 8541, triple 0 0 2501888028, triple 1 5 476550099,
     triple 0 29 161412129, primeOnly p10007552123, triple 0 0 2501888029, triple 3 3 400302083,
     triple 0 9 454888731, triple 1 45 70975545, triple 0 0 2501888030, triple 15 195 2988219,
     triple 0 1 1667925353, triple 569 1295 13511, triple 0 0 2501888031, triple 1 1 1111950235,
     triple 0 35 135237189, triple 3 5 285930059, triple 0 0 2501888032, triple 9 13871 65577,
     triple 0 13535 369635, triple 1 11 256603899, triple 0 0 2501888033, primeOnly p10007552141,
     triple 0 1 1667925355, primeOnly p10007552143, triple 0 0 2501888034, triple 1 3 667170141,
     triple 0 15 294339767, primeOnly p10007552147, triple 0 0 2501888035, triple 5 17 75244751,
     triple 0 3 1000755213, triple 1 1 1111950237, triple 0 0 2501888036, triple 29 41 7507539,
     triple 0 1 1667925357, trivial⟩

set_option maxRecDepth 4096 in
private theorem g75 : Found 75 :=
  endpoints 10011245987 75 (by decide) (semi p1297 p7718771) (semi p2 p5005623031)
    ⟨triple 0 0 2502811495, triple 29 101 3135371, triple 0 3 1001124597, triple 1 15 196298939,
     triple 0 0 2502811496, triple 5 231 6138101, triple 0 1 1668540997, triple 3 21 87054311,
     triple 0 0 2502811497, triple 1 13905 239955, triple 0 11 385047921, primeOnly p10011245999,
     triple 0 0 2502811498, triple 575 1017 17025, triple 0 51 94445715, triple 1 1 1112360665,
     triple 0 0 2502811499, triple 3 689 2897609, triple 0 1 1668540999, triple 5 5 204311141,
     triple 0 0 2502811500, triple 1 3905 854127, triple 0 3 1001124599, triple 11 3359 229125,
     triple 0 0 2502811501, triple 191 1379 37559, triple 0 5 715088999, triple 1 3 667416399,
     triple 0 0 2502811502, primeOnly p10011246017, triple 0 1 1668541001, triple 429 825 28085,
     triple 0 0 2502811503, triple 1 1 1112360667, triple 0 19085 262251, primeOnly p10011246023,
     triple 0 0 2502811504, triple 3 3 400449839, triple 0 81 60308709, triple 1 165 19982525,
     triple 0 0 2502811505, triple 35 105 2528729, triple 0 1 1668541003, triple 197 1809 27777,
     triple 0 0 2502811506, triple 1 567 5864817, triple 0 17 263453841, triple 3 5 286035599,
     triple 0 0 2502811507, triple 11 1101 698181, triple 0 855 5840865, triple 1 1 1112360669,
     triple 0 0 2502811508, triple 21 17325 25119, triple 0 1 1668541005, triple 125 4131 19071,
     triple 0 0 2502811509, triple 1 3 667416401, triple 0 107 45923145, triple 9 3851 236207,
     triple 0 0 2502811510, triple 5 27 49316481, triple 0 3 1001124603, triple 1 29 107647805,
     triple 0 0 2502811511, triple 17 39 12851405, triple 0 1 1668541007, triple 3 51 37778285,
     triple 0 0 2502811512, triple 1 1 1112360671, triple 0 9 455056637, triple 15 821 715547,
     triple 0 0 2502811513, triple 65 71 2046869, trivial⟩

set_option maxRecDepth 4096 in
private theorem g76 : Found 76 :=
  endpoints 10019703055 76 (by decide) (semi p5 p2003940611) (semi p47 p213185173)
    ⟨triple 0 0 2504925762, triple 1 5 477128715, triple 0 27 172753499, primeOnly p10019703059,
     triple 0 0 2504925763, triple 659 809 18689, triple 0 81 60359655, triple 1 3389 984929,
     triple 0 0 2504925764, triple 3 749 2668361, triple 0 1 1669950509, triple 9 17 47941161,
     triple 0 0 2504925765, triple 1 1 1113300339, triple 0 3 1001970305, triple 5 939 1521131,
     triple 0 0 2504925766, triple 129 161 469239, triple 0 165 29999109, triple 1 3 667980203,
     triple 0 0 2504925767, primeOnly p10019703077, triple 0 1 1669950511, primeOnly p10019703079,
     triple 0 0 2504925768, triple 1 99 33068325, triple 0 35 135401391, triple 11 15 45338021,
     triple 0 0 2504925769, triple 3 5 286277229, triple 0 17 263676395, triple 1 1 1113300341,
     triple 0 0 2504925770, triple 9 195 4623765, triple 0 1 1669950513, primeOnly p10019703091,
     triple 0 0 2504925771, triple 1 41 77672115, triple 0 23667 211661, triple 3 21 87127851,
     triple 0 0 2504925772, primeOnly p10019703097, triple 0 227 21877079, triple 1 5 477128717,
     triple 0 0 2504925773, triple 429 1059 21909, triple 0 1 1669950515, triple 135 311 233661,
     triple 0 0 2504925774, triple 1 1 1113300343, triple 0 5 715693077, triple 111 171 512541,
     triple 0 0 2504925775, triple 11 69 10855581, triple 0 3 1001970309, triple 1 9 303627365,
     triple 0 0 2504925776, triple 5 5 204483735, triple 0 1 1669950517, triple 3 77 25366335,
     triple 0 0 2504925777, triple 1 15 196464765, triple 0 21 217819631, triple 35 599 450585,
     triple 0 0 2504925778, primeOnly p10019703121, triple 0 9 455441049, triple 1 1 1113300345,
     triple 0 0 2504925779, triple 3 3 400788123, triple 0 1 1669950519, triple 5 291 4885275,
     triple 0 0 2504925780, triple 1 30107 110925, triple 0 3 1001970311, trivial⟩

set_option maxRecDepth 4096 in
private theorem g77 : Found 77 :=
  endpoints 1000024117646 77 (by decide) (semi p2 p500012058823) (semi p2351 p425361173)
    ⟨triple 1 41 7752124941, triple 0 0 250006029410, triple 15 21 2557606437, triple 0 1 166670686273,
     triple 11 5075 15151649, triple 0 0 250006029411, triple 1 9 30303761139, triple 0 5589 89431595,
     triple 3 29 6451768499, triple 0 0 250006029412, primeOnly p1000024117657, triple 0 39 12195416067,
     triple 1 1 111113790849, triple 0 0 250006029413, triple 905 1607 685245, triple 0 1 166670686275,
     primeOnly p1000024117663, triple 0 0 250006029414, triple 1 3 66668274509, triple 0 5 71430294117,
     primeOnly p1000024117667, triple 0 0 250006029415, primeOnly p1000024117669, triple 0 3 100002411765,
     triple 1 518655 642699, triple 0 0 250006029416, triple 5 261 543196151, triple 0 1 166670686277,
     triple 3 3 40000964705, triple 0 0 250006029417, triple 1 1 111113790851, triple 0 1247 400329909,
     triple 2925 3081 110817, triple 0 0 250006029418, triple 17 32529 1617927, triple 0 347 1432699307,
     triple 1 15 19608316031, triple 0 0 250006029419, triple 3 27 6896718051, triple 0 1 166670686279,
     triple 5 5 20408655461, triple 0 0 250006029420, triple 1 45 7092369627, triple 0 3 100002411767,
     primeOnly p1000024117691, triple 0 0 250006029421, triple 459 13335 162647, triple 0 5 71430294119,
     triple 1 1 111113790853, triple 0 0 250006029422, triple 9 63851 1423757, triple 0 1 166670686281,
     triple 39 231 104681681, triple 0 0 250006029423, triple 1 5 47620196079, triple 0 376817 1326927,
     triple 11 57 1303812407, triple 0 0 250006029424, triple 3 261029 766209, triple 0 23745 21055797,
     triple 1 137 2398139369, triple 0 0 250006029425, triple 35 44925 601589, triple 0 1 166670686283,
     primeOnly p1000024117711, triple 0 0 250006029426, triple 1 1 111113790855, triple 0 27 17241795131,
     triple 3 5 28572117647, triple 0 0 250006029427, triple 15 29 1897578969, triple 0 21 21739654731,
     triple 1 9 30303761141, triple 0 0 250006029428, triple 129 24377 313127, triple 0 1 166670686285,
     trivial⟩

set_option maxRecDepth 4096 in
private theorem g78 : Found 78 :=
  endpoints 1000001908571 78 (by decide) (semi p61 p16393473911) (semi p3329 p300391081)
    ⟨triple 0 0 250000477141, triple 21 29 1402527219, triple 0 3317 150648071, triple 1 1 111111323173,
     triple 0 0 250000477142, triple 5 15 8403377381, triple 0 1 166666984761, primeOnly p1000001908579,
     triple 0 0 250000477143, triple 1 11 25641074577, triple 0 101 4854378195, triple 795 6131 204581,
     triple 0 0 250000477144, triple 3 67259 2973495, triple 0 27 17241412215, triple 1 9 30303088137,
     triple 0 0 250000477145, triple 87 4089 2746509, triple 0 1 166666984763, triple 5 45 3039519477,
     triple 0 0 250000477146, triple 1 1 111111323175, triple 0 11 38461611867, triple 3 501 397615071,
     triple 0 0 250000477147, primeOnly p1000001908597, triple 0 5 71428707755, triple 1 249 1328023781,
     triple 0 0 250000477148, triple 671 1437 1032581, triple 0 1 166666984765, primeOnly p1000001908603,
     triple 0 0 250000477149, triple 1 3 66666793905, triple 0 641075 779937, triple 11 35 2079006045,
     triple 0 0 250000477150, triple 9 2387 38053269, triple 0 3 100000190859, triple 1 1 111111323177,
     triple 0 0 250000477151, primeOnly p1000001908613, triple 0 1 166666984767, triple 3 27 6896564885,
     triple 0 0 250000477152, triple 1 189 1745204027, triple 0 335 1483682355, triple 5 17 7518811341,
     triple 0 0 250000477153, primeOnly p1000001908621, triple 0 18267 27368817, triple 1 651 510465495,
     triple 0 0 250000477154, triple 3 3 40000076343, triple 0 1 166666984769, triple 165 741 8059265,
     triple 0 0 250000477155, triple 1 1 111111323179, triple 0 3 100000190861, triple 9 767 118217507,
     triple 0 0 250000477156, triple 5 5 20408202215, triple 0 1047 476645331, triple 1 3 66666793907,
     triple 0 0 250000477157, primeOnly p1000001908637, triple 0 1 166666984771, triple 975 6297 162491,
     triple 0 0 250000477158, triple 1 23337 14282271, triple 0 9 45454632209, primeOnly p1000001908643,
     triple 0 0 250000477159, triple 3 15 11764728335, triple 0 11 38461611869, triple 1 1 111111323181,
     triple 0 0 250000477160, trivial⟩

set_option maxRecDepth 4096 in
private theorem g79 : Found 79 :=
  endpoints 1000020623779 79 (by decide) (semi p41593 p24043003) (semi p2 p500010311929)
    ⟨triple 0 0 250005155943, triple 1 9011 36984377, triple 0 57 8474751047, primeOnly p1000020623783,
     triple 0 0 250005155944, triple 3 101 1941787617, triple 0 234767 2129795, triple 1 1 111113402641,
     triple 0 0 250005155945, triple 9 585 154873875, triple 0 1 166670103963, triple 5 5 20408584157,
     triple 0 0 250005155946, triple 1 485 684476811, triple 0 27 17241734891, triple 3 99 1980238857,
     triple 0 0 250005155947, triple 11 965 79549805, triple 0 5 71430044555, triple 1 35 9009194807,
     triple 0 0 250005155948, primeOnly p1000020623801, triple 0 1 166670103965, triple 45 137 153072189,
     triple 0 0 250005155949, triple 1 1 111113402643, triple 0 2445 204336047, primeOnly p1000020623807,
     triple 0 0 250005155950, triple 15 17 3096039081, triple 0 3 100002062379, triple 1 9 30303655265,
     triple 0 0 250005155951, triple 269 10457 352815, triple 0 1 166670103967, triple 3 71 2739782529,
     triple 0 0 250005155952, triple 1 399 831272337, triple 0 54329 9203037, triple 5 39197 3644481,
     triple 0 0 250005155953, triple 51 61665 305969, triple 0 9 45455482899, triple 1 1 111113402645,
     triple 0 0 250005155954, triple 3 3 40000824951, triple 0 1 166670103969, primeOnly p1000020623827,
     triple 0 0 250005155955, triple 1 6687 49834085, triple 0 3 100002062381, triple 29 15359 2100039,
     triple 0 0 250005155956, triple 5 9 12987280827, triple 0 21 21739578777, triple 1 3 66668041587,
     triple 0 0 250005155957, primeOnly p1000020623837, triple 0 1 166670103971, triple 147 32097 209087,
     triple 0 0 250005155958, triple 1 1 111113402647, triple 0 111 4424870015, triple 15 39 1434749817,
     triple 0 0 250005155959, triple 3 387 514149419, triple 0 429 1160116731, triple 1 5 47620029705,
     triple 0 0 250005155960, triple 11 69 1083445961, triple 0 1 166670103973, triple 65 46815 318807,
     triple 0 0 250005155961, triple 1 2397 138949647, triple 0 5 71430044559, triple 3 9 18182193159,
     triple 0 0 250005155962, triple 21 639 67830197, trivial⟩

set_option maxRecDepth 4096 in
private theorem g80 : Found 80 :=
  endpoints 1000013430441 80 (by decide) (semi p3 p333337810147) (semi p7 p142859061503)
    ⟨triple 0 11 38462055015, triple 57 7871 2152847, triple 0 0 250003357609, triple 3 1229 162471717,
     triple 0 15 29412159717, triple 1 1 111112603381, triple 0 0 250003357610, triple 9 51 1715288901,
     triple 0 1 166668905073, triple 5 17625 8104557, triple 0 0 250003357611, triple 1 45 7092293831,
     triple 0 3189 156692795, triple 3 11 15384822005, triple 0 0 250003357612, triple 221 387 11527929,
     triple 0 5 71429530745, triple 1 1085 306658517, triple 0 0 250003357613, primeOnly p1000013430461,
     triple 0 1 166668905075, triple 15 65 877974915, triple 0 0 250003357614, triple 1 1 111112603383,
     triple 0 17 26316142905, triple 29 6447 5002091, triple 0 0 250003357615, triple 21 25929 1676711,
     triple 0 3 100001343045, triple 1 9 30303437285, triple 0 0 250003357616, triple 95 1739 5921547,
     triple 0 1 166668905077, triple 3 3 40000537217, triple 0 0 250003357617, triple 1 105 3115306635,
     triple 0 107 4587217569, triple 5 129 1090527185, triple 0 0 250003357618, triple 11 35 2079029999,
     triple 0 9 45455155929, triple 1 1 111112603385, triple 0 0 250003357619, triple 3 17 10526457161,
     triple 0 1 166668905079, primeOnly p1000013430487, triple 0 0 250003357620, triple 1 27 11494407245,
     triple 0 3 100001343047, primeOnly p1000013430491, triple 0 0 250003357621, triple 5 5 20408437355,
     triple 0 11 38462055017, triple 1 3 66667562031, triple 0 0 250003357622, triple 15 4491 13092435,
     triple 0 1 166668905081, triple 1617 2025 304721, triple 0 0 250003357623, triple 1 1 111112603387,
     triple 0 51 9434088965, triple 249 1091 3645119, triple 0 0 250003357624, triple 3 113487 1762307,
     triple 0 995 501511247, triple 1 5 47619687165, triple 0 0 250003357625, primeOnly p1000013430509,
     triple 0 1 166668905083, primeOnly p1000013430511, triple 0 0 250003357626, triple 1 41 7752042095,
     triple 0 5 71429530749, triple 3 9 18182062371, triple 0 0 250003357627, triple 657 1451 1044369,
     triple 0 27 17241610869, triple 1 1 111112603389, triple 0 0 250003357628, trivial⟩

set_option maxRecDepth 4096 in
private theorem g81 : Found 81 :=
  endpoints 1000010438641 81 (by decide) (semi p13451 p74344691) (semi p2 p500005219361)
    ⟨triple 0 9717 51446157, triple 1 50051 6659675, triple 0 0 250002609659, triple 3 65 2985105785,
     triple 0 1 166668406439, triple 9 419 215938335, triple 0 0 250002609660, triple 1 1 111112270959,
     triple 0 3 100001043863, triple 5 5 20408376297, triple 0 0 250002609661, triple 165 1997 2995539,
     triple 0 81 6024159267, triple 1 3 66667362575, triple 0 0 250002609662, triple 29 77 408334191,
     triple 0 1 166668406441, triple 41 8229 2825421, triple 0 0 250002609663, triple 1 11 25641293297,
     triple 0 71981 6946155, triple 329 1325 2276697, triple 0 0 250002609664, triple 3 5 28571726817,
     triple 0 2691 185668479, triple 1 1 111112270961, triple 0 0 250002609665, triple 9 17 4784738939,
     triple 0 1 166668406443, triple 57 8829 1919297, triple 0 0 250002609666, triple 1 74895 4450601,
     triple 0 11 38461939947, triple 3 3 40000417545, triple 0 0 250002609667, triple 189 8511 615017,
     triple 0 565467 884229, triple 1 5 47619544697, triple 0 0 250002609668, triple 1115 1799 497091,
     triple 0 1 166668406445, triple 225 10665 412985, triple 0 0 250002609669, triple 1 1 111112270963,
     triple 0 5 71429317047, triple 11 76247 1008849, triple 0 0 250002609670, triple 59 221 73513961,
     triple 0 3 100001043867, triple 1 9 30303346625, triple 0 0 250002609671, triple 5 241049 592647,
     triple 0 1 166668406447, triple 3 80175 2494505, triple 0 0 250002609672, triple 1 261279 1275777,
     triple 0 21 21739357361, primeOnly p1000010438699, triple 0 0 250002609673, triple 15 129 449039261,
     triple 0 9 45455019939, triple 1 1 111112270965, triple 0 0 250002609674, triple 3 39 4878099699,
     triple 0 1 166668406449, triple 5 17 7518875477, triple 0 0 250002609675, triple 1 71 4566257709,
     triple 0 3 100001043869, primeOnly p1000010438711, triple 0 0 250002609676, triple 9 11 6993079989,
     triple 0 5 71429317049, triple 1 3 66667362579, triple 0 0 250002609677, triple 137 77039 93381,
     triple 0 1 166668406451, triple 29 227 140866379, triple 0 0 250002609678, triple 1 1 111112270967,
     trivial⟩

set_option maxRecDepth 4096 in
private theorem g82 : Found 82 :=
  endpoints 1000002618799 82 (by decide) (semi p20101 p49748899) (semi p7 p142857516983)
    ⟨triple 0 0 250000654698, triple 1 1 111111402087, triple 0 9 45454664489, triple 15 71 805803881,
     triple 0 0 250000654699, triple 3 417 477328217, triple 0 3851 129769349, triple 1 65 4975137405,
     triple 0 0 250000654700, triple 81 87 135373305, triple 0 1 166667103133, triple 5 57 2421313845,
     triple 0 0 250000654701, triple 1 9 30303109659, triple 0 29 16129074495, triple 3 42741 4679139,
     triple 0 0 250000654702, triple 69 1617 8699531, triple 0 5 71428758485, triple 1 1 111111402089,
     triple 0 0 250000654703, triple 429 1299 1783389, triple 0 1 166667103135, triple 11 2877 26718747,
     triple 0 0 250000654704, triple 1 3 66666841253, triple 0 659 756431631, triple 227 13685 319047,
     triple 0 0 250000654705, primeOnly p1000002618829, triple 0 3 100000261881, triple 1 501 662692257,
     triple 0 0 250000654706, primeOnly p1000002618833, triple 0 1 166667103137, triple 3 9 18181865795,
     triple 0 0 250000654707, triple 1 1 111111402091, triple 0 15821 31599651, triple 5 5 20408216709,
     triple 0 0 250000654708, primeOnly p1000002618841, triple 0 77 6329130497, triple 1 55335 6023711,
     triple 0 0 250000654709, triple 3 29 6451629797, triple 0 1 166667103139, triple 4967 5307 37905,
     triple 0 0 250000654710, triple 1 11 25641092789, triple 0 3 100000261883, triple 41 41 540834297,
     triple 0 0 250000654711, triple 5 95 1472757905, triple 0 15 29411841729, triple 1 1 111111402093,
     triple 0 0 250000654712, triple 9 39 2217300705, triple 0 1 166667103141, triple 21 35 1175091207,
     triple 0 0 250000654713, triple 1 279 1186242725, triple 0 11 38461639185, triple 125 1739 4522707,
     triple 0 0 250000654714, triple 3 1665 119976317, triple 0 455 1094094767, triple 1 5 47619172325,
     triple 0 0 250000654715, primeOnly p1000002618869, triple 0 1 166667103143, triple 15 22271 2641029,
     triple 0 0 250000654716, triple 1 1 111111402095, triple 0 5 71428758489, triple 3 3 40000104753,
     triple 0 0 250000654717, triple 17 17 2770090355, triple 0 165 2994019815, triple 1 9 30303109661,
     triple 0 0 250000654718, trivial⟩

set_option maxRecDepth 4096 in
private theorem g83 : Found 83 :=
  endpoints 1000000557455 83 (by decide) (semi p5 p200000111491) (semi p2 p500000278769)
    ⟨triple 0 0 250000139362, triple 9 9 8264467415, triple 0 5 71428611245, triple 1 1 111111173049,
     triple 0 0 250000139363, triple 21 3669 11843715, triple 0 1 166666759575, primeOnly p1000000557463,
     triple 0 0 250000139364, triple 1 3 66666703829, triple 0 249 1992032981, primeOnly p1000000557467,
     triple 0 0 250000139365, triple 29 57 546747159, triple 0 3 100000055745, triple 1 21021 15855657,
     triple 0 0 250000139366, primeOnly p1000000557473, triple 0 1 166666759577, triple 3 3 40000022297,
     triple 0 0 250000139367, triple 1 1 111111173051, triple 0 11 38461559901, triple 5 9 12987020225,
     triple 0 0 250000139368, primeOnly p1000000557481, triple 0 45 10638303801, triple 1 189 1745201669,
     triple 0 0 250000139369, triple 3 15 11764712439, triple 0 1 166666759579, primeOnly p1000000557487,
     triple 0 0 250000139370, triple 1 237 1394700915, triple 0 3 100000055747, triple 11 17 4048585251,
     triple 0 0 250000139371, triple 5 128471 1111961, triple 0 22499 22221245, triple 1 1 111111173053,
     triple 0 0 250000139372, primeOnly p1000000557497, triple 0 1 166666759581, triple 2249 11391 38991,
     triple 0 0 250000139373, triple 1 9 30303047195, triple 0 15 29411781101, primeOnly p1000000557503,
     triple 0 0 250000139374, triple 3 27 6896555567, triple 0 95 5154642047, triple 1 5 47619074165,
     triple 0 0 250000139375, primeOnly p1000000557509, triple 0 1 166666759583, primeOnly p1000000557511,
     triple 0 0 250000139376, triple 1 1 111111173055, triple 0 5 71428611249, triple 3 35 5405408417,
     triple 0 0 250000139377, triple 11 41 1788909761, triple 0 2355 212134185, triple 1 15 19607854067,
     triple 0 0 250000139378, triple 5 105 1335114227, triple 0 1 166666759585, triple 9 4011 22653659,
     triple 0 0 250000139379, triple 1 3 66666703833, triple 0 125 3937010067, triple 191 5439 952277,
     triple 0 0 250000139380, triple 17 45 1119821451, triple 0 3 100000055751, triple 1 1 111111173057,
     triple 0 0 250000139381, triple 591 2775 607251, triple 0 1 166666759587, triple 3 5 28571444499,
     triple 0 0 250000139382, triple 1 501 662690891, trivial⟩

set_option maxRecDepth 4096 in
private theorem g84 : Found 84 :=
  endpoints 1000020123589 84 (by decide) (semi p461 p2169241049) (semi p947 p1055987459)
    ⟨triple 0 3 100002012357, triple 1 111 2949911867, triple 0 0 250005030896, triple 407 6131 398667,
     triple 0 1 166670020597, triple 3 153999 1298717, triple 0 0 250005030897, triple 1 9 30303640107,
     triple 0 59 8196886257, triple 5 5 20408573949, triple 0 0 250005030898, triple 15 431 135853839,
     triple 0 27 17241726267, triple 1 1 111113347065, triple 0 0 250005030899, triple 3 555 359073651,
     triple 0 1 166670020599, triple 21 51 820361051, triple 0 0 250005030900, triple 1 11 25641541629,
     triple 0 3 100002012359, primeOnly p1000020123611, triple 0 0 250005030901, triple 5 231 613133121,
     triple 0 24279 20592645, triple 1 3 66668008239, triple 0 0 250005030902, triple 101 13829 701967,
     triple 0 1 166670020601, triple 9 71 1245355071, triple 0 0 250005030903, triple 1 1 111113347067,
     triple 0 11 38462312445, triple 107 13911 659417, triple 0 0 250005030904, triple 3 3 40000804943,
     triple 0 2265 220560237, triple 1 5 47620005885, triple 0 0 250005030905, triple 45 65 317567519,
     triple 0 1 166670020603, triple 27 23079 1494017, triple 0 0 250005030906, triple 1 35 9009190301,
     triple 0 5 71430008829, triple 3 11 15384924977, triple 0 0 250005030907, primeOnly p1000020123637,
     triple 0 225 2202687495, triple 1 1 111113347069, triple 0 0 250005030908, triple 5 9 12987274331,
     triple 0 1 166670020605, triple 39 99 241492421, triple 0 0 250005030909, triple 1 3 66668008241,
     triple 0 29 16129356831, primeOnly p1000020123647, triple 0 0 250005030910, triple 1481 1787 376925,
     triple 0 3 100002012363, triple 1 165 1996048149, triple 0 0 250005030911, triple 17 21 2288375567,
     triple 0 1 166670020607, triple 3 5 28572003531, triple 0 0 250005030912, triple 1 1 111113347071,
     triple 0 4887 102272459, triple 59 567 28811549, triple 0 0 250005030913, triple 11 43539 1766715,
     triple 0 5 71430008831, triple 1 9 30303640109, triple 0 0 250005030914, triple 3 585 340722357,
     triple 0 1 166670020609, triple 95 441 23271975, triple 0 0 250005030915, triple 1 5 47620005887,
     triple 0 3 100002012365, primeOnly p1000020123671, triple 0 0 250005030916, trivial⟩

set_option maxRecDepth 4096 in
private theorem g85 : Found 85 :=
  endpoints 1000130757922 85 (by decide) (semi p2 p500065378961) (semi p137 p7300224511)
    ⟨triple 9 161 557797409, triple 0 0 250032689479, triple 3 3 40005230315, triple 0 125 3937522667,
     triple 1 5 47625274185, triple 0 0 250032689480, primeOnly p1000130757929, triple 0 1 166688459653,
     triple 21 171 251352287, triple 0 0 250032689481, triple 1 21995 15155561, triple 0 5 71437911279,
     triple 3 15 11766244209, triple 0 0 250032689482, triple 2901 9827 35049, triple 0 11 38466567611,
     triple 1 1 111125639769, triple 0 0 250032689483, triple 5 4449 32099711, triple 0 1 166688459655,
     triple 249 365 10857177, triple 0 0 250032689484, triple 1 3 66675383861, triple 0 381 1305653729,
     primeOnly p1000130757947, triple 0 0 250032689485, primeOnly p1000130757949, triple 0 3 100013075793,
     triple 1 11 25644378407, triple 0 0 250032689486, triple 149 23975 276237, triple 0 1 166688459657,
     triple 3 5 28575164511, triple 0 0 250032689487, triple 1 1 111125639771, triple 0 825 604673975,
     primeOnly p1000130757959, triple 0 0 250032689488, triple 39 57 413448017, triple 0 5 71437911281,
     triple 1 45 7093125941, triple 0 0 250032689489, triple 3 29 6452456501, triple 0 1 166688459659,
     triple 9 16125 5637809, triple 0 0 250032689490, triple 1 5 47625274187, triple 0 3 100013075795,
     primeOnly p1000130757971, triple 0 0 250032689491, primeOnly p1000130757973, triple 0 17 26319230471,
     triple 1 1 111125639773, triple 0 0 250032689492, triple 11 21 3344918921, triple 0 1 166688459661,
     triple 795 34517 36351, triple 0 0 250032689493, triple 1 189 1745428895, triple 0 65 7463662371,
     triple 5 87 1605346319, triple 0 0 250032689494, triple 3 155 1274051919, triple 0 15 29415610527,
     triple 1 95 3436875455, triple 0 0 250032689495, triple 9 209 430905107, triple 0 1 166688459663,
     triple 41 645 35948769, triple 0 0 250032689496, triple 1 1 111125639775, triple 0 617 807860061,
     triple 3 240041 833291, triple 0 0 250032689497, triple 5 237 597806787, triple 0 19181 26068151,
     triple 1 35 9010187007, triple 0 0 250032689498, triple 281 18909 186875, triple 0 1 166688459665,
     triple 11 15 4525478541, triple 0 0 250032689499, triple 1 3 66675383865, triple 0 2435 205197117,
     trivial⟩

set_option maxRecDepth 4096 in
private theorem g86 : Found 86 :=
  endpoints 1000009602599 86 (by decide) (semi p7 p142858514657) (semi p5 p200001920537)
    ⟨triple 0 0 250002400648, triple 1151 11045 78509, triple 0 21 21739339185, triple 1 1 111112178065,
     triple 0 0 250002400649, triple 3 11 15384763115, triple 0 1 166668267099, triple 15 147 394792577,
     triple 0 0 250002400650, triple 1 35 9009095517, triple 0 3 100000960259, primeOnly p1000009602611,
     triple 0 0 250002400651, triple 5 5 20408359235, triple 0 9 45454981935, triple 1 3 66667306839,
     triple 0 0 250002400652, primeOnly p1000009602617, triple 0 1 166668267101, triple 65 83001 179817,
     triple 0 0 250002400653, triple 1 1 111112178067, triple 0 699 713273609, triple 59 1121 14598039,
     triple 0 0 250002400654, triple 3 3 40000384103, triple 0 1107 450860955, triple 1 5 47619504885,
     triple 0 0 250002400655, triple 725 827 1659261, triple 0 1 166668267103, triple 11 17 4048621871,
     triple 0 0 250002400656, triple 1 39 8130159369, triple 0 5 71429257329, triple 3 20505 9752859,
     triple 0 0 250002400657, primeOnly p1000009602637, triple 0 69315 7213305, triple 1 1 111112178069,
     triple 0 0 250002400658, triple 5 15 8403442037, triple 0 1 166668267105, primeOnly p1000009602643,
     triple 0 0 250002400659, triple 1 3 66667306841, triple 0 35 13513643277, triple 9 459 197201655,
     triple 0 0 250002400660, triple 29 2349 13721127, triple 0 3 100000960263, triple 1 165 1996027149,
     triple 0 0 250002400661, triple 41 1325 17525271, triple 0 1 166668267107, triple 3 5 28571702931,
     triple 0 0 250002400662, triple 1 1 111112178071, triple 0 9 45454981937, triple 95 105 96349319,
     triple 0 0 250002400663, triple 69 10637 1323867, triple 0 5 71429257331, triple 1 27 11494363247,
     triple 0 0 250002400664, triple 3 191 1036279379, triple 0 1 166668267109, primeOnly p1000009602667,
     triple 0 0 250002400665, triple 1 5 47619504887, triple 0 3 100000960265, triple 21 447 96834471,
     triple 0 0 250002400666, primeOnly p1000009602673, triple 0 39 12195239055, triple 1 1 111112178073,
     triple 0 0 250002400667, primeOnly p1000009602677, triple 0 1 166668267111, triple 45 77 269326581,
     triple 0 0 250002400668, triple 1 160115 2081829, triple 0 101 4854415545, triple 5 11 10989116511,
     triple 0 0 250002400669, trivial⟩

set_option maxRecDepth 4096 in
private theorem g87 : Found 87 :=
  endpoints 1000045927331 87 (by decide) (semi p11 p90913266121) (semi p2 p500022963709)
    ⟨triple 0 0 250011481831, triple 29 41 750221999, triple 0 45 10638786459, triple 1 3 66669728487,
     triple 0 0 250011481832, triple 237 3801 1100259, triple 0 1 166674321221, triple 65 485 30648989,
     triple 0 0 250011481833, triple 1 1 111116214147, triple 0 5 71431851951, primeOnly p1000045927343,
     triple 0 0 250011481834, triple 3 38745 5161925, triple 0 51 9434395539, triple 1 209981 1587501,
     triple 0 0 250011481835, triple 5 9849 14502455, triple 0 1 166674321223, primeOnly p1000045927351,
     triple 0 0 250011481836, triple 1 9 30304422039, triple 0 269 1845103185, triple 3 221 896902175,
     triple 0 0 250011481837, triple 15 13031 4513635, triple 0 43571 11475521, triple 1 1 111116214149,
     triple 0 0 250011481838, triple 11 149 509447745, triple 0 1 166674321225, triple 5 17 7519142309,
     triple 0 0 250011481839, triple 1 3 66669728489, triple 0 87 5618235545, triple 27 71 472388249,
     triple 0 0 250011481840, primeOnly p1000045927369, triple 0 3 100004592735, triple 1 2687 123967511,
     triple 0 0 250011481841, primeOnly p1000045927373, triple 0 1 166674321227, triple 3 3 40001837093,
     triple 0 0 250011481842, triple 1 1 111116214151, triple 0 675 738586355, triple 81 14151 851319,
     triple 0 0 250011481843, triple 45 171 122991749, triple 0 17 26316998087, triple 1 101 3236394585,
     triple 0 0 250011481844, triple 3 455 437656859, triple 0 1 166674321229, triple 11 11 5917431521,
     triple 0 0 250011481845, triple 1 539 616171241, triple 0 3 100004592737, triple 5 5 20409100557,
     triple 0 0 250011481846, primeOnly p1000045927393, triple 0 12965 38561189, triple 1 1 111116214153,
     triple 0 0 250011481847, triple 9 69 1280468535, triple 0 1 166674321231, triple 21 51 820382219,
     triple 0 0 250011481848, triple 1 17 17544665391, triple 0 195 2538187631, triple 39 407 59636585,
     triple 0 0 250011481849, triple 3 5 28572740781, triple 0 65 7463029307, triple 1 57 5649976989,
     triple 0 0 250011481850, triple 225 629 6981755, triple 0 1 166674321233, triple 107 1085 8440415,
     triple 0 0 250011481851, triple 1 1 111116214155, triple 0 16899 29585405, triple 3 1541 129623579,
     triple 0 0 250011481852, primeOnly p1000045927417, trivial⟩

set_option maxRecDepth 4096 in
private theorem g88 : Found 88 :=
  endpoints 1000014909853 88 (by decide) (semi p653 p1531416401) (semi p3919 p255170939)
    ⟨triple 0 15 29412203229, triple 1 3 66667660655, triple 0 0 250003727462, primeOnly p1000014909857,
     triple 0 1 166669151641, triple 5 105 1335133389, triple 0 0 250003727463, triple 1 9 30303482115,
     triple 0 129 3816850799, triple 17 755 69527559, triple 0 0 250003727464, triple 3 171 1156086599,
     triple 0 5 71429636417, triple 1 1 111112767761, triple 0 0 250003727465, primeOnly p1000014909869,
     triple 0 1 166669151643, triple 15 25035 2349497, triple 0 0 250003727466, triple 1 5 47619757611,
     triple 0 267 1858763771, triple 3 3 40000596393, triple 0 0 250003727467, primeOnly p1000014909877,
     triple 0 39 12195303777, triple 1 86489 3854021, triple 0 0 250003727468, triple 11 455 168324339,
     triple 0 1 166669151645, triple 9 155 579047427, triple 0 0 250003727469, triple 1 1 111112767763,
     triple 0 71 6849417189, triple 5 87 1605160367, triple 0 0 250003727470, triple 35 35 730471079,
     triple 0 3 100001490987, triple 1 51 6289401947, triple 0 0 250003727471, triple 699 13521 105489,
     triple 0 1 166669151647, triple 3 27 6896654549, triple 0 0 250003727472, triple 1 249 1328041047,
     triple 0 21 21739454561, triple 77 102531 123455, triple 0 0 250003727473, triple 5 5 20408467547,
     triple 0 225 2202676011, triple 1 1 111112767765, triple 0 0 250003727474, triple 3 9 18182089269,
     triple 0 1 166669151649, triple 11 70727 1087589, triple 0 0 250003727475, triple 1 238937 1395075,
     triple 0 3 100001490989, triple 29 69 454345709, triple 0 0 250003727476, primeOnly p1000014909913,
     triple 0 70421 7100057, triple 1 3 66667660659, triple 0 0 250003727477, triple 95 237 43135697,
     triple 0 1 166669151651, triple 39 45 518949095, triple 0 0 250003727478, triple 1 1 111112767767,
     triple 0 5 71429636421, triple 125 18125 434385, triple 0 0 250003727479, triple 3 3 40000596395,
     triple 0 35 13513714997, triple 1 9 30303482117, triple 0 0 250003727480, triple 5 19481 7332507,
     triple 0 1 166669151653, triple 585 8705 195657, triple 0 0 250003727481, triple 1 11 25641407945,
     triple 0 245591 2035917, triple 3 107 1834889741, triple 0 0 250003727482, primeOnly p1000014909937,
     triple 0 9 45455223177, triple 1 1 111112767769, triple 0 0 250003727483, trivial⟩

set_option maxRecDepth 4096 in
private theorem g89 : Found 89 :=
  endpoints 1000010037814 89 (by decide) (semi p2 p500005018907) (semi p3 p333336679301)
    ⟨triple 3 70899 2820861, triple 0 0 250002509452, triple 5 88287 1618077, triple 0 9 45455001717,
     triple 1 11 25641283019, triple 0 0 250002509453, primeOnly p1000010037821, triple 0 1 166668339635,
     triple 279 519 6830621, triple 0 0 250002509454, triple 1 1 111112226423, triple 0 17 26316053625,
     triple 29 1169 27547725, triple 0 0 250002509455, triple 9 150297 604859, triple 0 3 100001003781,
     triple 1 5 47619525609, triple 0 0 250002509456, primeOnly p1000010037833, triple 0 1 166668339637,
     triple 3 85605 2336279, triple 0 0 250002509457, triple 1 27 11494368249, triple 0 5 71429288415,
     triple 171 6759 854961, triple 0 0 250002509458, triple 15 129 449039081, triple 0 281 1766802185,
     triple 1 1 111112226425, triple 0 0 250002509459, triple 3 5 28571715365, triple 0 1 166668339639,
     triple 81 6161 1954941, triple 0 0 250002509460, triple 1 87 3745355945, triple 0 3 100001003783,
     triple 9 65 1356865721, triple 0 0 250002509461, triple 107 165 54936549, triple 0 21 21739348647,
     triple 1 3 66667335855, triple 0 0 250002509462, triple 101 275 35049945, triple 0 1 166668339641,
     triple 5 155 909927239, triple 0 0 250002509463, triple 1 1 111112226427, triple 0 9 45455001719,
     triple 1431 3065 227531, triple 0 0 250002509464, triple 3 1067 187092615, triple 0 5 71429288417,
     triple 1 507 654885419, triple 0 0 250002509465, primeOnly p1000010037869, triple 0 1 166668339643,
     triple 11 11 5917219157, triple 0 0 250002509466, triple 1 5 47619525611, triple 0 485 1026704349,
     triple 3 3 40000401513, triple 0 0 250002509467, triple 21 35 1175099925, triple 0 381 1305496131,
     triple 1 1 111112226429, triple 0 0 250002509468, primeOnly p1000010037881, triple 0 1 166668339645,
     triple 17 819 64107315, triple 0 0 250002509469, triple 1 3 66667335857, triple 0 441 1128679499,
     triple 5 82889 1723449, triple 0 0 250002509470, triple 29 39 786789957, triple 0 3 100001003787,
     triple 1 69 4694882805, triple 0 0 250002509471, primeOnly p1000010037893, triple 0 1 166668339647,
     triple 3 9 18182000687, triple 0 0 250002509472, triple 1 1 111112226431, triple 0 95 5154690915,
     triple 41 45 494809517, triple 0 0 250002509473, triple 5 93129 1533951, triple 0 17 26316053627,
     trivial⟩

set_option maxRecDepth 4096 in
private theorem g90 : Found 90 :=
  endpoints 1000054415003 90 (by decide) (semi p7 p142864916429) (semi p571 p1751408783)
    ⟨triple 0 0 250013603749, triple 3 17 10526888577, triple 0 14945 33453347, triple 1 1 111117157221,
     triple 0 0 250013603750, triple 11 29 2481524601, triple 0 1 166675735833, triple 35 8931 3025689,
     triple 0 0 250013603751, triple 1 567 585854957, triple 0 123047 4063641, triple 3 15 11765346057,
     triple 0 0 250013603752, triple 5 41 3322439915, triple 0 39 12195785547, triple 1 9 30304679241,
     triple 0 0 250013603753, triple 69 5709 2466339, triple 0 1 166675735835, triple 107 111 81193017,
     triple 0 0 250013603754, triple 1 1 111117157223, triple 0 951 524687519, primeOnly p1000054415027,
     triple 0 0 250013603755, triple 27 57 584485337, triple 0 3 100005441501, triple 1 5 47621638809,
     triple 0 0 250013603756, triple 65 21345 699215, triple 0 1 166675735837, triple 3 11 15385452537,
     triple 0 0 250013603757, triple 1 3389 98304767, triple 0 5 71432458215, primeOnly p1000054415039,
     triple 0 0 250013603758, triple 9 9 8264912519, triple 0 81 6024424185, triple 1 1 111117157225,
     triple 0 0 250013603759, triple 3 5 28572983285, triple 0 1 166675735839, triple 651 2675 572085,
     triple 0 0 250013603760, triple 1 15 19608910097, triple 0 3 100005441503, triple 125 3879 2028971,
     triple 0 0 250013603761, triple 59 827 19776035, triple 0 875 570156449, triple 1 3 66670294335,
     triple 0 0 250013603762, triple 1149 2607 333021, triple 0 1 166675735841, triple 5 39 3484510155,
     triple 0 0 250013603763, triple 1 1 111117157227, triple 0 17 26317221447, triple 9 9375 9695427,
     triple 0 0 250013603764, triple 3 1625 122932317, triple 0 5 71432458217, triple 1 917 362732829,
     triple 0 0 250013603765, primeOnly p1000054415069, triple 0 1 166675735843, triple 29 149 213641189,
     triple 0 0 250013603766, triple 1 5 47621638811, triple 0 9 45457018865, triple 3 3 40002176601,
     triple 0 0 250013603767, triple 71 311 43767971, triple 0 4407 113410569, triple 1 1 111117157229,
     triple 0 0 250013603768, triple 17 1521 34559711, triple 0 1 166675735845, triple 15 461 127055571,
     triple 0 0 250013603769, triple 1 3 66670294337, triple 0 85227 5866865, triple 5 11 10989608955,
     triple 0 0 250013603770, triple 21 905 47938947, triple 0 3 100005441507, triple 1 238589 1397165,
     triple 0 0 250013603771, trivial⟩

set_option maxRecDepth 4096 in
private theorem g91 : Found 91 :=
  endpoints 1000012644542 91 (by decide) (semi p2 p500006322271) (semi p3 p333337548211)
    ⟨triple 1 9 30303413469, triple 0 0 250003161134, triple 3 81 2409669021, triple 0 1 166668774089,
     triple 5 2739 52119279, triple 0 0 250003161135, triple 1 1 111112516059, triple 0 3 100001264453,
     primeOnly p1000012644551, triple 0 0 250003161136, triple 11 15 4524944091, triple 0 5 71429474609,
     triple 1 3 66667509635, triple 0 0 250003161137, triple 807 4209 293541, triple 0 1 166668774091,
     triple 21 21 1890383069, triple 0 0 250003161138, triple 1 5 47619649739, triple 0 105 4672956281,
     triple 57 1991 8504447, triple 0 0 250003161139, triple 3 9 18182048081, triple 0 11 38462024789,
     triple 1 1 111112516061, triple 0 0 250003161140, triple 17 17 2770118127, triple 0 1 166668774093,
     triple 59 5099 3213809, triple 0 0 250003161141, triple 1 111 2949889805, triple 0 77 6329193951,
     triple 3 3 40000505781, triple 0 0 250003161142, primeOnly p1000012644577, triple 0 179 2762465867,
     triple 1 11 25641349859, triple 0 0 250003161143, triple 101 23337 415991, triple 0 1 166668774095,
     primeOnly p1000012644583, triple 0 0 250003161144, triple 1 1 111112516063, triple 0 29 16129236201,
     triple 9 15 5347661199, triple 0 0 250003161145, triple 5 27 4926170661, triple 0 3 100001264457,
     triple 1 147 2237164751, triple 0 0 250003161146, triple 99 54191 182699, triple 0 1 166668774097,
     triple 3 30755 6502665, triple 0 0 250003161147, triple 1 44681 7460051, triple 0 9 45455120207,
     triple 2079 8781 54711, triple 0 0 250003161148, triple 35 177 150990885, triple 0 41 11628054005,
     triple 1 1 111112516065, triple 0 0 250003161149, triple 3 11 15384809915, triple 0 1 166668774099,
     triple 17 1509 34832721, triple 0 0 250003161150, triple 1 9 30303413471, triple 0 3 100001264459,
     primeOnly p1000012644611, triple 0 0 250003161151, triple 45 1107 19185629, triple 0 6359 78604985,
     triple 1 3 66667509639, triple 0 0 250003161152, triple 5 29 4608353199, triple 0 1 166668774101,
     triple 407 1911 1278105, triple 0 0 250003161153, triple 1 1 111112516067, triple 0 57 8474683427,
     triple 71 63077 217167, triple 0 0 250003161154, triple 3 3 40000505783, triple 0 17 26316122225,
     triple 1 291 1137670811, triple 0 0 250003161155, primeOnly p1000012644629, triple 0 1 166668774103,
     triple 5 5 20408421317, triple 0 0 250003161156, trivial⟩

set_option maxRecDepth 4096 in
private theorem g92 : Found 92 :=
  endpoints 1000029742559 92 (by decide) (semi p9931 p100697789) (semi p1367 p731550653)
    ⟨triple 0 0 250007435638, triple 3249 4175 73641, triple 0 179 2762513099, triple 1 41 7752168545,
     triple 0 0 250007435639, triple 3 5 28572278357, triple 0 1 166671623759, primeOnly p1000029742567,
     triple 0 0 250007435640, triple 1 1 111114415839, triple 0 3 100002974255, triple 39 39 594901689,
     triple 0 0 250007435641, primeOnly p1000029742573, triple 0 17 26316572171, triple 1 3 66668649503,
     triple 0 0 250007435642, triple 51 149 124956857, triple 0 1 166671623761, triple 5 2669 53486105,
     triple 0 0 250007435643, triple 1 101 3236342207, triple 0 11 38462682405, triple 27 209 163430255,
     triple 0 0 250007435644, triple 3 161 1227030357, triple 0 5 71430695897, triple 1 1 111114415841,
     triple 0 0 250007435645, primeOnly p1000029742589, triple 0 1 166671623763, triple 9 1781 50988105,
     triple 0 0 250007435646, triple 1 5 47620463931, triple 0 174455 2866119, triple 3 11 15385072961,
     triple 0 0 250007435647, triple 35 86571 312195, triple 0 21 21739777011, triple 1 129 2544604941,
     triple 0 0 250007435648, triple 191 2997 1727741, triple 0 1 166671623765, triple 111 501 17594075,
     triple 0 0 250007435649, triple 1 1 111114415843, triple 0 41 11628252819, triple 5 965 147736701,
     triple 0 0 250007435650, triple 15 309 189148805, triple 0 3 100002974259, triple 1 3927 84841751,
     triple 0 0 250007435651, triple 9 1931 47031449, triple 0 1 166671623767, triple 3 155 1273923237,
     triple 0 0 250007435652, triple 1 111251 2996261, triple 0 65 7462908525, primeOnly p1000029742619,
     triple 0 0 250007435653, triple 5 11 10989337829, triple 0 1665 299948931, triple 1 1 111114415845,
     triple 0 0 250007435654, triple 3 3 40001189703, triple 0 1 166671623769, triple 59 87 184201461,
     triple 0 0 250007435655, triple 1 13161 25324259, triple 0 3 100002974261, triple 17 116979 449927,
     triple 0 0 250007435656, triple 545 5207 350969, triple 0 11 38462682407, triple 1 3 66668649507,
     triple 0 0 250007435657, primeOnly p1000029742637, triple 0 1 166671623771, triple 147 18491 362925,
     triple 0 0 250007435658, triple 1 1 111114415847, triple 0 5 71430695901, triple 15 76947 764469,
     triple 0 0 250007435659, triple 3 57 3389931329, triple 0 9 45455897391, triple 1 11 25641788271,
     triple 0 0 250007435660, triple 5 41 3322357947, triple 0 1 166671623773, trivial⟩

set_option maxRecDepth 4096 in
private theorem g93 : Found 93 :=
  endpoints 1000057226638 93 (by decide) (semi p2 p500028613319) (semi p197 p5076432623)
    ⟨triple 489 1437 1415409, triple 0 0 250014306658, triple 9 35 2457143061, triple 0 3327 150203847,
     triple 1 1 111117469625, triple 0 0 250014306659, triple 3 15 11765379135, triple 0 1 166676204439,
     triple 29 105 301494489, triple 0 0 250014306660, triple 1 11 25642492989, triple 0 3 100005722663,
     triple 5 45 3039687617, triple 0 0 250014306661, triple 1751 2067 275727, triple 0 33737 14820491,
     triple 1 3 66670481775, triple 0 0 250014306662, primeOnly p1000057226657, triple 0 1 166676204441,
     primeOnly p1000057226659, triple 0 0 250014306663, triple 1 1 111117469627, triple 0 11 38463739485,
     triple 9 17 4784962805, triple 0 0 250014306664, triple 3 5 28573063617, triple 0 27 17242365975,
     triple 1 81 4016294081, triple 0 0 250014306665, primeOnly p1000057226669, triple 0 1 166676204443,
     triple 885 9437 119445, triple 0 0 250014306666, triple 1 137 2398218767, triple 0 9 45457146665,
     triple 3 3 40002289065, triple 0 0 250014306667, triple 281 23885 147935, triple 0 21 21740374491,
     triple 1 1 111117469629, triple 0 0 250014306668, triple 51 965 19512929, triple 0 1 166676204445,
     primeOnly p1000057226683, triple 0 0 250014306669, triple 1 3 66670481777, triple 0 5 71432659047,
     primeOnly p1000057226687, triple 0 0 250014306670, triple 101 111 85922949, triple 0 3 100005722667,
     triple 1 149 2207631845, triple 0 0 250014306671, triple 5 5 20409331155, triple 0 1 166676204447,
     triple 3 27 6896946389, triple 0 0 250014306672, triple 1 1 111117469631, triple 0 45 10638906665,
     triple 177 269 20615909, triple 0 0 250014306673, triple 11 17 4048814681, triple 0 163481 3058595,
     triple 1 171 1926892535, triple 0 0 250014306674, triple 3 1359 146959179, triple 0 1 166676204449,
     triple 5 9 12987756189, triple 0 0 250014306675, triple 1 29 10753303511, triple 0 3 100005722669,
     primeOnly p1000057226711, triple 0 0 250014306676, triple 15 459 127607147, triple 0 5 71432659049,
     triple 1 1 111117469633, triple 0 0 250014306677, triple 87 27881 402989, triple 0 1 166676204451,
     primeOnly p1000057226719, triple 0 0 250014306678, triple 1 5 47621772699, triple 0 995 501533211,
     triple 77 63599 199035, triple 0 0 250014306679, triple 3 3 40002289067, triple 0 59 8197190381,
     triple 1 11 25642492991, triple 0 0 250014306680, triple 9 737 123023399, triple 0 1 166676204453,
     trivial⟩

set_option maxRecDepth 4096 in
private theorem g94 : Found 94 :=
  endpoints 1000139889019 94 (by decide) (semi p4789 p208841071) (semi p197 p5076852229)
    ⟨triple 0 0 250034972253, triple 1 5 47625708999, triple 0 1569 318313139, triple 9 21 3953122089,
     triple 0 0 250034972254, triple 3 3 40005595559, triple 0 15 29415879087, triple 1 87 3745842279,
     triple 0 0 250034972255, triple 45 33299 639005, triple 0 1 166689981503, triple 2085 8711 54999,
     triple 0 0 250034972256, triple 1 1 111126654335, triple 0 9 45460904045, triple 3 5 28575425399,
     triple 0 0 250034972257, triple 57 165 101506127, triple 0 13005 38446215, triple 1 99 3300791711,
     triple 0 0 250034972258, triple 41 395 58587069, triple 0 1 166689981505, triple 15 255 228917345,
     triple 0 0 250034972259, triple 1 3 66675992601, triple 0 21 21742171499, triple 11 279 273785897,
     triple 0 0 250034972260, triple 5 27 4926797481, triple 0 3 100013988903, triple 1 1 111126654337,
     triple 0 0 250034972261, primeOnly p1000139889053, triple 0 1 166689981507, triple 3 567 351543017,
     triple 0 0 250034972262, triple 1 135 2433430385, triple 0 14079 35513807, primeOnly p1000139889059,
     triple 0 0 250034972263, primeOnly p1000139889061, triple 0 61869 8082459, triple 1 5 47625709001,
     triple 0 0 250034972264, triple 3 225 881180517, triple 0 1 166689981509, triple 9 66971 1357587,
     triple 0 0 250034972265, triple 1 1 111126654339, triple 0 3 100013988905, triple 39 417 58218747,
     triple 0 0 250034972266, triple 11 1491 51529695, triple 0 149 3311721485, triple 1 3 66675992603,
     triple 0 0 250034972267, triple 5 15 8404536881, triple 0 1 166689981511, primeOnly p1000139889079,
     triple 0 0 250034972268, triple 1 35 9010269269, triple 0 95 5155360251, primeOnly p1000139889083,
     triple 0 0 250034972269, triple 3 51 3774112787, triple 0 11 38466918809, triple 1 1 111126654341,
     triple 0 0 250034972270, triple 9 17 4785358319, triple 0 1 166689981513, triple 5 315 450716487,
     triple 0 0 250034972271, triple 1 345 960749171, triple 0 15 29415879089, triple 3 857 232861439,
     triple 0 0 250034972272, triple 681 1485 984755, triple 0 5 71438563505, triple 1 11 25644612539,
     triple 0 0 250034972273, triple 147 2391 2804991, triple 0 1 166689981515, primeOnly p1000139889103,
     triple 0 0 250034972274, triple 1 1 111126654343, triple 0 81 6024939089, triple 27 59 565370201,
     triple 0 0 250034972275, primeOnly p1000139889109, triple 0 3 100013988909, triple 1 9 30307269365,
     triple 0 0 250034972276, trivial⟩

set_option maxRecDepth 4096 in
private theorem g95 : Found 95 :=
  endpoints 1000092759986 95 (by decide) (semi p2 p500046379993) (semi p313 p3195184537)
    ⟨triple 1 11147 29900819, triple 0 0 250023189995, triple 27 177 192658977, triple 0 1 166682126663,
     triple 11 11 5917708637, triple 0 0 250023189996, triple 1 1 111121417775, triple 0 15 29414492939,
     triple 3 5 28574078855, triple 0 0 250023189997, primeOnly p1000092759997, triple 0 35 13514767025,
     triple 1 21 14494097969, triple 0 0 250023189998, triple 51 15599 1209515, triple 0 1 166682126665,
     primeOnly p1000092760003, triple 0 0 250023189999, triple 1 3 66672850665, triple 0 71 6849950409,
     triple 9 17 4785132821, triple 0 0 250023190000, triple 5 41 3322567307, triple 0 3 100009275999,
     triple 1 1 111121417777, triple 0 0 250023190001, primeOnly p1000092760013, triple 0 1 166682126667,
     triple 3 99 1980381701, triple 0 0 250023190002, triple 1 11 25643404101, triple 0 9 45458761817,
     triple 59 6471 2532821, triple 0 0 250023190003, primeOnly p1000092760021, triple 0 21 21741146955,
     triple 1 5 47623464761, triple 0 0 250023190004, triple 3 3 40003710399, triple 0 1 166682126669,
     triple 569 10845 161469, triple 0 0 250023190005, triple 1 1 111121417779, triple 0 3 100009276001,
     triple 221 23537 190521, triple 0 0 250023190006, primeOnly p1000092760033, triple 0 125 3937373069,
     triple 1 3 66672850667, triple 0 0 250023190007, triple 5 118547 1205157, triple 0 1 166682126671,
     primeOnly p1000092760039, triple 0 0 250023190008, triple 1 101 3236546147, triple 0 37445 13353441,
     triple 11 52151 1475085, triple 0 0 250023190009, triple 3 15 11765797175, triple 0 81 6024655179,
     triple 1 1 111121417781, triple 0 0 250023190010, triple 347 14367 199427, triple 0 1 166682126673,
     triple 5 9 12988217661, triple 0 0 250023190011, triple 1 181407 1837637, triple 0 51 9434837357,
     triple 3 101397 1972587, triple 0 0 250023190012, triple 249 659 6027885, triple 0 5 71435197145,
     triple 1 189 1745362581, triple 0 0 250023190013, triple 45 2589 8212491, triple 0 1 166682126675,
     triple 39 105 227967347, triple 0 0 250023190014, triple 1 1 111121417783, triple 0 737 676652745,
     triple 315 12107 260537, triple 0 0 250023190015, triple 11 15147 5078235, triple 0 3 100009276005,
     triple 1 65 4975585869, triple 0 0 250023190016, triple 9 57 1540974975, triple 0 1 166682126677,
     triple 3 3 40003710401, triple 0 0 250023190017, triple 1 137 2398303979, triple 0 43575 11475005,
     triple 5 15 8404140839, triple 0 0 250023190018, trivial⟩

set_option maxRecDepth 4096 in
private theorem g96 : Found 96 :=
  endpoints 10000647238 96 (by decide) (semi p2 p5000323619) (semi p2 p5000323667)
    ⟨triple 9 15 53479395, triple 0 0 2500161808, triple 11 21377 35981, triple 0 309 16078209,
     triple 1 1 1111183025, triple 0 0 2500161809, triple 3 17 105269969, triple 0 1 1666774539,
     triple 87 489 228851, triple 0 0 2500161810, triple 1 23061 144539, triple 0 3 1000064723,
     triple 5 105 13351997, triple 0 0 2500161811, primeOnly p10000647253, triple 0 11 384640277,
     triple 1 3 666709815, triple 0 0 2500161812, triple 59 561 291197, triple 0 1 1666774541,
     primeOnly p10000647259, triple 0 0 2500161813, triple 1 1 1111183027, triple 0 147 33559217,
     triple 45 2457 86529, triple 0 0 2500161814, triple 3 5 285732777, triple 0 39 121959111,
     triple 1 11 256426851, triple 0 0 2500161815, primeOnly p10000647269, triple 0 1 1666774543,
     primeOnly p10000647271, triple 0 0 2500161816, triple 1 15 196091121, triple 0 27 172424951,
     triple 3 3 400025889, triple 0 0 2500161817, triple 69 965 145659, triple 0 1565 3191015,
     triple 1 1 1111183029, triple 0 0 2500161818, primeOnly p10000647281, triple 0 1 1666774545,
     triple 9 17 47849985, triple 0 0 2500161819, triple 1 3 666709817, triple 0 5 714331947,
     primeOnly p10000647287, triple 0 0 2500161820, triple 101 129 741171, triple 0 3 1000064727,
     triple 1 197 16751501, triple 0 0 2500161821, triple 5 11 109897221, triple 0 1 1666774547,
     triple 3 179 11050437, triple 0 0 2500161822, triple 1 1 1111183031, triple 0 429 11601677,
     triple 41 2085 111437, triple 0 0 2500161823, primeOnly p10000647301, triple 0 17 263174927,
     triple 1 27 114949967, triple 0 0 2500161824, triple 3 9 181829949, triple 0 1 1666774549,
     triple 5 5 204094841, triple 0 0 2500161825, triple 1 10769 309491, triple 0 3 1000064729,
     primeOnly p10000647311, triple 0 0 2500161826, primeOnly p10000647313, triple 0 5 714331949,
     triple 1 1 1111183033, triple 0 0 2500161827, triple 137 605 118527, triple 0 1 1666774551,
     triple 11 21 33446979, triple 0 0 2500161828, triple 1 5 476221299, triple 0 107 45874527,
     triple 57 8835 19179, triple 0 0 2500161829, triple 3 3 400025891, triple 0 6267 797625,
     triple 1 9 303049917, triple 0 0 2500161830, triple 95 95 1062879, triple 0 1 1666774553,
     triple 65 651 228579, triple 0 0 2500161831, triple 1 1 1111183035, trivial⟩

set_option maxRecDepth 4096 in
private theorem g97 : Found 97 :=
  endpoints 1000085121577 97 (by decide) (semi p158113 p6325129) (semi p2 p500042560837)
    ⟨triple 0 71 6849898091, triple 1 57 5650198425, triple 0 0 250021280393, triple 5 11 10989946389,
     triple 0 1 166680853595, primeOnly p1000085121583, triple 0 0 250021280394, triple 1 1 111120569063,
     triple 0 485 1026781437, triple 99 189 51842055, triple 0 0 250021280395, triple 17 6597 7976367,
     triple 0 3 100008512157, triple 1 4811 69262767, triple 0 0 250021280396, primeOnly p1000085121593,
     triple 0 1 166680853597, triple 3 5 28573860615, triple 0 0 250021280397, triple 1 1787 186339689,
     triple 0 69 7042852967, triple 39 59 399874097, triple 0 0 250021280398, triple 387 31325 82065,
     triple 0 5 71434651541, triple 1 1 111120569065, triple 0 0 250021280399, triple 3 15 11765707311,
     triple 0 1 166680853599, triple 9 11 6993602247, triple 0 0 250021280400, triple 1 5 47623101027,
     triple 0 3 100008512159, primeOnly p1000085121611, triple 0 0 250021280401, triple 755 11159 118367,
     triple 0 917 544115951, triple 1 3 66672341439, triple 0 0 250021280402, triple 819 825 1472949,
     triple 0 1 166680853601, triple 125 1227 6407391, triple 0 0 250021280403, triple 1 1 111120569067,
     triple 0 15 29414268281, triple 5 77 1808472189, triple 0 0 250021280404, triple 3 3 40003404863,
     triple 0 7865 63562037, triple 1 17 17545353009, triple 0 0 250021280405, triple 9 311 290469101,
     triple 0 1 166680853603, triple 87 107 103090929, triple 0 0 250021280406, triple 1 11 25643208245,
     triple 0 212367 2354591, triple 3 191 1036357637, triple 0 0 250021280407, triple 5 183875 776981,
     triple 0 57 8475297639, triple 1 1 111120569069, triple 0 0 250021280408, triple 51 19181 983657,
     triple 0 1 166680853605, triple 111 209 41944599, triple 0 0 250021280409, triple 1 3 66672341441,
     triple 0 11 38464812369, primeOnly p1000085121647, triple 0 0 250021280410, primeOnly p1000085121649,
     triple 0 3 100008512163, triple 1 5 47623101029, triple 0 0 250021280411, triple 21 437 99047747,
     triple 0 1 166680853607, triple 3 741 269201915, triple 0 0 250021280412, triple 1 1 111120569071,
     triple 0 5 71434651545, triple 11 8625 8917307, triple 0 0 250021280413, triple 41 16877 1377911,
     triple 0 9 45458414619, triple 1 135 2433297131, triple 0 0 250021280414, triple 3 5 28573860617,
     triple 0 1 166680853609, triple 567 2079 844601, triple 0 0 250021280415, triple 1 65 4975547867,
     triple 0 3 100008512165, primeOnly p1000085121671, triple 0 0 250021280416, triple 9 15 5348048777,
     trivial⟩

set_option maxRecDepth 4096 in
private theorem g98 : Found 98 :=
  endpoints 1000022670617 98 (by decide) (semi p313 p3194960609) (semi p5 p200004534143)
    ⟨triple 0 1 166670445101, triple 5 5 20408625929, triple 0 0 250005667653, triple 1 1 111113630067,
     triple 0 17 26316386067, primeOnly p1000022670623, triple 0 0 250005667654, triple 3 3 40000906823,
     triple 0 5 71430190757, triple 1 21 14493082181, triple 0 0 250005667655, triple 855 2709 430425,
     triple 0 1 166670445103, primeOnly p1000022670631, triple 0 0 250005667656, triple 1 5 47620127171,
     triple 0 11 38462410407, triple 3 4601 43450907, triple 0 0 250005667657, triple 29 29 1040606315,
     triple 0 670047 746229, triple 1 1 111113630069, triple 0 0 250005667658, triple 17 7715 6820365,
     triple 0 1 166670445105, triple 15 27 2028443549, triple 0 0 250005667659, triple 1 3 66668178041,
     triple 0 34547 14472525, triple 5 9 12987307409, triple 0 0 250005667660, triple 197 17357 289487,
     triple 0 3 100002267063, triple 1 671 495305927, triple 0 0 250005667661, triple 45 59 348804557,
     triple 0 1 166670445107, triple 3 455 437646681, triple 0 0 250005667662, triple 1 1 111113630071,
     triple 0 9 45455575937, primeOnly p1000022670659, triple 0 0 250005667663, triple 5 99 1414459221,
     triple 0 71 6849470345, triple 1 3405 97840001, triple 0 0 250005667664, triple 3 429 464047641,
     triple 0 1 166670445109, triple 161 3819 1605627, triple 0 0 250005667665, triple 1 9 30303717291,
     triple 0 3 100002267065, primeOnly p1000022670671, triple 0 0 250005667666, triple 11 21 3344557425,
     triple 0 1479 337617375, triple 1 1 111113630073, triple 0 0 250005667667, triple 15 126711 464235,
     triple 0 1 166670445111, triple 17 281 185981525, triple 0 0 250005667668, triple 1 51 6289450757,
     triple 0 5 71430190761, primeOnly p1000022670683, triple 0 0 250005667669, triple 3 221 896881317,
     triple 0 11 38462410409, triple 1 87 3745403259, triple 0 0 250005667670, triple 5 5279 27051765,
     triple 0 1 166670445113, triple 9 9 8264650169, triple 0 0 250005667671, triple 1 1 111113630075,
     triple 0 15 29412431489, triple 3 129 1526752167, triple 0 0 250005667672, triple 41 771 30085821,
     triple 0 17 26316386069, triple 1 11 25641606939, triple 0 0 250005667673, triple 27 65 514679705,
     triple 0 1 166670445115, triple 5 1151 123903191, triple 0 0 250005667674, triple 1 3 66668178045,
     triple 0 5075 98485587, triple 155 209 30187539, triple 0 0 250005667675, primeOnly p1000022670709,
     triple 0 3 100002267069, triple 1 1 111113630077, triple 0 0 250005667676, triple 9 35 2457058157,
     triple 0 1 166670445117, trivial⟩

set_option maxRecDepth 4096 in
private theorem g99 : Found 99 :=
  endpoints 19000149829114 99 (by decide) (semi p2 p9500074914557) (semi p7 p2714307118459)
    ⟨triple 3 5 542861423687, triple 0 0 4750037457277, triple 15 17 58823993277, triple 0 3669 2587871127,
     triple 1 1 2111127758789, triple 0 0 4750037457278, primeOnly p19000149829121, triple 0 1 3166691638185,
     primeOnly p19000149829123, triple 0 0 4750037457279, triple 1 3 1266676655273, triple 0 3185 2980883247,
     primeOnly p19000149829127, triple 0 0 4750037457280, triple 5 2081 1303075907, triple 0 3 1900014982911,
     triple 1 4241 1492666337, triple 0 0 4750037457281, triple 9 1487 1160031125, triple 0 1 3166691638187,
     triple 3 27 131035516061, triple 0 0 4750037457282, triple 1 1 2111127758791, triple 0 57 161018218889,
     primeOnly p19000149829139, triple 0 0 4750037457283, triple 11 45 31096808229, triple 0 155 60510031301,
     triple 1 5 904769039481, triple 0 0 4750037457284, triple 3 41 88372789901, triple 0 1 3166691638189,
     primeOnly p19000149829147, triple 0 0 4750037457285, triple 1 87 71161609845, triple 0 3 1900014982913,
     triple 15 431 2581191389, triple 0 0 4750037457286, primeOnly p19000149829153, triple 0 11 730774993427,
     triple 1 1 2111127758793, triple 0 0 4750037457287, triple 5 1635 1658098421, triple 0 1 3166691638191,
     triple 21 51 15586669259, triple 0 0 4750037457288, triple 1 71 86758675017, triple 0 441 21444864365,
     triple 129 225 638939697, triple 0 0 4750037457289, triple 3 107 34862660235, triple 0 9 863643174051,
     triple 1 11 487183328951, triple 0 0 4750037457290, primeOnly p19000149829169, triple 0 1 3166691638193,
     triple 5 5 387758159777, triple 0 0 4750037457291, triple 1 1 2111127758795, triple 0 17 500003942871,
     triple 3 3 760005993165, triple 0 0 4750037457292, triple 9 281 6103485327, triple 0 5 1357153559225,
     triple 1 379007 16710375, triple 0 0 4750037457293, primeOnly p19000149829181, triple 0 1 3166691638195,
     triple 69 28629 9346781, triple 0 0 4750037457294, triple 1 3 1266676655277, triple 0 29 306454029501,
     triple 35 110259 4657289, triple 0 0 4750037457295, triple 25587 26685 27821, triple 0 3 1900014982917,
     triple 1 1 2111127758797, triple 0 0 4750037457296, triple 11 17 76923683517, triple 0 1 3166691638197,
     triple 3 329 11480453067, triple 0 0 4750037457297, triple 1 39 154472762837, triple 0 330051 28783481,
     triple 5 9 246755192585, triple 0 0 4750037457298, triple 629 795 37780641, triple 0 15 558827936151,
     triple 1 65 94528108601, triple 0 0 4750037457299, triple 3 21 165218694165, triple 0 1 3166691638199,
     primeOnly p19000149829207, triple 0 0 4750037457300, triple 1 1 2111127758799, triple 0 3 1900014982919,
     primeOnly p19000149829211, triple 0 0 4750037457301, trivial⟩

set_option maxRecDepth 4096 in
private theorem g100 : Found 100 :=
  endpoints 5100063527689 100 (by decide) (semi p13 p392312579053) (semi p14759 p345556171)
    ⟨triple 0 3 510006352767, triple 1 1 566673725297, triple 0 0 1275015881921, triple 41 71 1624741485,
     triple 0 1 850010587947, triple 3 254871 4002041, triple 0 0 1275015881922, triple 1 45 36170663315,
     triple 0 249 10159489097, triple 5 345 2099655629, triple 0 0 1275015881923, triple 569 2307 3868257,
     triple 0 9 231821069439, triple 1 29 54839392769, triple 0 0 1275015881924, triple 3 17 53684879237,
     triple 0 1 850010587949, triple 21 66975 3310715, triple 0 0 1275015881925, triple 1 1 566673725299,
     triple 0 3 510006352769, triple 35 107579 1281261, triple 0 0 1275015881926, triple 5 5 104082929135,
     triple 0 419789 6074525, triple 1 3 340004235179, triple 0 0 1275015881927, triple 6447 12225 64677,
     triple 0 1 850010587951, triple 39 281 439546971, triple 0 0 1275015881928, triple 1 4907 346307021,
     triple 0 179 14088573279, triple 209 641 37590849, triple 0 0 1275015881929, triple 3 3 204002541107,
     triple 0 361521 7053579, triple 1 1 566673725301, triple 0 0 1275015881930, triple 419 995 12150615,
     triple 0 1 850010587953, primeOnly p5100063527731, triple 0 0 1275015881931, triple 1 27 58621419857,
     triple 0 5 364290251979, triple 3 9 92728427775, triple 0 0 1275015881932, triple 161 437 71272739,
     triple 0 4077 625161009, triple 1 31847 53377535, triple 0 0 1275015881933, triple 5 11 56044654149,
     triple 0 1 850010587955, triple 17 51 5064611247, triple 0 0 1275015881934, triple 1 1 566673725303,
     triple 0 9 231821069441, triple 749 1397 4854201, triple 0 0 1275015881935, primeOnly p5100063527749,
     triple 0 3 510006352773, triple 1 11465 148253349, triple 0 0 1275015881936, triple 21 195 1125593361,
     triple 0 1 850010587957, triple 3 5 145716100791, triple 0 0 1275015881937, triple 1 9 154547379627,
     triple 0 876789 2908367, triple 15 291 1023903537, triple 0 0 1275015881938, triple 95 9585 5484297,
     triple 0 5 364290251981, triple 1 1 566673725305, triple 0 0 1275015881939, triple 3 29 32903635661,
     triple 0 1 850010587959, triple 11 305 1277891135, triple 0 0 1275015881940, triple 1 5 242860167987,
     triple 0 3 510006352775, triple 1091 19487 239421, triple 0 0 1275015881941, primeOnly p5100063527773,
     triple 0 19029 133993575, triple 1 3 340004235183, triple 0 0 1275015881942, primeOnly p5100063527777,
     triple 0 1 850010587961, triple 9 41 10782375321, triple 0 0 1275015881943, triple 1 1 566673725307,
     triple 0 227451 11211245, triple 5 69 10261697237, triple 0 0 1275015881944, triple 3 35 27567910959,
     triple 0 567 4481602395, triple 1 65 25373450385, triple 0 0 1275015881945, trivial⟩

end SemiGap

set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a123375_R1.H1 := by
  intro n hi lo
  interval_cases n
  · exact SemiGap.g1
  · exact SemiGap.g2
  · exact SemiGap.g3
  · exact SemiGap.g4
  · exact SemiGap.g5
  · exact SemiGap.g6
  · exact SemiGap.g7
  · exact SemiGap.g8
  · exact SemiGap.g9
  · exact SemiGap.g10
  · exact SemiGap.g11
  · exact SemiGap.g12
  · exact SemiGap.g13
  · exact SemiGap.g14
  · exact SemiGap.g15
  · exact SemiGap.g16
  · exact SemiGap.g17
  · exact SemiGap.g18
  · exact SemiGap.g19
  · exact SemiGap.g20
  · exact SemiGap.g21
  · exact SemiGap.g22
  · exact SemiGap.g23
  · exact SemiGap.g24
  · exact SemiGap.g25
  · exact SemiGap.g26
  · exact SemiGap.g27
  · exact SemiGap.g28
  · exact SemiGap.g29
  · exact SemiGap.g30
  · exact SemiGap.g31
  · exact SemiGap.g32
  · exact SemiGap.g33
  · exact SemiGap.g34
  · exact SemiGap.g35
  · exact SemiGap.g36
  · exact SemiGap.g37
  · exact SemiGap.g38
  · exact SemiGap.g39
  · exact SemiGap.g40
  · exact SemiGap.g41
  · exact SemiGap.g42
  · exact SemiGap.g43
  · exact SemiGap.g44
  · exact SemiGap.g45
  · exact SemiGap.g46
  · exact SemiGap.g47
  · exact SemiGap.g48
  · exact SemiGap.g49
  · exact SemiGap.g50
  · exact SemiGap.g51
  · exact SemiGap.g52
  · exact SemiGap.g53
  · exact SemiGap.g54
  · exact SemiGap.g55
  · exact SemiGap.g56
  · exact SemiGap.g57
  · exact SemiGap.g58
  · exact SemiGap.g59
  · exact SemiGap.g60
  · exact SemiGap.g61
  · exact SemiGap.g62
  · exact SemiGap.g63
  · exact SemiGap.g64
  · exact SemiGap.g65
  · exact SemiGap.g66
  · exact SemiGap.g67
  · exact SemiGap.g68
  · exact SemiGap.g69
  · exact SemiGap.g70
  · exact SemiGap.g71
  · exact SemiGap.g72
  · exact SemiGap.g73
  · exact SemiGap.g74
  · exact SemiGap.g75
  · exact SemiGap.g76
  · exact SemiGap.g77
  · exact SemiGap.g78
  · exact SemiGap.g79
  · exact SemiGap.g80
  · exact SemiGap.g81
  · exact SemiGap.g82
  · exact SemiGap.g83
  · exact SemiGap.g84
  · exact SemiGap.g85
  · exact SemiGap.g86
  · exact SemiGap.g87
  · exact SemiGap.g88
  · exact SemiGap.g89
  · exact SemiGap.g90
  · exact SemiGap.g91
  · exact SemiGap.g92
  · exact SemiGap.g93
  · exact SemiGap.g94
  · exact SemiGap.g95
  · exact SemiGap.g96
  · exact SemiGap.g97
  · exact SemiGap.g98
  · exact SemiGap.g99
  · exact SemiGap.g100
