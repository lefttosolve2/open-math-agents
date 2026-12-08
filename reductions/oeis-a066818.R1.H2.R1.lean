import OMAReductions.R_oeis_a066818_R1

/-!
A finite list of partial sums cannot cover the tail: a translate of a factorial
makes every one of the shifts composite. Infinitely many Sophie Germain primes
are therefore necessary. At each such prime cutoff the remaining condition has
a finite certificate, using ordinary primality and sums over finite intervals.
-/

namespace OMA.R_oeis_a066818_R1_H2_R1

open OMA.S_oeis_a066818

private theorem sum_prefix (P : ℕ → Prop) [DecidablePred P] (t : ℕ) :
    (∑ i ∈ Finset.range (Nat.count P t), Nat.nth P i) =
      ∑ p ∈ (Finset.range t).filter P, p := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases h : P t
    · simp [Nat.count_succ, h, Finset.range_add_one,
        Finset.filter_insert, Finset.sum_insert, ih, Nat.nth_count h]
    · simp [Nat.count_succ, h, Finset.range_add_one, Finset.filter_insert, ih]

private theorem shifts_hit (bits start width n : ℕ) (hlo : start ≤ n) (hhi : n-start < width)
    (ss : List (ℕ × ℕ)) (h : ∀ v ∈ ss, bits.testBit (n+v.2) = true) :
    (ss.foldr (fun v acc => (bits >>> (start+v.2)) &&& acc) (2^width-1)).testBit (n-start) = true := by
  induction ss with
  | nil =>
    change ((2^width-1 : ℕ).testBit (n-start)) = true
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true hhi]
  | cons v vs ih =>
    simp only [List.foldr_cons, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight]
    rw [show start + v.2 + (n-start) = n + v.2 by omega]
    exact ⟨h v List.mem_cons_self, ih (fun a ha => h a (List.mem_cons_of_mem _ ha))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem checked_range {n : ℕ} (lo : 2000 < n) (hi : n ≤ 10000) :
    ∃ k : ℕ, 0 < k ∧ (n + ∑ i ∈ Finset.range k, sg i).Prime := by
  let P := fun p : ℕ => p.Prime ∧ (2*p+1).Prime
  -- Entries give an exclusive prime cutoff and its partial sum.
  let tab : List (ℕ × ℕ) := [
    (3,2), (4,5), (6,10), (12,21), (24,44), (30,73), (42,114),
    (54,167), (84,250), (90,339), (114,452), (132,583), (174,756), (180,935),
    (192,1126), (234,1359), (240,1598), (252,1849), (282,2130), (294,2423), (360,2782),
    (420,3201), (432,3632), (444,4075), (492,4566), (510,5075), (594,5668), (642,6309),
    (654,6962), (660,7621), (684,8304), (720,9023), (744,9766), (762,10527), (810,11336),
    (912,12247), (954,13200), (1014,14213), (1020,15232), (1032,16263), (1050,17312), (1104,18415),
    (1224,19638), (1230,20867), (1290,22156), (1410,23565), (1440,25004), (1452,26455), (1482,27936),
    (1500,29435), (1512,30946), (1560,32505), (1584,34088), (1602,35689), (1734,37422), (1812,39233),
    (1890,41122), (1902,43023), (1932,44954)]
  -- Fixed-width entries record the sum below each cutoff. The recurrence checks all entries.
  let tabSum (t : ℕ) : ℕ := (0xaf9aa80fa80fa80fa80fa80fa80fa80fa80fa80fa80fa80fa80fa80fa80fa80fa80fa80fa80fa80fa80fa80fa80fa80fa80fa80fa80fa80fa80fa80fa80fa0a2a0a2a0a2a0a2a0a2a0a2a0a2a0a2a0a2a0a2a0a2a0a2994199419941994199419941994199419941994199419941994199419941994199419941994199419941994199419941994199419941994199419941994199419941994199419941994199419941994199419941994199419941994199419941994199419941994199419941994199419941994199419941994199419941994199419941994199419941994199419941994199419941994199419941922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e8b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698528852885288528852885288528852885288528852885288528852885288528852885287ef97ef97ef97ef97ef97ef97ef97ef97ef97ef97ef97ef97ef97ef97ef97ef97ef97ef97ef97ef97ef97ef97ef97ef978e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e272fb72fb72fb72fb72fb72fb72fb72fb72fb72fb72fb72fb6d206d206d206d206d206d206d206d206d206d206d206d206d206d206d206d206d206d2067576757675767576757675767576757675767576757675767576757675767576757675767576757675767576757675767576757675767576757675761ac61ac61ac61ac61ac61ac61ac61ac61ac61ac61ac61ac5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c5183518351835183518351835183518351835183518351835183518351835183518351835183518351835183518351835183518351835183518351835183518351835183518351835183518351835183518351835183518351835183518351835183518351835183518351835183518351835183518351834cb64cb64cb64cb64cb64cb647ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef43a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a03f873f873f873f873f873f873f873f873f873f873f873f873f873f873f873f873f873f873b803b803b803b803b803b803b803b803b803b803b803b803785378537853785378537853390339033903390339033903390339033903390339033903390339033903390339033903390339033903390339033903390339033903390339033903390339033903390339033903390339033903390339033903390339033903390339033903390339033903390339033903390339033903390339033902fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c48291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f262626262626262626262626262626262626262626262626262626262626262626262626233f233f233f233f233f233f233f233f233f233f233f233f233f233f233f233f233f233f233f233f233f233f233f233f2070207020702070207020702070207020702070207020702070207020702070207020702070207020702070207020702070207020702070207020702070207020702070207020701dc51dc51dc51dc51dc51dc51dc51dc51dc51dc51dc51dc51dc51dc51dc51dc51dc51dc51dc51dc51dc51dc51dc51dc51b321b321b321b321b321b3218a518a518a518a518a518a518a518a518a518a518a518a516241624162416241624162416241624162416241624162416241624162416241624162416241624162416241624162416241624162416241624162416241624162416241624162416241624162416241624162416241624162416241624162413d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d311d611d611d611d611d611d611d611d611d611d611d611d611d611d611d611d611d611d60feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0e300e300e300e300e300e300e300e300e300e300e300e300c810c810c810c810c810c810c810c810c810c810c810c810ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade097709770977097709770977097709770977097709770977097709770977097709770977097709770977097709770977097709770977097709770977097709770977097709770977097709770977097709770977097709770977097709770977097709770977097709770977097709770977097709770977097709770977097709770977085208520852085208520852085208520852085208520852073907390739073907390739073907390739073907390739073907390739073907390739073907390739073907390739073907390739073907390739063e063e063e063e063e063e063e063e063e063e063e063e054f054f054f054f054f054f04660466046604660466046604660466046604660466046604660466046604660466046604660466046604660466046604660466046604660466046604660466046604660466046604660466046604660466046603a703a703a703a703a703a703a703a703a703a703a703a702f402f402f402f402f402f402470247024702470247024702470247024702470247024702470247024702470247024702470247024702470247024702470247024702470247024702470247024702470247024702470247024702470247024701c401c401c401c401c401c401c401c401c401c401c401c401c401c401c401c401c401c401530153015301530153015301530153015301530153015301530153015301530153015301530153015301530153015300fa00fa00fa00fa00fa00fa00a700a700a700a700a700a700a700a700a700a700a700a700a700a700a700a700a700a700a700a700a700a700a700a700a700a700a700a700a700a7007200720072007200720072007200720072007200720072004900490049004900490049004900490049004900490049002c002c002c002c002c002c001500150015001500150015001500150015001500150015000a000a000a000a000a000a000500050002000000000000 >>> (16*t)) % 65536
  have seed : tabSum 0 = 0 := by decide +kernel
  -- Up to 3863 a composite has a prime divisor below 63.
  let shortDs : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]
  let quick (x : ℕ) := decide (1 < x) && shortDs.all (fun d => decide (d=x ∨ ¬ d ∣ x))
  have smalls : ∀ d : Fin 63, d.val.Prime → d.val ∈ shortDs := by decide +kernel
  have nontrivial : ∀ d ∈ shortDs, 1 < d := by decide +kernel
  have quick_ok (x : ℕ) (hx : x ≤ 3863) : quick x = true ↔ x.Prime := by
    simp only [quick, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hx1, ha⟩
      by_contra hnp
      have hs := Nat.minFac_sq_le_self (by omega : 0 < x) hnp
      have hl : x.minFac < 63 := by nlinarith only [hs,hx]
      have hmp := Nat.minFac_prime (by omega : x ≠ 1)
      rcases ha x.minFac (smalls ⟨_,hl⟩ hmp) with eq | nd
      · exact hnp (eq ▸ hmp)
      · exact nd (Nat.minFac_dvd x)
    · intro hprime
      refine ⟨hprime.one_lt, fun d hd => ?_⟩
      by_cases hh : d ∣ x
      · exact Or.inl ((hprime.eq_one_or_self_of_dvd d hh).resolve_left (by have := nontrivial d hd; omega))
      · exact Or.inr hh
  have good (j : ℕ) (hj : j < 1932) : (quick j && quick (2*j+1)) = true ↔ P j := by
    rw [Bool.and_eq_true, quick_ok j (by omega), quick_ok _ (by omega)]
  have runStep : (List.range 1932).all (fun j => decide (tabSum (j+1) = tabSum j +
      (if quick j && quick (2*j+1) then j else 0))) = true := by decide +kernel
  have step (j : Fin 1932) : tabSum (j.val+1) = tabSum j + (if P j then j.val else 0) := by
    have hh := of_decide_eq_true (List.all_eq_true.mp runStep j.val (List.mem_range.mpr j.isLt))
    change tabSum (j.val+1) = tabSum j + (if (quick j && quick (2*j.val+1)) = true then j.val else 0) at hh
    by_cases hj : P j
    · simpa only [if_pos hj, if_pos ((good _ j.isLt).mpr hj)] using hh
    · simpa only [if_neg hj, if_neg (fun h => hj ((good _ j.isLt).mp h))] using hh
  have sum_correct (t : ℕ) (ht : t ≤ 1932) :
      (∑ p ∈ (Finset.range t).filter P, p) = tabSum t := by
    induction t with
    | zero => simp [seed]
    | succ t ih =>
      have hh := step ⟨t, by omega⟩
      change tabSum (t+1) = tabSum t + (if P t then t else 0) at hh
      rw [hh, ← ih (by omega)]
      by_cases h : P t <;>
        simp [Finset.range_add_one, Finset.filter_insert, h, Finset.sum_insert, add_comm]
  have tableOk : ∀ v ∈ tab, 2 < v.1 ∧ v.1 ≤ 1932 ∧ v.2 ≤ 44954 ∧ tabSum v.1 = v.2 := by
    decide +kernel
  have certified (v : ℕ × ℕ) (hv : v ∈ tab) : 2 < v.1 ∧ v.2 ≤ 44954 ∧
      (∑ p ∈ (Finset.range v.1).filter P, p) = v.2 := by
    obtain ⟨hl, hi, hs, he⟩ := tableOk v hv
    exact ⟨hl, hs, (sum_correct _ hi).trans he⟩
  -- Row (d,k) marks the multiples d*j for j < 2^k; each row reaches 55000.
  let pattern (d k : ℕ) := Nat.rec (motive := fun _ => ℕ) 1
    (fun j bits => bits ||| (bits <<< (d * 2^j))) k
  have multHit (d k j : ℕ) (hj : j < 2^k) : (pattern d k).testBit (d*j) = true := by
    induction k generalizing j with
    | zero =>
      have hz : j = 0 := by simpa using hj
      subst j
      simp [pattern]
    | succ k ih =>
      change ((_ ||| ((_ : ℕ) <<< (d * 2^k))) : ℕ).testBit (d*j) = true
      rw [Nat.testBit_or, Bool.or_eq_true]
      by_cases h : j < 2^k
      · exact Or.inl (ih j h)
      · right
        have hle : d * 2^k ≤ d*j := Nat.mul_le_mul_left d (by omega)
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨hle, ?_⟩
        rw [← Nat.mul_sub]
        apply ih
        rw [pow_succ] at hj
        omega
  let divs : List (ℕ × ℕ) := [
    (2,15), (3,15), (5,14), (7,13), (11,13), (13,13), (17,12),
    (19,12), (23,12), (29,11), (31,11), (37,11), (41,11), (43,11),
    (47,11), (53,11), (59,10), (61,10), (67,10), (71,10), (73,10),
    (79,10), (83,10), (89,10), (97,10), (101,10), (103,10), (107,10),
    (109,9), (113,9), (127,9), (131,9), (137,9), (139,9), (149,9),
    (151,9), (157,9), (163,9), (167,9), (173,9), (179,9), (181,9),
    (191,9), (193,9), (197,9), (199,9), (211,9), (223,8), (227,8),
    (229,8), (233,8)]
  have factors : ∀ d : Fin 235, d.val.Prime →
      ∃ r ∈ divs, r.1 = d.val ∧ 55000 ≤ r.1 * 2^r.2 := by decide +kernel
  let sieve (ds : List (ℕ × ℕ)) := ds.foldr (fun r acc => pattern r.1 r.2 ||| acc) 0
  have inSieve (ds : List (ℕ × ℕ)) (r : ℕ × ℕ) (hm : r ∈ ds) (x : ℕ)
      (hit : (pattern r.1 r.2).testBit x = true) : (sieve ds).testBit x = true := by
    induction ds with
    | nil => simp at hm
    | cons v vs ih =>
      change (pattern v.1 v.2 ||| sieve vs).testBit x = true
      rw [Nat.testBit_or, Bool.or_eq_true]
      rcases List.mem_cons.mp hm with he | he
      · exact Or.inl (he ▸ hit)
      · exact Or.inr (ih he)
  have composite (x : ℕ) (hlo : 1 < x) (hhi : x < 55000) (hn : ¬ x.Prime) :
      (sieve divs).testBit x = true := by
    have hs := Nat.minFac_sq_le_self (by omega : 0 < x) hn
    have hd : x.minFac < 235 := by nlinarith only [hs,hhi]
    obtain ⟨r, hr, he, hlim⟩ := factors ⟨x.minFac, hd⟩ (Nat.minFac_prime (by omega))
    obtain ⟨j, hj⟩ := Nat.minFac_dvd x
    have hmul : r.1 * j = x := by simpa [he] using hj.symm
    apply inSieve divs r hr
    rw [← hmul]
    apply multHit
    apply Nat.lt_of_mul_lt_mul_left (a := r.1)
    omega
  let mask (ss : List (ℕ × ℕ)) := ss.foldr
    (fun v acc => (sieve divs >>> (2001+v.2)) &&& acc) (2^8000-1)
  have empty : mask tab = 0 := by decide +kernel
  by_contra! h
  have all (v : ℕ × ℕ) (hv : v ∈ tab) : (sieve divs).testBit (n+v.2) = true := by
    obtain ⟨hl, ht, hsum⟩ := certified v hv
    have h3 : Nat.count P 3 = 1 := by decide
    have countpos := Nat.count_monotone P (show 3 ≤ v.1 from hl)
    have hn := h (Nat.count P v.1) (by omega)
    change ¬ (n + ∑ k ∈ Finset.range (Nat.count P v.1), Nat.nth P k).Prime at hn
    rw [sum_prefix, hsum] at hn
    exact composite _ (by omega) (by omega) hn
  have hh : (mask tab).testBit (n-2001) = true :=
    shifts_hit (sieve divs) 2001 8000 n (by omega) (by omega) tab all
  simp [empty] at hh

private theorem prime_classes {p : ℕ} (hp : p.Prime) (h : 3 < p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ 2 ∣ p := fun d => (by omega : 2 ≠ p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp d)
  have h3 : ¬ 3 ∣ p := fun d => (by omega : 3 ≠ p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp d)
  omega

private theorem prefix_mod_six (t : ℕ) (ht : 4 ≤ t) :
    ((∑ p ∈ (Finset.range t).filter (fun p : ℕ => p.Prime ∧ (2*p+1).Prime), p) +
      Nat.count (fun p : ℕ => p.Prime ∧ (2*p+1).Prime) t) % 6 = 1 := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    let P := fun p : ℕ => p.Prime ∧ (2*p+1).Prime
    change ((∑ p ∈ (Finset.range (t+1)).filter P, p) + Nat.count P (t+1)) % 6 = 1
    change ((∑ p ∈ (Finset.range t).filter P, p) + Nat.count P t) % 6 = 1 at ih
    by_cases h : P t
    · have ht5 : t % 6 = 5 := by
        have := prime_classes h.1 (by omega)
        have := prime_classes h.2 (by omega)
        omega
      simp [Nat.count_succ, h, Finset.range_add_one, Finset.filter_insert, Finset.sum_insert]
      omega
    · simpa [Nat.count_succ, h, Finset.range_add_one, Finset.filter_insert] using ih

/-- Arbitrarily far out, arbitrarily long intervals defeat every prescribed finite set
of initial Sophie Germain shifts. -/
theorem factorial_blocks (A L K : ℕ) : ∃ n > A, ∀ j ≤ L, ∀ k ≤ K,
    ¬ (n + j + ∑ i ∈ Finset.range k, sg i).Prime := by
  let S := fun k : ℕ => ∑ i ∈ Finset.range k, sg i
  have mono : Monotone S := by
    apply monotone_nat_of_le_succ
    intro k
    simp [S, Finset.sum_range_succ]
  let M := (2 + L + S K).factorial
  have hM : 0 < M := Nat.factorial_pos _
  have hlarge : A+1 ≤ (A+1)*M := Nat.le_mul_of_pos_right _ hM
  refine ⟨(A+1)*M+2, by omega, ?_⟩
  intro j hj k hk
  change ¬ ((A+1)*M+2+j+S k).Prime
  have hsum := mono hk
  have hd : 2+j+S k ∣ M := Nat.dvd_factorial (by omega) (by omega)
  have hc : 2+j+S k ∣ (A+1)*M + (2+j+S k) :=
    dvd_add (dvd_mul_of_dvd_right hd _) (dvd_refl _)
  rw [← Nat.add_assoc, ← Nat.add_assoc] at hc
  exact Nat.not_prime_of_dvd_of_lt hc (by omega) (by omega)

private theorem infinite_of_tail (cover : OMA.R_oeis_a066818_R1.H2) :
    {p : ℕ | p.Prime ∧ (2*p+1).Prime}.Infinite := by
  classical
  intro h
  let S := fun k : ℕ => ∑ i ∈ Finset.range k, sg i
  let K := h.toFinset.card
  have stable (k : ℕ) (hk : K ≤ k) : S k = S K := by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have hz : sg k = 0 := Nat.nth_of_card_le h hk
      simpa [S, Finset.sum_range_succ, hz] using ih
  obtain ⟨n, hn, block⟩ := factorial_blocks 2000 0 K
  obtain ⟨k, _, hp⟩ := cover n hn
  have block' (t : ℕ) (ht : t ≤ K) : ¬ (n + S t).Prime := by
    simpa [S] using block 0 (by omega) t ht
  change (n + S k).Prime at hp
  rcases le_total k K with hk | hk
  · exact block' k hk hp
  · rw [stable k hk] at hp
    exact block' K (le_refl _) hp

/-- The infinitude required by the original covering assertion. -/
def H1 : Prop := {p : ℕ | p.Prime ∧ (2*p+1).Prime}.Infinite

/-- Each Sophie Germain prime cutoff admits one finite search bound for all its starts. -/
def H2 : Prop := ∀ q : ℕ, q.Prime → (2*q+1).Prime → ∃ T : ℕ,
  ∀ n : ℕ, 10000 < n → n ≤ q → ¬ (n+2).Prime →
    ∃ t ≤ T, 3 < t ∧
      (let k := Nat.count (fun p : ℕ => p.Prime ∧ (2*p+1).Prime) t
       k % 6 = n % 6 ∨ k % 6 = (n+2) % 6) ∧ (n + ∑ p ∈ (Finset.range t).filter
      (fun p : ℕ => p.Prime ∧ (2*p+1).Prime), p).Prime

theorem main : H1 → H2 → OMA.R_oeis_a066818_R1.H2 := by
  intro hi hcert n hn
  by_cases hs : n ≤ 10000
  · exact checked_range hn hs
  let P := fun p : ℕ => p.Prime ∧ (2*p+1).Prime
  have two : P 2 := by decide
  by_cases h2 : (n+2).Prime
  · refine ⟨1, by decide, ?_⟩
    have h0 := Nat.nth_count two
    have hc : Nat.count P 2 = 0 := by decide
    rw [hc] at h0
    simpa [Finset.sum_range_one, sg, P] using (show (n+Nat.nth P 0).Prime by rwa [h0])
  obtain ⟨q,hq,hnq⟩ := Set.Infinite.exists_gt (s := {p : ℕ | P p}) hi n
  obtain ⟨T, all⟩ := hcert q hq.1 hq.2
  obtain ⟨t,_,ht,_,hp⟩ := all n (by omega) hnq.le h2
  have hpos := Nat.count_monotone P (by omega : 3 ≤ t)
  have h3 : Nat.count P 3 = 1 := by decide
  refine ⟨Nat.count P t, by omega, ?_⟩
  simpa only [sg, P, sum_prefix] using hp

/-- Both hypotheses follow from the tail conjecture, including the uniform finite bound. -/
theorem necessary (cover : OMA.R_oeis_a066818_R1.H2) : H1 ∧ H2 := by
  classical
  have hi := infinite_of_tail cover
  refine ⟨hi, ?_⟩
  intro q _ _
  let P := fun p : ℕ => p.Prime ∧ (2*p+1).Prime
  have witness (n : ℕ) (hn : 2000 < n) (h2 : ¬ (n+2).Prime) : ∃ t : ℕ, 3 < t ∧
      (Nat.count P t % 6 = n % 6 ∨ Nat.count P t % 6 = (n+2) % 6) ∧
      (n + ∑ p ∈ (Finset.range t).filter P, p).Prime := by
    obtain ⟨k,hk,hp⟩ := cover n hn
    let t := Nat.nth P k
    have hct : Nat.count P t = k := Nat.count_nth_of_infinite hi k
    have hsp : (n + ∑ p ∈ (Finset.range t).filter P, p).Prime := by
      rw [← sum_prefix, hct]
      exact hp
    have ht : 3 < t := by
      by_contra! hh
      have hz : Nat.count P 2 = 0 := by decide
      have hl : 2 < t := by
        by_contra! he
        have := Nat.count_monotone P he
        omega
      have he : t = 3 := by omega
      rw [he, show (∑ p ∈ (Finset.range 3).filter P, p) = 2 by decide] at hsp
      exact h2 hsp
    have hm := prefix_mod_six t (by omega)
    change ((∑ p ∈ (Finset.range t).filter P, p) + Nat.count P t) % 6 = 1 at hm
    have hc := prime_classes hsp (by omega)
    exact ⟨t,ht, by omega, hsp⟩
  let t (n : ℕ) := if h : 2000 < n ∧ ¬ (n+2).Prime then (witness n h.1 h.2).choose else 0
  refine ⟨(Finset.range (q+1)).sup t, ?_⟩
  intro n hn hnq h2
  refine ⟨t n, Finset.le_sup (f := t) (Finset.mem_range.mpr (by omega)), ?_⟩
  simpa only [t, dif_pos (And.intro (by omega : 2000 < n) h2)] using (witness n (by omega) h2).choose_spec

end OMA.R_oeis_a066818_R1_H2_R1
