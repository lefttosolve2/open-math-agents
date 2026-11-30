import OMAReductions.R_oeis_a114785_R1
import Mathlib

-- Step oeis-a114785.R1.H1: hypothesis H1 of reduction oeis-a114785.R1
-- Credit: @rubencampanacho

open OMA.S_oeis_a114785

private def powMod (a e m : ℕ) : ℕ :=
  if e = 0 then 1 % m
  else
    let half := powMod a (e / 2) m
    let sq := (half * half) % m
    if e % 2 = 0 then sq else (sq * (a % m)) % m

private lemma powMod_eq (a e m : ℕ) : powMod a e m = a ^ e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    unfold powMod
    split_ifs with he0 he2
    · subst he0; simp
    · have hlt : e / 2 < e := Nat.div_lt_self (by omega) (by decide)
      rw [ih (e / 2) hlt]
      have heq : e = 2 * (e / 2) := by omega
      conv_rhs => rw [heq, two_mul, pow_add]
      simp [Nat.mul_mod]
    · have hlt : e / 2 < e := Nat.div_lt_self (by omega) (by decide)
      rw [ih (e / 2) hlt]
      have heq : e = 2 * (e / 2) + 1 := by omega
      conv_rhs => rw [heq, two_mul, pow_add, pow_add, pow_one]
      simp [Nat.mul_mod]

private def prodFac (fac : List (ℕ × ℕ)) : ℕ :=
  fac.foldl (fun acc x => acc * x.1 ^ x.2) 1

private lemma prodFac_eq_prod (fac : List (ℕ × ℕ)) :
    prodFac fac = (fac.map (fun x => x.1 ^ x.2)).prod := by
  unfold prodFac
  suffices ∀ init, fac.foldl (fun acc x => acc * x.1 ^ x.2) init =
      init * (fac.map (fun x => x.1 ^ x.2)).prod by
    simpa using this 1
  induction fac with
  | nil => intro init; simp
  | cons hd tl ih =>
    intro init
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    rw [ih, mul_assoc]

private lemma prime_dvd_prodFac {q : ℕ} (hq : q.Prime) (fac : List (ℕ × ℕ))
    (hfac_prime : ∀ x ∈ fac, x.1.Prime) (hdvd : q ∣ prodFac fac) :
    ∃ x ∈ fac, q = x.1 := by
  rw [prodFac_eq_prod] at hdvd
  induction fac with
  | nil =>
    simp at hdvd
    exact absurd hdvd hq.ne_one
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · have hqhd : q ∣ hd.1 := hq.dvd_of_dvd_pow h1
      have hhd_prime : hd.1.Prime := hfac_prime hd (List.mem_cons_self ..)
      exact ⟨hd, List.mem_cons_self .., (Nat.prime_dvd_prime_iff_eq hq hhd_prime).mp hqhd⟩
    · obtain ⟨x, hxmem, hxeq⟩ := ih (fun y hy => hfac_prime y (List.mem_cons_of_mem hd hy)) h2
      exact ⟨x, List.mem_cons_of_mem hd hxmem, hxeq⟩

private lemma prime_of_cert (p a : ℕ) (fac : List (ℕ × ℕ))
    (hp2 : 2 ≤ p)
    (hprod : prodFac fac = p - 1)
    (hpow1 : powMod a (p - 1) p = 1)
    (hfac : ∀ x ∈ fac, x.1.Prime ∧ powMod a ((p - 1) / x.1) p ≠ 1) :
    p.Prime := by
  haveI : NeZero p := ⟨by omega⟩
  apply lucas_primality p (a : ZMod p)
  · have h1 : ((a ^ (p - 1) : ℕ) : ZMod p) = (1 : ZMod p) := by
      rw [← ZMod.natCast_mod, ← powMod_eq, hpow1, Nat.cast_one]
    simpa [Nat.cast_pow] using h1
  · intro q hq hdvd
    rw [← hprod] at hdvd
    obtain ⟨x, hxmem, rfl⟩ := prime_dvd_prodFac hq fac (fun y hy => (hfac y hy).1) hdvd
    intro hbad
    have h1 : (a ^ ((p - 1) / x.1) : ℕ) % p = 1 % p := by
      rw [← ZMod.natCast_eq_natCast_iff']
      simpa [Nat.cast_pow] using hbad
    rw [← powMod_eq, Nat.mod_eq_of_lt (by omega)] at h1
    exact (hfac x hxmem).2 h1

private def checkCert (p a : ℕ) (fac : List (ℕ × ℕ)) : Bool :=
  decide (2 ≤ p) &&
  decide (prodFac fac = p - 1) &&
  decide (powMod a (p - 1) p = 1) &&
  fac.all (fun x => decide (powMod a ((p - 1) / x.1) p ≠ 1))

private def isSmallPrime (n : ℕ) : Bool :=
  decide (n < 2000) && decide (n.Prime)

private def certList : List (ℕ × ℕ × List (ℕ × ℕ)) :=
[
  (2053, 2, [(2, 2), (3, 3), (19, 1)]),
  (2069, 2, [(2, 2), (11, 1), (47, 1)]),
  (2381, 3, [(2, 2), (5, 1), (7, 1), (17, 1)]),
  (2393, 3, [(2, 3), (13, 1), (23, 1)]),
  (2819, 2, [(2, 1), (1409, 1)]),
  (3109, 6, [(2, 2), (3, 1), (7, 1), (37, 1)]),
  (3137, 3, [(2, 6), (7, 2)]),
  (3163, 3, [(2, 1), (3, 1), (17, 1), (31, 1)]),
  (3167, 5, [(2, 1), (1583, 1)]),
  (3181, 7, [(2, 2), (3, 1), (5, 1), (53, 1)]),
  (3191, 11, [(2, 1), (5, 1), (11, 1), (29, 1)]),
  (3229, 6, [(2, 2), (3, 1), (269, 1)]),
  (3251, 6, [(2, 1), (5, 3), (13, 1)]),
  (3257, 3, [(2, 3), (11, 1), (37, 1)]),
  (3271, 3, [(2, 1), (3, 1), (5, 1), (109, 1)]),
  (3299, 2, [(2, 1), (17, 1), (97, 1)]),
  (3307, 2, [(2, 1), (3, 1), (19, 1), (29, 1)]),
  (3313, 10, [(2, 4), (3, 2), (23, 1)]),
  (3319, 6, [(2, 1), (3, 1), (7, 1), (79, 1)]),
  (3323, 2, [(2, 1), (11, 1), (151, 1)]),
  (3329, 3, [(2, 8), (13, 1)]),
  (3331, 3, [(2, 1), (3, 2), (5, 1), (37, 1)]),
  (3343, 5, [(2, 1), (3, 1), (557, 1)]),
  (3347, 2, [(2, 1), (7, 1), (239, 1)]),
  (3359, 11, [(2, 1), (23, 1), (73, 1)]),
  (3361, 22, [(2, 5), (3, 1), (5, 1), (7, 1)]),
  (3371, 2, [(2, 1), (5, 1), (337, 1)]),
  (3373, 5, [(2, 2), (3, 1), (281, 1)]),
  (3389, 3, [(2, 2), (7, 1), (11, 2)]),
  (3433, 5, [(2, 3), (3, 1), (11, 1), (13, 1)]),
  (3449, 3, [(2, 3), (431, 1)]),
  (3457, 7, [(2, 7), (3, 3)]),
  (3461, 2, [(2, 2), (5, 1), (173, 1)]),
  (3463, 3, [(2, 1), (3, 1), (577, 1)]),
  (3467, 2, [(2, 1), (1733, 1)]),
  (3491, 2, [(2, 1), (5, 1), (349, 1)]),
  (3499, 2, [(2, 1), (3, 1), (11, 1), (53, 1)]),
  (3541, 7, [(2, 2), (3, 1), (5, 1), (59, 1)]),
  (3547, 2, [(2, 1), (3, 2), (197, 1)]),
  (3847, 5, [(2, 1), (3, 1), (641, 1)]),
  (4139, 2, [(2, 1), (2069, 1)]),
  (4229, 2, [(2, 2), (7, 1), (151, 1)]),
  (4271, 7, [(2, 1), (5, 1), (7, 1), (61, 1)]),
  (4759, 3, [(2, 1), (3, 1), (13, 1), (61, 1)]),
  (5051, 2, [(2, 1), (5, 2), (101, 1)]),
  (5581, 6, [(2, 2), (3, 2), (5, 1), (31, 1)]),
  (5953, 7, [(2, 6), (3, 1), (31, 1)]),
  (6337, 10, [(2, 6), (3, 2), (11, 1)]),
  (6599, 13, [(2, 1), (3299, 1)]),
  (8287, 3, [(2, 1), (3, 1), (1381, 1)]),
  (8329, 7, [(2, 3), (3, 1), (347, 1)]),
  (8681, 15, [(2, 3), (5, 1), (7, 1), (31, 1)]),
  (10753, 11, [(2, 9), (3, 1), (7, 1)]),
  (11503, 3, [(2, 1), (3, 4), (71, 1)]),
  (13883, 2, [(2, 1), (11, 1), (631, 1)]),
  (16553, 3, [(2, 3), (2069, 1)]),
  (19891, 2, [(2, 1), (3, 2), (5, 1), (13, 1), (17, 1)]),
  (21013, 2, [(2, 2), (3, 1), (17, 1), (103, 1)]),
  (23813, 2, [(2, 2), (5953, 1)]),
  (27773, 2, [(2, 2), (53, 1), (131, 1)]),
  (33107, 2, [(2, 1), (16553, 1)]),
  (33113, 3, [(2, 3), (4139, 1)]),
  (33149, 2, [(2, 2), (8287, 1)]),
  (33151, 3, [(2, 1), (3, 1), (5, 2), (13, 1), (17, 1)]),
  (33179, 2, [(2, 1), (53, 1), (313, 1)]),
  (33199, 3, [(2, 1), (3, 1), (11, 1), (503, 1)]),
  (33211, 2, [(2, 1), (3, 4), (5, 1), (41, 1)]),
  (33223, 10, [(2, 1), (3, 1), (7, 2), (113, 1)]),
  (33311, 11, [(2, 1), (5, 1), (3331, 1)]),
  (33317, 2, [(2, 2), (8329, 1)]),
  (33349, 2, [(2, 2), (3, 1), (7, 1), (397, 1)]),
  (33353, 3, [(2, 3), (11, 1), (379, 1)]),
  (33409, 7, [(2, 7), (3, 2), (29, 1)]),
  (33479, 17, [(2, 1), (19, 1), (881, 1)]),
  (33487, 6, [(2, 1), (3, 1), (5581, 1)]),
  (33503, 5, [(2, 1), (7, 1), (2393, 1)]),
  (33521, 6, [(2, 4), (5, 1), (419, 1)]),
  (40591, 13, [(2, 1), (3, 2), (5, 1), (11, 1), (41, 1)]),
  (55547, 2, [(2, 1), (27773, 1)]),
  (83299, 2, [(2, 1), (3, 1), (13883, 1)]),
  (150151, 6, [(2, 1), (3, 1), (5, 2), (7, 1), (11, 1), (13, 1)]),
  (166613, 2, [(2, 2), (23, 1), (1811, 1)]),
  (208333, 2, [(2, 2), (3, 4), (643, 1)]),
  (333101, 2, [(2, 2), (5, 2), (3331, 1)]),
  (333103, 3, [(2, 1), (3, 1), (7, 2), (11, 1), (103, 1)]),
  (333131, 2, [(2, 1), (5, 1), (7, 1), (4759, 1)]),
  (333139, 3, [(2, 1), (3, 1), (13, 1), (4271, 1)]),
  (333197, 2, [(2, 2), (83299, 1)]),
  (333227, 2, [(2, 1), (166613, 1)]),
  (333233, 3, [(2, 4), (59, 1), (353, 1)]),
  (333269, 2, [(2, 2), (13, 2), (17, 1), (29, 1)]),
  (333283, 11, [(2, 1), (3, 1), (55547, 1)]),
  (333337, 5, [(2, 3), (3, 1), (17, 1), (19, 1), (43, 1)]),
  (333341, 2, [(2, 2), (5, 1), (7, 1), (2381, 1)]),
  (333367, 3, [(2, 1), (3, 1), (11, 1), (5051, 1)]),
  (333383, 5, [(2, 1), (7, 1), (23813, 1)]),
  (333397, 2, [(2, 2), (3, 5), (7, 3)]),
  (333419, 2, [(2, 1), (47, 1), (3547, 1)]),
  (333439, 6, [(2, 1), (3, 1), (7, 1), (17, 1), (467, 1)]),
  (381301, 6, [(2, 2), (3, 1), (5, 2), (31, 1), (41, 1)]),
  (833377, 5, [(2, 5), (3, 1), (8681, 1)]),
  (923861, 2, [(2, 2), (5, 1), (7, 1), (6599, 1)]),
  (3333263, 5, [(2, 1), (263, 1), (6337, 1)]),
  (3333277, 2, [(2, 2), (3, 2), (53, 1), (1747, 1)]),
  (3333401, 6, [(2, 3), (5, 2), (7, 1), (2381, 1)]),
  (3333431, 17, [(2, 1), (5, 1), (31, 1), (10753, 1)]),
  (3333509, 2, [(2, 2), (833377, 1)]),
  (33333193, 5, [(2, 3), (3, 2), (17, 1), (113, 1), (241, 1)]),
  (33333241, 11, [(2, 3), (3, 1), (5, 1), (229, 1), (1213, 1)]),
  (33333281, 3, [(2, 5), (5, 1), (208333, 1)]),
  (33333523, 3, [(2, 1), (3, 1), (37, 1), (150151, 1)]),
  (79452047, 5, [(2, 1), (43, 1), (923861, 1)]),
  (333333293, 2, [(2, 2), (2053, 1), (40591, 1)]),
  (333333379, 3, [(2, 1), (3, 2), (7, 2), (19, 1), (19891, 1)]),
  (456692107, 2, [(2, 1), (3, 1), (13, 1), (509, 1), (11503, 1)]),
  (555555521, 3, [(2, 6), (5, 1), (13, 1), (83, 1), (1609, 1)]),
  (3333333127, 3, [(2, 1), (3, 1), (555555521, 1)]),
  (3333333173, 2, [(2, 2), (13, 1), (19, 1), (877, 1), (3847, 1)]),
  (16666666619, 6, [(2, 1), (7, 1), (17, 1), (29, 1), (571, 1), (4229, 1)]),
  (33333333157, 5, [(2, 2), (3, 2), (503, 1), (653, 1), (2819, 1)]),
  (33333333239, 13, [(2, 1), (16666666619, 1)]),
  (33333333421, 2, [(2, 2), (3, 1), (5, 1), (31, 1), (47, 1), (381301, 1)]),
  (42929058059, 2, [(2, 1), (47, 1), (456692107, 1)]),
  (294922628865331, 2, [(2, 1), (3, 1), (5, 1), (229, 1), (42929058059, 1)]),
  (541123261982431, 3, [(2, 1), (3, 1), (5, 1), (131, 1), (1733, 1), (79452047, 1)]),
  (3333333333333333333333333333333333443, 2, [(2, 1), (7, 1), (71, 1), (21013, 1), (294922628865331, 1), (541123261982431, 1)])
]

private def checkCertsGo (prev : List ℕ) : List (ℕ × ℕ × List (ℕ × ℕ)) → Bool
  | [] => true
  | (p, a, fac) :: rest =>
    checkCert p a fac &&
    fac.all (fun x => isSmallPrime x.1 || prev.contains x.1) &&
    checkCertsGo (p :: prev) rest

private lemma allCertsValid : checkCertsGo [] certList = true := by
  decide +kernel

private lemma cert_list_prime :
    ∀ prev : List ℕ, (∀ r ∈ prev, r.Prime) →
    ∀ cs : List (ℕ × ℕ × List (ℕ × ℕ)),
      checkCertsGo prev cs = true →
      ∀ c ∈ cs, c.1.Prime := by
  intro prev hprev cs
  induction cs generalizing prev with
  | nil => intro _ c hc; cases hc
  | cons hd tl ih =>
    rcases hd with ⟨p, a, fac⟩
    intro hgo c hc
    unfold checkCertsGo at hgo
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hgo
    obtain ⟨⟨hchk, hfac_ok⟩, hrest⟩ := hgo
    unfold checkCert at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
    obtain ⟨⟨⟨hp2, hprod⟩, hpow1⟩, hne1⟩ := hchk
    have hp_prime : p.Prime := by
      apply prime_of_cert p a fac hp2 hprod hpow1
      intro x hx
      refine ⟨?_, hne1 x hx⟩
      rcases hfac_ok x hx with hsm | hmem
      · unfold isSmallPrime at hsm
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hsm
        exact hsm.2
      · exact hprev x.1 (List.contains_iff_mem.mp hmem)
    simp only [List.mem_cons] at hc
    rcases hc with rfl | htl
    · exact hp_prime
    · refine ih (p :: prev) ?_ hrest c htl
      intro r hr
      simp only [List.mem_cons] at hr
      rcases hr with rfl | hrprev
      · exact hp_prime
      · exact hprev r hrprev

private lemma isCertifiedPrime_sound (p : ℕ)
    (h : (isSmallPrime p || certList.any (fun c => decide (c.1 = p))) = true) :
    p.Prime := by
  simp only [Bool.or_eq_true] at h
  rcases h with hsm | hcert
  · unfold isSmallPrime at hsm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsm
    exact hsm.2
  · rw [List.any_eq_true] at hcert
    obtain ⟨c, hcmem, hceq⟩ := hcert
    rw [decide_eq_true_eq] at hceq
    subst hceq
    exact cert_list_prime [] (fun _ h => by cases h) certList allCertsValid c hcmem

private def primes100 : Array ℕ :=
  #[2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541]

private def wits101 : Array ℕ :=
  #[0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 1, 1, 4, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 3, 3, 2, 1, 2, 7, 3, 1, 3, 2, 2, 8, 1, 1, 7, 2, 1, 1, 5, 3, 2, 2, 2, 3, 1, 3, 8, 5, 1, 1, 4, 3, 1, 4, 5, 3, 6, 1, 2, 1, 2, 1, 3, 1, 2, 2, 1, 3, 1, 6, 3, 1, 3, 4, 2, 3, 8, 4, 1, 3, 34, 1, 1, 1, 1, 1, 2, 2, 1, 1, 2, 4, 2, 5, 1]

private lemma primes100_prime : ∀ i : Fin 100, (primes100[i.1]!).Prime := by
  decide +kernel

private lemma primes100_count : ∀ i : Fin 100, Nat.count Nat.Prime (primes100[i.1]!) = i.1 := by
  decide +kernel

private lemma nth_prime_eq (i : ℕ) (hi : i < 100) :
    Nat.nth Nat.Prime i = primes100[i]! := by
  have h1 := primes100_count ⟨i, hi⟩
  have h2 := primes100_prime ⟨i, hi⟩
  dsimp only at h1 h2
  conv_lhs => rw [← h1]
  exact Nat.nth_count h2

private lemma all_wits_valid :
    ∀ n : Fin 101, 3 < n.1 →
      1 ≤ wits101[n.1]! ∧
        (isSmallPrime (prefixed (wits101[n.1]!) (primes100[n.1 - 1]!)) ||
          certList.any (fun c => decide (c.1 = prefixed (wits101[n.1]!) (primes100[n.1 - 1]!)))) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a114785_R1.H1 := by
  intro n hn3 hn100
  have hvalid := all_wits_valid ⟨n, by omega⟩ hn3
  dsimp only at hvalid
  refine ⟨wits101[n]!, hvalid.1, ?_⟩
  unfold prime
  rw [nth_prime_eq (n - 1) (by omega)]
  exact isCertifiedPrime_sound _ hvalid.2
