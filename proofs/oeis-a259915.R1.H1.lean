import OMAReductions.R_oeis_a259915_R1

namespace OMA.P_oeis_a259915_R1_H1

open ArithmeticFunction

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

private def isPrimeB (v : ℕ) : Bool :=
  decide (2 ≤ v) && smallPrimes.all (fun p => decide (p = v) || decide (v % p ≠ 0))

private def tinyPrimes : List ℕ := [2, 3, 5, 7, 11]

private def isPrimeSmall (v : ℕ) : Bool :=
  decide (2 ≤ v) && tinyPrimes.all (fun p => decide (p = v) || decide (v % p ≠ 0))

private lemma mem_tiny_prime {p : ℕ} (hp : p ∈ tinyPrimes) : p.Prime := by
  simp only [tinyPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  all_goals decide

private lemma isPrimeSmall_of_prime {d : ℕ} (hd : d.Prime) : isPrimeSmall d = true := by
  simp only [isPrimeSmall, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
  refine ⟨hd.two_le, fun p hp => ?_⟩
  by_cases hmod : d % p = 0
  · left
    rcases hd.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero hmod) with h1 | hself
    · have := (mem_tiny_prime hp).two_le; omega
    · exact hself
  · right; exact hmod

private def checkSmallPrimes : Bool :=
  (List.range 53).all fun d => !isPrimeSmall d || smallPrimes.contains d

set_option maxRecDepth 4000 in
private lemma checkSmallPrimes_eq : checkSmallPrimes = true := by rfl

private lemma prime_mem_smallPrimes {d : ℕ} (hd : d.Prime) (hle : d ≤ 52) : d ∈ smallPrimes := by
  have hchk := checkSmallPrimes_eq
  unfold checkSmallPrimes at hchk
  rw [List.all_eq_true] at hchk
  have h := hchk d (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq] at h
  rcases h with hf | hmem
  · rw [isPrimeSmall_of_prime hd] at hf; exact absurd hf (by decide)
  · exact hmem

private lemma isPrimeB_sound {v : ℕ} (hv : v ≤ 2663) (h : isPrimeB v = true) : v.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true] at h
  obtain ⟨hv2, hall⟩ := h
  by_contra hnp
  have hd_prime : v.minFac.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : v.minFac ∣ v := Nat.minFac_dvd v
  have hd_lt : v.minFac < v := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => by
    rw [heq] at hd_prime; exact hnp hd_prime)
  have hd_sq : v.minFac ^ 2 ≤ v := Nat.minFac_sq_le_self (by omega) hnp
  have hd_le : v.minFac ≤ 52 := by nlinarith
  have hd_mem : v.minFac ∈ smallPrimes := prime_mem_smallPrimes hd_prime hd_le
  rcases hall v.minFac hd_mem with heq | hmod
  · omega
  · exact hmod (Nat.mod_eq_zero_of_dvd hd_dvd)

private def geomSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => geomSum p e + p ^ (e + 1)

private lemma sigma_prime_pow_eq (p : ℕ) (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) = geomSum p e := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.divisors_prime_pow hp,
    Finset.sum_map, Function.Embedding.coeFn_mk]
  induction e with
  | zero => simp [geomSum]
  | succ e ih => rw [Finset.sum_range_succ, ih, geomSum]

private def evalProd : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * evalProd rest

private def evalSig : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => geomSum p e * evalSig rest

private def evalPhi : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => (p ^ (e - 1) * (p - 1)) * evalPhi rest

private def validFact : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, e) :: rest =>
    decide (p ≤ 2663) && isPrimeB p && decide (1 ≤ e) &&
    rest.all (fun pe => decide (p < pe.1)) && validFact rest

private lemma coprime_evalProd {p : ℕ} (hp : p.Prime) :
    ∀ L : List (ℕ × ℕ), validFact L = true → L.all (fun pe => decide (p < pe.1)) = true →
      Nat.Coprime p (evalProd L)
  | [], _, _ => Nat.coprime_one_right p
  | (q, e) :: rest, hval, hlt => by
    simp only [validFact, Bool.and_eq_true, decide_eq_true_eq] at hval
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hlt
    have hq : q.Prime := isPrimeB_sound hval.1.1.1.1 hval.1.1.1.2
    have hpq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (by omega)
    exact Nat.Coprime.mul_right (hpq.pow_right e) (coprime_evalProd hp rest hval.2 hlt.2)

private lemma evalProd_pos : ∀ L : List (ℕ × ℕ), validFact L = true → 0 < evalProd L
  | [], _ => by simp [evalProd]
  | (p, e) :: rest, hval => by
    simp only [validFact, Bool.and_eq_true, decide_eq_true_eq] at hval
    have hp : p.Prime := isPrimeB_sound hval.1.1.1.1 hval.1.1.1.2
    exact Nat.mul_pos (Nat.pos_of_ne_zero (pow_ne_zero e hp.ne_zero)) (evalProd_pos rest hval.2)

private lemma sigma_evalProd : ∀ L : List (ℕ × ℕ), validFact L = true →
    sigma 1 (evalProd L) = evalSig L
  | [], _ => by simp [evalProd, evalSig]
  | (p, e) :: rest, hval => by
    simp only [validFact, Bool.and_eq_true, decide_eq_true_eq] at hval
    have hp : p.Prime := isPrimeB_sound hval.1.1.1.1 hval.1.1.1.2
    have hcop : Nat.Coprime (p ^ e) (evalProd rest) :=
      (coprime_evalProd hp rest hval.2 hval.1.2).pow_left e
    simp only [evalProd, evalSig]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      sigma_prime_pow_eq p hp e, sigma_evalProd rest hval.2]

private lemma totient_evalProd : ∀ L : List (ℕ × ℕ), validFact L = true →
    Nat.totient (evalProd L) = evalPhi L
  | [], _ => by simp [evalProd, evalPhi]
  | (p, e) :: rest, hval => by
    simp only [validFact, Bool.and_eq_true, decide_eq_true_eq] at hval
    have hp : p.Prime := isPrimeB_sound hval.1.1.1.1 hval.1.1.1.2
    have hcop : Nat.Coprime (p ^ e) (evalProd rest) :=
      (coprime_evalProd hp rest hval.2 hval.1.2).pow_left e
    simp only [evalProd, evalPhi]
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow hp hval.1.1.2, totient_evalProd rest hval.2]

private def witnesses : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × ℕ × ℕ) := [
  (1, [], [], 1, 1),
  (2, [(5, 1), (17, 1)], [(2, 1), (5, 1), (17, 1)], 8, 18),
  (3, [], [(3, 1)], 1, 2),
  (4, [(3, 1), (7, 1), (13, 1)], [(2, 2), (3, 1), (7, 1), (13, 1)], 12, 56),
  (5, [(2, 1), (17, 1)], [(2, 1), (5, 1), (17, 1)], 4, 18),
  (6, [(5, 1), (17, 1)], [(2, 1), (3, 1), (5, 1), (17, 1)], 8, 36),
  (7, [(2, 1), (5, 1)], [(2, 1), (5, 1), (7, 1)], 2, 12),
  (8, [(2, 2), (7, 1), (13, 1)], [(2, 5), (7, 1), (13, 1)], 12, 84),
  (9, [(2, 1), (5, 3)], [(2, 1), (3, 2), (5, 3)], 10, 78),
  (10, [(17, 1)], [(2, 1), (5, 1), (17, 1)], 4, 18),
  (11, [(2, 1)], [(2, 1), (11, 1)], 1, 6),
  (12, [(3, 2), (13, 1), (19, 1)], [(2, 2), (3, 3), (13, 1), (19, 1)], 36, 280),
  (13, [(2, 2), (3, 1), (17, 1)], [(2, 2), (3, 1), (13, 1), (17, 1)], 8, 84),
  (14, [(5, 1)], [(2, 1), (5, 1), (7, 1)], 2, 12),
  (15, [(2, 1), (17, 1)], [(2, 1), (3, 1), (5, 1), (17, 1)], 4, 36),
  (16, [(2, 1), (3, 1), (7, 1), (13, 1)], [(2, 5), (3, 1), (7, 1), (13, 1)], 12, 168),
  (17, [(2, 1), (5, 1)], [(2, 1), (5, 1), (17, 1)], 2, 18),
  (18, [(2, 2), (3, 1), (5, 1)], [(2, 3), (3, 3), (5, 1)], 4, 60),
  (19, [(2, 3), (5, 1), (17, 1)], [(2, 3), (5, 1), (17, 1), (19, 1)], 16, 180),
  (20, [(2, 2), (3, 1), (5, 1)], [(2, 4), (3, 1), (5, 2)], 4, 62),
  (21, [(2, 1), (5, 1)], [(2, 1), (3, 1), (5, 1), (7, 1)], 2, 24),
  (22, [], [(2, 1), (11, 1)], 1, 6),
  (23, [(5, 1)], [(5, 1), (23, 1)], 2, 12),
  (24, [(2, 2), (7, 1), (13, 1)], [(2, 5), (3, 1), (7, 1), (13, 1)], 12, 168),
  (25, [(2, 4), (3, 1)], [(2, 4), (3, 1), (5, 2)], 4, 62),
  (26, [(2, 1), (17, 1)], [(2, 2), (13, 1), (17, 1)], 4, 42),
  (27, [(2, 3), (5, 1)], [(2, 3), (3, 3), (5, 1)], 4, 60),
  (28, [(11, 1), (41, 1)], [(2, 2), (7, 1), (11, 1), (41, 1)], 20, 168),
  (29, [(2, 3), (17, 1)], [(2, 3), (17, 1), (29, 1)], 8, 90),
  (30, [(17, 1)], [(2, 1), (3, 1), (5, 1), (17, 1)], 4, 36),
  (31, [(2, 1), (5, 1)], [(2, 1), (5, 1), (31, 1)], 2, 24),
  (32, [(3, 1), (7, 1), (13, 1)], [(2, 5), (3, 1), (7, 1), (13, 1)], 12, 168),
  (33, [(2, 1)], [(2, 1), (3, 1), (11, 1)], 1, 12),
  (34, [(5, 1)], [(2, 1), (5, 1), (17, 1)], 2, 18),
  (35, [(2, 1)], [(2, 1), (5, 1), (7, 1)], 1, 12),
  (36, [(7, 1), (727, 1)], [(2, 2), (3, 2), (7, 1), (727, 1)], 66, 728),
  (37, [(2, 1), (5, 1), (7, 1), (151, 1)], [(2, 1), (5, 1), (7, 1), (37, 1), (151, 1)], 60, 912),
  (38, [(2, 2), (3, 1), (5, 1), (17, 1)], [(2, 3), (3, 1), (5, 1), (17, 1), (19, 1)], 16, 360),
  (39, [(11, 1), (41, 1)], [(3, 1), (11, 1), (13, 1), (41, 1)], 20, 168),
  (40, [(2, 1), (5, 1)], [(2, 4), (5, 2)], 2, 31),
  (41, [(2, 2), (3, 1), (5, 1)], [(2, 2), (3, 1), (5, 1), (41, 1)], 4, 84),
  (42, [(5, 1)], [(2, 1), (3, 1), (5, 1), (7, 1)], 2, 24),
  (43, [(2, 1), (5, 1), (197, 1)], [(2, 1), (5, 1), (43, 1), (197, 1)], 28, 396),
  (44, [(2, 1), (3, 1), (19, 1)], [(2, 3), (3, 1), (11, 1), (19, 1)], 6, 120),
  (45, [(2, 1), (3, 1), (19, 1)], [(2, 1), (3, 3), (5, 1), (19, 1)], 6, 120),
  (46, [(17, 1)], [(2, 1), (17, 1), (23, 1)], 4, 36),
  (47, [(2, 1)], [(2, 1), (47, 1)], 1, 12),
  (48, [(2, 1), (3, 2), (13, 1), (19, 1)], [(2, 5), (3, 3), (13, 1), (19, 1)], 36, 840),
  (49, [(5, 1), (37, 1)], [(5, 1), (7, 2), (37, 1)], 12, 114),
  (50, [(2, 3)], [(2, 4), (5, 2)], 2, 31),
  (51, [(2, 1), (5, 1)], [(2, 1), (3, 1), (5, 1), (17, 1)], 2, 36),
  (52, [(17, 1)], [(2, 2), (13, 1), (17, 1)], 4, 42),
  (53, [(5, 1)], [(5, 1), (53, 1)], 2, 18),
  (54, [(2, 1), (3, 1), (7, 1), (13, 1)], [(2, 2), (3, 4), (7, 1), (13, 1)], 12, 308),
  (55, [(17, 1)], [(5, 1), (11, 1), (17, 1)], 4, 36),
  (56, [(3, 1), (5, 1), (19, 1)], [(2, 3), (3, 1), (5, 1), (7, 1), (19, 1)], 12, 240),
  (57, [(3, 2), (7, 1)], [(3, 3), (7, 1), (19, 1)], 6, 80),
  (58, [(2, 2), (3, 1), (17, 1)], [(2, 3), (3, 1), (17, 1), (29, 1)], 8, 180),
  (59, [(2, 3)], [(2, 3), (59, 1)], 2, 30),
  (60, [(2, 2), (3, 3), (5, 1)], [(2, 4), (3, 4), (5, 2)], 12, 341),
  (61, [(2, 4), (3, 1), (17, 1)], [(2, 4), (3, 1), (17, 1), (61, 1)], 16, 372),
  (62, [(5, 1)], [(2, 1), (5, 1), (31, 1)], 2, 24),
  (63, [(3, 1), (19, 1)], [(3, 3), (7, 1), (19, 1)], 6, 80),
  (64, [(2, 5), (3, 5), (19, 1)], [(2, 11), (3, 5), (19, 1)], 216, 5460),
  (65, [(11, 1), (251, 1)], [(5, 1), (11, 1), (13, 1), (251, 1)], 50, 504),
  (66, [], [(2, 1), (3, 1), (11, 1)], 1, 12),
  (67, [(5, 1), (101, 1)], [(5, 1), (67, 1), (101, 1)], 20, 204),
  (68, [(11, 1), (41, 1)], [(2, 2), (11, 1), (17, 1), (41, 1)], 20, 252),
  (69, [(5, 1)], [(3, 1), (5, 1), (23, 1)], 2, 24),
  (70, [], [(2, 1), (5, 1), (7, 1)], 1, 12),
  (71, [(2, 1), (5, 1)], [(2, 1), (5, 1), (71, 1)], 2, 36),
  (72, [(2, 4), (3, 1), (101, 1)], [(2, 7), (3, 3), (101, 1)], 40, 1020),
  (73, [(5, 1), (23, 1), (2663, 1)], [(5, 1), (23, 1), (73, 1), (2663, 1)], 484, 5328),
  (74, [(5, 1), (7, 1), (151, 1)], [(2, 1), (5, 1), (7, 1), (37, 1), (151, 1)], 60, 912),
  (75, [(2, 4), (3, 3)], [(2, 4), (3, 4), (5, 2)], 12, 341),
  (76, [(2, 1), (5, 1), (17, 1)], [(2, 3), (5, 1), (17, 1), (19, 1)], 8, 180),
  (77, [(5, 1)], [(5, 1), (7, 1), (11, 1)], 2, 24),
  (78, [(2, 1), (17, 1)], [(2, 2), (3, 1), (13, 1), (17, 1)], 4, 84),
  (79, [(3, 1), (19, 1)], [(3, 1), (19, 1), (79, 1)], 6, 80),
  (80, [(5, 1)], [(2, 4), (5, 2)], 2, 31),
  (81, [], [(3, 4)], 1, 11),
  (82, [(2, 1), (5, 1)], [(2, 2), (5, 1), (41, 1)], 2, 42),
  (83, [(2, 1), (3, 1), (7, 1), (13, 1)], [(2, 1), (3, 1), (7, 1), (13, 1), (83, 1)], 12, 336),
  (84, [(11, 1), (41, 1)], [(2, 2), (3, 1), (7, 1), (11, 1), (41, 1)], 20, 336),
  (85, [(2, 1)], [(2, 1), (5, 1), (17, 1)], 1, 18),
  (86, [(5, 1), (197, 1)], [(2, 1), (5, 1), (43, 1), (197, 1)], 28, 396),
  (87, [(2, 3), (17, 1)], [(2, 3), (3, 1), (17, 1), (29, 1)], 8, 180),
  (88, [(3, 1), (19, 1)], [(2, 3), (3, 1), (11, 1), (19, 1)], 6, 120),
  (89, [(2, 3), (5, 1)], [(2, 3), (5, 1), (89, 1)], 4, 90),
  (90, [(2, 2), (3, 1)], [(2, 3), (3, 3), (5, 1)], 2, 60),
  (91, [(2, 2), (3, 1)], [(2, 2), (3, 1), (7, 1), (13, 1)], 2, 56),
  (92, [(3, 1), (5, 1), (7, 1), (13, 1)], [(2, 2), (3, 1), (5, 1), (7, 1), (13, 1), (23, 1)], 24, 672),
  (93, [(2, 1), (5, 1)], [(2, 1), (3, 1), (5, 1), (31, 1)], 2, 48),
  (94, [], [(2, 1), (47, 1)], 1, 12),
  (95, [(2, 3), (17, 1)], [(2, 3), (5, 1), (17, 1), (19, 1)], 8, 180),
  (96, [(3, 2), (13, 1), (19, 1)], [(2, 5), (3, 3), (13, 1), (19, 1)], 36, 840),
  (97, [(2, 1), (5, 1)], [(2, 1), (5, 1), (97, 1)], 2, 42),
  (98, [(17, 1), (37, 1)], [(2, 1), (7, 2), (17, 1), (37, 1)], 24, 342),
  (99, [(5, 3)], [(3, 2), (5, 3), (11, 1)], 10, 156),
  (100, [(2, 2), (3, 1)], [(2, 4), (3, 1), (5, 2)], 2, 62),
  (101, [(2, 1), (31, 1), (271, 1)], [(2, 1), (31, 1), (101, 1), (271, 1)], 90, 1632),
  (102, [(5, 1)], [(2, 1), (3, 1), (5, 1), (17, 1)], 2, 36),
  (103, [(3, 2), (7, 1)], [(3, 2), (7, 1), (103, 1)], 6, 104),
  (104, [(2, 2), (3, 1), (17, 1)], [(2, 5), (3, 1), (13, 1), (17, 1)], 8, 252),
  (105, [(2, 1)], [(2, 1), (3, 1), (5, 1), (7, 1)], 1, 24),
  (106, [(17, 1)], [(2, 1), (17, 1), (53, 1)], 4, 54),
  (107, [(2, 1)], [(2, 1), (107, 1)], 1, 18),
  (108, [(2, 1), (5, 1)], [(2, 3), (3, 3), (5, 1)], 2, 60),
  (109, [(3, 1), (19, 1), (197, 1)], [(3, 1), (19, 1), (109, 1), (197, 1)], 84, 1320),
  (110, [(2, 1), (3, 1), (7, 1), (13, 1), (17, 1)], [(2, 2), (3, 1), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1)], 48, 2016),
  (111, [(2, 1), (5, 1), (7, 1), (151, 1)], [(2, 1), (3, 1), (5, 1), (7, 1), (37, 1), (151, 1)], 60, 1824),
  (112, [(2, 1), (11, 1), (41, 1)], [(2, 5), (7, 1), (11, 1), (41, 1)], 20, 504),
  (113, [(2, 1), (37, 1)], [(2, 1), (37, 1), (113, 1)], 6, 114),
  (114, [(2, 2), (3, 1), (5, 3)], [(2, 3), (3, 2), (5, 3), (19, 1)], 20, 780),
  (115, [], [(5, 1), (23, 1)], 1, 12),
  (116, [(2, 1), (17, 1)], [(2, 3), (17, 1), (29, 1)], 4, 90),
  (117, [(2, 5), (3, 1), (19, 1)], [(2, 5), (3, 3), (13, 1), (19, 1)], 24, 840),
  (118, [(2, 2), (3, 1)], [(2, 3), (3, 1), (59, 1)], 2, 60),
  (119, [], [(7, 1), (17, 1)], 1, 12),
  (120, [(2, 1), (5, 1)], [(2, 4), (3, 1), (5, 2)], 2, 62),
  (121, [(3, 1), (13, 1), (151, 1)], [(3, 1), (11, 2), (13, 1), (151, 1)], 60, 1064),
  (122, [(2, 3), (17, 1)], [(2, 4), (17, 1), (61, 1)], 8, 186),
  (123, [(2, 5), (5, 1)], [(2, 5), (3, 1), (5, 1), (41, 1)], 8, 252),
  (124, [(11, 1), (41, 1)], [(2, 2), (11, 1), (31, 1), (41, 1)], 20, 336),
  (125, [(2, 1), (3, 2), (7, 1), (17, 1)], [(2, 1), (3, 2), (5, 3), (7, 1), (17, 1)], 24, 936),
  (126, [(2, 2), (3, 1), (5, 1), (17, 1)], [(2, 3), (3, 3), (5, 1), (7, 1), (17, 1)], 16, 720),
  (127, [(2, 1), (5, 1)], [(2, 1), (5, 1), (127, 1)], 2, 48),
  (128, [(3, 1), (17, 1), (19, 1), (101, 1)], [(2, 7), (3, 1), (17, 1), (19, 1), (101, 1)], 240, 6120),
  (129, [(2, 1), (5, 1), (197, 1)], [(2, 1), (3, 1), (5, 1), (43, 1), (197, 1)], 28, 792),
  (130, [(5, 2), (181, 1)], [(2, 1), (5, 3), (13, 1), (181, 1)], 60, 1092),
  (131, [(5, 1), (197, 1)], [(5, 1), (131, 1), (197, 1)], 28, 396),
  (132, [(2, 1), (3, 2), (7, 1)], [(2, 3), (3, 3), (7, 1), (11, 1)], 6, 240),
  (133, [(2, 3), (5, 1)], [(2, 3), (5, 1), (7, 1), (19, 1)], 4, 120),
  (134, [(17, 1), (101, 1)], [(2, 1), (17, 1), (67, 1), (101, 1)], 40, 612),
  (135, [(2, 3)], [(2, 3), (3, 3), (5, 1)], 2, 60),
  (136, [(3, 1), (5, 1), (19, 1)], [(2, 3), (3, 1), (5, 1), (17, 1), (19, 1)], 12, 360),
  (137, [(2, 1), (31, 1), (1471, 1)], [(2, 1), (31, 1), (137, 1), (1471, 1)], 210, 4416),
  (138, [(17, 1)], [(2, 1), (3, 1), (17, 1), (23, 1)], 4, 72),
  (139, [(2, 2), (19, 1)], [(2, 2), (19, 1), (139, 1)], 6, 140),
  (140, [(2, 1), (3, 1), (19, 1)], [(2, 3), (3, 1), (5, 1), (7, 1), (19, 1)], 6, 240)
]

private def checkAll : Bool :=
  (List.range 141).all fun n =>
    decide (n = 0) ||
      match witnesses.getD (n - 1) (0, [], [], 0, 0) with
      | (n', Lk, Lkn, r1, r2) =>
        decide (n' = n) && validFact Lk && validFact Lkn &&
        decide (evalProd Lkn = evalProd Lk * n) &&
        decide (evalPhi Lk = r1 * r1) && decide (evalSig Lkn = r2 * r2)

set_option maxRecDepth 4000 in
private lemma checkAll_eq : checkAll = true := by rfl

end OMA.P_oeis_a259915_R1_H1

theorem OMA.solution : OMA.R_oeis_a259915_R1.H1 := by
  intro n hpos hle
  have hchk := OMA.P_oeis_a259915_R1_H1.checkAll_eq
  unfold OMA.P_oeis_a259915_R1_H1.checkAll at hchk
  rw [List.all_eq_true] at hchk
  have h := hchk n (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h0 | hok
  · omega
  · cases hget : OMA.P_oeis_a259915_R1_H1.witnesses.getD (n - 1) (0, [], [], 0, 0) with
    | mk n' rest =>
      rcases rest with ⟨Lk, Lkn, r1, r2⟩
      rw [hget] at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨⟨⟨_, hvk⟩, hvkn⟩, hprod⟩, h1⟩, h2⟩ := hok
      refine ⟨OMA.P_oeis_a259915_R1_H1.evalProd Lk,
        OMA.P_oeis_a259915_R1_H1.evalProd_pos Lk hvk, ?_, ?_⟩
      · refine ⟨r1, ?_⟩
        rw [OMA.P_oeis_a259915_R1_H1.totient_evalProd Lk hvk, h1]
      · refine ⟨r2, ?_⟩
        rw [← hprod, OMA.P_oeis_a259915_R1_H1.sigma_evalProd Lkn hvkn, h2]
