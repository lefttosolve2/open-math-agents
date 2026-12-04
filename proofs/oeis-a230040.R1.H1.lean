import OMAReductions.R_oeis_a230040_R1

open OMA.S_oeis_a230040

private def isPrime200 (p : ℕ) : Bool :=
  2 ≤ p && (List.range' 2 14).all (fun d => d * d > p || p % d != 0)

private theorem isPrime200_iff {p : ℕ} (hp200 : p ≤ 200) : isPrime200 p = true ↔ p.Prime := by
  constructor
  · intro h
    simp only [isPrime200, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    by_contra hnp
    have hm_prime := Nat.minFac_prime (by omega : p ≠ 1)
    have hm_dvd := Nat.minFac_dvd p
    have hm_sq : p.minFac * p.minFac ≤ p := by
      simpa only [sq] using Nat.minFac_sq_le_self (by omega : 0 < p) hnp
    have hm_ge2 : 2 ≤ p.minFac := hm_prime.two_le
    have hm_lt : p.minFac < 16 := by nlinarith
    have hm_mem : p.minFac ∈ List.range' 2 14 := List.mem_range'.mpr ⟨p.minFac - 2, by omega, by omega⟩
    have hc := h.2 p.minFac hm_mem
    have hmod : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd hm_dvd
    rcases hc with hgt | hne
    · omega
    · exact hne hmod
  · intro hp
    simp only [isPrime200, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, bne_iff_ne, ne_eq]
    refine ⟨hp.two_le, fun d hd => ?_⟩
    rw [List.mem_range'] at hd
    by_cases hgt : p < d * d
    · left; simp [hgt]
    · right
      intro hmod
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
      have hdd : d * d ≤ p := Nat.le_of_not_lt hgt
      have hp2 : 2 ≤ p := hp.two_le
      rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl
      · omega
      · nlinarith

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151]

private theorem smallPrimes_complete {q : ℕ} (hq155 : q ≤ 155) (hq : q.Prime) :
    q ∈ smallPrimes := by
  have hall : ((List.range 156).filter isPrime200).all (fun d => d ∈ smallPrimes) = true := by
    set_option maxRecDepth 4096 in
    decide
  have hmem : q ∈ (List.range 156).filter isPrime200 := by
    rw [List.mem_filter, List.mem_range]
    exact ⟨by omega, (isPrime200_iff (by omega)).mpr hq⟩
  simpa only [decide_eq_true_eq] using (List.all_eq_true.mp hall) q hmem

private def isPrime24k (p : ℕ) : Bool :=
  2 ≤ p && smallPrimes.all (fun d => d * d > p || p % d != 0)

private theorem isPrime24k_sound {p : ℕ} (hp24k : p ≤ 24000) (h : isPrime24k p = true) :
    p.Prime := by
  simp only [isPrime24k, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  by_contra hnp
  have hm_prime := Nat.minFac_prime (by omega : p ≠ 1)
  have hm_dvd := Nat.minFac_dvd p
  have hm_sq : p.minFac * p.minFac ≤ p := by
    simpa only [sq] using Nat.minFac_sq_le_self (by omega : 0 < p) hnp
  have hm_le : p.minFac ≤ 155 := by nlinarith
  have hm_mem := smallPrimes_complete hm_le hm_prime
  have hc := h.2 p.minFac hm_mem
  have hmod : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd hm_dvd
  rcases hc with hgt | hne
  · omega
  · exact hne hmod

private def isSG24k (p : ℕ) : Bool :=
  2 * p + 1 ≤ 24000 && isPrime24k p && isPrime24k (2 * p + 1)

private theorem isSG24k_sound {p : ℕ} (h : isSG24k p = true) : IsSophieGermain p := by
  simp only [isSG24k, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hbd, h1⟩, h2⟩
  exact ⟨isPrime24k_sound (by omega) h1, isPrime24k_sound hbd h2⟩

private def wits230040 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(3, 1, 1, 1), (4, 1, 1, 2), (5, 1, 2, 2), (6, 1, 1, 4), (7, 1, 1, 5), (8, 1, 2, 5), (9, 1, 1, 7), (10, 1, 2, 7), (11, 1, 1, 9), (12, 1, 2, 9), (13, 1, 5, 7), (14, 1, 4, 9), (15, 1, 5, 9), (16, 1, 1, 14), (17, 1, 1, 15), (18, 1, 2, 15), (19, 1, 4, 14), (20, 1, 4, 15), (21, 1, 1, 19), (22, 1, 2, 19), (23, 1, 7, 15), (24, 1, 1, 22), (25, 1, 2, 22), (26, 15, 2, 9), (27, 1, 4, 22), (28, 1, 5, 22), (29, 1, 9, 19), (30, 1, 7, 22), (31, 1, 1, 29), (32, 1, 1, 30), (33, 1, 2, 30), (34, 1, 1, 32), (35, 1, 2, 32), (36, 1, 5, 30), (37, 1, 4, 32), (38, 1, 5, 32), (39, 1, 9, 29), (40, 1, 7, 32), (41, 1, 1, 39), (42, 1, 1, 40), (43, 1, 2, 40), (44, 1, 1, 42), (45, 1, 2, 42), (46, 1, 5, 40), (47, 1, 4, 42), (48, 1, 5, 42), (49, 1, 1, 47), (50, 1, 2, 47), (51, 1, 1, 49), (52, 1, 2, 49), (53, 1, 5, 47), (54, 1, 4, 49), (55, 1, 5, 49), (56, 1, 15, 40), (57, 1, 7, 49), (58, 1, 15, 42), (59, 1, 9, 49), (60, 1, 19, 40), (61, 1, 30, 30), (62, 1, 1, 60), (63, 1, 2, 60), (64, 1, 14, 49), (65, 1, 4, 60), (66, 1, 5, 60), (67, 1, 19, 47), (68, 1, 7, 60), (69, 1, 19, 49), (70, 1, 9, 60), (71, 1, 30, 40), (72, 1, 1, 70), (73, 1, 2, 70), (74, 1, 1, 72), (75, 1, 2, 72), (76, 1, 1, 74), (77, 1, 2, 74), (78, 1, 5, 72), (79, 1, 4, 74), (80, 1, 5, 74), (81, 1, 40, 40), (82, 1, 7, 74), (83, 1, 22, 60), (84, 1, 1, 82), (85, 1, 2, 82), (86, 1, 15, 70), (87, 1, 1, 85), (88, 1, 2, 85), (89, 1, 14, 74), (90, 1, 4, 85), (91, 1, 5, 85), (92, 1, 9, 82), (93, 1, 7, 85), (94, 1, 19, 74), (95, 1, 9, 85), (96, 60, 4, 32), (97, 1, 14, 82), (98, 1, 15, 82), (99, 1, 49, 49), (100, 1, 14, 85), (101, 1, 1, 99), (102, 1, 2, 99), (103, 1, 30, 72), (104, 1, 4, 99), (105, 1, 5, 99), (106, 15, 42, 49), (107, 1, 7, 99), (108, 1, 22, 85), (109, 1, 1, 107), (110, 1, 2, 107), (111, 1, 1, 109), (112, 1, 1, 110), (113, 1, 2, 110), (114, 1, 4, 109), (115, 1, 4, 110), (116, 1, 1, 114), (117, 1, 2, 114), (118, 1, 7, 110), (119, 1, 4, 114), (120, 1, 5, 114), (121, 1, 60, 60), (122, 1, 1, 120), (123, 1, 2, 120), (124, 1, 9, 114), (125, 1, 4, 120), (126, 1, 1, 124), (127, 1, 2, 124), (128, 1, 7, 120), (129, 1, 1, 127), (130, 1, 2, 127), (131, 1, 60, 70), (132, 1, 4, 127), (133, 1, 5, 127), (134, 1, 9, 124), (135, 1, 7, 127), (136, 1, 15, 120), (137, 1, 1, 135), (138, 1, 2, 135), (139, 1, 14, 124), (140, 1, 4, 135), (141, 1, 5, 135), (142, 1, 14, 127), (143, 1, 7, 135), (144, 1, 19, 124), (145, 1, 9, 135), (146, 1, 60, 85), (147, 1, 19, 127), (148, 1, 40, 107), (149, 1, 39, 109), (150, 1, 14, 135)]

private def ok230040 (t : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (n, x, y, z) := t
  x + y + z == n && y ≤ z &&
    isSG24k (6 * x - 1) && isSG24k (6 * y - 1) && isSG24k (6 * z - 1) &&
    isSG24k (6 * x * y - 1) && isSG24k (6 * x * z - 1)

private theorem wits_fst : wits230040.map Prod.fst = List.range' 3 148 := by
  set_option maxRecDepth 4096 in
  decide

private theorem wits_ok : wits230040.all ok230040 = true := by
  set_option maxRecDepth 4096 in
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a230040_R1.H1 := by
  intro n hn1 hn2
  have hm : n ∈ List.range' 3 148 := List.mem_range'.mpr ⟨n - 3, by omega, by omega⟩
  rw [← wits_fst, List.mem_map] at hm
  obtain ⟨⟨n', x, y, z⟩, ht, hEq⟩ := hm
  dsimp at hEq
  subst hEq
  have hok := (List.all_eq_true.mp wits_ok) _ ht
  simp only [ok230040, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨hsum, hyz⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
  exact ⟨x, y, z, hsum, hyz, isSG24k_sound h1, isSG24k_sound h2, isSG24k_sound h3,
    isSG24k_sound h4, isSG24k_sound h5⟩
