import OMAReductions.R_oeis_a391563_R1

private def isPrime360 (p : ℕ) : Bool :=
  p == 2 || p == 3 || p == 5 || p == 7 || p == 11 || p == 13 || p == 17 ||
  (2 ≤ p && p < 361 && p % 2 != 0 && p % 3 != 0 && p % 5 != 0 && p % 7 != 0 &&
    p % 11 != 0 && p % 13 != 0 && p % 17 != 0)

private lemma isPrime360_sound {p : ℕ} (h : isPrime360 p = true) : p.Prime := by
  unfold isPrime360 at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h
  rcases h with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | ⟨⟨⟨⟨⟨⟨⟨⟨h2, hlt⟩, hm2⟩, hm3⟩, hm5⟩, hm7⟩, hm11⟩, hm13⟩, hm17⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · by_contra hnp
    have hq_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hq_sq : p.minFac * p.minFac ≤ p := by
      have := Nat.minFac_sq_le_self (by omega) hnp
      simpa [sq] using this
    have hq_dvd : p.minFac ∣ p := Nat.minFac_dvd p
    have hq_le : p.minFac ≤ 18 := by nlinarith
    have hq_ge : 2 ≤ p.minFac := hq_prime.two_le
    have hq_mod : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd hq_dvd
    interval_cases q : p.minFac
    all_goals first | omega | (exfalso; revert hq_prime; decide)

private def revPairs : List (ℕ × ℕ) :=
  [(11, 11), (41, 14), (7, 7), (61, 16), (3, 3), (43, 34), (2, 2), (5, 5), (241, 142), (13, 31), (83, 38), (31, 13), (47, 74), (17, 71)]

private lemma revPairs_ok :
    ∀ x ∈ revPairs, x.1.Prime ∧ Nat.ofDigits 10 (Nat.digits 10 x.1).reverse = x.2 := by
  intro x hx
  simp only [revPairs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨isPrime360_sound (by decide), by decide⟩

private def wits : List (ℕ × ℕ) :=
  [(5, 2), (2, 0), (3, 0), (13, 6), (5, 0), (3, 1), (7, 0), (5, 1), (13, 2), (7, 1), (11, 0), (7, 3), (13, 0), (11, 1), (19, 2), (13, 1), (17, 0), (13, 3), (19, 0), (17, 1), (29, 4), (19, 1), (23, 0), (19, 3), (29, 2), (23, 1), (31, 2), (23, 3), (29, 0), (7, 5), (31, 0), (29, 1), (37, 2), (31, 1), (43, 4), (31, 3), (37, 0), (47, 6), (43, 2), (37, 1), (41, 0), (37, 3), (43, 0), (41, 1), (53, 4), (43, 1), (47, 0), (43, 3), (53, 2), (47, 1), (59, 4), (47, 3), (53, 0), (31, 5), (59, 2), (53, 1), (61, 2), (53, 3), (59, 0), (37, 5), (61, 0), (59, 1), (67, 2), (61, 1), (73, 4), (61, 3), (67, 0), (41, 10), (73, 2), (67, 1), (71, 0), (67, 3), (73, 0), (71, 1), (79, 2), (73, 1), (83, 7), (73, 3), (79, 0), (89, 6), (89, 4), (79, 1), (83, 0), (79, 3), (89, 2), (83, 1), (67, 9), (83, 3), (89, 0), (67, 5), (97, 7), (89, 1), (97, 2), (89, 3), (103, 4), (73, 5), (97, 0), (107, 6), (103, 2), (97, 1), (101, 0), (97, 3), (103, 0), (101, 1), (109, 2), (103, 1), (107, 0), (103, 3), (109, 0), (107, 1), (109, 11), (109, 1), (113, 0), (109, 3), (113, 11), (113, 1), (97, 9), (113, 3), (127, 4), (97, 5), (127, 7), (131, 6), (127, 2), (101, 5), (131, 7), (103, 5), (127, 0), (137, 6), (137, 4), (127, 1), (131, 0), (127, 3), (137, 2), (131, 1), (139, 2), (131, 3), (137, 0), (7, 8), (139, 0), (137, 1), (149, 4), (139, 1), (151, 4), (139, 3), (149, 2), (83, 12), (151, 2), (157, 6), (149, 0), (127, 5), (151, 0), (149, 1), (157, 2), (151, 1), (163, 4), (151, 3), (157, 0), (167, 6), (163, 2), (157, 1), (167, 7), (157, 3), (163, 0), (173, 6), (173, 4), (163, 1), (167, 0), (163, 3), (173, 2), (167, 1), (179, 4), (167, 3), (173, 0), (151, 5), (179, 2), (173, 1), (181, 2), (173, 3), (179, 0), (157, 5), (181, 0), (179, 1), (191, 4), (181, 1), (193, 4), (181, 3), (191, 2), (197, 6), (193, 2), (167, 5), (191, 0), (61, 8), (193, 0), (191, 1), (199, 2), (193, 1), (197, 0), (193, 3), (199, 0), (197, 1), (181, 9), (199, 1), (211, 4), (199, 3), (211, 7), (179, 10), (211, 2), (181, 10), (149, 13), (79, 8), (211, 0), (149, 12), (193, 9), (211, 1), (223, 4), (211, 3), (223, 7), (227, 6), (223, 2), (197, 5), (229, 4), (199, 5), (223, 0), (233, 6), (229, 2), (223, 1), (227, 0), (223, 3), (229, 0), (227, 1), (239, 4), (229, 1), (233, 0), (229, 3), (239, 2), (233, 1), (241, 2), (233, 3), (239, 0), (109, 8), (241, 0), (239, 1), (251, 4), (241, 1), (251, 7), (241, 3), (251, 2), (257, 6), (257, 4), (227, 5), (251, 0), (229, 5), (257, 2), (251, 1), (263, 4), (251, 3), (257, 0), (127, 8), (263, 2), (257, 1), (269, 4), (257, 3), (263, 0), (241, 5), (269, 2), (263, 1), (271, 2), (263, 3), (269, 0), (139, 8), (271, 0), (269, 1), (277, 2), (271, 1), (283, 4), (271, 3), (277, 0), (251, 10), (283, 2), (277, 1), (281, 0), (277, 3), (283, 0), (281, 1), (293, 4), (283, 1), (293, 7), (283, 3), (293, 2)]

private def checkWits : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | n, (p, idx) :: rest =>
    match revPairs[idx]? with
    | some (_, rev) => isPrime360 p && (p + rev == n) && checkWits (n + 1) rest
    | none => false

set_option maxRecDepth 2048 in
private lemma checkWits_ok : checkWits 12 wits = true := by decide

set_option maxRecDepth 2048 in
private lemma wits_len : wits.length = 289 := by decide

private lemma extract_wit :
    ∀ (base : ℕ) (L : List (ℕ × ℕ)), checkWits base L = true →
      ∀ (k : ℕ) (hk : k < L.length),
        ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
          p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = base + k
  | _, [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | base, (p, idx) :: rest, hc, 0, _ => by
      simp only [checkWits] at hc
      cases hget : revPairs[idx]? with
      | none => simp [hget] at hc
      | some x =>
        rcases x with ⟨r, rev⟩
        simp only [hget, Bool.and_eq_true, beq_iff_eq] at hc
        rcases hc with ⟨⟨hp, hsum⟩, _⟩
        have hmem : (r, rev) ∈ revPairs := List.mem_of_getElem? hget
        rcases revPairs_ok (r, rev) hmem with ⟨hrp, hrev⟩
        exact ⟨p, r, isPrime360_sound hp, hrp, by rw [hrev, hsum, Nat.add_zero]⟩
  | base, (p, idx) :: rest, hc, k + 1, hk => by
      simp only [checkWits] at hc
      cases hget : revPairs[idx]? with
      | none => simp [hget] at hc
      | some x =>
        rcases x with ⟨r, rev⟩
        simp only [hget, Bool.and_eq_true] at hc
        have hrec := extract_wit (base + 1) rest hc.2 k (by simpa using hk)
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using hrec

theorem OMA.solution : OMA.R_oeis_a391563_R1.H1 := by
  intro n hle h12
  have hk : n - 12 < wits.length := by rw [wits_len]; omega
  have h := extract_wit 12 wits checkWits_ok (n - 12) hk
  have hn : 12 + (n - 12) = n := by omega
  simpa [hn] using h
