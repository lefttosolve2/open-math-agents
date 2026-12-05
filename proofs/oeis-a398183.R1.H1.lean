import OMAReductions.R_oeis_a398183_R1

private def isPrime440 (p : ℕ) : Bool :=
  p == 2 || p == 3 || p == 5 || p == 7 || p == 11 || p == 13 || p == 17 || p == 19 ||
  (2 ≤ p && p < 441 && p % 2 != 0 && p % 3 != 0 && p % 5 != 0 && p % 7 != 0 &&
    p % 11 != 0 && p % 13 != 0 && p % 17 != 0 && p % 19 != 0)

private lemma isPrime440_sound {p : ℕ} (h : isPrime440 p = true) : p.Prime := by
  unfold isPrime440 at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h
  rcases h with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) |
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨h2, hlt⟩, hm2⟩, hm3⟩, hm5⟩, hm7⟩, hm11⟩, hm13⟩, hm17⟩, hm19⟩
  · decide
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
    have hq_le : p.minFac ≤ 20 := by nlinarith
    have hq_ge : 2 ≤ p.minFac := hq_prime.two_le
    have hq_mod : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd hq_dvd
    interval_cases q : p.minFac
    all_goals first | omega | (exfalso; revert hq_prime; decide)

private def wits : List (ℕ × ℕ) :=
  [(3, 7), (3, 5), (5, 7), (3, 7), (3, 5), (5, 7), (3, 7), (5, 11), (7, 11), (3, 13), (3, 5), (5, 7), (7, 19), (3, 11), (5, 11), (3, 7), (3, 5), (5, 7), (3, 7), (5, 11), (7, 11), (3, 13), (5, 11), (7, 13), (3, 19), (3, 5), (5, 7), (7, 31), (3, 11), (5, 11), (3, 7), (3, 5), (5, 7), (7, 13), (3, 11), (5, 11), (3, 7), (5, 17), (7, 11), (3, 13), (5, 11), (7, 13), (19, 31), (3, 11), (5, 13), (3, 7), (3, 5), (5, 7), (3, 7), (3, 5), (5, 7), (3, 7), (5, 11), (7, 11), (13, 19), (11, 17), (13, 17), (19, 31), (3, 17), (5, 19), (3, 7), (5, 23), (7, 11), (3, 13), (3, 5), (5, 7), (7, 19), (11, 17), (11, 13), (3, 13), (3, 5), (5, 7), (7, 19), (3, 11), (5, 11), (7, 13), (3, 17), (5, 11), (3, 7), (5, 23), (7, 11), (3, 13), (5, 11), (7, 13), (3, 19), (3, 5), (5, 7), (7, 31), (11, 17), (11, 13), (3, 13), (3, 5), (5, 7), (3, 7), (3, 5), (5, 7), (7, 13), (11, 17), (11, 13), (13, 19), (3, 17), (5, 17), (7, 19), (23, 29), (11, 23), (13, 31), (3, 29), (5, 17), (3, 7), (3, 5), (5, 7), (3, 7), (5, 11), (7, 11), (3, 13), (3, 5), (5, 7), (7, 19), (11, 17), (11, 13), (3, 13), (5, 17), (7, 17), (3, 19), (5, 11), (7, 13), (3, 37), (5, 11), (7, 13), (3, 31), (3, 5), (5, 7), (7, 37), (3, 11), (5, 11), (3, 7), (3, 5), (5, 7), (7, 13), (11, 23), (11, 13), (3, 13), (5, 17), (7, 17), (19, 31), (11, 23), (13, 23), (31, 37), (3, 17), (5, 19), (3, 7), (3, 5), (5, 7), (3, 7), (5, 11), (7, 11), (13, 19), (11, 17), (13, 17), (19, 61), (3, 17), (5, 19), (7, 31), (3, 23), (5, 11), (7, 13), (29, 53), (11, 17), (3, 13), (3, 5), (5, 7), (3, 7), (5, 11), (7, 11), (3, 13), (5, 11), (7, 13), (19, 31), (3, 11), (5, 13), (7, 37), (3, 17), (5, 11), (7, 13), (3, 23), (5, 11), (3, 7), (5, 29), (7, 11), (3, 13), (5, 11), (7, 13), (19, 31), (3, 11)]

private def checkWits : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | n, (p, q) :: rest =>
    decide (p < q) && decide (q ≤ n) &&
      isPrime440 p && isPrime440 q &&
      isPrime440 (2 * n - p) && isPrime440 (2 * n - q) &&
      checkWits (n + 1) rest

set_option maxRecDepth 2048 in
private lemma checkWits_ok : checkWits 7 wits = true := by decide

set_option maxRecDepth 2048 in
private lemma wits_len : wits.length = 194 := by decide

private lemma extract_wit :
    ∀ (base : ℕ) (L : List (ℕ × ℕ)), checkWits base L = true →
      ∀ (k : ℕ) (_hk : k < L.length),
        ∃ p q : ℕ, p < q ∧
          OMA.S_oeis_a398183.hasGoldbachPartner (base + k) p ∧
          OMA.S_oeis_a398183.hasGoldbachPartner (base + k) q
  | _, [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | base, (p, q) :: rest, hc, 0, _ => by
      simp only [checkWits, Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with ⟨⟨⟨⟨⟨⟨hpq, hqn⟩, hp⟩, hq⟩, h2p⟩, h2q⟩, _⟩
      exact ⟨p, q, hpq,
        ⟨by omega, isPrime440_sound hp, by simpa using isPrime440_sound h2p⟩,
        ⟨by omega, isPrime440_sound hq, by simpa using isPrime440_sound h2q⟩⟩
  | base, (_, _) :: rest, hc, k + 1, hk => by
      simp only [checkWits, Bool.and_eq_true] at hc
      have hrec := extract_wit (base + 1) rest hc.2 k (by simpa using hk)
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using hrec

private lemma no_two_3 :
    ¬ ∃ p q : ℕ, p < q ∧
      OMA.S_oeis_a398183.hasGoldbachPartner 3 p ∧
      OMA.S_oeis_a398183.hasGoldbachPartner 3 q := by
  rintro ⟨p, q, hpq, ⟨hple, hpp, hp2⟩, ⟨hqle, hqp, _⟩⟩
  have hp2ge : 2 ≤ p := hpp.two_le
  interval_cases p
  · exact absurd hp2 (by decide)
  · omega

private lemma no_two_4 :
    ¬ ∃ p q : ℕ, p < q ∧
      OMA.S_oeis_a398183.hasGoldbachPartner 4 p ∧
      OMA.S_oeis_a398183.hasGoldbachPartner 4 q := by
  rintro ⟨p, q, hpq, ⟨hple, hpp, hp2⟩, ⟨hqle, hqp, _⟩⟩
  have hp2ge : 2 ≤ p := hpp.two_le
  interval_cases p
  · exact absurd hp2 (by decide)
  · have hq4 : q = 4 := by omega
    subst hq4
    exact absurd hqp (by decide)
  · omega

private lemma no_two_6 :
    ¬ ∃ p q : ℕ, p < q ∧
      OMA.S_oeis_a398183.hasGoldbachPartner 6 p ∧
      OMA.S_oeis_a398183.hasGoldbachPartner 6 q := by
  rintro ⟨p, q, hpq, ⟨hple, hpp, hp2⟩, ⟨hqle, hqp, _⟩⟩
  have hp2ge : 2 ≤ p := hpp.two_le
  interval_cases p
  · exact absurd hp2 (by decide)
  · exact absurd hp2 (by decide)
  · exact absurd hpp (by decide)
  · have hq6 : q = 6 := by omega
    subst hq6
    exact absurd hqp (by decide)
  · omega

theorem OMA.solution : OMA.R_oeis_a398183_R1.H1 := by
  intro n hle h3
  constructor
  · intro hno
    by_contra hne
    push_neg at hne
    rcases hne with ⟨h3', h4', h6'⟩
    by_cases h5 : n = 5
    · subst h5
      exact hno ⟨3, 5, by omega,
        ⟨by omega, by decide, by decide⟩,
        ⟨by omega, by decide, by decide⟩⟩
    · have hge7 : 7 ≤ n := by omega
      have hk : n - 7 < wits.length := by rw [wits_len]; omega
      have hw := extract_wit 7 wits checkWits_ok (n - 7) hk
      have hn : 7 + (n - 7) = n := by omega
      rw [hn] at hw
      exact hno hw
  · rintro (rfl | rfl | rfl)
    · exact no_two_3
    · exact no_two_4
    · exact no_two_6
