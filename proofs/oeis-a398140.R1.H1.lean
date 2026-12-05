import OMAReductions.R_oeis_a398140_R1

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

private def dvd4 (d m : ℕ) : Bool :=
  m % d == 0 || (m + 1) % d == 0 || (m + 2) % d == 0 || (m + 3) % d == 0

private lemma dvd_prod_of_dvd4 {d m : ℕ} (h : dvd4 d m = true) :
    d ∣ m * (m + 1) * (m + 2) * (m + 3) := by
  unfold dvd4 at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((h0 | h1) | h2) | h3)
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h1) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h2) _) _
  · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h3) _

private lemma not_dvd_prod_of_dvd4_false {q m : ℕ} (hq : q.Prime) (h : dvd4 q m = false) :
    ¬ q ∣ m * (m + 1) * (m + 2) * (m + 3) := by
  unfold dvd4 at h
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
  rcases h with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  intro hd
  rcases hq.dvd_mul.mp hd with h012 | h3'
  · rcases hq.dvd_mul.mp h012 with h01 | h2'
    · rcases hq.dvd_mul.mp h01 with h0' | h1'
      · exact h0 (Nat.mod_eq_zero_of_dvd h0')
      · exact h1 (Nat.mod_eq_zero_of_dvd h1')
    · exact h2 (Nat.mod_eq_zero_of_dvd h2')
  · exact h3 (Nat.mod_eq_zero_of_dvd h3')

private def wits : List (ℕ × ℕ) :=
  [(7, 11), (7, 11), (5, 11), (11, 17), (11, 17), (11, 23), (11, 71), (5, 37), (7, 37), (7, 19), (13, 19), (17, 19), (5, 7), (17, 79), (7, 13), (7, 41), (7, 41), (5, 7), (11, 17), (11, 17), (11, 17), (7, 11), (5, 11), (7, 11), (17, 89), (11, 13), (11, 13), (5, 7), (7, 19), (7, 19), (7, 19), (11, 19), (5, 7), (13, 97), (13, 101), (7, 11), (7, 17), (5, 13), (11, 13), (11, 13), (11, 13), (11, 53), (5, 53), (7, 11), (7, 11), (13, 37), (13, 37), (5, 7), (11, 19), (7, 19), (7, 13), (7, 13), (5, 7), (11, 13), (13, 17), (13, 17), (7, 11), (5, 11), (7, 31), (11, 31), (11, 31), (11, 127), (5, 7), (7, 13), (7, 13), (7, 11), (17, 19), (5, 7), (13, 19), (11, 17), (7, 17), (7, 17), (5, 17), (11, 23), (11, 23), (11, 47), (17, 47), (5, 11), (7, 11), (7, 11), (11, 29), (11, 29), (5, 7), (11, 37), (7, 37), (7, 19), (7, 17), (5, 7), (13, 17), (19, 31), (17, 31), (7, 13), (5, 13), (7, 53), (11, 23), (11, 23), (11, 23), (5, 7), (7, 11), (7, 11), (7, 11), (13, 83), (5, 7), (11, 13), (11, 13), (7, 13), (7, 17), (5, 19), (11, 29), (13, 29), (13, 29), (13, 59), (5, 11), (7, 59), (7, 89), (11, 13), (11, 13), (5, 7), (11, 13), (7, 23), (7, 11), (7, 11), (5, 7), (13, 17), (11, 19), (11, 19), (7, 19), (5, 97), (7, 13), (11, 13), (11, 13), (17, 197), (5, 7), (7, 11), (7, 11), (7, 67), (11, 29)]

private def checkWits : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | m, (q, p) :: rest =>
    isPrime360 q && isPrime360 p && decide (q < p) &&
      dvd4 p m && !dvd4 q m && checkWits (m + 1) rest

set_option maxRecDepth 2048 in
private lemma checkWits_ok : checkWits 64 wits = true := by decide

set_option maxRecDepth 2048 in
private lemma wits_len : wits.length = 137 := by decide

private lemma extract_wit :
    ∀ (base : ℕ) (L : List (ℕ × ℕ)), checkWits base L = true →
      ∀ (k : ℕ) (hk : k < L.length),
        ¬ OMA.S_oeis_a398140.PC ((base + k) * (base + k + 1) * (base + k + 2) * (base + k + 3))
  | _, [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | base, (q, p) :: rest, hc, 0, _ => by
      simp only [checkWits, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
      rcases hc with ⟨⟨⟨⟨⟨hq, hp⟩, hqp⟩, hpd⟩, hqnd⟩, _⟩
      intro hpc
      have hqp' : q.Prime := isPrime360_sound hq
      have hpp' : p.Prime := isPrime360_sound hp
      have hq_dvd := hpc p q hpp' hqp' hqp (by simpa using dvd_prod_of_dvd4 hpd)
      exact not_dvd_prod_of_dvd4_false hqp' hqnd (by simpa using hq_dvd)
  | base, (q, p) :: rest, hc, k + 1, hk => by
      simp only [checkWits, Bool.and_eq_true] at hc
      have hrec := extract_wit (base + 1) rest hc.2 k (by simpa using hk)
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using hrec

theorem OMA.solution : OMA.R_oeis_a398140_R1.H1 := by
  intro m hle _ hpc
  by_contra hgt
  push_neg at hgt
  have hk : m - 64 < wits.length := by rw [wits_len]; omega
  have h := extract_wit 64 wits checkWits_ok (m - 64) hk
  have hm : 64 + (m - 64) = m := by omega
  rw [hm] at h
  exact h hpc
