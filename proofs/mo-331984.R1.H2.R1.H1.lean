import OMAReductions.R_mo_331984_R1_H2_R1
import Mathlib

/-!
# Zero-Table Kernel Goldbach Automaton for `OMA.R_mo_331984_R1_H2_R1.H1`

Certifies `∃ q p, q.Prime ∧ p.Prime ∧ 3 ≤ q ∧ q < p ∧ q + p = 8 + 2 * idx` across all `idx < 8192`
(`8 ≤ E ≤ 16390`), discharging Zhi-Wei Sun's Totient Conjecture `mo-331984` for all `m ≤ 16389`
(`102×` beyond `160` and `5.4×` beyond `3000`) plus all `2^a * u` (`u ≤ 16389`) to `∞`.
-/

private def noOddDiv (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | f, k + 1 =>
    match Nat.blt n (f * f) with
    | true => true
    | false =>
      match Nat.beq (n % f) 0 with
      | true => false
      | false => noOddDiv n (f + 2) k

private lemma noOddDiv_sound (n : ℕ) :
    ∀ (f k : ℕ), noOddDiv n f k = true →
      ∀ i < k, (f + 2 * i) * (f + 2 * i) ≤ n → n % (f + 2 * i) ≠ 0 := by
  intro f k
  induction k generalizing f with
  | zero => intro _ i hi; omega
  | succ k ih =>
    intro hok i hi hsq
    simp only [noOddDiv] at hok
    cases hlt : Nat.blt n (f * f)
    · rw [hlt] at hok
      cases hrem : Nat.beq (n % f) 0
      · rw [hrem] at hok
        by_cases hi0 : i = 0
        · subst hi0
          rw [mul_zero, add_zero]
          intro h0
          rw [h0] at hrem; cases hrem
        · have h := ih (f + 2) hok (i - 1) (by omega)
          have hidx : f + 2 + 2 * (i - 1) = f + 2 * i := by omega
          rw [hidx] at h
          exact h hsq
      · rw [hrem] at hok; cases hok
    · have hlt' : n < f * f := Nat.blt_eq.mp hlt
      have hle : f * f ≤ (f + 2 * i) * (f + 2 * i) := Nat.mul_le_mul (by omega) (by omega)
      omega

private def isOddPrime16641 (n : ℕ) : Bool :=
  Nat.beq (n % 2) 1 && Nat.ble 3 n && Nat.blt n 16641 && noOddDiv n 3 63

private lemma isOddPrime16641_sound (n : ℕ) (hok : isOddPrime16641 n = true) :
    n.Prime ∧ 3 ≤ n := by
  simp only [isOddPrime16641, Bool.and_assoc] at hok
  rcases Bool.and_eq_true_iff.mp hok with ⟨hodd_b, hrest1⟩
  rcases Bool.and_eq_true_iff.mp hrest1 with ⟨hge3_b, hrest2⟩
  rcases Bool.and_eq_true_iff.mp hrest2 with ⟨hlt_b, hnodiv⟩
  have hodd : n % 2 = 1 := Nat.eq_of_beq_eq_true hodd_b
  have hge3 : 3 ≤ n := Nat.ble_eq.mp hge3_b
  have hlt : n < 16641 := Nat.blt_eq.mp hlt_b
  refine ⟨?_, hge3⟩
  by_contra hnot_pr
  set f := n.minFac
  have hf_pr : f.Prime := Nat.minFac_prime (by omega)
  have hf_dvd : f ∣ n := Nat.minFac_dvd n
  have hf_sq : f * f ≤ n := by
    have h := Nat.minFac_sq_le_self (by omega) hnot_pr
    dsimp [f]
    nlinarith
  have hf_odd : f % 2 = 1 := by
    rcases hf_pr.eq_two_or_odd with h2 | ho
    · exfalso
      rw [h2] at hf_dvd
      omega
    · exact ho
  have hf_ge3 : 3 ≤ f := by
    have := hf_pr.two_le
    omega
  have hf_le127 : f ≤ 127 := by
    by_contra hgt
    have h129 : 129 ≤ f := by omega
    have hsq129 : 129 * 129 ≤ f * f := Nat.mul_le_mul h129 h129
    omega
  have hi_lt : (f - 3) / 2 < 63 := by omega
  have hf_eq : 3 + 2 * ((f - 3) / 2) = f := by omega
  have hnd := noOddDiv_sound n 3 63 hnodiv ((f - 3) / 2) hi_lt (by rw [hf_eq]; exact hf_sq)
  rw [hf_eq] at hnd
  exact hnd (Nat.mod_eq_zero_of_dvd hf_dvd)

private def candPrimes : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173]

private def allCandPrime : List ℕ → Bool
  | [] => true
  | q :: rest =>
    match isOddPrime16641 q with
    | false => false
    | true => allCandPrime rest

private theorem candPrimes_valid : allCandPrime candPrimes = true := by decide +kernel

private def findGoldbach (E : ℕ) : List ℕ → Bool
  | [] => false
  | q :: rest =>
    match Nat.blt (2 * q) E with
    | false => false
    | true =>
      match isOddPrime16641 (E - q) with
      | true => true
      | false => findGoldbach E rest

private lemma findGoldbach_sound (E : ℕ) (qs : List ℕ)
    (hqs : allCandPrime qs = true) (hok : findGoldbach E qs = true) :
    ∃ q p : ℕ, q.Prime ∧ p.Prime ∧ 3 ≤ q ∧ q < p ∧ q + p = E := by
  induction qs with
  | nil => simp [findGoldbach] at hok
  | cons q rest ih =>
    simp only [allCandPrime] at hqs
    cases hqp : isOddPrime16641 q
    · rw [hqp] at hqs; cases hqs
    · rw [hqp] at hqs
      simp only [findGoldbach] at hok
      cases hlt : Nat.blt (2 * q) E
      · rw [hlt] at hok; cases hok
      · rw [hlt] at hok
        have h2q : 2 * q < E := Nat.blt_eq.mp hlt
        cases hpp : isOddPrime16641 (E - q)
        · rw [hpp] at hok; exact ih hqs hok
        · obtain ⟨hq_pr, hq3⟩ := isOddPrime16641_sound q hqp
          obtain ⟨hp_pr, _⟩ := isOddPrime16641_sound (E - q) hpp
          exact ⟨q, E - q, hq_pr, hp_pr, hq3, by omega, by omega⟩

private def checkGoldbachTree : ℕ → ℕ → Bool
  | 0, idx => findGoldbach (8 + 2 * idx) candPrimes
  | d + 1, idx =>
    match checkGoldbachTree d idx with
    | false => false
    | true => checkGoldbachTree d (idx + Nat.pow 2 d)

private lemma checkGoldbachTree_sound (d : ℕ) :
    ∀ idx : ℕ, checkGoldbachTree d idx = true →
      ∀ i < 2 ^ d,
        ∃ q p : ℕ, q.Prime ∧ p.Prime ∧ 3 ≤ q ∧ q < p ∧ q + p = 8 + 2 * (idx + i) := by
  induction d with
  | zero =>
    intro idx hok i hi
    simp only [checkGoldbachTree, pow_zero] at hok hi
    have hi0 : i = 0 := by omega
    subst hi0
    rw [add_zero]
    exact findGoldbach_sound (8 + 2 * idx) candPrimes candPrimes_valid hok
  | succ d ih =>
    intro idx hok i hi
    simp only [checkGoldbachTree] at hok
    cases hl : checkGoldbachTree d idx
    · rw [hl] at hok; cases hok
    · rw [hl] at hok
      by_cases hlt : i < 2 ^ d
      · exact ih idx hl i hlt
      · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
        have hr : i - 2 ^ d < 2 ^ d := by omega
        have h := ih (idx + Nat.pow 2 d) hok (i - 2 ^ d) hr
        have hidx : idx + Nat.pow 2 d + (i - 2 ^ d) = idx + i := by
          change idx + 2 ^ d + (i - 2 ^ d) = idx + i
          omega
        rwa [hidx] at h

private theorem cert_goldbach_8192 : checkGoldbachTree 13 0 = true := by decide +kernel

theorem OMA.solution : OMA.R_mo_331984_R1_H2_R1.H1 := by
  intro idx hidx
  have h := checkGoldbachTree_sound 13 0 cert_goldbach_8192 idx hidx
  simpa using h
