import OMAReductions.R_oeis_a108393_R1

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499]

private lemma smallPrimes_cover : ∀ q < 501, q.Prime → q ∈ smallPrimes := by decide +kernel

private def isPrimeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && smallPrimes.all (fun q => decide (p < q * q ∨ p % q ≠ 0))

private lemma isPrimeB_sound (p : ℕ) (hp : p < 251001) (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨hp2, hall⟩
  by_contra hnp
  have h1 : p ≠ 1 := by omega
  have hmf : p.minFac.Prime := Nat.minFac_prime h1
  have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hlt : p.minFac < 501 := by nlinarith
  have hmem : p.minFac ∈ smallPrimes := smallPrimes_cover p.minFac hlt hmf
  have hq := hall p.minFac hmem
  have hdvd : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)
  rcases hq with hlt2 | hne
  · nlinarith
  · exact hne hdvd

private def witnesses : List ℕ := [
  0, 0, 1, 2, 0, 2, 0, 2, 0, 0, 0, 4, 0, 2, 0, 0, 0, 2, 0, 6, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 4, 0, 4, 0, 0, 0, 0, 0, 2, 0, 0, 0, 4, 0, 8, 0, 0, 0, 2, 0, 0,
  0, 0, 0, 10, 0, 0, 0, 0, 0, 6, 0, 10, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 2, 0,
  0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0,
  0, 10, 0, 2, 0, 0, 0, 10, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 8, 0, 0, 0, 16, 0, 0, 0, 0, 0, 2, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14,
  0, 4, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 10, 0,
  0, 0, 0, 0, 4, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 2, 0, 0, 0, 8, 0, 16,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0,
  0, 0, 8, 0, 4, 0, 0, 0, 2, 0, 0, 0, 0, 0, 10, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 14, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 10, 0, 6, 0, 0, 0,
  0, 0, 2, 0, 0, 0, 4, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 4, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 14,
  0, 0, 0, 8, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 2, 0,
  0, 0, 0, 0, 6, 0, 0, 0, 12, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0,
  0, 4, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 4, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 6, 0, 12, 0, 0, 0, 0, 0, 4, 0, 0, 0, 28, 0, 0, 0, 0, 0, 10,
  0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 6, 0, 2, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 4,
  0
]

private def checkFrom : ℕ → List ℕ → Bool
  | _, [] => true
  | p, k :: rest =>
    (decide (¬ p.Prime ∨ p = 23 ∨ p = 83 ∨ p = 113 ∨ p = 811) ||
      (decide (1 ≤ k ∧ p ^ 2 + k ^ 2 < (p + 1) ^ 2 ∧ p ^ 2 + k ^ 2 < 251001) &&
        isPrimeB (p ^ 2 + k ^ 2))) &&
      checkFrom (p + 1) rest

private lemma checkFrom_sound : ∀ (i : ℕ) (L : List ℕ),
    checkFrom i L = true →
    ∀ p : ℕ, i ≤ p → p < i + L.length →
      p.Prime → p ∉ ({23, 83, 113, 811} : Finset ℕ) →
      ∃ k : ℕ, 1 ≤ k ∧ (p ^ 2 + k ^ 2).Prime ∧ p ^ 2 + k ^ 2 < (p + 1) ^ 2 := by
  intro i L
  induction L generalizing i with
  | nil => intro _ p h1 h2; simp at h2; omega
  | cons k tl ih =>
    intro h p h1 h2 hp hne
    simp only [checkFrom, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hnow, hrest⟩
    by_cases hpi : p = i
    · subst hpi
      rcases hnow with hskip | ⟨⟨hk1, hlt, hbd⟩, hpr⟩
      · exfalso
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
        rcases hskip with hnp | rfl | rfl | rfl | rfl
        · exact hnp hp
        · exact hne.1 rfl
        · exact hne.2.1 rfl
        · exact hne.2.2.1 rfl
        · exact hne.2.2.2 rfl
      · exact ⟨k, hk1, isPrimeB_sound _ hbd hpr, hlt⟩
    · simp only [List.length_cons] at h2
      exact ih (i + 1) hrest p (by omega) (by omega) hp hne

private lemma witnesses_ok : checkFrom 0 witnesses = true := by decide +kernel
private lemma witnesses_len : witnesses.length = 501 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a108393_R1.H1 := by
  intro p hle hp hne
  have h := checkFrom_sound 0 witnesses witnesses_ok p (Nat.zero_le p)
  rw [witnesses_len] at h
  exact h (by omega) hp hne
