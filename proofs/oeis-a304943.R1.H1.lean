import OMAReductions.R_oeis_a304943_R1

open OMA.S_oeis_a304943

private def sqPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17]

private lemma sqPrimes_cover : ∀ q < 18, q.Prime → q ∈ sqPrimes := by decide +kernel

private def isSqFreeB (m : ℕ) : Bool :=
  decide (0 < m) && sqPrimes.all (fun p => decide (m % (p * p) ≠ 0))

private lemma isSqFreeB_sound (m : ℕ) (hm : m ≤ 300) (h : isSqFreeB m = true) : Squarefree m := by
  simp only [isSqFreeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨hpos, hall⟩
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdvd
  have hle : p * p ≤ m := Nat.le_of_dvd hpos hdvd
  have hlt : p < 18 := by nlinarith
  have hmem : p ∈ sqPrimes := sqPrimes_cover p hlt hp
  exact hall p hmem (Nat.mod_eq_zero_of_dvd hdvd)

private def witnesses : List ℕ := [
  2, 4, 2, 4, 2, 4, 2, 4, 6, 5, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 6,
  5, 6, 8, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 6, 5, 2, 4, 6, 5,
  2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 6, 5, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 6,
  5, 2, 4, 2, 4, 7, 5, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 6, 5,
  2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 6, 5, 2, 4, 6, 5, 2, 4, 6,
  5, 2, 4, 2, 4, 2, 4, 2, 4, 6, 5, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 6, 5, 2, 4,
  2, 4, 7, 5, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 6, 5, 6, 8, 2, 4, 7,
  5, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 6, 5, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4,
  2, 4, 2, 4, 2, 4, 6, 5, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 6,
  5, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 6, 5, 6, 8, 2, 4, 2, 4,
  2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 6, 5, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 6,
  5, 2, 4, 6, 5, 2, 4, 2, 4, 2, 4, 2, 4, 6, 5, 2, 4, 2, 4, 2, 4, 6, 5, 2
]

private def checkFrom : ℕ → List ℕ → Bool
  | _, [] => true
  | n, k :: rest =>
    decide (0 < trib k ∧ trib k < n ∧ (n - trib k) % 2 = 1 ∧ n - trib k ≤ 300) &&
      isSqFreeB (n - trib k) && checkFrom (n + 1) rest

private lemma checkFrom_sound : ∀ (i : ℕ) (L : List ℕ),
    checkFrom i L = true →
    ∀ n : ℕ, i ≤ n → n < i + L.length →
      ∃ k : ℕ, 0 < trib k ∧ trib k < n ∧ Odd (n - trib k) ∧ Squarefree (n - trib k) := by
  intro i L
  induction L generalizing i with
  | nil => intro _ n h1 h2; simp at h2; omega
  | cons k tl ih =>
    intro h n h1 h2
    simp only [checkFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨htpos, htlt, hodd, hle⟩, hsq⟩, hrest⟩
    by_cases hni : n = i
    · subst hni
      exact ⟨k, htpos, htlt, Nat.odd_iff.mpr hodd, isSqFreeB_sound _ hle hsq⟩
    · simp only [List.length_cons] at h2
      exact ih (i + 1) hrest n (by omega) (by omega)

private lemma witnesses_ok : checkFrom 2 witnesses = true := by decide +kernel
private lemma witnesses_len : witnesses.length = 299 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a304943_R1.H1 := by
  intro n hle hgt
  have h := checkFrom_sound 2 witnesses witnesses_ok n (by omega)
  rw [witnesses_len] at h
  exact h (by omega)
