import OMAReductions.R_oeis_a257317_R1

open OMA.S_oeis_a257317

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

private lemma smallPrimes_cover : ∀ q < 53, q.Prime → q ∈ smallPrimes := by decide +kernel

private def isPrimeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && smallPrimes.all (fun q => decide (p < q * q ∨ p % q ≠ 0))

private lemma isPrimeB_sound (p : ℕ) (hp : p < 2809) (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨hp2, hall⟩
  by_contra hnp
  have h1 : p ≠ 1 := by omega
  have hmf : p.minFac.Prime := Nat.minFac_prime h1
  have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hlt : p.minFac < 53 := by nlinarith
  have hmem : p.minFac ∈ smallPrimes := smallPrimes_cover p.minFac hlt hmf
  have hq := hall p.minFac hmem
  have hdvd : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)
  rcases hq with hlt2 | hne
  · nlinarith
  · exact hne hdvd

private def witnesses : List (ℕ × ℕ) := [
  (2, 4), (2, 6), (2, 10), (2, 14), (4, 14), (2, 20), (4, 20), (2, 24), (4, 24), (6, 24), (2, 34), (2, 36),
  (4, 36), (6, 36), (2, 46), (2, 50), (4, 50), (6, 50), (10, 50), (2, 60), (2, 64), (2, 66), (4, 66), (6, 66),
  (2, 76), (2, 80), (4, 80), (6, 80), (10, 80), (2, 90), (2, 94), (6, 90), (6, 94), (2, 104), (4, 104), (6, 104),
  (10, 104), (2, 116), (4, 116), (6, 116), (10, 116), (14, 116), (36, 94), (20, 116), (34, 104), (2, 140), (4, 140), (2, 144),
  (4, 144), (6, 144), (2, 154), (14, 144), (6, 154), (20, 144), (14, 154), (24, 144), (20, 154), (2, 174), (4, 174), (6, 174),
  (10, 174), (14, 174), (2, 190), (20, 174), (6, 190), (2, 200), (4, 200), (2, 206), (4, 206), (6, 206), (2, 214), (14, 206),
  (2, 220), (20, 206), (6, 220), (24, 206), (14, 220), (36, 200), (20, 220), (36, 206), (24, 220), (50, 200), (36, 214), (50, 206),
  (36, 220), (60, 200), (50, 214), (60, 206), (50, 220), (2, 270), (2, 274), (2, 276), (4, 276), (6, 276), (2, 286), (14, 276),
  (6, 286), (2, 294), (4, 294), (6, 294), (10, 294), (14, 294), (24, 286), (20, 294), (46, 270), (24, 294), (36, 286), (50, 276),
  (34, 294), (36, 294), (50, 286), (60, 276), (2, 340), (2, 344), (4, 344), (2, 350), (4, 350), (2, 354), (4, 354), (6, 354),
  (2, 364), (14, 354), (6, 364), (20, 354), (14, 364), (24, 354), (20, 364), (2, 384), (4, 384), (6, 384), (10, 384), (14, 384),
  (36, 364), (20, 384), (64, 344), (2, 410), (4, 410), (6, 410), (10, 410), (14, 410), (60, 364), (2, 426), (2, 430), (2, 434),
  (4, 434), (2, 440), (4, 440), (6, 440), (10, 440), (14, 440), (24, 430), (20, 440), (34, 426), (24, 440), (34, 434), (36, 434),
  (34, 440), (2, 476), (4, 476), (6, 476), (2, 484), (14, 476), (6, 484), (2, 494), (2, 496), (6, 494), (6, 496), (14, 494),
  (14, 496), (20, 494), (20, 496), (24, 494), (24, 496), (50, 476), (34, 494), (36, 494), (36, 496), (2, 536), (4, 536), (2, 540),
  (4, 540), (6, 540), (10, 540), (14, 540), (2, 556), (20, 540), (6, 556), (2, 566), (4, 566), (6, 566), (2, 574), (14, 566),
  (6, 574), (20, 566), (14, 574), (24, 566), (20, 574), (2, 596), (4, 596), (6, 596), (10, 596), (14, 596), (36, 574), (20, 596),
  (60, 556), (24, 596), (50, 574), (2, 624), (4, 624), (6, 624), (10, 624), (14, 624), (46, 596), (2, 644), (4, 644), (2, 650),
  (4, 650), (6, 650), (10, 650), (14, 650), (90, 574), (2, 666), (4, 666), (6, 666), (2, 676), (14, 666), (6, 676), (20, 666),
  (14, 676), (24, 666), (2, 694), (2, 696), (4, 696), (2, 704), (4, 704), (2, 710), (4, 710), (2, 714), (4, 714), (6, 714),
  (10, 714), (14, 714), (34, 696), (20, 714), (34, 704), (24, 714), (34, 710), (2, 746), (4, 746), (6, 746), (10, 746), (2, 756),
  (4, 756), (6, 756), (10, 756), (2, 770), (4, 770), (6, 770), (10, 770), (2, 780), (4, 780), (6, 780), (10, 780), (2, 794),
  (4, 794), (6, 794), (10, 794), (14, 794), (64, 746), (20, 794), (34, 780), (24, 794), (64, 756), (66, 756), (34, 794), (36, 794),
  (64, 770), (66, 770), (46, 794), (50, 794), (64, 780), (66, 780), (2, 850), (60, 794), (6, 850), (66, 794), (14, 850), (2, 864),
  (4, 864), (6, 864), (10, 864), (14, 864), (206, 676), (20, 864), (2, 886), (24, 864), (6, 886), (2, 896), (4, 896), (6, 896)
]

private def checkFrom : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | n, (xa, xb) :: rest =>
    let a := xa / 3
    let b := xb / 3
    decide (a ≠ b ∧ (a % 2 = 0 ∨ b % 2 = 0) ∧ n = a + b ∧
      3 * xa + 1 < 2809 ∧ 3 * xb + 1 < 2809) &&
      isPrimeB (3 * xa - 1) && isPrimeB (3 * xa + 1) &&
      isPrimeB (3 * xb - 1) && isPrimeB (3 * xb + 1) &&
      checkFrom (n + 1) rest

private lemma checkFrom_sound : ∀ (k : ℕ) (L : List (ℕ × ℕ)),
    checkFrom k L = true →
    ∀ n : ℕ, k ≤ n → n < k + L.length →
      ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ n = a + b := by
  intro k L
  induction L generalizing k with
  | nil => intro _ n h1 h2; simp at h2; omega
  | cons hd tl ih =>
    rcases hd with ⟨xa, xb⟩
    intro h n h1 h2
    simp only [checkFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨hne, hpar, heq, hba, hbb⟩, hp1⟩, hp2⟩, hp3⟩, hp4⟩, hrest⟩
    by_cases hnk : n = k
    · subst hnk
      refine ⟨xa / 3, xb / 3,
        ⟨xa, isPrimeB_sound _ (by omega) hp1, isPrimeB_sound _ hba hp2, rfl⟩,
        ⟨xb, isPrimeB_sound _ (by omega) hp3, isPrimeB_sound _ hbb hp4, rfl⟩,
        hne, ?_, heq⟩
      rcases hpar with ha | hb
      · exact Or.inl (Nat.even_iff.mpr ha)
      · exact Or.inr (Nat.even_iff.mpr hb)
    · simp only [List.length_cons] at h2
      exact ih (k + 1) hrest n (by omega) (by omega)

private lemma witnesses_ok : checkFrom 1 witnesses = true := by decide +kernel
private lemma witnesses_len : witnesses.length = 300 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a257317_R1.H1 := by
  intro n hle hpos
  have h := checkFrom_sound 1 witnesses witnesses_ok n hpos
  rw [witnesses_len] at h
  exact h (by omega)
