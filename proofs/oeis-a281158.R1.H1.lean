import OMAReductions.R_oeis_a281158_R1

open OMA.S_oeis_a281158

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283]

private lemma smallPrimes_cover : ∀ q < 284, q.Prime → q ∈ smallPrimes := by decide +kernel
private lemma smallPrimes_ge2 : ∀ q ∈ smallPrimes, 2 ≤ q := by decide +kernel

private def isPrimeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && smallPrimes.all (fun q => decide (p < q * q ∨ p % q ≠ 0))

private lemma isPrimeB_sound (p : ℕ) (hp : p < 80656) (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨hp2, hall⟩
  by_contra hnp
  have h1 : p ≠ 1 := by omega
  have hmf : p.minFac.Prime := Nat.minFac_prime h1
  have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hlt : p.minFac < 284 := by nlinarith
  have hmem : p.minFac ∈ smallPrimes := smallPrimes_cover p.minFac hlt hmf
  have hq := hall p.minFac hmem
  have hdvd : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)
  rcases hq with hlt2 | hne
  · nlinarith
  · exact hne hdvd

private lemma isPrimeB_complete (p : ℕ) (hp : p.Prime) : isPrimeB p = true := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hp.two_le, fun q hq => ?_⟩
  by_cases hlt : p < q * q
  · exact Or.inl hlt
  · right
    intro hmod
    have hq2 := smallPrimes_ge2 q hq
    rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl
    · omega
    · nlinarith

private lemma natAbs_sub_eq (n p : ℕ) (h : p ≤ n) : Int.natAbs ((n : ℤ) - (p : ℤ)) = n - p := by
  omega

private def witnesses : List ℕ := [
  3, 3, 5, 5, 3, 5, 3, 5, 5, 3, 3, 11, 7, 5, 11, 3, 7, 11, 5, 3,
  5, 3, 5, 5, 3, 13, 7, 5, 5, 5, 5, 11, 7, 5, 13, 5, 3, 7, 17, 3,
  3, 7, 5, 17, 5, 3, 7, 11, 7, 3, 13, 13, 5, 5, 3, 5, 17, 5, 7, 5,
  3, 3, 31, 7, 3, 29, 23, 5, 17, 11, 19, 11, 17, 5, 23, 5, 3, 7, 5, 5,
  5, 7, 17, 5, 3, 13, 11, 17, 5, 11, 3, 3, 5, 7, 5, 5, 11, 5, 5, 11,
  3, 11, 11, 37, 5, 3, 3, 5, 5, 11, 5, 7, 11, 17, 5, 3, 13, 5, 5, 11,
  5, 3, 5, 5, 3, 13, 3, 5, 7, 3, 3, 11, 37, 19, 31, 5, 11, 5, 5, 23,
  13, 3, 7, 19, 3, 3, 13, 31, 7, 11, 13, 3, 5, 7, 3, 23, 7, 31, 5, 13,
  3, 7, 7, 5, 13, 5, 7, 17, 7, 5, 13, 3, 5, 5, 5, 19, 11, 5, 5, 5,
  3, 3, 41, 7, 43, 13, 3, 11, 7, 11, 19, 7, 5, 17, 23, 3, 3
]

private def checkFrom : ℕ → List ℕ → Bool
  | _, [] => true
  | n, p :: rest =>
    decide (p < n ∧ p < 80656 ∧ n ^ 2 + (n - p) ^ 2 < 80656) &&
      isPrimeB p && isPrimeB (n ^ 2 + (n - p) ^ 2) &&
      (List.range p).all (fun q => !isPrimeB q || !isPrimeB (n ^ 2 + (n - q) ^ 2)) &&
      checkFrom (n + 1) rest

private lemma checkFrom_sound : ∀ (k : ℕ) (L : List ℕ),
    checkFrom k L = true →
    ∀ n : ℕ, k ≤ n → n < k + L.length → ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  intro k L
  induction L generalizing k with
  | nil => intro _ n h1 h2; simp at h2; omega
  | cons p tl ih =>
    intro h n h1 h2
    simp only [checkFrom, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
    rcases h with ⟨⟨⟨⟨⟨hpn, hpbd, hvalbd⟩, hpp⟩, hvalp⟩, hmin⟩, hrest⟩
    by_cases hnk : n = k
    · subst hnk
      refine ⟨p, ⟨⟨isPrimeB_sound p hpbd hpp, ?_⟩, ?_⟩, hpn⟩
      · rw [natAbs_sub_eq n p (by omega)]
        exact isPrimeB_sound _ hvalbd hvalp
      · intro q ⟨hqp, hqval⟩
        by_contra hlt
        have hqp_lt : q < p := by omega
        rw [natAbs_sub_eq n q (by omega)] at hqval
        rcases hmin q hqp_lt with h1' | h2'
        · rw [isPrimeB_complete q hqp] at h1'; cases h1'
        · rw [isPrimeB_complete _ hqval] at h2'; cases h2'
    · simp only [List.length_cons] at h2
      exact ih (k + 1) hrest n (by omega) (by omega)

private lemma witnesses_ok : checkFrom 4 witnesses = true := by decide +kernel
private lemma witnesses_len : witnesses.length = 197 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a281158_R1.H1 := by
  intro n hle hgt
  have h := checkFrom_sound 4 witnesses witnesses_ok n (by omega)
  rw [witnesses_len] at h
  exact h (by omega)
