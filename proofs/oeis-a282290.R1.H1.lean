import OMAReductions.R_oeis_a282290_R1

open OMA.S_oeis_a282290

private def sqPrimes : List ℕ := [2, 3, 5, 7, 11, 13]

private lemma sqPrimes_cover : ∀ q < 15, q.Prime → q ∈ sqPrimes := by decide +kernel

private def isSqFreeB (m : ℕ) : Bool :=
  decide (1 < m) && sqPrimes.all (fun p => decide (m % (p * p) ≠ 0))

private lemma isSqFreeB_sound (m : ℕ) (hm : m ≤ 200) (h : isSqFreeB m = true) :
    IsSquarefreeGtOne m := by
  simp only [isSqFreeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨hgt1, hall⟩
  refine ⟨hgt1, ?_⟩
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdvd
  have hle : p * p ≤ m := Nat.le_of_dvd (by omega) hdvd
  have hlt : p < 15 := by nlinarith
  have hmem : p ∈ sqPrimes := sqPrimes_cover p hlt hp
  exact hall p hmem (Nat.mod_eq_zero_of_dvd hdvd)

private lemma proper_prime_pow (p e : ℕ) (hp : p.Prime) (he : 2 ≤ e) : IsProperPrimePow (p ^ e) := by
  refine ⟨(isPrimePow_pow_iff (by omega)).mpr hp.isPrimePow, ?_⟩
  intro hpr
  have hdvd : p ∣ p ^ e := dvd_pow_self p (by omega)
  have hlt : p < p ^ e := by
    have h2 : p * p ≤ p ^ e := by
      calc p * p = p ^ 2 := by ring
        _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
    have := hp.two_le
    nlinarith
  rcases hpr.eq_one_or_self_of_dvd p hdvd with h1 | h2
  · exact hp.ne_one h1
  · omega

private def witnesses : List (ℕ × ℕ) := [
  (2, 2), (2, 2), (2, 2), (3, 2), (2, 3), (2, 2), (2, 2), (3, 2), (2, 2), (2, 2), (2, 2), (3, 2), (2, 2), (2, 3), (2, 2),
  (3, 2), (2, 2), (2, 2), (2, 2), (3, 2), (2, 3), (2, 2), (2, 3), (3, 2), (2, 2), (2, 2), (2, 2), (5, 2), (2, 2), (2, 2),
  (2, 2), (3, 2), (2, 2), (2, 2), (2, 2), (3, 2), (2, 2), (2, 2), (2, 2), (3, 2), (2, 3), (2, 2), (2, 2), (3, 2), (2, 4),
  (2, 3), (2, 2), (3, 2), (2, 2), (2, 4), (2, 2), (3, 2), (2, 2), (2, 2), (2, 2), (3, 2), (2, 2), (2, 2), (2, 3), (3, 2),
  (2, 2), (2, 2), (2, 2), (5, 2), (2, 2), (2, 2), (2, 2), (3, 2), (2, 2), (2, 2), (2, 3), (3, 2), (2, 2), (2, 2), (2, 2),
  (5, 2), (2, 3), (2, 2), (2, 2), (3, 2), (2, 2), (2, 2), (2, 2), (3, 2), (2, 2), (2, 3), (2, 2), (3, 2), (2, 2), (2, 2),
  (2, 2), (3, 2), (2, 2), (2, 3), (2, 3), (3, 2), (2, 2), (2, 2), (2, 2), (5, 2), (2, 2), (2, 2), (2, 2), (3, 2), (2, 2),
  (2, 2), (2, 2), (3, 2), (2, 2), (2, 2), (2, 2), (3, 2), (2, 3), (2, 2), (2, 2), (3, 2), (2, 4), (2, 2), (2, 2), (3, 2),
  (2, 4), (2, 3), (2, 2), (3, 2), (2, 2), (2, 2), (2, 2), (3, 2), (2, 2), (2, 2), (2, 3), (3, 2), (2, 2), (2, 2), (2, 2),
  (5, 2), (2, 2), (2, 2), (2, 2), (3, 2), (2, 2), (2, 2), (2, 3), (3, 2), (2, 2), (2, 3), (2, 2), (5, 2), (2, 3), (2, 2),
  (2, 2), (3, 2), (2, 2), (2, 2), (2, 2), (3, 2), (2, 2), (2, 3), (2, 2), (3, 2), (2, 2), (2, 2), (2, 2), (3, 2), (2, 3),
  (2, 2), (2, 3), (3, 2), (2, 2), (2, 2), (3, 2), (5, 2), (2, 2), (2, 2), (2, 2), (5, 2), (2, 2), (2, 2), (2, 2), (3, 2),
  (2, 2), (2, 2), (2, 2), (3, 2), (2, 3), (2, 2), (2, 2), (3, 2), (2, 2), (2, 2), (2, 2), (3, 2)
]

private def checkFrom : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | n, (p, e) :: rest =>
    decide (p.Prime ∧ 2 ≤ e ∧ p ^ e ≤ n ∧ n - p ^ e ≤ 200) &&
      isSqFreeB (n - p ^ e) && checkFrom (n + 1) rest

private lemma checkFrom_sound : ∀ (k : ℕ) (L : List (ℕ × ℕ)),
    checkFrom k L = true →
    ∀ n : ℕ, k ≤ n → n < k + L.length → 0 < a n := by
  intro k L
  induction L generalizing k with
  | nil => intro _ n h1 h2; simp at h2; omega
  | cons hd tl ih =>
    rcases hd with ⟨p, e⟩
    intro h n h1 h2
    simp only [checkFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨hp, he, hle, hsuble⟩, hsq⟩, hrest⟩
    by_cases hnk : n = k
    · subst hnk
      unfold a
      apply Finset.card_pos.mpr
      refine ⟨p ^ e, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        proper_prime_pow p e hp he, isSqFreeB_sound _ hsuble hsq⟩⟩
    · simp only [List.length_cons] at h2
      exact ih (k + 1) hrest n (by omega) (by omega)

private lemma witnesses_ok : checkFrom 9 witnesses = true := by decide +kernel
private lemma witnesses_len : witnesses.length = 192 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a282290_R1.H1 := by
  intro n hle hgt
  have h := checkFrom_sound 9 witnesses witnesses_ok n (by omega)
  rw [witnesses_len] at h
  exact h (by omega)
