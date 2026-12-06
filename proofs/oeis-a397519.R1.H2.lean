import OMAReductions.R_oeis_a397519_R1

-- Credit: @manolosake
-- uses note #1272029
-- The cutoff argument of @survexman and @ANaka, by induction on the bound.

open OMA.S_oeis_a397519

private lemma cutoff (a : ℕ → ℕ) (fresh : ∀ n, ∀ r < n, a r ≠ a n) (k : ℕ) :
    ∃ N, ∀ n ≥ N, k ≤ a n := by
  induction k with
  | zero => exact ⟨0, fun n _ => Nat.zero_le (a n)⟩
  | succ k ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases hk : ∃ j, a j = k
    · obtain ⟨j, hj⟩ := hk
      refine ⟨max N (j + 1), fun n hn => ?_⟩
      have h := hN n (by omega)
      have hne := fresh n j (by omega)
      omega
    · refine ⟨N, fun n hn => ?_⟩
      have h := hN n hn
      have hne : a n ≠ k := fun he => hk ⟨n, he⟩
      omega

theorem OMA.solution : OMA.R_oeis_a397519_R1.H2 := by
  intro a ha m compatible
  by_contra missing
  obtain ⟨N, hN⟩ := cutoff a (fun n => (ha n).1.1) (m + 1)
  obtain ⟨n, hn, ok⟩ := compatible N
  have eligible : Eligible a n m := ⟨fun r _ he => missing ⟨r, he⟩, ok⟩
  exact Nat.not_succ_le_self m (le_trans (hN n hn) ((ha n).2 eligible))
