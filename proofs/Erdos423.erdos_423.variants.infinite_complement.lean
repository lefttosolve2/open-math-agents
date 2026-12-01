import FormalConjectures.ErdosProblems.«423»

open Erdos423 Finset Filter

theorem OMA.solution : type_of% @Erdos423.erdos_423.variants.infinite_complement := by
  intro a ha hfin
  have hnd := erdos_423.variants.nondecreasing a ha
  obtain ⟨M, hM⟩ := not_forall.mp (ha.infinite_compl_of_unbounded · hfin)
  simp [eventually_atTop] at hM
  obtain ⟨c, N, hlin⟩ := converges_of_monotone_of_bounded (f := fun n => a (n + 1) - (n + 1))
    (fun _ _ h => hnd _ _ (by omega) (by omega)) (c := M) fun n => by
      obtain ⟨k, hk, h⟩ := hM (n + 1); have := hnd _ k (by omega) hk; omega
  replace hlin (n) (hn : N < n) : a n = n + c := by
    have := hlin (n - 1) (by omega); rw [Nat.sub_add_cancel (by omega)] at this
    have := ha.le_apply n (by omega); omega
  have hsum (k j') (hk : N < k) (hkj : k ≤ j') : 2 * ∑ l ∈ Ico k j', a l + (k + c) ^ 2 + j' = (j' + c) ^ 2 + k := by
    induction j', hkj using Nat.le_induction with
    | base => simp
    | succ j' hkj ih => rw [sum_Ico_succ_top hkj, hlin j' (by omega)]; linarith
  obtain ⟨m, hm⟩ := exists_gt (∑ l ∈ Ico 1 (N + 1), a l + (N + 1 + c) ^ 2 + N + c + 3)
  have hmt : m < 2 ^ m := Nat.lt_two_pow_self
  have := Nat.le_self_pow two_ne_zero (2 ^ m)
  obtain ⟨i, j, hi, hij, -, heq⟩ := (ha.2.2 (2 * (2 ^ m) ^ 2 - c) (by omega)).1
  rw [hlin _ (by omega), Nat.sub_add_cancel (by omega), ← Ico_add_one_right_eq_Icc] at heq
  have hj : N < j := by
    by_contra! h
    have := sum_le_sum_of_subset (f := a) (Ico_subset_Ico hi (by omega : j + 1 ≤ N + 1))
    omega
  by_cases hNi : N < i
  · have := hsum i (j + 1) hNi (by omega)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    have hfac : (d + 2) * (2 * i + 2 * c + d + 1) = 2 ^ (2 * m + 2) := by
      rw [pow_succ, pow_succ, pow_mul']; linarith
    obtain ⟨p, -, hp⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro _ hfac)
    obtain ⟨q, -, hq⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro_left _ hfac)
    cases p <;> cases q <;> simp [pow_succ] at hp hq <;> omega
  · have := sum_le_sum_of_subset (f := a) (Ico_subset_Ico_left (b := N + 1) hi)
    have := sum_Ico_consecutive a (by omega : i ≤ N + 1) (by omega : N + 1 ≤ j + 1)
    have := hsum (N + 1) (j + 1) (by omega) (by omega)
    rcases le_or_gt (2 * 2 ^ m) (j + c) with h | h
    · nlinarith [Nat.mul_le_mul h h, Nat.zero_le (∑ l ∈ Ico i (N + 1), a l)]
    · nlinarith [Nat.mul_le_mul_right (j + c + 2 * 2 ^ m) h]
