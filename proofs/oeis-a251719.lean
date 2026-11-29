import OMAStatements.S_oeis_a251719
import Mathlib

/-!
OEIS A251719 (Karttunen's comment, under its proviso). Write `f = A250474`. If `f` is strictly
increasing on `n ≥ 1`, then `f k ≥ k`, the defining set of `a m` is a nonempty up-set of `[1, ∞)`,
and `a m ≤ k ↔ m < f k` for `k ≥ 1`. Everything follows: `a` is nondecreasing, `a m = n` exactly
for `f (n-1) ≤ m < f n` (`n ≥ 2`), `a m = 1` for `m < f 1 = 4`, `a (f n) = n + 1`, and the number
of `m` with `a m = n` is `f n - f (n-1)`.
-/

open OMA.S_oeis_a251719 in
theorem OMA.solution : type_of% @OMA.S_oeis_a251719.main := by
  intro H
  have hf1 : A250474 1 = 4 := by
    have hp : OMA.S_oeis_a251719.prime 1 = 2 := by
      simp [OMA.S_oeis_a251719.prime, Nat.nth_prime_zero_eq_two]
    show lpfCount (OMA.S_oeis_a251719.prime 1) = 4
    rw [hp]
    unfold lpfCount
    have hiff : ∀ k ∈ Finset.Icc 1 (2 ^ 3),
        (2 ∣ k ∧ ∀ q ∈ Finset.range 2, q.Prime → ¬ q ∣ k) ↔ 2 ∣ k := by
      intro k _
      constructor
      · exact fun h => h.1
      · intro h
        refine ⟨h, fun q hq hqp => ?_⟩
        have hq2 : q < 2 := Finset.mem_range.1 hq
        interval_cases q
        · exact absurd hqp Nat.not_prime_zero
        · exact absurd hqp Nat.not_prime_one
    rw [Finset.filter_congr hiff]
    decide
  have hmono : ∀ i j, 1 ≤ i → i ≤ j → A250474 i ≤ A250474 j := by
    intro i j hi hij
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih => exact le_trans ih (H j (by omega)).le
  have hge : ∀ k, 1 ≤ k → k ≤ A250474 k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rw [hf1]; norm_num
    | succ k hk ih => have := H k hk; omega
  have hne : ∀ m, ({k : ℕ | 1 ≤ k ∧ m < A250474 k} : Set ℕ).Nonempty := fun m =>
    ⟨m + 1, by omega, by have := hge (m+1) (by omega); omega⟩
  have hmem : ∀ m, 1 ≤ a m ∧ m < A250474 (a m) := fun m => Nat.sInf_mem (hne m)
  have hle : ∀ m k, 1 ≤ k → (a m ≤ k ↔ m < A250474 k) := by
    intro m k hk
    constructor
    · intro h
      have hm := hmem m
      exact lt_of_lt_of_le hm.2 (hmono _ _ hm.1 h)
    · intro h
      exact Nat.sInf_le ⟨hk, h⟩
  have ha1 : ∀ j, j < 4 → a j = 1 := by
    intro j hj
    have h1 := (hle j 1 le_rfl).2 (by rw [hf1]; exact hj)
    have h2 := (hmem j).1
    omega
  refine ⟨⟨?_, ?_⟩, ⟨ha1 1 (by norm_num), ha1 2 (by norm_num), ha1 3 (by norm_num), ?_⟩, ?_⟩
  · intro n _
    have h := hmem (n + 1)
    exact (hle n (a (n+1)) h.1).2 (by have := h.2; omega)
  · intro m hm
    rcases Nat.eq_or_lt_of_le hm with h | h
    · subst h
      exact ⟨1, le_rfl, ha1 1 (by norm_num)⟩
    · refine ⟨A250474 (m - 1), by have := hge (m-1) (by omega); omega, ?_⟩
      have hH := H (m-1) (by omega)
      rw [show m - 1 + 1 = m by omega] at hH
      have h1 : a (A250474 (m-1)) ≤ m := (hle _ m (by omega)).2 hH
      have h2 : ¬ a (A250474 (m-1)) ≤ m - 1 := by
        rw [hle _ (m-1) (by omega)]
        exact lt_irrefl _
      omega
  · intro n hn
    constructor
    · have h1 : a (A250474 n) ≤ n + 1 := (hle _ (n+1) (by omega)).2 (H n hn)
      have h2 : ¬ a (A250474 n) ≤ n := by
        rw [hle _ n hn]
        exact lt_irrefl _
      omega
    · intro m _ hmlt
      have := (hle m n hn).2 hmlt
      omega
  · intro n hn
    have hset : {m : ℕ | 1 ≤ m ∧ a m = n} =
        ↑(Finset.Ico (A250474 (n-1)) (A250474 n)) := by
      ext m
      simp only [Set.mem_setOf_eq, Finset.coe_Ico, Set.mem_Ico]
      constructor
      · rintro ⟨_, hmn⟩
        constructor
        · by_contra hcon
          have hcon' : m < A250474 (n-1) := lt_of_not_ge hcon
          have := (hle m (n-1) (by omega)).2 hcon'
          omega
        · exact (hle m n (by omega)).1 (le_of_eq hmn)
      · rintro ⟨h1, h2⟩
        have hpos : 1 ≤ A250474 (n-1) := le_trans (by omega) (hge (n-1) (by omega))
        refine ⟨by omega, ?_⟩
        have hA := (hle m n (by omega)).2 h2
        have hB : ¬ a m ≤ n - 1 := by
          rw [hle m (n-1) (by omega)]
          omega
        omega
    rw [hset, Set.ncard_coe_finset, Nat.card_Ico]
    unfold A251723
    rw [show n - 1 + 1 = n by omega]
    have hlt := H (n-1) (by omega)
    rw [show n - 1 + 1 = n by omega] at hlt
    exact Nat.cast_sub hlt.le
