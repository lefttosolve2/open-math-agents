import OMAStatements.S_oeis_a328375

/-!
# Reduction R1 for `oeis-a328375`

Splits the conjecture of Chai Wah Wu (OEIS A328375): if `n > 30536` then `a(n) = n + 3623`,
where `a(n)` is the `n`-th (1-indexed) `k` such that the decimal expansion of `2 ^ k` contains
`777`, i.e. `a(n) = Nat.nth Has777 (n - 1)`.

* `H1`: Finite verification of the last term before the tail: `a(30537) = 34160`, i.e.
  `Nat.nth Has777 30536 = 34160`. This is a bounded numerical statement, checkable by direct
  computation of `2 ^ k` for `k` up to `34160`.
* `H2`: Tail claim (the open content). Every `k >= 34160` satisfies `Has777`, i.e. the decimal
  expansion of `2 ^ k` contains `777` for all `k` from `34160` on. This is where the heuristic
  density / no-gaps argument for the tail of the sequence lives.

Together: `H1` plus `Nat.nth_count` gives that exactly `30536` values below `34160` satisfy
`Has777`; combined with `H2` every integer from `34160` on is in the sequence, so its
`(30536 + j)`-th term is `34160 + j`, which for `n = 30537 + j > 30536` reads `n + 3623`.
-/

namespace OMA.R_oeis_a328375_R1

open OMA.S_oeis_a328375

/-- Finite verification: `a(30537) = 34160`, i.e. the `30537`-th (1-indexed) `k` with `777` in
the decimal expansion of `2 ^ k` is `34160`. -/
def H1 : Prop := Nat.nth Has777 30536 = 34160

/-- Tail claim: every `k >= 34160` satisfies `Has777`, i.e. the decimal expansion of `2 ^ k`
contains the substring `777` for all `k >= 34160`. -/
def H2 : Prop := ∀ k : ℕ, 34160 ≤ k → Has777 k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a328375.main := by
  intro h1 h2 n hn
  classical
  -- The set of indices satisfying `Has777` is infinite, because `H2` holds from `34160` on.
  have hpinf : (Set.ofPred Has777).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    exact ⟨max a 34160 + 1, h2 _ (by omega), by omega⟩
  -- Since `a(30537) = 34160`, exactly `30536` values below `34160` satisfy `Has777`.
  have hc : Nat.count Has777 34160 = 30536 := by
    have h := Nat.count_nth_of_infinite (p := Has777) hpinf 30536
    rwa [h1] at h
  -- Every integer from `34160` on is in the sequence, so the terms are consecutive.
  have key : ∀ j : ℕ, Nat.nth Has777 (30536 + j) = 34160 + j ∧
      Nat.count Has777 (34160 + j) = 30536 + j := by
    intro j
    induction j with
    | zero =>
      refine ⟨?_, ?_⟩
      · have h := Nat.nth_count (p := Has777) (n := 34160) (h2 34160 le_rfl)
        rw [hc] at h
        simpa using h
      · simpa using hc
    | succ j ih =>
      have hpj : Has777 (34160 + j) := h2 _ (by omega)
      have hcnt : Nat.count Has777 (34160 + j + 1) = 30536 + j + 1 := by
        have h := Nat.count_succ (p := Has777) (n := 34160 + j)
        rw [if_pos hpj, ih.2] at h
        exact h
      refine ⟨?_, hcnt⟩
      · have h := Nat.nth_count (p := Has777) (n := 34160 + j + 1) (h2 _ (by omega))
        rw [hcnt] at h
        exact h
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = 30537 + j := ⟨n - 30537, by omega⟩
  have hn1 : 30537 + j - 1 = 30536 + j := by omega
  rw [hn1]
  rw [(key j).1]
  omega

end OMA.R_oeis_a328375_R1
