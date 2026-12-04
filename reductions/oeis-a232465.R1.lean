import OMAStatements.S_oeis_a232465

-- Reduction oeis-a232465.R1 of A232465: n admitting no k with prime(k) + prime(n-k) - 1 prime.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a232465_R1

/-- Every n other than 1, 3 and 6 admits such a k (the open core). -/
def H1 : Prop :=
  ∀ n : ℕ,
    (1 ≤ n ∧ ¬ ∃ k : ℕ, 0 < k ∧ 2 * k ≤ n ∧
      (_root_.OMA.S_oeis_a232465.prime k + _root_.OMA.S_oeis_a232465.prime (n - k) - 1).Prime) →
    (n = 1 ∨ n = 3 ∨ n = 6)

/-- None of 1, 3 and 6 does (a finite check: 2 * k <= n bounds k, and only the first five primes
are involved). -/
def H2 : Prop :=
  ∀ n : ℕ, (n = 1 ∨ n = 3 ∨ n = 6) →
    (1 ≤ n ∧ ¬ ∃ k : ℕ, 0 < k ∧ 2 * k ≤ n ∧
      (_root_.OMA.S_oeis_a232465.prime k + _root_.OMA.S_oeis_a232465.prime (n - k) - 1).Prime)

/-- Pinning the k-th prime: the index is the number of primes below it. -/
lemma nth_eq (q i : ℕ) (hq : q.Prime) (hc : Nat.count Nat.Prime q = i) :
    Nat.nth Nat.Prime i = q := by
  rw [← hc]
  exact Nat.nth_count hq

lemma p1 : _root_.OMA.S_oeis_a232465.prime 1 = 2 :=
  nth_eq 2 0 (by norm_num) (by decide +kernel)

lemma p2 : _root_.OMA.S_oeis_a232465.prime 2 = 3 :=
  nth_eq 3 1 (by norm_num) (by decide +kernel)

lemma p3 : _root_.OMA.S_oeis_a232465.prime 3 = 5 :=
  nth_eq 5 2 (by norm_num) (by decide +kernel)

lemma p4 : _root_.OMA.S_oeis_a232465.prime 4 = 7 :=
  nth_eq 7 3 (by norm_num) (by decide +kernel)

lemma p5 : _root_.OMA.S_oeis_a232465.prime 5 = 11 :=
  nth_eq 11 4 (by norm_num) (by decide +kernel)

lemma h2_true : H2 := by
  intro n hn
  rcases hn with rfl | rfl | rfl
  · refine ⟨by norm_num, ?_⟩
    rintro ⟨k, hk, hle, -⟩
    omega
  · refine ⟨by norm_num, ?_⟩
    rintro ⟨k, hk, hle, hp⟩
    have hkb : k ≤ 1 := by omega
    interval_cases k <;> norm_num [p1, p2, p3, p4, p5] at hp
  · refine ⟨by norm_num, ?_⟩
    rintro ⟨k, hk, hle, hp⟩
    have hkb : k ≤ 3 := by omega
    interval_cases k <;> norm_num [p1, p2, p3, p4, p5] at hp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a232465.main := by
  intro h1 h2
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h1 n h, fun h => h2 n h⟩

end OMA.R_oeis_a232465_R1
