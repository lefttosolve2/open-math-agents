import OMAStatements.S_oeis_a362527

-- Reduction oeis-a362527.R2 of A362527: a(1) = 2 and a(n+1) is the largest prime <= a(n) + n.
-- Credit: @Handfulhappiness
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A362527 is increasing, from a short-interval prime hypothesis

`a (n + 1)` is the largest prime `≤ a n + n`, so `a n < a (n + 1)` exactly when there is a prime in
`(a n, a n + n]`. By induction `a n` is prime and `2 * a n + n ≤ n ^ 2 + 4`; for `n ≥ 5` this gives
`2 * a n < n ^ 2`, i.e. `Nat.sqrt (2 * a n) ≤ n`, so a prime in `(a n, a n + √(2 · a n)]` lies at most
`a n + n`. The interval hypothesis is split at 100: `H2` is the finite range `11 ≤ x < 100` (decidable)
and `H1` is the open tail `x ≥ 100` (it would follow from Cramér's conjecture). The values
`a 1, …, a 5 = 2, 3, 5, 7, 11` are computed directly, so the gap after the prime 7 (which is 4,
too large for the `√(2 · 7)` bound) is never needed.
-/

namespace OMA.R_oeis_a362527_R2

open OMA.S_oeis_a362527

/-- Open tail: every interval `(x, x + √(2·x)]` with `x ≥ 100` contains a prime (Cramér-strength). -/
def H1 : Prop := ∀ x : ℕ, 100 ≤ x → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + Nat.sqrt (2 * x)

/-- Finite range: every interval `(x, x + √(2·x)]` with `11 ≤ x < 100` contains a prime. -/
def H2 : Prop := ∀ x : Fin 100, 11 ≤ x.1 → ∃ p : Fin (x.1 + Nat.sqrt (2 * x.1) + 1),
  (p : ℕ).Prime ∧ x.1 < p.1

lemma bdd (B : ℕ) : BddAbove {p : ℕ | p.Prime ∧ p ≤ B} := ⟨B, fun _ h => h.2⟩

lemma step (m : ℕ) (hm : 1 ≤ m) : a (m + 1) = sSup {p : ℕ | p.Prime ∧ p ≤ a m + m} := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [a]

lemma sup_eq (B q : ℕ) (hq : q.Prime) (hqB : q ≤ B) (hmax : ∀ p : ℕ, p.Prime → p ≤ B → p ≤ q) :
    sSup {p : ℕ | p.Prime ∧ p ≤ B} = q :=
  le_antisymm (csSup_le ⟨q, hq, hqB⟩ fun p hp => hmax p hp.1 hp.2) (le_csSup (bdd B) ⟨hq, hqB⟩)

lemma a1 : a 1 = 2 := by rw [a]

lemma a2 : a 2 = 3 := by
  rw [step 1 le_rfl, a1]
  exact sup_eq _ 3 (by norm_num) (by norm_num) (fun p _ h => by omega)

lemma a3 : a 3 = 5 := by
  rw [step 2 (by norm_num), a2]
  exact sup_eq _ 5 (by norm_num) (by norm_num) (fun p _ h => by omega)

lemma a4 : a 4 = 7 := by
  rw [step 3 (by norm_num), a3]
  refine sup_eq _ 7 (by norm_num) (by norm_num) (fun p hp h => ?_)
  by_contra hc
  obtain rfl : p = 8 := by omega
  norm_num at hp

lemma a5 : a 5 = 11 := by
  rw [step 4 (by norm_num), a4]
  exact sup_eq _ 11 (by norm_num) (by norm_num) (fun p _ h => by omega)

lemma mem (m : ℕ) (hm : 1 ≤ m) (hp : (a m).Prime) :
    (a (m + 1)).Prime ∧ a (m + 1) ≤ a m + m ∧ a m ≤ a (m + 1) := by
  rw [step m hm]
  have hS := Nat.sSup_mem (s := {p : ℕ | p.Prime ∧ p ≤ a m + m}) ⟨a m, hp, Nat.le_add_right _ _⟩
    (bdd (a m + m))
  exact ⟨hS.1, hS.2, le_csSup (bdd _) ⟨hp, Nat.le_add_right _ _⟩⟩

lemma inv (m : ℕ) (hm : 1 ≤ m) : (a m).Prime ∧ 2 * a m + m ≤ m * m + 4 := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [a1]
    exact ⟨by norm_num, by norm_num⟩
  | succ m hm ih =>
    obtain ⟨h1, h2, _⟩ := mem m hm ih.1
    exact ⟨h1, by nlinarith [ih.2]⟩

lemma ge11 (m : ℕ) (hm : 5 ≤ m) : 11 ≤ a m := by
  induction m, hm using Nat.le_induction with
  | base => rw [a5]
  | succ m hm ih => exact ih.trans (mem m (by omega) (inv m (by omega)).1).2.2

lemma sqrt_le (n : ℕ) (h : 5 ≤ n) : Nat.sqrt (2 * a n) ≤ n := by
  have hb : 2 * a n + n ≤ n * n + 4 := (inv n (by omega)).2
  have h2 : 2 * a n ≤ n * n := by nlinarith
  have hsqN : Nat.sqrt (n * n) ≤ n := by
    exact Nat.le_of_lt_succ ((Nat.sqrt_lt' (m := n * n) (n := n + 1)).2 (by nlinarith))
  exact (Nat.sqrt_le_sqrt h2).trans hsqN

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a362527.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 5 with h5 | h5
  · interval_cases n <;> norm_num [a1, a2, a3, a4, a5]
  · have h11 : 11 ≤ a n := ge11 n h5
    have hsq : Nat.sqrt (2 * a n) ≤ n := sqrt_le n h5
    have hq : ∃ p : ℕ, p.Prime ∧ a n < p ∧ p ≤ a n + Nat.sqrt (2 * a n) := by
      rcases Nat.lt_or_ge (a n) 100 with hx | hx
      · obtain ⟨p, hp⟩ := h2 ⟨a n, hx⟩ h11
        exact ⟨p.1, hp.1, hp.2, Nat.le_of_lt_succ p.2⟩
      · exact h1 (a n) hx
    obtain ⟨q, hqPrime, hqLt, hqLe⟩ := hq
    have hqN : q ≤ a n + n := hqLe.trans (Nat.add_le_add_left hsq (a n))
    rw [step n hn]
    exact lt_of_lt_of_le hqLt (le_csSup (bdd _) ⟨hqPrime, hqN⟩)

end OMA.R_oeis_a362527_R2
