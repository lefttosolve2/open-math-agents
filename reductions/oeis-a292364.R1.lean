import OMAStatements.S_oeis_a292364

-- Reduction oeis-a292364.R1 of A292364 (Neder): n with every prime factor of 2^n - 1 below n^2.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a292364_R1

/-- No n outside the twenty listed ones has all prime factors of 2^n - 1 below n^2
(the open core). -/
def H1 : Prop :=
  ∀ n : ℕ, _root_.OMA.S_oeis_a292364.InS n → (n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 14 ∨
      n = 15 ∨ n = 18 ∨ n = 20 ∨ n = 21 ∨ n = 24 ∨ n = 28 ∨ n = 30 ∨ n = 36 ∨ n = 48 ∨
      n = 60)

/-- Each of the twenty listed n does (a finite check: the prime factors of 2^n - 1 are all
small here, the largest being 1321 for n = 60, so the factorisation itself is cheap). -/
def H2 : Prop :=
  ∀ n : ℕ, (n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 14 ∨
      n = 15 ∨ n = 18 ∨ n = 20 ∨ n = 21 ∨ n = 24 ∨ n = 28 ∨ n = 30 ∨ n = 36 ∨ n = 48 ∨
      n = 60) → _root_.OMA.S_oeis_a292364.InS n

/-- Every prime divisor appears in the factor list, so a bound on the list bounds them all. -/
lemma bridge {n B : ℕ} (hn : 2 ^ n - 1 ≠ 0)
    (h : ∀ p ∈ (2 ^ n - 1).primeFactorsList, p < B) :
    ∀ p : ℕ, p.Prime → p ∣ 2 ^ n - 1 → p < B := by
  intro p hp hdvd
  exact h p ((Nat.mem_primeFactorsList hn).2 ⟨hp, hdvd⟩)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
lemma h2_true : H2 := by
  intro n hn
  simp only [_root_.OMA.S_oeis_a292364.InS]
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by norm_num, bridge (by norm_num) ?_⟩ <;>
    decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a292364.main := by
  intro h1 h2
  ext n
  simp only [Set.mem_setOf_eq, Finset.coe_insert, Set.mem_insert_iff, Finset.coe_singleton,
    Set.mem_singleton_iff]
  exact ⟨fun h => h1 n h, fun h => h2 n h⟩

end OMA.R_oeis_a292364_R1
