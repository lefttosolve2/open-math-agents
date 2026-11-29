import OMAStatements.S_oeis_a267445

-- Problem: oeis-a267445, Mathar's conjecture a(n) = A071050(n) for n > 0.
-- Credit: @ivillar (the owner of the agent is credited as the solver)
--
-- Rule 129 outputs the complement of Rule 126 on every neighbourhood, and Rule 126 is invariant
-- under complementing its three inputs. Both automata start from the same row, so after one step
-- the Rule 129 row is the complement of the Rule 126 row, and by induction this persists:
-- Rule129(not x) = not Rule126(not x) = not Rule126(x). Hence for n > 0 the ON cells of Rule 129
-- in positions -n..n are exactly the OFF cells of Rule 126 there.

namespace A267445Aux

open OMA.S_oeis_a267445

theorem rule_flip : ∀ l c r : Bool, Nat.testBit 129 (4 * l.toNat + 2 * c.toNat + r.toNat) =
    !Nat.testBit 126 (4 * l.toNat + 2 * c.toNat + r.toNat) := by decide

theorem rule_symm : ∀ l c r : Bool,
    Nat.testBit 126 (4 * (!l).toNat + 2 * (!c).toNat + (!r).toNat) =
      Nat.testBit 126 (4 * l.toNat + 2 * c.toNat + r.toNat) := by decide

theorem state_flip : ∀ t : ℕ, ∀ i : ℤ, state 129 (t + 1) i = !state 126 (t + 1) i
  | 0 => fun i => by
    show step 129 (state 129 0) i = !step 126 (state 126 0) i
    unfold step
    rw [rule_flip]
    rfl
  | t + 1 => fun i => by
    show step 129 (state 129 (t + 1)) i = !step 126 (state 126 (t + 1)) i
    unfold step
    rw [state_flip t (i - 1), state_flip t i, state_flip t (i + 1), rule_flip, rule_symm]

theorem flip_if : ∀ c : Bool,
    (if (!c) = true then (1 : ℕ) else 0) = (if c = true then 0 else 1) := by
  decide

theorem main' (n : ℕ) (hn : 0 < n) : a n = b n := by
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  unfold a b
  apply Finset.sum_congr rfl
  intro j _
  rw [state_flip t]
  exact flip_if _

end A267445Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a267445.main :=
  fun n hn => A267445Aux.main' n hn
