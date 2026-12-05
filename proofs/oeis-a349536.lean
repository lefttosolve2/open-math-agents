import OMAStatements.S_oeis_a349536

-- DuYeon
open OMA.S_oeis_a349536

private instance (z : ℕ) : Decidable (IsHyp z) :=
  decidable_of_iff (∃ x ∈ Finset.range z, ∃ y ∈ Finset.range z, 0 < x ∧ 0 < y ∧ x^2+y^2=z^2) (by simp only [Finset.mem_range, IsHyp])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a349536.main) := by
  intro H
  have p : h 25 = 61 := by
    change Nat.nth IsHyp 24 = 61
    rw [show 24 = Nat.count IsHyp 61 by decide +kernel]
    exact Nat.nth_count (by decide +kernel)
  have q : h 26 = 65 := by
    change Nat.nth IsHyp 25 = 65
    rw [show 25 = Nat.count IsHyp 65 by decide +kernel]
    exact Nat.nth_count (by decide +kernel)
  have he := H 25 (by decide) (by decide)
  change (a 26 : ℤ) - a 25 = 2 ^ (m (h 26) - 1) at he
  unfold a at he
  rw [q, p, show m 65 = 2 by decide +kernel] at he
  have partition : Finset.Icc 1 65 = Finset.Icc 1 61 ∪ Finset.Icc 62 65 := by decide
  rw [partition, Finset.sum_union (by decide), Nat.cast_add,
    show (∑ z ∈ Finset.Icc 62 65, T z) = 4 by decide +kernel] at he
  omega
