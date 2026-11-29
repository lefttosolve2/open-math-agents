import OMAStatements.S_oeis_a332886

-- Problem: oeis-a332886
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a332886.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_oeis_a332886

namespace A332886

lemma p_zero : p 0 = 1 := by
  simp [p]

lemma two_le_p {n : ℕ} (hn : 2 ≤ n) : 2 ≤ p n := by
  change 1 < Fintype.card (Nat.Partition n)
  rw [Fintype.one_lt_card_iff]
  refine ⟨Nat.Partition.indiscrete n, Nat.Partition.ofComposition n (Composition.ones n), ?_⟩
  intro h
  have hlen := congrArg (fun q : Nat.Partition n => q.parts.card) h
  have hn0 : n ≠ 0 := by omega
  have heq : 1 = n := by
    simpa [Nat.Partition.indiscrete_parts hn0, Nat.Partition.ofComposition,
      Composition.ones_blocks] using hlen
  omega

lemma two_le_a {n : ℕ} (hn : 2 ≤ n) : 2 ≤ a n := by
  let D : Set ℕ := {v | (∃ k : ℕ, v = p k) ∧ v ∣ p n}
  have hp := two_le_p hn
  have hfin : D.Finite := by
    apply (Set.finite_Iic (p n)).subset
    intro v hv
    exact Nat.le_of_dvd (by omega) hv.2
  change 1 < D.ncard
  exact (Set.one_lt_ncard hfin).2
    ⟨1, ⟨⟨0, p_zero.symm⟩, one_dvd _⟩, p n, ⟨⟨n, rfl⟩, dvd_refl _⟩, by omega⟩

lemma finite_fiber_one : {n : ℕ | a n = 1}.Finite := by
  apply (Set.finite_Iio (2 : ℕ)).subset
  intro n hn
  change a n = 1 at hn
  change n < 2
  by_contra! h
  have := two_le_a h
  omega

end A332886

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a332886.main) := by
  intro h
  exact h 1 (by decide) A332886.finite_fiber_one
