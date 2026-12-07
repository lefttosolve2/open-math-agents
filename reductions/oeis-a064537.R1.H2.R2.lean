import OMAReductions.R_oeis_a064537_R1

/-!
# Exceptional orbits for A064537

An exceptional orbit never reaches a multiple of three. Its forward images
are exceptional as well. If each such orbit grows, a single exceptional
starting value already yields infinitely many. A count of surviving starting
residues shows that the exceptional set has natural density zero. The
remaining assertion asks whether an infinite exceptional set must have
positive upper density.
-/

namespace OMA.R_oeis_a064537_R1_H2_R2

open Classical in
/-- Exceptional orbits increase and the exceptional starting values have density zero. -/
def H1 : Prop :=
  let f := fun n : ℕ => if n % 3 = 1 then 5 * (n / 3) else 5 * (n / 3) + 3
  let bad := fun n : ℕ => ∀ j : ℕ, (f^[j]) n % 3 ≠ 0
  (∀ n, bad n → n < f n) ∧
    ∀ D : ℕ, ∃ M : ℕ, ∀ N ≥ M, D * ((Finset.range N).filter bad).card ≤ N

open Classical in
/-- An infinite exceptional set would have positive upper density. -/
def H2 : Prop :=
  let f := fun n : ℕ => if n % 3 = 1 then 5 * (n / 3) else 5 * (n / 3) + 3
  let bad := fun n : ℕ => ∀ j : ℕ, (f^[j]) n % 3 ≠ 0
  (Set.ofPred bad).Infinite →
    ∃ D : ℕ, ∀ M : ℕ, ∃ N ≥ M, N < D * ((Finset.range N).filter bad).card

theorem main : H1 → H2 → OMA.R_oeis_a064537_R1.H2 := by
  classical
  rintro ⟨growth, sparse⟩ dense
  intro n _
  by_contra! h
  let f := fun n : ℕ => if n % 3 = 1 then 5 * (n / 3) else 5 * (n / 3) + 3
  let bad := fun n : ℕ => ∀ j : ℕ, (f^[j]) n % 3 ≠ 0
  have forward (k : ℕ) : bad ((f^[k]) n) := by
    intro j
    rw [← Function.iterate_add_apply]
    exact h (j + k)
  have increasing (k : ℕ) : k ≤ (f^[k]) n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact Nat.succ_le_of_lt (ih.trans_lt (growth _ (forward k)))
  have hinfinite : (Set.ofPred bad).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro B
    exact ⟨(f^[B + 1]) n, forward _, lt_of_lt_of_le (Nat.lt_succ_self B) (increasing _)⟩
  obtain ⟨D, large⟩ := dense hinfinite
  obtain ⟨M, small⟩ := sparse D
  obtain ⟨N, hN, largeN⟩ := large M
  exact (not_lt_of_ge (small N hN)) largeN

end OMA.R_oeis_a064537_R1_H2_R2
