import OMAReductions.R_oeis_a000961_R2_H2_R1

-- Step oeis-a000961.R2.H2.R1.H2: hypothesis H2 of reduction oeis-a000961.R2.H2.R1
-- Credit: @DmitriyBereza
-- H2 := ∀ T : Finset ℕ, T.Nonempty → (∀ r ∈ T, r.Prime ∧ Odd r) →   (∏ r ∈ T, (r : ℤ)) ≤     (∏ r ∈ T, ((r : ℤ) - 1)) + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)

open scoped BigOperators

private lemma prod_le_prod_sub_add_deletion_sum :
    ∀ (T : Finset ℕ), (∀ r ∈ T, 1 ≤ r) →
      (∏ r ∈ T, (r : ℤ)) ≤
        (∏ r ∈ T, ((r : ℤ) - 1)) + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ) := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    simp
  | @insert p s hp ih =>
    intro hall
    have hp1 : (1 : ℤ) ≤ (p : ℤ) := by
      exact_mod_cast hall p (Finset.mem_insert_self p s)
    have hs1 : ∀ r ∈ s, 1 ≤ r := fun r hr => hall r (Finset.mem_insert_of_mem hr)
    have hih := ih hs1
    have hsum_nonneg : (0 : ℤ) ≤ ∑ r ∈ s, ∏ q ∈ s.erase r, (q : ℤ) := by
      apply Finset.sum_nonneg
      intro r _
      apply Finset.prod_nonneg
      intro q _
      exact Int.natCast_nonneg q
    rw [Finset.prod_insert hp,
      Finset.prod_insert (f := fun r : ℕ => ((r : ℤ) - 1)) hp,
      OMA.R_oeis_a000961_R2.deletion_sum_insert s p hp]
    set N : ℤ := ∏ r ∈ s, (r : ℤ)
    set A : ℤ := ∏ r ∈ s, ((r : ℤ) - 1)
    set S : ℤ := ∑ r ∈ s, ∏ q ∈ s.erase r, (q : ℤ)
    have hmul : ((p : ℤ) - 1) * N ≤ ((p : ℤ) - 1) * (A + S) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    calc
      (p : ℤ) * N = ((p : ℤ) - 1) * N + N := by ring
      _ ≤ ((p : ℤ) - 1) * (A + S) + N := by linarith [hmul]
      _ ≤ ((p : ℤ) - 1) * (A + S) + N + S := by linarith [hsum_nonneg]
      _ = ((p : ℤ) - 1) * A + (N + (p : ℤ) * S) := by ring

theorem OMA.solution : OMA.R_oeis_a000961_R2_H2_R1.H2 := by
  intro T _ hall
  exact prod_le_prod_sub_add_deletion_sum T fun r hr => (hall r hr).1.one_le
