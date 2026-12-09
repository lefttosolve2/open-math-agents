import OMAStatements.S_mo_264734

open OMA.S_mo_264734

theorem OMA.solution : type_of% @OMA.S_mo_264734.main := by
  classical
  intro n d X
  have hn : 2 * n = ∑ i : Fin n, (2 : ℕ) := by simp [Nat.mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · intro a
    calc
      n = ∑ i : Fin n, (1 : ℕ) := by simp
      _ ≤ ∑ i : Fin n, ((if ∀ j k, X i j = X i k then 1 else 0) +
          ∑ j : Fin d, if X i a = X i j then 0 else 1) := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases h : ∀ j k, X i j = X i k
        · simp only [if_pos h]
          omega
        · have hex : ∃ j : Fin d, X i a ≠ X i j := by
            by_contra hn
            push Not at hn
            exact h (fun j k => (hn j).symm.trans (hn k))
          obtain ⟨j, hj⟩ := hex
          simp only [if_neg h, zero_add]
          calc
            1 = (if X i a = X i j then 0 else 1) := by simp [hj]
            _ ≤ ∑ k : Fin d, if X i a = X i k then 0 else 1 :=
              Finset.single_le_sum (f := fun k : Fin d => if X i a = X i k then (0 : ℕ) else 1)
                (fun k _ => Nat.zero_le _) (Finset.mem_univ j)
      _ = constantRows X + ∑ j, distance X a j := by
        simp only [constantRows, distance, Finset.sum_add_distrib]
        rw [Finset.sum_comm]
  · intro a b c
    rw [hn]
    simp only [constantRows, distance, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    by_cases h : ∀ j k, X i j = X i k
    · simp only [if_pos h, if_pos (h a b), if_pos (h b c), if_pos (h c a)]
      decide
    · simp only [if_neg h]
      cases ha : X i a <;> cases hb : X i b <;> cases hc : X i c <;>
        simp [ha, hb, hc]
  · intro a b u v
    rw [hn]
    simp only [constantRows, distance, columnSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    by_cases h : ∀ j k, X i j = X i k
    · simp only [if_pos h, if_pos (h a b), if_pos (h u v)]
      rw [← h a b, ← h a u, ← h a v]
      cases X i a <;> decide
    · simp only [if_neg h]
      cases ha : X i a <;> cases hb : X i b <;> cases hu : X i u <;>
        cases hv : X i v <;> simp [ha, hb, hu, hv] <;> decide
