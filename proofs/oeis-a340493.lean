import OMAStatements.S_oeis_a340493

-- Crux: ∀ n : ℕ, OMA.S_oeis_a340493.partitionCount n ≤
--   OMA.S_oeis_a340493.partitionCount (n + 1).

open OMA.S_oeis_a340493

private theorem partitionCount_le_succ (n : ℕ) :
    partitionCount n ≤ partitionCount (n + 1) := by
  let addOne (p : Nat.Partition n) : Nat.Partition (n + 1) :=
    { parts := 1 ::ₘ p.parts
      parts_pos := by
        intro i hi
        rcases Multiset.mem_cons.mp hi with rfl | hi
        · exact Nat.zero_lt_one
        · exact p.parts_pos hi
      parts_sum := by
        rw [Multiset.sum_cons, p.parts_sum, Nat.add_comm] }
  apply Fintype.card_le_of_injective addOne
  intro p q h
  apply Nat.Partition.ext
  exact (Multiset.cons_inj_right 1).mp (congrArg Nat.Partition.parts h)

theorem OMA.solution : type_of% @OMA.S_oeis_a340493.main := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    have columnCount_le_succ : columnCount n ≤ columnCount (n + 1) := by
      unfold columnCount
      rw [Finset.sum_range_succ]
      exact Nat.le_add_right _ _
    have included : table n ⊆ table (n + 1) :=
      Finset.product_subset_product (Finset.range_mono (partitionCount_le_succ n))
        (Finset.range_mono columnCount_le_succ)
    have card_table (k : ℕ) : (table k).card = cumulative k := by
      calc
        (table k).card = (Finset.range (partitionCount k)).card *
            (Finset.range (columnCount k)).card := Finset.card_product _ _
        _ = cumulative k := by simp only [Finset.card_range, cumulative]
    change cumulative (n + 1) - cumulative n = (table (n + 1) \ table n).card
    simp only [Finset.card_sdiff_of_subset included, card_table]
