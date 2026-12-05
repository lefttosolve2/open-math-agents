import OMAStatements.S_oeis_a173239

-- Credit: @ehsanmok

open OMA.S_oeis_a173239 in
theorem OMA.solution : type_of% @OMA.S_oeis_a173239.main := by
  classical
  -- adding `m` copies of `k` is a bijection onto partitions with at least `m` parts `k`
  have key : ∀ (k a m N : ℕ), 0 < k → a + m * k = N →
      (Finset.univ.filter (fun π : Nat.Partition N => m ≤ π.parts.count k)).card =
        Fintype.card (Nat.Partition a) := by
    intro k a m N hk h
    subst h
    symm
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun σ _ => (⟨σ.parts + Multiset.replicate m k, ?_, ?_⟩ :
      Nat.Partition (a + m * k))) ?_ ?_ ?_
    · intro i hi
      rcases Multiset.mem_add.mp hi with hi | hi
      · exact σ.parts_pos hi
      · rw [Multiset.eq_of_mem_replicate hi]
        exact hk
    · simp [σ.parts_sum, Multiset.sum_replicate, mul_comm]
    · intro σ _
      simp [Multiset.count_replicate_self]
    · intro σ _ τ _ h
      have := congrArg Nat.Partition.parts h
      exact Nat.Partition.ext (add_right_cancel this)
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      have hle : Multiset.replicate m k ≤ π.parts := Multiset.le_count_iff_replicate_le.mp hπ
      have hdecomp : π.parts - Multiset.replicate m k + Multiset.replicate m k = π.parts :=
        tsub_add_cancel_of_le hle
      refine ⟨⟨π.parts - Multiset.replicate m k, ?_, ?_⟩, Finset.mem_univ _, ?_⟩
      · intro i hi
        exact π.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi)
      · have hs := congrArg Multiset.sum hdecomp
        rw [Multiset.sum_add, π.parts_sum, Multiset.sum_replicate, smul_eq_mul] at hs
        omega
      · exact Nat.Partition.ext hdecomp
  have hmin : ∀ c M : ℕ, ∑ j ∈ Finset.range M, (if j + 1 ≤ c then 1 else 0) = min c M := by
    intro c M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      split_ifs <;> omega
  intro k n hk
  have hk0 : 0 < k := hk
  have hcount : ∀ π : Nat.Partition (n + k), π.parts.count k ≤ n / k + 1 := by
    intro π
    have hle : Multiset.replicate (π.parts.count k) k ≤ π.parts :=
      Multiset.le_count_iff_replicate_le.mp le_rfl
    have hdecomp := tsub_add_cancel_of_le hle
    have hs := congrArg Multiset.sum hdecomp
    rw [Multiset.sum_add, π.parts_sum, Multiset.sum_replicate, smul_eq_mul] at hs
    rw [← Nat.add_div_right n hk0, Nat.le_div_iff_mul_le hk0]
    omega
  unfold rowSum numParts T p
  symm
  calc ∑ π : Nat.Partition (n + k), π.parts.count k
      = ∑ π : Nat.Partition (n + k), ∑ j ∈ Finset.range (n / k + 1),
          (if j + 1 ≤ π.parts.count k then 1 else 0) := by
        refine Finset.sum_congr rfl (fun π _ => ?_)
        rw [hmin]
        exact (min_eq_left (hcount π)).symm
    _ = ∑ j ∈ Finset.range (n / k + 1), ∑ π : Nat.Partition (n + k),
          (if j + 1 ≤ π.parts.count k then 1 else 0) := Finset.sum_comm
    _ = ∑ j ∈ Finset.range (n / k + 1), Fintype.card (Nat.Partition (n - k * j)) := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        rw [Finset.sum_boole, Nat.cast_id]
        apply key k (n - k * j) (j + 1) (n + k) hk0
        have hj' : j ≤ n / k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h1 : k * j ≤ k * (n / k) := Nat.mul_le_mul_left k hj'
        have h2 : k * (n / k) ≤ n := Nat.mul_div_le n k
        have h3 : (j + 1) * k = k * j + k := by ring
        rw [h3]
        omega
