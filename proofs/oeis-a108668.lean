import OMAStatements.S_oeis_a108668

open OMA.S_oeis_a108668

private theorem short_block (n : ℕ) (h : survivor n) : (decimal n).length ≤ 10 := by
  by_contra! hlong
  let i := begins n
  let d := digit i
  have hd : d < 10 := Nat.mod_lt _ (by decide)
  have notErased (j : ℕ) (hj₁ : i ≤ j) (hj₂ : j ≤ i + d + 1) :
      ∀ t, j ∉ erasures t := by
    intro t ht
    exact h.1 j hj₁ (by dsimp [i] at *; omega) ⟨t, ht⟩
  have hbefore : i ∉ erasures i := notErased i le_rfl (by omega) i
  have hnext : ∀ j ∈ List.range' (i + 1) (d + 1),
      (decide (j ∉ erasures i)) = true := by
    intro j hj
    simp only [List.mem_range'_1] at hj
    exact decide_eq_true (notErased j (by omega) (by omega) i)
  have hf : (List.range' (i + 1) (d + 1)).filter (fun j => j ∉ erasures i) =
      List.range' (i + 1) (d + 1) :=
    List.filter_eq_self.mpr hnext
  have he : eraseAt (erasures i) i = i + d + 1 := by
    unfold eraseAt
    change (((List.range' (i + 1) (d + 1) ++
      List.range' (i + d + 2) (erasures i).card).filter (fun j => j ∉ erasures i))[d]?).getD
      (i + 1) = i + d + 1
    rw [List.filter_append, hf, List.getElem?_append_left (by simp)]
    simp [Nat.add_assoc, Nat.add_comm]
  have hm : i + d + 1 ∈ erasures (i + 1) := by
    simp [erasures, hbefore, he]
  exact notErased _ (by omega) le_rfl (i + 1) hm

theorem OMA.solution : type_of% @OMA.S_oeis_a108668.main := by
  refine (Set.finite_lt_nat (10^10)).subset ?_
  intro n hn
  change n < 10 ^ 10
  by_cases hz : n = 0
  · simp [hz]
  have hlen := short_block n hn
  simp [decimal, hz] at hlen
  exact lt_of_lt_of_le (Nat.lt_base_pow_length_digits (by decide : 1 < 10))
    (Nat.pow_le_pow_right (by decide) hlen)
