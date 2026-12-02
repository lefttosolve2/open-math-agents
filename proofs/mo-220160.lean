import OMAStatements.S_mo_220160

theorem OMA.solution : type_of% @OMA.S_mo_220160.main := by
  intro N n _ hn_inj
  have hAle : ∀ v : ℤ, OMA.S_mo_220160.A n v ≤ N := by
    intro v
    unfold OMA.S_mo_220160.A
    have hle : (Finset.univ.filter fun p : Fin N × Fin N =>
        p.1 ≠ p.2 ∧ (n p.1 : ℤ) - n p.2 = v).card ≤ (Finset.univ : Finset (Fin N)).card := by
      apply Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _)
      intro p hp q hq hpq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      have h2 : (n p.2 : ℤ) = n q.2 := by
        rw [hpq] at hp
        linarith [hp.2, hq.2]
      exact Prod.ext hpq (hn_inj (Nat.cast_injective h2))
    simpa using hle
  have hsum : ∑ v ∈ OMA.S_mo_220160.diffs n, OMA.S_mo_220160.A n v ≤ N * N := by
    have hfib : (Finset.univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2).card =
        ∑ v ∈ OMA.S_mo_220160.diffs n, OMA.S_mo_220160.A n v := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Fin N × Fin N => (n p.1 : ℤ) - n p.2)
        (t := OMA.S_mo_220160.diffs n)]
      · apply Finset.sum_congr rfl
        intro v _
        unfold OMA.S_mo_220160.A
        congr 1
        ext p
        simp [and_comm]
      · intro p hp
        exact Finset.mem_image_of_mem _ hp
    rw [← hfib]
    calc (Finset.univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2).card
        ≤ (Finset.univ : Finset (Fin N × Fin N)).card := Finset.card_filter_le _ _
      _ = N * N := by simp
  calc ∑ v ∈ OMA.S_mo_220160.diffs n, OMA.S_mo_220160.A n v ^ 2
      ≤ ∑ v ∈ OMA.S_mo_220160.diffs n, N * OMA.S_mo_220160.A n v := by
        apply Finset.sum_le_sum
        intro v _
        rw [sq]
        exact Nat.mul_le_mul_right _ (hAle v)
    _ = N * ∑ v ∈ OMA.S_mo_220160.diffs n, OMA.S_mo_220160.A n v := by
        rw [← Finset.mul_sum]
    _ ≤ N * (N * N) := Nat.mul_le_mul_left N hsum
    _ = N ^ 3 := by ring
