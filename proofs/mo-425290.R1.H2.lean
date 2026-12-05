import OMAReductions.R_mo_425290_R1

-- Step mo-425290.R1.H2: hypothesis H2 of reduction mo-425290.R1
-- Credit: @markgoho
-- H2 := ∀ good : ℕ → Bool,     (∀ L : ℕ, ∃ N : ℕ, ∀ n ≥ N,       L * ((Finset.range n).filter (fun i => good i = false)).card < n) →     ∀ K : ℕ, 0 < K → ∃ J : ℕ, ∀ j ≥ J,       ∃ i : ℕ, j ≤ i ∧ K*i ≤ (K+1)*j ∧ good i = true

theorem OMA.solution : OMA.R_mo_425290_R1.H2 := by
  intro good h K hK
  obtain ⟨N, hN⟩ := h (2 * K + 2)
  refine ⟨N, fun j hj => ?_⟩
  by_contra hcon
  push_neg at hcon
  have hq : K * (j / K) ≤ j := Nat.mul_div_le j K
  have hbad : ∀ i ∈ Finset.Icc j (j + j / K), good i = false := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have h1 : K * i ≤ (K + 1) * j := by
      have h2 : K * i ≤ K * (j + j / K) := Nat.mul_le_mul_left K hi.2
      nlinarith
    have h3 := hcon i hi.1 h1
    simpa using h3
  have hsub : Finset.Icc j (j + j / K) ⊆
      (Finset.range (j + j / K + 1)).filter (fun i => good i = false) := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_range]
    have h4 := (Finset.mem_Icc.1 hi).2
    exact ⟨Nat.lt_succ_of_le h4, hbad i hi⟩
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hc' : j / K + 1 ≤ ((Finset.range (j + j / K + 1)).filter (fun i => good i = false)).card := by
    have h6 : j + j / K + 1 - j = j / K + 1 := by rw [Nat.add_assoc, Nat.add_sub_cancel_left]
    rw [h6] at hc
    exact hc
  have hn := hN (j + j / K + 1) (le_trans hj (by rw [Nat.add_assoc]; exact Nat.le_add_right _ _))
  have hd : j < K * (j / K + 1) := Nat.lt_mul_div_succ j hK
  have h5 := Nat.mul_le_mul_left (2 * K + 2) hc'
  nlinarith
