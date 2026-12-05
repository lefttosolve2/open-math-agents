import OMAReductions.R_oeis_a290203_R2

-- Step oeis-a290203.R2.H1: hypothesis H1 of reduction oeis-a290203.R2
-- Credit: @markgoho
-- H1 := ∀ Q m k j : ℕ, Q.Prime → k ≤ m → ¬ Q ∣ m.choose k → k % Q ^ j ≤ m % Q ^ j

theorem OMA.solution : OMA.R_oeis_a290203_R2.H1 := by
  intro Q m k j hQ hkm hnd
  by_contra hlt
  have hlt' : m % Q ^ j < k % Q ^ j := Nat.lt_of_not_le hlt
  have hfact : Fact Q.Prime := ⟨hQ⟩
  have hj : 1 ≤ j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    rw [hj0, pow_zero, Nat.mod_one, Nat.mod_one] at hlt'
    omega
  have hP : 0 < Q ^ j := Nat.pow_pos hQ.pos
  have hcarry : Q ^ j ≤ k % Q ^ j + (m - k) % Q ^ j := by
    by_contra h
    have h' : k % Q ^ j + (m - k) % Q ^ j < Q ^ j := Nat.lt_of_not_le h
    have hadd := Nat.add_mod k (m - k) (Q ^ j)
    rw [Nat.add_sub_cancel' hkm, Nat.mod_eq_of_lt h'] at hadd
    rw [hadd] at hlt'
    exact absurd hlt' (Nat.not_lt.mpr (Nat.le_add_right _ _))
  have hv := padicValNat_choose (p := Q) (b := max (Nat.log Q m) j + 1) hkm
    (Nat.lt_succ_of_le (le_max_left _ _))
  have hmem : j ∈ Finset.filter (fun i => Q ^ i ≤ k % Q ^ i + (m - k) % Q ^ i)
      (Finset.Ico 1 (max (Nat.log Q m) j + 1)) :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨hj, Nat.lt_succ_of_le (le_max_right _ _)⟩, hcarry⟩
  have hpos := Finset.card_pos.mpr ⟨j, hmem⟩
  rw [← hv] at hpos
  exact hnd (dvd_of_one_le_padicValNat hpos)
