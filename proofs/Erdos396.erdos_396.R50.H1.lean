import OMAReductions.R_Erdos396_erdos_396_R50

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R50.H1 := by
  have hhockey : ∀ k N : ℕ,
      (k + 2) * ∑ m ∈ Finset.Ico k (N + 1), m.descFactorial (k + 1) =
        (N + 1).descFactorial (k + 2) := by
    intro k N
    induction N with
    | zero =>
      cases k with
      | zero => simp
      | succ k =>
        have hemp : Finset.Ico (k + 1) 1 = ∅ := Finset.Ico_eq_empty (by omega)
        rw [hemp, Finset.sum_empty, mul_zero]
        exact (Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)).symm
    | succ N ih =>
      by_cases hkn : k ≤ N + 1
      · have hsplit : Finset.Ico k (N + 2) = insert (N + 1) (Finset.Ico k (N + 1)) := by
          ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnot : N + 1 ∉ Finset.Ico k (N + 1) := by simp
        rw [hsplit, Finset.sum_insert hnot, Nat.mul_add, ih]
        have hsucc1 : (N + 1).descFactorial (k + 2) = (N + 1).descFactorial (k + 1) * (N - k) := by
          have := Nat.descFactorial_succ (N + 1) (k + 1)
          have hsub : N + 1 - (k + 1) = N - k := by omega
          rw [hsub] at this
          linarith
        have hsucc2 : (N + 2).descFactorial (k + 2) = (N + 2) * (N + 1).descFactorial (k + 1) := by
          exact Nat.succ_descFactorial_succ (N + 1) (k + 1)
        by_cases hkn' : k ≤ N
        · rw [hsucc1, hsucc2]
          have : (k + 2) + (N - k) = N + 2 := by omega
          calc (k + 2) * (N + 1).descFactorial (k + 1) + (N + 1).descFactorial (k + 1) * (N - k)
              = ((k + 2) + (N - k)) * (N + 1).descFactorial (k + 1) := by ring
            _ = (N + 2) * (N + 1).descFactorial (k + 1) := by rw [this]
        · have hk_eq : k = N + 1 := by omega
          subst hk_eq
          have hz1 : (N + 1).descFactorial (N + 3) = 0 :=
            Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
          have hz2 : (N + 2).descFactorial (N + 3) = 0 :=
            Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
          have hz3 : (N + 1).descFactorial (N + 2) = 0 :=
            Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
          rw [hz1, hz2, hz3]
          simp
      · have hemp : Finset.Ico k (N + 2) = ∅ := Finset.Ico_eq_empty (by omega)
        rw [hemp, Finset.sum_empty, mul_zero]
        exact (Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)).symm
  refine ⟨hhockey, ?_⟩
  intro k n hkn
  have hmirror : n.descFactorial (k + 1) = (n - k).ascFactorial (k + 1) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.ascFactorial_eq_prod_range]
    rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    omega
  have hshift : (n - k) * (n + 1).descFactorial (k + 1) = (n + 1) * n.descFactorial (k + 1) := by
    have h1 := Nat.succ_descFactorial_succ n (k + 1)
    have h2 := Nat.descFactorial_succ (n + 1) (k + 1)
    have hsub : n + 1 - (k + 1) = n - k := by omega
    rw [hsub] at h2
    have h3 : (n + 1).descFactorial (k + 2) = (n + 1) * n.descFactorial (k + 1) := h1
    linarith
  have hfac : ∀ p : ℕ,
      (n + 1).factorization p + (n.descFactorial (k + 1)).factorization p =
        (n - k).factorization p + ((n + 1).descFactorial (k + 1)).factorization p := by
    intro p
    have hd1 : n.descFactorial (k + 1) ≠ 0 := by
      have hm := Nat.factorial_mul_descFactorial (by omega : k + 1 ≤ n)
      intro h0; rw [h0, mul_zero] at hm; exact Nat.factorial_ne_zero n hm.symm
    have hd2 : (n + 1).descFactorial (k + 1) ≠ 0 := by
      have hm := Nat.factorial_mul_descFactorial (by omega : k + 1 ≤ n + 1)
      intro h0; rw [h0, mul_zero] at hm; exact Nat.factorial_ne_zero (n + 1) hm.symm
    have h := congrArg (fun x => x.factorization p) hshift.symm
    rw [Nat.factorization_mul (Nat.succ_ne_zero n) hd1,
      Nat.factorization_mul (by omega : n - k ≠ 0) hd2,
      Finsupp.add_apply, Finsupp.add_apply] at h
    exact h
  refine ⟨hmirror, hshift, hfac, ?_⟩
  rw [hmirror]
