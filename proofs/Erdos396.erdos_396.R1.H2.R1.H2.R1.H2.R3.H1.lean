import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R3

lemma erdos396_padic_sum_bound (k n p m : ℕ) (hp : p.Prime) (hkn : k < n)
    (hkp : k + 1 < p) (hbound : ∀ i ≤ k, padicValNat p (n - i) ≤ m) :
    ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤ m := by
  letI : Fact p.Prime := ⟨hp⟩
  let I := (Finset.range (k + 1)).filter fun i => padicValNat p (n - i) ≠ 0
  have hIcard : I.card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro i j hi hj
    rcases Finset.mem_filter.mp hi with ⟨hir, hiz⟩
    rcases Finset.mem_filter.mp hj with ⟨hjr, hjz⟩
    have hi_le : i ≤ k := by simpa using Finset.mem_range.mp hir
    have hj_le : j ≤ k := by simpa using Finset.mem_range.mp hjr
    have hdivi : p ∣ n - i :=
      (dvd_iff_padicValNat_ne_zero (p := p) (n := n - i) (by omega)).2 hiz
    have hdivj : p ∣ n - j :=
      (dvd_iff_padicValNat_ne_zero (p := p) (n := n - j) (by omega)).2 hjz
    rcases le_total i j with hij | hji
    · by_cases heq : i = j
      · exact heq
      · have hlt : i < j := lt_of_le_of_ne hij heq
        have hd : p ∣ j - i := by
          have hsub := Nat.dvd_sub hdivi hdivj
          have heqsub : (n - i) - (n - j) = j - i := by omega
          rw [← heqsub]
          exact hsub
        have hpos : 0 < j - i := by omega
        have hple : p ≤ j - i := Nat.le_of_dvd hpos hd
        omega
    · by_cases heq : i = j
      · exact heq
      · have hlt : j < i := lt_of_le_of_ne hji (Ne.symm heq)
        have hd : p ∣ i - j := by
          have hsub := Nat.dvd_sub hdivj hdivi
          have heqsub : (n - j) - (n - i) = i - j := by omega
          rw [← heqsub]
          exact hsub
        have hpos : 0 < i - j := by omega
        have hple : p ≤ i - j := Nat.le_of_dvd hpos hd
        omega
  have hsum : (∑ i ∈ Finset.range (k + 1), padicValNat p (n - i)) =
      ∑ i ∈ I, padicValNat p (n - i) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hnot
    have hzero : padicValNat p (n - i) = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hi, hne⟩)
    exact hzero
  have hcase : I.card = 0 ∨ I.card = 1 := by omega
  rcases hcase with hzero | hone
  · have hIempty : I = ∅ := Finset.card_eq_zero.mp hzero
    rw [hsum, hIempty, Finset.sum_empty]
    exact Nat.zero_le _
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hone
    have hir : i ∈ Finset.range (k + 1) := by
      have : i ∈ I := by rw [hi]; simp
      exact (Finset.mem_filter.mp this).1
    have hi_le : i ≤ k := by simpa using Finset.mem_range.mp hir
    rw [hsum, hi, Finset.sum_singleton]
    exact hbound i hi_le

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R3.H1 := by
  intro k n p m hp hkn hkp hbound
  exact erdos396_padic_sum_bound k n p m hp hkn hkp hbound
