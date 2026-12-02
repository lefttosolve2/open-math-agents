import OMAReductions.R_Erdos396_erdos_396_R34

-- Step Erdos396.erdos_396.R34.H1: hypothesis H1 of reduction Erdos396.erdos_396.R34

lemma oma396_sum_single (k n p : ℕ) (hkn : k < n) (hp : p.Prime) (hkp : k < p) :
    ∃ j ∈ Finset.range (k + 1), ∀ i ∈ Finset.range (k + 1), i ≠ j →
      (n - i).factorization p = 0 := by
  by_cases h : ∃ j ∈ Finset.range (k + 1), p ∣ n - j
  · obtain ⟨j, hj, hpj⟩ := h
    refine ⟨j, hj, fun i hi hij => ?_⟩
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hpi
    rw [Finset.mem_range] at hi hj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hd : p ∣ (n - i) - (n - j) := Nat.dvd_sub hpi hpj
      have he : (n - i) - (n - j) = j - i := by omega
      rw [he] at hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    · have hd : p ∣ (n - j) - (n - i) := Nat.dvd_sub hpj hpi
      have he : (n - j) - (n - i) = i - j := by omega
      rw [he] at hd
      have := Nat.le_of_dvd (by omega) hd
      omega
  · push_neg at h
    refine ⟨0, by simp, fun i hi _ => Nat.factorization_eq_zero_of_not_dvd (h i hi)⟩

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R34.H1 := by
  refine ⟨fun n p hn hp => ?_, fun k n hkn => ?_⟩
  · rw [Nat.centralBinom_eq_two_mul_choose]
    exact ⟨Nat.factorization_choose_le_log, Nat.pow_factorization_choose_le (by omega)⟩
  · have hd0 : n.descFactorial (k + 1) ≠ 0 := by
      rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
    have hc0 : n.centralBinom ≠ 0 := Nat.centralBinom_ne_zero n
    have hprod : ∀ p, (n.descFactorial (k + 1)).factorization p =
        ∑ i ∈ Finset.range (k + 1), (n - i).factorization p := by
      intro p
      rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod]
      · simp
      · intro i hi
        rw [Finset.mem_range] at hi
        omega
    rw [← Nat.factorization_le_iff_dvd hd0 hc0, Finsupp.le_def]
    constructor
    · intro h
      refine ⟨fun p _ _ => h p, fun p _ _ i hi => ?_⟩
      refine le_trans ?_ (h p)
      rw [hprod p]
      exact Finset.single_le_sum (f := fun i => (n - i).factorization p)
        (fun _ _ => Nat.zero_le _) hi
    · rintro ⟨hlow, hhigh⟩ p
      by_cases hp : p.Prime
      · by_cases hpk : p ≤ k
        · exact hlow p hp hpk
        · push_neg at hpk
          obtain ⟨j, hj, hz⟩ := oma396_sum_single k n p hkn hp hpk
          rw [hprod p, Finset.sum_eq_single_of_mem j hj hz]
          exact hhigh p hp hpk j hj
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
        exact Nat.zero_le _
