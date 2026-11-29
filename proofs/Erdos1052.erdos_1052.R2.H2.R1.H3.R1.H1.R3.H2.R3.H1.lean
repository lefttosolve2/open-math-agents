import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3_H2_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3_H2_R3.H1 := by
  classical
  intro d b c T hd ho hone hT bal
  obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hone
  have hsD : s ∈ d.primeFactors := by simp [hs]
  have sp := Nat.prime_of_mem_primeFactors hsD
  have sd := Nat.dvd_of_mem_primeFactors hsD
  have s2 : s ≠ 2 := by
    rintro rfl
    exact ho.not_two_dvd_nat sd
  have prodPos : 0 < ∏ p ∈ T, p := Finset.prod_pos fun p hp => (hT p hp).1.pos
  have rhsPos : 0 < 2 ^ b * d * (∏ p ∈ T, p) := by positivity
  have divBal : (∏ p ∈ T, (p + 1)) ∣ 2 ^ b * d * (∏ p ∈ T, p) := by
    rw [← bal]
    simpa [add_comm] using dvd_mul_left (∏ p ∈ T, (1 + p)) c
  have budget (r : ℕ) (hr : r ≠ 2) :
      (∑ p ∈ T, (p + 1).factorization r) ≤ d.factorization r + (if r ∈ T then 1 else 0) := by
    have nz : (∏ p ∈ T, (p + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
    have h := (Nat.factorization_le_iff_dvd nz rhsPos.ne').mpr divBal r
    change (∏ p ∈ T, (p + 1)).factorization r ≤ _ at h
    simp only [Nat.factorization_mul (by positivity : 2 ^ b * d ≠ 0) prodPos.ne',
      Nat.factorization_mul (by positivity : 2 ^ b ≠ 0) hd.ne', Finsupp.add_apply,
      Nat.factorization_prod_apply (fun (p : ℕ) (_ : p ∈ T) => by omega : ∀ p ∈ T, p+1 ≠ 0),
      Nat.factorization_prod_apply (fun p hp => (hT p hp).1.ne_zero),
      Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hr, zero_add] at h
    have sumEq : (∑ x ∈ T, x.factorization r) = ∑ x ∈ T, (if x = r then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [(hT x hx).1.factorization]
      simp [Finsupp.single_apply]
    rw [sumEq] at h
    simpa using h
  let E := T.filter (fun p => s ∣ p+1)
  refine ⟨E, ?_, ?_⟩
  · have sn : s ∉ T := fun h => (hT s h).2.2 sd
    have B := budget s s2
    simp [sn] at B
    calc
      E.card = ∑ _ ∈ E, 1 := by simp
      _ ≤ ∑ p ∈ E, (p+1).factorization s := Finset.sum_le_sum fun p hp =>
        sp.factorization_pos_of_dvd (by omega) (Finset.mem_filter.mp hp).2
      _ ≤ ∑ p ∈ T, (p+1).factorization s :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; omega)
      _ ≤ d.factorization s := B
      _ ≤ d := Nat.factorization_le_of_le_pow (by
        have := Nat.lt_pow_self sp.one_lt (n := d)
        omega)
  · intro p hp q he
    have mem : q ∈ T.filter (fun r => r ∣ p+1) := by simp [he]
    obtain ⟨hq, hdiv⟩ := Finset.mem_filter.mp mem
    have qp := (hT q hq).1
    have pp := (hT p hp).1
    obtain ⟨m, hm⟩ := hdiv
    have m0 : m ≠ 0 := by rintro rfl; simp at hm
    have m1 : m ≠ 1 := by
      rintro rfl
      simp only [mul_one] at hm
      have ev := pp.odd_of_ne_two (hT p hp).2.1
      have od := qp.odd_of_ne_two (hT q hq).2.1
      obtain ⟨i, hi⟩ := ev
      obtain ⟨j, hj⟩ := od
      omega
    have hlt := Nat.mul_le_mul_left q (show 2 ≤ m by omega)
    have := qp.one_lt
    refine ⟨by omega, ?_⟩
    by_cases hexc : p ∈ E
    · exact Or.inl hexc
    right
    have form : m = 2 ^ m.primeFactorsList.length := by
      apply Nat.eq_prime_pow_of_unique_prime_dvd m0
      intro r rp rm
      by_contra r2
      have rd : r ∣ p+1 := hm ▸ dvd_mul_of_dvd_right rm q
      have rnd : ¬ r ∣ d := by
        intro h
        have hmem := Nat.mem_primeFactors.mpr ⟨rp, h, hd.ne'⟩
        rw [hs, Finset.mem_singleton] at hmem
        exact hexc (Finset.mem_filter.mpr ⟨hp, hmem ▸ rd⟩)
      have B := budget r r2
      rw [Nat.factorization_eq_zero_of_not_dvd rnd, zero_add] at B
      have single := Finset.single_le_sum (f := fun x : ℕ => (x+1).factorization r)
        (fun _ _ => Nat.zero_le _) hp
      have pos := rp.factorization_pos_of_dvd (by omega : p+1 ≠ 0) rd
      by_cases hrT : r ∈ T
      · have memr : r ∈ T.filter (fun x => x ∣ p+1) := Finset.mem_filter.mpr ⟨hrT, rd⟩
        rw [he, Finset.mem_singleton] at memr
        subst r
        have sq : q^2 ∣ p+1 := by rw [hm, pow_two]; exact Nat.mul_dvd_mul_left q rm
        have := (qp.pow_dvd_iff_le_factorization (by omega : p+1 ≠ 0)).mp sq
        rw [if_pos hrT] at B
        omega
      · rw [if_neg hrT] at B
        omega
    exact ⟨_, by rw [hm, form, mul_comm]⟩
