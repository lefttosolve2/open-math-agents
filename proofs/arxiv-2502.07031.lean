import OMAStatements.S_arxiv_2502_07031

open OMA.S_arxiv_2502_07031 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2502_07031.main := by
  have hge : ∀ n, 2 ≤ sylvester n := by
    intro n
    induction n with
    | zero => simp [sylvester]
    | succ k ih =>
      simp only [sylvester]
      have : 1 ≤ sylvester k - 1 := by omega
      nlinarith [Nat.mul_le_mul ih this]
  have hP : ∀ n, sylvester n - 1 = ∏ i ∈ Finset.range n, sylvester i := by
    intro n
    induction n with
    | zero => simp [sylvester]
    | succ k ih =>
      rw [Finset.prod_range_succ, ← ih]
      simp only [sylvester]
      rw [Nat.add_sub_cancel, Nat.mul_comm]
  have hdvd : ∀ n i, i < n → sylvester i ∣ sylvester n - 1 := by
    intro n i hi
    rw [hP]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_range.2 hi)
  have hS : ∀ n, ∑ i ∈ Finset.range n, (sylvester n - 1) / sylvester i + 1 = sylvester n - 1 := by
    intro n
    induction n with
    | zero => simp [sylvester]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hk := hge k
      have h1 : ∀ i ∈ Finset.range k,
          (sylvester (k + 1) - 1) / sylvester i = sylvester k * ((sylvester k - 1) / sylvester i) := by
        intro i hi
        obtain ⟨c, hc⟩ := hdvd k i (Finset.mem_range.1 hi)
        have hpos : 0 < sylvester i := by have := hge i; omega
        have e : sylvester (k + 1) - 1 = sylvester i * (sylvester k * c) := by
          simp only [sylvester]
          have : sylvester k * (sylvester k - 1) + 1 - 1 = sylvester k * (sylvester k - 1) := by omega
          rw [this, hc]; ring
        rw [e, hc, Nat.mul_div_cancel_left _ hpos, Nat.mul_div_cancel_left _ hpos]
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
      have h2 : (sylvester (k + 1) - 1) / sylvester k = sylvester k - 1 := by
        simp only [sylvester]
        have : sylvester k * (sylvester k - 1) + 1 - 1 = sylvester k * (sylvester k - 1) := by omega
        rw [this]; exact Nat.mul_div_cancel_left _ (by omega)
      rw [h2]
      obtain ⟨S, hSdef⟩ : ∃ S, S = ∑ i ∈ Finset.range k, (sylvester k - 1) / sylvester i := ⟨_, rfl⟩
      rw [← hSdef] at ih ⊢
      simp only [sylvester]
      obtain ⟨t, ht⟩ : ∃ t, sylvester k = t + 2 := ⟨sylvester k - 2, by omega⟩
      rw [ht] at ih ⊢
      have : S = t := by omega
      rw [this]
      have e : t + 2 - 1 = t + 1 := by omega
      rw [e]
      simp only [Nat.add_sub_cancel]
      ring
  refine ⟨?_, by norm_num [index, sylvester], by norm_num [index, sylvester],
    by norm_num [index, sylvester], by norm_num [index, sylvester]⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm := hge m
  have hd1 : d1 (m + 1) = 2 * (sylvester m - 1) := by
    simp only [d1, Nat.add_sub_cancel]; omega
  have hd1dvd : ∀ i < m, sylvester i ∣ d1 (m + 1) := fun i hi => by
    rw [hd1]; exact Dvd.dvd.mul_left (hdvd m i hi) 2
  have hS2 := hS (m + 1)
  have hSm := hS m
  have hsum2 : ∑ i ∈ Finset.range (m + 1), d2 (m + 1) / sylvester i = d2 (m + 1) - 1 := by
    simp only [d2]; omega
  have hw2 : ∀ i ∈ Finset.range (m + 1), w2 (m + 1) i = d2 (m + 1) / sylvester i := fun i hi => by
    simp [w2, Finset.mem_range.1 hi]
  refine ⟨fun i hi => hdvd _ i hi, hsum2, ?_, ?_, ?_, ?_⟩
  · rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : ∀ i ∈ Finset.range m, w1 (m + 1) i = 2 * ((sylvester m - 1) / sylvester i) := fun i hi => by
      have hi' := Finset.mem_range.1 hi
      have : i + 2 ≤ m + 1 := by omega
      simp only [w1, this, if_true, hd1]
      exact Nat.mul_div_assoc 2 (hdvd m i hi')
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    simp only [w1, hd1]
    simp
    omega
  · intro i hi
    by_cases h : i + 2 ≤ m + 1
    · simp only [w1, h, if_true]
      exact Nat.div_dvd_of_dvd (hd1dvd i (by omega))
    · simp [w1, h]
  · rw [Finset.sum_range_succ, Finset.sum_congr rfl hw2]
    simp [w2, hsum2]
    simp only [d2] at *
    omega
  · intro i hi
    by_cases h : i < m + 1
    · simp only [w2, h, if_true]
      exact Nat.div_dvd_of_dvd (hdvd _ i h)
    · simp [w2, h]
