import OMAStatements.S_mo_446718
import Mathlib
theorem greedy446718 : ∀ (a : ℕ) (r : ℚ) (m : ℕ), r.num.natAbs = a → 0 ≤ r → r < 1 / (m : ℚ) →
    ∃ S : Finset ℕ, (∀ n ∈ S, m < n) ∧ r = ∑ n ∈ S, 1 / (n : ℚ) := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro r m ha hr hrm
  rcases hr.eq_or_lt with h0 | hpos
  · exact ⟨∅, by simp, by simp [← h0]⟩
  have hm : (0 : ℚ) < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hrm; linarith
    · exact_mod_cast h
  have hm1 : (1 : ℚ) ≤ m := by
    have : 0 < m := by exact_mod_cast hm
    exact_mod_cast this
  have h1 : 1 / r ≤ (⌈1 / r⌉₊ : ℚ) := Nat.le_ceil _
  have h2 : (⌈1 / r⌉₊ : ℚ) < 1 / r + 1 := Nat.ceil_lt_add_one (by positivity)
  set n := ⌈1 / r⌉₊ with hn
  have hmr : (m : ℚ) < 1 / r := (lt_one_div hpos hm).1 hrm
  have hmn : (m : ℚ) < n := lt_of_lt_of_le hmr h1
  have hmn' : m < n := by exact_mod_cast hmn
  have hnpos : (0 : ℚ) < n := lt_trans hm hmn
  have hr1 : r < 1 := lt_of_lt_of_le hrm (by rw [div_le_one hm]; exact hm1)
  have hinv : 1 / (n : ℚ) ≤ r := by
    rw [div_le_iff₀ hnpos]
    rw [div_le_iff₀ hpos] at h1
    linarith
  have hr'0 : 0 ≤ r - 1 / n := by linarith
  have hnr : (n : ℚ) * r < 1 + r := by
    have := mul_lt_mul_of_pos_right h2 hpos
    rwa [add_mul, one_div_mul_cancel hpos.ne', one_mul] at this
  have hr'n : r - 1 / n < 1 / (n : ℚ) := by
    rw [lt_div_iff₀ hnpos, sub_mul, one_div_mul_cancel hnpos.ne']
    nlinarith
  have hnum : (r - 1 / n).num.natAbs < a := by
    by_cases hz : r - 1 / n = 0
    · rw [hz]
      have : 0 < r.num := Rat.num_pos.2 hpos
      simp only [Rat.num_zero, Int.natAbs_zero]
      omega
    have hp : (0 : ℚ) < r.num := by exact_mod_cast Rat.num_pos.2 hpos
    have hq : (0 : ℚ) < r.den := by exact_mod_cast r.den_pos
    have hrq : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
    have hdiv : r - 1 / (n : ℚ) = Rat.divInt (r.num * n - r.den) (r.den * n) := by
      rw [Rat.divInt_eq_div]
      push_cast
      conv_lhs => rw [hrq]
      field_simp
    have hX1 : r.num * n - r.den < r.num := by
      have h3 : (n : ℚ) - 1 < r.den / r.num := by
        have := sub_lt_iff_lt_add.2 h2
        rwa [hrq, one_div_div] at this
      have h4 := (lt_div_iff₀ hp).1 h3
      have h5 : (r.num : ℚ) * n - r.den < r.num := by linarith
      exact_mod_cast h5
    have hX0 : 0 ≤ r.num * n - r.den := by
      have h3 := hinv
      rw [hrq, div_le_div_iff₀ hnpos hq] at h3
      have h5 : (0 : ℚ) ≤ r.num * n - r.den := by linarith
      exact_mod_cast h5
    have hXne : r.num * n - r.den ≠ 0 := by
      intro h; apply hz; rw [hdiv, h]; simp
    have hd : (r - 1 / (n : ℚ)).num ∣ r.num * n - r.den := by
      rw [hdiv]
      exact Rat.num_dvd _ (by have : (0 : ℤ) < r.den * n := by positivity
                              omega)
    have h6 := Int.natAbs_le_of_dvd_ne_zero hd hXne
    have h7 : (r.num * n - r.den).natAbs < r.num.natAbs := by omega
    omega
  obtain ⟨S, hS, hsum⟩ := ih _ hnum (r - 1 / n) n rfl hr'0 hr'n
  refine ⟨insert n S, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hmn'
    · exact lt_trans hmn' (hS x hx)
  · rw [Finset.sum_insert (fun h => lt_irrefl n (hS n h)), ← hsum]
    ring
theorem OMA.solution : type_of% @OMA.S_mo_446718.main := by
  intro r hr
  have hex : ∃ k : ℕ, r < harmonic k := by
    obtain ⟨k, hk⟩ := exists_nat_gt (Real.exp (r : ℝ))
    refine ⟨k, ?_⟩
    have h1 := log_add_one_le_harmonic k
    have h2 : (r : ℝ) < Real.log ((k + 1 : ℕ) : ℝ) := by
      rw [Real.lt_log_iff_exp_lt (by positivity)]
      push_cast
      linarith
    have h3 := lt_of_lt_of_le h2 h1
    exact_mod_cast h3
  classical
  let k := Nat.find hex
  have hk : r < harmonic k := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    intro h
    have := hk
    rw [h, harmonic_zero] at this
    linarith
  obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hjle : harmonic j ≤ r := by
    have := Nat.find_min hex (show j < k by omega)
    exact not_lt.1 this
  have hk' : r < harmonic (j + 1) := hj ▸ hk
  rw [harmonic_succ] at hk'
  have hj1 : r - harmonic j < 1 / ((j + 1 : ℕ) : ℚ) := by
    rw [one_div]; linarith
  obtain ⟨S, hS, hsum⟩ := greedy446718 _ (r - harmonic j) (j + 1) rfl (by linarith) hj1
  refine ⟨Finset.Icc 1 j ∪ S, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact (Finset.mem_Icc.1 h).1
    · have := hS x h; omega
  · rw [Finset.sum_union]
    · rw [← hsum]
      have : ∑ n ∈ Finset.Icc 1 j, 1 / (n : ℚ) = harmonic j := by
        rw [harmonic_eq_sum_Icc]; simp [one_div]
      rw [this]; ring
    · rw [Finset.disjoint_left]
      intro x hx hxS
      have := hS x hxS
      have := (Finset.mem_Icc.1 hx).2
      omega
