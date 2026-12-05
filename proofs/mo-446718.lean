import OMAStatements.S_mo_446718

open Finset

theorem OMA.greedy : ∀ a : ℕ, ∀ b k : ℕ, 0 < a → 1 ≤ k → k * a < b →
    ∃ S : Finset ℕ, (∀ n ∈ S, k < n) ∧ (a : ℚ) / b = ∑ n ∈ S, 1 / (n : ℚ) := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b k ha hk hlt
    have hab : a < b := lt_of_le_of_lt (Nat.le_mul_of_pos_left a hk) hlt
    have hb : 0 < b := lt_trans ha hab
    obtain ⟨q, hq⟩ : ∃ q, q = b / a := ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m, m = b % a := ⟨_, rfl⟩
    have hbq : b = a * q + m := by rw [hq, hm]; exact (Nat.div_add_mod b a).symm
    have hma : m < a := by rw [hm]; exact Nat.mod_lt b ha
    by_cases hm0 : m = 0
    · -- a divides b
      have hbq' : b = a * q := by rw [hbq, hm0, add_zero]
      have hkq : k < q := by
        rw [hbq', mul_comm] at hlt
        exact lt_of_mul_lt_mul_left hlt (Nat.zero_le a)
      refine ⟨{q}, by simpa using hkq, ?_⟩
      have hq0' : (q : ℚ) ≠ 0 := by
        have : 0 < q := lt_of_le_of_lt (Nat.zero_le k) hkq
        exact_mod_cast this.ne'
      have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
      rw [sum_singleton, hbq']
      push_cast
      field_simp
    · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
      obtain ⟨a', ha'⟩ : ∃ a', a = m + a' := Nat.exists_eq_add_of_le hma.le
      have ha'pos : 0 < a' := by omega
      have ha'lt : a' < a := by omega
      have hkd : k < q + 1 := by
        by_contra hcon
        have h1 : q + 1 ≤ k := not_lt.mp hcon
        have h2 : (q + 1) * a ≤ k * a := Nat.mul_le_mul_right a h1
        have h3 : (q + 1) * a = a * q + a := by ring
        omega
      have key : a * (q + 1) = b + a' := by
        have h3 : a * (q + 1) = a * q + a := by ring
        omega
      have hlt' : (q + 1) * a' < b * (q + 1) := by
        have h4 : a' < b := lt_trans ha'lt hab
        calc (q + 1) * a' = a' * (q + 1) := mul_comm _ _
          _ < b * (q + 1) := Nat.mul_lt_mul_of_pos_right h4 (Nat.succ_pos q)
      obtain ⟨S, hS, hsum⟩ := ih a' ha'lt (b * (q + 1)) (q + 1) ha'pos (Nat.succ_pos q) hlt'
      refine ⟨insert (q + 1) S, ?_, ?_⟩
      · intro n hn
        rcases mem_insert.1 hn with rfl | hn
        · exact hkd
        · exact lt_trans hkd (hS n hn)
      · have hdS : (q + 1) ∉ S := fun h => lt_irrefl _ (hS _ h)
        rw [sum_insert hdS, ← hsum]
        have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
        have hd0 : ((q : ℚ) + 1) ≠ 0 := by positivity
        have keyQ : (a : ℚ) * ((q : ℚ) + 1) = b + a' := by exact_mod_cast key
        push_cast
        field_simp
        linear_combination keyQ

def OMA.Hsum (m : ℕ) : ℚ := ∑ i ∈ range m, 1 / ((i : ℚ) + 1)

theorem OMA.Hsum_unbounded (r : ℚ) : ∃ n, r < OMA.Hsum n := by
  have ht := Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨n, hn⟩ := (ht.eventually_gt_atTop (r : ℝ)).exists
  refine ⟨n, ?_⟩
  have hcast : ((OMA.Hsum n : ℚ) : ℝ) = ∑ i ∈ range n, 1 / ((i : ℝ) + 1) := by
    simp [OMA.Hsum]
  have h2 : (r : ℝ) < ((OMA.Hsum n : ℚ) : ℝ) := by rw [hcast]; exact hn
  exact_mod_cast h2

theorem OMA.Hsum_eq (m : ℕ) :
    OMA.Hsum m = ∑ j ∈ ((range m).image (fun i : ℕ => i + 1) : Finset ℕ), 1 / (j : ℚ) := by
  rw [sum_image (by intro x _ y _ h; simpa using h)]
  simp [OMA.Hsum]

theorem OMA.solution : type_of% @OMA.S_mo_446718.main := by
  intro r hr
  have hex := OMA.Hsum_unbounded r
  classical
  obtain ⟨n, hn, hmin⟩ : ∃ n, r < OMA.Hsum n ∧ ∀ k < n, ¬ r < OMA.Hsum k :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp [OMA.Hsum] at hn
    linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hle : OMA.Hsum m ≤ r := not_lt.mp (hmin m (Nat.lt_succ_self m))
  have hHsucc : OMA.Hsum (m + 1) = OMA.Hsum m + 1 / ((m : ℚ) + 1) := by
    simp [OMA.Hsum, sum_range_succ]
  have hmemS0 : ∀ j ∈ (range m).image (fun i => i + 1), 0 < j ∧ j < m + 1 := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hj
    have := mem_range.1 hi
    omega
  by_cases heq : r = OMA.Hsum m
  · exact ⟨(range m).image (fun i => i + 1), fun j hj => (hmemS0 j hj).1,
      by rw [heq, OMA.Hsum_eq]⟩
  · obtain ⟨t, ht⟩ : ∃ t, t = r - OMA.Hsum m := ⟨_, rfl⟩
    have hpos : 0 < t := by
      rw [ht]
      exact sub_pos.mpr (lt_of_le_of_ne hle (Ne.symm heq))
    have hlt : t < 1 / ((m : ℚ) + 1) := by
      rw [Nat.succ_eq_add_one, hHsucc] at hn
      rw [ht]
      linarith
    have hnum : 0 < t.num := Rat.num_pos.mpr hpos
    obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = t.num := ⟨t.num.toNat, Int.toNat_of_nonneg hnum.le⟩
    have ha0 : 0 < a := by
      have : (0 : ℤ) < (a : ℤ) := by rw [ha]; exact hnum
      exact_mod_cast this
    have hta : t = (a : ℚ) / (t.den : ℚ) := by
      have h := (Rat.num_div_den t).symm
      rw [← ha, Int.cast_natCast] at h
      exact h
    have hden : (0 : ℚ) < (t.den : ℚ) := by exact_mod_cast t.den_pos
    have hk : (m + 1) * a < t.den := by
      rw [hta, div_lt_div_iff₀ hden (by positivity)] at hlt
      have h5 : (((m + 1) * a : ℕ) : ℚ) < ((t.den : ℕ) : ℚ) := by
        push_cast
        linarith
      exact_mod_cast h5
    obtain ⟨S, hS, hsum⟩ := OMA.greedy a t.den (m + 1) ha0 (Nat.succ_pos m) hk
    refine ⟨(range m).image (fun i => i + 1) ∪ S, ?_, ?_⟩
    · intro j hj
      rcases mem_union.1 hj with hj | hj
      · exact (hmemS0 j hj).1
      · exact lt_trans (Nat.succ_pos m) (hS j hj)
    · have hdisj : Disjoint ((range m).image (fun i => i + 1)) S := by
        rw [disjoint_left]
        intro j hj hjS
        have h6 := hS j hjS
        have h7 := (hmemS0 j hj).2
        omega
      rw [sum_union hdisj, ← OMA.Hsum_eq, ← hsum, ← hta, ht]
      ring
