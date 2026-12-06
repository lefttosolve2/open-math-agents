import OMAStatements.S_arxiv_2305_18058

private lemma sum_choose_half_odd (g : ℕ) :
    2 * ∑ t ∈ Finset.range (g + 1), (2 * g + 1).choose t = 2 * 4 ^ g := by
  have htot : ∑ t ∈ Finset.range (2 * g + 2), (2 * g + 1).choose t = 2 ^ (2 * g + 1) :=
    Nat.sum_range_choose (2 * g + 1)
  have hsplit : (∑ t ∈ Finset.range (2 * g + 2), (2 * g + 1).choose t) =
      (∑ t ∈ Finset.range (g + 1), (2 * g + 1).choose t) +
      (∑ t ∈ Finset.range (g + 1), (2 * g + 1).choose (g + 1 + t)) := by
    rw [show 2 * g + 2 = (g + 1) + (g + 1) by omega, Finset.sum_range_add]
  have hsymm : (∑ t ∈ Finset.range (g + 1), (2 * g + 1).choose (g + 1 + t)) =
      ∑ t ∈ Finset.range (g + 1), (2 * g + 1).choose t := by
    refine Finset.sum_bij (fun t _ => g - t) ?_ ?_ ?_ ?_
    · intro t ht; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega)
    · intro t1 h1 t2 h2 h; have := Finset.mem_range.mp h1; have := Finset.mem_range.mp h2; omega
    · intro s hs; exact ⟨g - s, Finset.mem_range.mpr (by have := Finset.mem_range.mp hs; omega), by have := Finset.mem_range.mp hs; omega⟩
    · intro t ht
      have ht' := Finset.mem_range.mp ht
      rw [← Nat.choose_symm (by omega : g + 1 + t ≤ 2 * g + 1)]
      congr 1; omega
  have hpow : 2 ^ (2 * g + 1) = 2 * 4 ^ g := by
    rw [pow_succ, pow_mul]; norm_num; ring
  omega

private lemma sum_choose_half_even (g : ℕ) :
    2 * ∑ t ∈ Finset.range g, (2 * g).choose t + (2 * g).choose g = 4 ^ g := by
  have htot : ∑ t ∈ Finset.range (2 * g + 1), (2 * g).choose t = 2 ^ (2 * g) :=
    Nat.sum_range_choose (2 * g)
  have hsplit : (∑ t ∈ Finset.range (2 * g + 1), (2 * g).choose t) =
      (∑ t ∈ Finset.range g, (2 * g).choose t) + (2 * g).choose g +
      (∑ t ∈ Finset.range g, (2 * g).choose (g + 1 + t)) := by
    rw [show 2 * g + 1 = (g + 1) + g by omega, Finset.sum_range_add, Finset.sum_range_succ]
  have hsymm : (∑ t ∈ Finset.range g, (2 * g).choose (g + 1 + t)) =
      ∑ t ∈ Finset.range g, (2 * g).choose t := by
    refine Finset.sum_bij (fun t _ => g - 1 - t) ?_ ?_ ?_ ?_
    · intro t ht; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega)
    · intro t1 h1 t2 h2 h; have := Finset.mem_range.mp h1; have := Finset.mem_range.mp h2; omega
    · intro s hs; exact ⟨g - 1 - s, Finset.mem_range.mpr (by have := Finset.mem_range.mp hs; omega), by have := Finset.mem_range.mp hs; omega⟩
    · intro t ht
      have ht' := Finset.mem_range.mp ht
      rw [← Nat.choose_symm (by omega : g + 1 + t ≤ 2 * g)]
      congr 1; omega
  have hpow : 2 ^ (2 * g) = 4 ^ g := by rw [pow_mul]; norm_num
  omega

private lemma choose_two_mul_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  have h : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
  exact Nat.mul_div_cancel' h

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_18058.main := by
  intro g hg
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 1 := ⟨g - 1, by omega⟩
  have hS0 : ∑ t ∈ Finset.range (m + 2), (2 * (m + 1) + 1).choose t = 4 ^ (m + 1) :=
    Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) (sum_choose_half_odd (m + 1))
  have hS1 : 2 * ∑ t ∈ Finset.range (m + 1), (2 * (m + 1)).choose t +
      (2 * (m + 1)).choose (m + 1) = 4 ^ (m + 1) := sum_choose_half_even (m + 1)
  have hS2 : 2 * ∑ t ∈ Finset.range m, (2 * m + 1).choose t + 2 * (2 * m + 1).choose m =
      2 * 4 ^ m := by
    have h := sum_choose_half_odd m
    rw [Finset.sum_range_succ] at h
    omega
  have hmid : 2 * (2 * m + 1).choose m = (2 * (m + 1)).choose (m + 1) := by
    have h1 : (2 * (m + 1)).choose (m + 1) = (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.choose_succ_succ]
    have h2 : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
      rw [← Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1)]
      congr 1; omega
    omega
  -- Work in ℤ!
  suffices hz : (2 : ℤ) * (∑ t ∈ Finset.range (m + 2),
      (((m + 1) + 1 - t).choose 2 : ℤ) * ((2 * (m + 1) + 1).choose t : ℤ)) =
      2 * (((m + 1 : ℕ) : ℤ) * (4 : ℤ) ^ m) by
    rw [Finset.sum_range_succ] at hz
    have hsub : m + 1 + 1 - (m + 1) = 1 := by omega
    rw [hsub] at hz
    simp only [show (1 : ℕ).choose 2 = 0 by decide, Nat.cast_zero, zero_mul, add_zero] at hz
    have hz' : (∑ t ∈ Finset.range (m + 1),
        (((m + 1) + 1 - t).choose 2 * (2 * (m + 1) + 1).choose t : ℤ)) =
        ((m + 1 : ℕ) * 4 ^ m : ℤ) := by linarith
    have hnat : ∑ t ∈ Finset.range (m + 1), ((m + 1) + 1 - t).choose 2 * (2 * (m + 1) + 1).choose t =
        (m + 1) * 4 ^ m := by exact_mod_cast hz'
    simpa using hnat
  have hterm : ∀ t ∈ Finset.range (m + 2),
      (2 : ℤ) * ((((m + 1) + 1 - t).choose 2 : ℤ) * ((2 * (m + 1) + 1).choose t : ℤ)) =
      ((m + 2 : ℤ) * (m + 1) * ((2 * (m + 1) + 1).choose t : ℤ)) -
      (2 * (m + 1 : ℤ) * ((t * (2 * (m + 1) + 1).choose t : ℕ) : ℤ)) +
      ((t * (t - 1) * (2 * (m + 1) + 1).choose t : ℕ) : ℤ) := by
    intro t ht
    have ht' : t ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hc : (2 : ℤ) * (((m + 1) + 1 - t).choose 2 : ℤ) =
        ((m + 1 + 1 - t : ℕ) : ℤ) * ((m + 1 - t : ℕ) : ℤ) := by
      have hnat := choose_two_mul_two (m + 1 + 1 - t)
      rw [show m + 1 + 1 - t - 1 = m + 1 - t by omega] at hnat
      exact_mod_cast hnat
    have h1 : ((m + 1 + 1 - t : ℕ) : ℤ) = (m : ℤ) + 2 - t := by omega
    have h2 : ((m + 1 - t : ℕ) : ℤ) = (m : ℤ) + 1 - t := by omega
    have h3 : ((t * (t - 1) : ℕ) : ℤ) = (t : ℤ) * ((t : ℤ) - 1) := by
      cases t with
      | zero => simp
      | succ k => push_cast; ring
    calc (2 : ℤ) * ((((m + 1) + 1 - t).choose 2 : ℤ) * ((2 * (m + 1) + 1).choose t : ℤ))
        = (2 * (((m + 1) + 1 - t).choose 2 : ℤ)) * ((2 * (m + 1) + 1).choose t : ℤ) := by ring
      _ = ((m : ℤ) + 2 - t) * ((m : ℤ) + 1 - t) * ((2 * (m + 1) + 1).choose t : ℤ) := by rw [hc, h1, h2]
      _ = ((m + 2 : ℤ) * (m + 1) * ((2 * (m + 1) + 1).choose t : ℤ)) -
          (2 * (m + 1 : ℤ) * ((t * (2 * (m + 1) + 1).choose t : ℕ) : ℤ)) +
          ((t * (t - 1) * (2 * (m + 1) + 1).choose t : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_mul, h3]
        ring
  rw [Finset.mul_sum, Finset.sum_congr rfl hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hA : (∑ t ∈ Finset.range (m + 2), ((2 * (m + 1) + 1).choose t : ℤ)) = (4 : ℤ) ^ (m + 1) := by
    exact_mod_cast hS0
  have hB : (∑ t ∈ Finset.range (m + 2), ((t * (2 * (m + 1) + 1).choose t : ℕ) : ℤ)) =
      (2 * (m + 1 : ℤ) + 1) * (∑ u ∈ Finset.range (m + 1), ((2 * (m + 1)).choose u : ℤ)) := by
    rw [Finset.sum_range_succ']
    simp only [zero_mul, Nat.cast_zero, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h' : (u + 1) * (2 * (m + 1) + 1).choose (u + 1) =
        (2 * (m + 1) + 1) * (2 * (m + 1)).choose u := by
      have := Nat.add_one_mul_choose_eq (2 * (m + 1)) u
      linarith
    exact_mod_cast h'
  have hC : (∑ t ∈ Finset.range (m + 2), ((t * (t - 1) * (2 * (m + 1) + 1).choose t : ℕ) : ℤ)) =
      (2 * (m + 1 : ℤ) + 1) * (2 * (m + 1 : ℤ)) *
        (∑ v ∈ Finset.range m, ((2 * m + 1).choose v : ℤ)) := by
    rw [Finset.sum_range_succ']
    simp only [zero_mul, Nat.cast_zero, add_zero]
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_self, mul_zero, zero_mul, Nat.cast_zero, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have h1 : (v + 2) * (2 * (m + 1) + 1).choose (v + 2) =
        (2 * (m + 1) + 1) * (2 * (m + 1)).choose (v + 1) := by
      have := Nat.add_one_mul_choose_eq (2 * (m + 1)) (v + 1)
      linarith
    have h2 : (v + 1) * (2 * (m + 1)).choose (v + 1) =
        (2 * (m + 1)) * (2 * m + 1).choose v := by
      have := Nat.add_one_mul_choose_eq (2 * m + 1) v
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega] at this
      linarith
    have h3 : (v + 2) * (v + 2 - 1) * (2 * (m + 1) + 1).choose (v + 2) =
        (2 * (m + 1) + 1) * (2 * (m + 1)) * (2 * m + 1).choose v := by
      have : (v + 2) * (v + 2 - 1) * (2 * (m + 1) + 1).choose (v + 2) =
          (v + 1) * ((v + 2) * (2 * (m + 1) + 1).choose (v + 2)) := by
        rw [show v + 2 - 1 = v + 1 by omega]; ring
      rw [this, h1]
      calc (v + 1) * ((2 * (m + 1) + 1) * (2 * (m + 1)).choose (v + 1))
          = (2 * (m + 1) + 1) * ((v + 1) * (2 * (m + 1)).choose (v + 1)) := by ring
        _ = (2 * (m + 1) + 1) * (2 * (m + 1)) * (2 * m + 1).choose v := by rw [h2]; ring
    exact_mod_cast h3
  rw [hA, hB, hC]
  have hS1z : 2 * (∑ u ∈ Finset.range (m + 1), ((2 * (m + 1)).choose u : ℤ)) +
      ((2 * (m + 1)).choose (m + 1) : ℤ) = (4 : ℤ) ^ (m + 1) := by exact_mod_cast hS1
  have hS2z : 2 * (∑ v ∈ Finset.range m, ((2 * m + 1).choose v : ℤ)) +
      ((2 * (m + 1)).choose (m + 1) : ℤ) = 2 * (4 : ℤ) ^ m := by
    rw [← hmid] at *; exact_mod_cast hS2
  have hpow : (4 : ℤ) ^ (m + 1) = 4 * (4 : ℤ) ^ m := by rw [pow_succ]; ring
  push_cast
  linear_combination (m + 2) * (m + 1) * hpow - (m + 1) * (2 * (m : ℤ) + 3) * hS1z +
    (m + 1) * (2 * (m : ℤ) + 3) * hS2z - (m + 1) * (2 * (m : ℤ) + 3) * hpow
