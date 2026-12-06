import OMAStatements.S_arxiv_2305_18058

private lemma sum_mul_choose (m : ℕ) :
    ∑ t ∈ Finset.range (m + 2), (t : ℤ) * ((m + 1).choose t : ℤ) =
      ((m + 1 : ℕ) : ℤ) * 2 ^ m := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  have hterm : ∀ t : ℕ, ((t + 1 : ℕ) : ℤ) * ((m + 1).choose (t + 1) : ℤ) =
      ((m + 1 : ℕ) : ℤ) * (m.choose t : ℤ) := by
    intro t
    exact_mod_cast (by
      rw [mul_comm, ← Nat.add_one_mul_choose_eq]
      : (t + 1) * (m + 1).choose (t + 1) = (m + 1) * m.choose t)
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  exact_mod_cast Nat.sum_range_choose m

private lemma sum_mul_pred_choose (m : ℕ) :
    ∑ t ∈ Finset.range (m + 3), (t : ℤ) * ((t : ℤ) - 1) * ((m + 2).choose t : ℤ) =
      ((m + 2 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ) * 2 ^ m := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.zero_add, Nat.cast_zero, Nat.cast_one, sub_self, mul_zero, zero_mul, add_zero]
  have hterm : ∀ t : ℕ,
      ((t + 2 : ℕ) : ℤ) * (((t + 2 : ℕ) : ℤ) - 1) * ((m + 2).choose (t + 2) : ℤ) =
        ((m + 2 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ) * (m.choose t : ℤ) := by
    intro t
    have h1 : (t + 2) * (m + 2).choose (t + 2) = (m + 2) * (m + 1).choose (t + 1) := by
      rw [mul_comm, ← Nat.add_one_mul_choose_eq]
    have h2 : (t + 1) * (m + 1).choose (t + 1) = (m + 1) * m.choose t := by
      rw [mul_comm, ← Nat.add_one_mul_choose_eq]
    have h3 : (t + 2) * (t + 1) * (m + 2).choose (t + 2) =
        (m + 2) * (m + 1) * m.choose t := by
      calc (t + 2) * (t + 1) * (m + 2).choose (t + 2)
          = (t + 1) * ((t + 2) * (m + 2).choose (t + 2)) := by ring
        _ = (t + 1) * ((m + 2) * (m + 1).choose (t + 1)) := by rw [h1]
        _ = (m + 2) * ((t + 1) * (m + 1).choose (t + 1)) := by ring
        _ = (m + 2) * ((m + 1) * m.choose t) := by rw [h2]
        _ = (m + 2) * (m + 1) * m.choose t := by ring
    have hsub : ((t + 2 : ℕ) : ℤ) - 1 = ((t + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hsub]
    exact_mod_cast h3
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  exact_mod_cast Nat.sum_range_choose m

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_18058.main := by
  intro g hg
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 1 := ⟨g - 1, by omega⟩
  have hmain : (4 : ℤ) * (∑ t ∈ Finset.range (m + 1),
      ((m + 2 - t).choose 2 * (2 * (m + 1) + 1).choose t : ℤ)) =
      (4 : ℤ) * (((m + 1) * 4 ^ m : ℕ) : ℤ) := by
    let f : ℕ → ℤ := fun t =>
      (((m + 2 : ℕ) : ℤ) - t) * (((m + 1 : ℕ) : ℤ) - t) * ((2 * m + 3).choose t : ℤ)
    have hlow : (2 : ℤ) * (∑ t ∈ Finset.range (m + 1),
        ((m + 2 - t).choose 2 * (2 * (m + 1) + 1).choose t : ℤ)) =
        ∑ t ∈ Finset.range (m + 1), f t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htm : t < m + 1 := Finset.mem_range.mp ht
      have hc2 : 2 * (m + 2 - t).choose 2 = (m + 2 - t) * (m + 1 - t) := by
        rw [Nat.choose_two_right]
        have heven : 2 ∣ (m + 2 - t) * (m + 2 - t - 1) := Nat.even_mul_pred_self (m + 2 - t) |>.two_dvd
        have hsub : m + 2 - t - 1 = m + 1 - t := by omega
        rw [hsub] at heven ⊢
        exact Nat.mul_div_cancel' heven
      have hc2z : (2 : ℤ) * ((m + 2 - t).choose 2 : ℤ) =
          (((m + 2 : ℕ) : ℤ) - t) * (((m + 1 : ℕ) : ℤ) - t) := by
        have hz : ((2 * (m + 2 - t).choose 2 : ℕ) : ℤ) = (((m + 2 - t) * (m + 1 - t) : ℕ) : ℤ) :=
          congrArg Nat.cast hc2
        push_cast [Nat.cast_sub (show t ≤ m + 2 by omega),
          Nat.cast_sub (show t ≤ m + 1 by omega)] at hz
        exact hz
      have h2m : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
      dsimp only [f]
      rw [h2m, ← mul_assoc, hc2z]
    have hfull_split : ∑ t ∈ Finset.range (2 * m + 4), f t =
        (2 : ℤ) * ∑ t ∈ Finset.range (m + 1), f t := by
      have h1 : 2 * m + 4 = (m + 1) + (m + 3) := by omega
      rw [h1, Finset.sum_range_add]
      have htail : ∑ x ∈ Finset.range (m + 3), f (m + 1 + x) =
          ∑ t ∈ Finset.range (m + 1), f t := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have hf0 : f (m + 1 + 0) = 0 := by dsimp only [f]; push_cast; ring
        have hf1 : f (m + 1 + 1) = 0 := by dsimp only [f]; push_cast; ring
        rw [hf0, hf1, add_zero, add_zero]
        rw [← Finset.sum_range_reflect f (m + 1)]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxm : x < m + 1 := Finset.mem_range.mp hx
        dsimp only [f]
        have hsym : (2 * m + 3).choose (m + 1 + (x + 2)) = (2 * m + 3).choose (m - x) := by
          rw [← Nat.choose_symm (show m + 1 + (x + 2) ≤ 2 * m + 3 by omega)]
          congr 1; omega
        have hidx : m + 1 - 1 - x = m - x := by omega
        rw [hidx, hsym]
        have hsub : ((m - x : ℕ) : ℤ) = (m : ℤ) - (x : ℤ) := Nat.cast_sub (by omega)
        rw [hsub]
        push_cast
        ring
      rw [htail, two_mul]
    have hfull_eval : ∑ t ∈ Finset.range (2 * m + 4), f t =
        (4 : ℤ) * (((m + 1) * 4 ^ m : ℕ) : ℤ) := by
      have hexpand : ∀ t : ℕ, f t =
          (((m + 1 : ℕ) : ℤ) * ((m + 2 : ℕ) : ℤ)) * ((2 * m + 3).choose t : ℤ) -
          (2 * ((m + 1 : ℕ) : ℤ)) * ((t : ℤ) * ((2 * m + 3).choose t : ℤ)) +
          ((t : ℤ) * ((t : ℤ) - 1) * ((2 * m + 3).choose t : ℤ)) := by
        intro t
        dsimp only [f]
        push_cast
        ring
      simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hS0 : ∑ t ∈ Finset.range (2 * m + 4), ((2 * m + 3).choose t : ℤ) = 2 ^ (2 * m + 3) := by
        exact_mod_cast Nat.sum_range_choose (2 * m + 3)
      have hS1 : ∑ t ∈ Finset.range (2 * m + 4), (t : ℤ) * ((2 * m + 3).choose t : ℤ) =
          ((2 * m + 3 : ℕ) : ℤ) * 2 ^ (2 * m + 2) := by
        simpa [Nat.add_assoc] using sum_mul_choose (2 * m + 2)
      have hS2 : ∑ t ∈ Finset.range (2 * m + 4), (t : ℤ) * ((t : ℤ) - 1) * ((2 * m + 3).choose t : ℤ) =
          ((2 * m + 3 : ℕ) : ℤ) * ((2 * m + 2 : ℕ) : ℤ) * 2 ^ (2 * m + 1) := by
        simpa [Nat.add_assoc] using sum_mul_pred_choose (2 * m + 1)
      rw [hS0, hS1, hS2]
      have hpow4 : ((4 : ℤ) ^ m) = (2 : ℤ) ^ (2 * m) := by
        rw [pow_mul]
        norm_num
      push_cast
      rw [hpow4]
      ring
    calc (4 : ℤ) * (∑ t ∈ Finset.range (m + 1),
            ((m + 2 - t).choose 2 * (2 * (m + 1) + 1).choose t : ℤ))
        = (2 : ℤ) * ((2 : ℤ) * (∑ t ∈ Finset.range (m + 1),
            ((m + 2 - t).choose 2 * (2 * (m + 1) + 1).choose t : ℤ))) := by ring
      _ = (2 : ℤ) * ∑ t ∈ Finset.range (m + 1), f t := by rw [hlow]
      _ = ∑ t ∈ Finset.range (2 * m + 4), f t := hfull_split.symm
      _ = (4 : ℤ) * (((m + 1) * 4 ^ m : ℕ) : ℤ) := hfull_eval
  have hcancel : ∑ t ∈ Finset.range (m + 1),
      ((m + 2 - t).choose 2 * (2 * (m + 1) + 1).choose t : ℤ) =
      (((m + 1) * 4 ^ m : ℕ) : ℤ) := mul_left_cancel₀ (by norm_num) hmain
  simpa only [Nat.add_sub_cancel] using (by exact_mod_cast hcancel :
    ∑ t ∈ Finset.range (m + 1), (m + 2 - t).choose 2 * (2 * (m + 1) + 1).choose t =
      (m + 1) * 4 ^ m)
