import OMAReductions.R_oeis_a379857_R1

-- Step oeis-a379857.R1.H1: hypothesis H1 of reduction oeis-a379857.R1
-- Credit: @theopavlove
-- H1 := (∀ n : ℕ, 0 < n → (a n : ℝ) < ((3 * (n : ℝ)) ^ ((1 : ℝ) / 3)))

open Finset

/-- A finset of positive integers bounded by `a` has at most `a` elements. -/
private lemma card_le_of_forall_le (s : Finset ℕ) (a : ℕ)
    (h1 : ∀ x ∈ s, 0 < x) (h2 : ∀ x ∈ s, x ≤ a) : s.card ≤ a := by
  have hsub : s ⊆ Finset.Icc 1 a := by
    intro x hx
    exact Finset.mem_Icc.mpr ⟨h1 x hx, h2 x hx⟩
  have h := Finset.card_le_card hsub
  rw [Nat.card_Icc] at h
  omega

/-- The sum of the squares of a finset of positive integers is at least the sum of
the squares of the first `s.card` positive integers, in the cleared form
`k * (k + 1) * (2 * k + 1) ≤ 6 * ∑ x ∈ s, x ^ 2`. -/
private lemma six_mul_sum_sq (s : Finset ℕ) (hpos : ∀ x ∈ s, 0 < x) :
    s.card * (s.card + 1) * (2 * s.card + 1) ≤ 6 * ∑ x ∈ s, x ^ 2 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a t hlt ih =>
    have hpos_t : ∀ x ∈ t, 0 < x := fun x hx => hpos x (mem_insert_of_mem hx)
    have hmem : a ∉ t := by
      intro h
      have := hlt a h
      omega
    have hcard : (insert a t).card = t.card + 1 := card_insert_of_notMem hmem
    have hsum : ∑ x ∈ insert a t, x ^ 2 = a ^ 2 + ∑ x ∈ t, x ^ 2 := by
      rw [sum_insert hmem]
    have hle : (insert a t).card ≤ a := by
      refine card_le_of_forall_le _ a hpos ?_
      intro x hx
      rcases mem_insert.mp hx with h | h
      · rw [h]
      · exact le_of_lt (hlt x h)
    have ih' := ih hpos_t
    rw [hcard] at hle ⊢
    rw [hsum]
    have hsq : (t.card + 1) ^ 2 ≤ a ^ 2 := by nlinarith
    have hid : (t.card + 1) * (t.card + 2) * (2 * (t.card + 1) + 1) =
        t.card * (t.card + 1) * (2 * t.card + 1) + 6 * (t.card + 1) ^ 2 := by ring
    rw [hid]
    nlinarith [ih', hsq]

theorem OMA.solution : OMA.R_oeis_a379857_R1.H1 := by
  intro n hn
  show (OMA.S_oeis_a379857.a n : ℝ) < (3 * (n : ℝ)) ^ ((1 : ℝ) / 3)
  set S : Finset (Finset ℕ) := (Finset.Icc 1 n).powerset.filter (fun s => ∑ x ∈ s, x ^ 2 = n)
    with hS
  set c : Finset ℕ := S.image Finset.card with hc
  have ha : OMA.S_oeis_a379857.a n = c.card := rfl
  rw [ha]
  rcases Finset.eq_empty_or_nonempty c with h0 | hne
  · rw [h0, Finset.card_empty]
    have hpos : (0 : ℝ) < (3 * (n : ℝ)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_pos_of_pos (by positivity) _
    simpa using hpos
  · set M : ℕ := c.max' hne with hM
    have hMmem : M ∈ c := Finset.max'_mem c hne
    obtain ⟨s, hsS, hsc⟩ := Finset.mem_image.mp hMmem
    have hsub : s ⊆ Finset.Icc 1 n := by
      have h1 := (Finset.mem_filter.mp hsS).1
      exact Finset.mem_powerset.mp h1
    have hssum : ∑ x ∈ s, x ^ 2 = n := (Finset.mem_filter.mp hsS).2
    have hspos : ∀ x ∈ s, 0 < x := fun x hx => (Finset.mem_Icc.mp (hsub hx)).1
    have hM1 : 1 ≤ M := by
      have hsne : s.Nonempty := by
        rcases Finset.eq_empty_or_nonempty s with h | h
        · rw [h] at hssum
          simp at hssum
          omega
        · exact h
      have : 0 < s.card := Finset.card_pos.mpr hsne
      omega
    have hbound : M * (M + 1) * (2 * M + 1) ≤ 6 * n := by
      have h6 := six_mul_sum_sq s hspos
      rw [hssum] at h6
      rwa [hsc] at h6
    have hM3 : (M : ℝ) ^ 3 < 3 * (n : ℝ) := by
      have hR : (M : ℝ) * (M + 1) * (2 * M + 1) ≤ 6 * (n : ℝ) := by exact_mod_cast hbound
      have hM1' : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      nlinarith [hR, hM1', sq_nonneg ((M : ℝ) - 1)]
    have hpow : ((M : ℝ) ^ 3) ^ ((1 : ℝ) / 3) = (M : ℝ) := by
      rw [show (1 : ℝ) / 3 = (((3 : ℕ) : ℝ))⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (x := (M : ℝ)) (by positivity) (by norm_num)
    have hMt : (M : ℝ) < (3 * (n : ℝ)) ^ ((1 : ℝ) / 3) := by
      have hz : (0 : ℝ) < (1 : ℝ) / 3 := by norm_num
      have key := (Real.rpow_lt_rpow_iff (x := (M : ℝ) ^ 3) (y := 3 * (n : ℝ))
        (z := (1 : ℝ) / 3) (by positivity) (by positivity) hz).mpr hM3
      rwa [hpow] at key
    have hcardle : c.card ≤ M := by
      refine card_le_of_forall_le c M ?_ (fun x hx => Finset.le_max' c x hx)
      intro x hx
      obtain ⟨u, huS, huc⟩ := Finset.mem_image.mp hx
      have hune : u.Nonempty := by
        have husum : ∑ y ∈ u, y ^ 2 = n := (Finset.mem_filter.mp huS).2
        rcases Finset.eq_empty_or_nonempty u with h | h
        · rw [h] at husum
          simp at husum
          omega
        · exact h
      have : 0 < u.card := Finset.card_pos.mpr hune
      omega
    have : (c.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcardle
    exact lt_of_le_of_lt this hMt
