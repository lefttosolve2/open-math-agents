import OMAStatements.S_oeis_a344083
/-! Shows (3,4,5) is the only listed Pythagorean triple with score 6, via a mod 3 argument on the legs. -/
open OMA.S_oeis_a344083

theorem p2 {k : ℕ} (hk : 3 ≤ k) : polygonal k 2 = k := by
  simp [polygonal]
  omega

theorem sp {m : ℕ} (hm : 3 ≤ m) :
    3 ≤ leastOrder m ∧ 1 ≤ f m ∧ polygonal (leastOrder m) (f m) = m := by
  classical
  have hex : ∃ k : ℕ, 3 ≤ k ∧ ∃ i : ℕ, 1 ≤ i ∧ polygonal k i = m := ⟨m, hm, 2, by decide, p2 hm⟩
  have hk : 3 ≤ leastOrder m ∧ ∃ i : ℕ, 1 ≤ i ∧ polygonal (leastOrder m) i = m := by
    simpa only [leastOrder, dif_pos hex] using Nat.find_spec hex
  obtain ⟨a, i, b⟩ := hk
  have hw : ∃ j : ℕ, 3 ≤ leastOrder m ∧ 1 ≤ j ∧ polygonal (leastOrder m) j = m :=
    ⟨i, a, b⟩
  simpa only [f, dif_pos hw] using Nat.find_spec hw

theorem lo {m k i : ℕ} (hk : 3 ≤ k) (hi : 1 ≤ i)
    (hki : polygonal k i = m) : leastOrder m ≤ k := by
  classical
  have hw : 3 ≤ k ∧ ∃ j : ℕ, 1 ≤ j ∧ polygonal k j = m := ⟨hk, i, hi, hki⟩
  have hex : ∃ k : ℕ, 3 ≤ k ∧ ∃ j : ℕ, 1 ≤ j ∧ polygonal k j = m := ⟨k, hw⟩
  simpa only [leastOrder, dif_pos hex] using Nat.find_min' hex hw

theorem ti {m : ℕ} (hm : 3 ≤ m) : 2 ≤ f m := by
  obtain ⟨_, hi, he⟩ := sp hm
  by_contra! h
  rw [show f m = 1 by omega] at he
  simp [polygonal] at he
  omega

theorem pg {k i : ℕ} (hk : 3 ≤ k) (hi : 3 ≤ i) :
    k + 3 ≤ polygonal k i := by
  have hmul := Nat.mul_le_mul_left (k - 2) (Nat.choose_le_choose 2 hi)
  simp [polygonal] at *
  omega

theorem i2 {m : ℕ} (hm : 3 ≤ m) : f m = 2 ↔ inA090467 m := by
  obtain ⟨hk, _, hvalue⟩ := sp hm
  constructor
  · intro hf
    refine ⟨by omega, ?_⟩
    rintro ⟨k, i, hk', hi, hki⟩
    have := pg hk' hi
    have := lo hk' (by omega) hki
    rw [hf, p2 hk] at hvalue
    omega
  · intro hterm
    have := ti hm
    by_contra
    exact hterm.2 ⟨_, f m, hk, by omega, hvalue⟩

theorem sm {m : ℕ} (hm : 0 < m) (hm' : m < 6) : inA090467 m := by
  refine ⟨hm, ?_⟩
  rintro ⟨k, i, hk, hi, he⟩
  have := pg hk hi
  omega

theorem l3 {x y z : ℕ} (he : x ^ 2 + y ^ 2 = z ^ 2) :
    3 ∣ x ∨ 3 ∣ y := by
  have h : (x ^ 2 + y ^ 2) % 3 = z ^ 2 % 3 := by rw [he]
  rw [Nat.add_mod, Nat.pow_mod, Nat.pow_mod y, Nat.pow_mod z] at h
  have := x.mod_lt (y := 3) (by simp)
  have := y.mod_lt (y := 3) (by simp)
  have := z.mod_lt (y := 3) (by simp)
  simp only [Nat.dvd_iff_mod_eq_zero]
  generalize x % 3 = a at *
  generalize y % 3 = b at *
  generalize z % 3 = c at *
  interval_cases a <;> interval_cases b <;> interval_cases c <;> simp_all

theorem t3 {m : ℕ} (hm : inA090467 m) (hdiv : 3 ∣ m) :
    m = 3 := by
  obtain ⟨t, ht⟩ := hdiv
  have := hm.1
  by_contra
  apply hm.2
  refine ⟨t + 1, 3, by omega, by decide, ?_⟩
  simp [polygonal]
  omega

theorem o3 {b z : ℕ} (hb : 0 < b)
    (he : 3 ^ 2 + b ^ 2 = z ^ 2) : b = 4 ∧ z = 5 := by
  have hlt : b < z := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle 2
    omega
  have hb' : b ≤ 4 := by nlinarith
  have hz : z ≤ 5 := by nlinarith
  interval_cases b <;> interval_cases z <;> norm_num at *

theorem tu {x y z : ℕ} (hx : 0 < x) (hxy : x ≤ y)
    (he : x ^ 2 + y ^ 2 = z ^ 2)
    (hm : inA090467 x ∧ inA090467 y ∧ inA090467 z) :
    x = 3 ∧ y = 4 ∧ z = 5 := by
  rcases l3 he with hdiv | hdiv
  · have hx3 := t3 hm.1 hdiv
    rw [hx3] at he
    exact ⟨hx3, o3 (by omega) he⟩
  · have hy3 := t3 hm.2.1 hdiv
    rw [hy3, add_comm] at he
    have := o3 hx he
    omega

theorem tb {x y z : ℕ} (hx : 0 < x) (hxy : x ≤ y)
    (he : x ^ 2 + y ^ 2 = z ^ 2) : 3 ≤ x ∧ 3 ≤ y ∧ 3 ≤ z := by
  have hlt : y < z := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle 2
    have : 0 < x ^ 2 := by positivity
    omega
  have hx' : 3 ≤ x := by
    by_contra! h
    interval_cases x <;> norm_num at he <;> nlinarith
  omega

theorem te {x y z : ℕ} (ht : listedTriple x y z) :
    x ^ 2 + y ^ 2 = z ^ 2 := by
  have he := ht.2.2.2
  unfold PythagoreanTriple at he
  rw [pow_two, pow_two, pow_two]
  exact_mod_cast he

theorem s6 {x y z : ℕ} (ht : listedTriple x y z) :
    score x y z = 6 ↔ inA090467 x ∧ inA090467 y ∧ inA090467 z := by
  obtain ⟨hx3, hy3, hz3⟩ := tb ht.1 ht.2.1 (te ht)
  have := ti hx3
  have := ti hy3
  have := ti hz3
  unfold score
  rw [← i2 hx3, ← i2 hy3, ← i2 hz3]
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a344083.main := by
  intro x y z
  have hmembers : (listedTriple x y z ∧ inA090467 x ∧ inA090467 y ∧ inA090467 z) ↔
      x = 3 ∧ y = 4 ∧ z = 5 := by
    constructor
    · rintro ⟨ht, hm⟩
      exact tu ht.1 ht.2.1 (te ht) hm
    · rintro ⟨rfl, rfl, rfl⟩
      refine ⟨?_, sm (by decide) (by decide), sm (by decide) (by decide),
        sm (by decide) (by decide)⟩
      norm_num [listedTriple, PythagoreanTriple]
  exact ⟨(and_congr_right s6).trans hmembers, hmembers⟩
