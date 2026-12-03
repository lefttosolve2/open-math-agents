import OMAStatements.S_arxiv_2209_04910

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_04910.main := by
  intro F _ _ _ hodd
  have hq0 : ((Fintype.card F : ℕ) : F) = 0 := FiniteField.cast_card_eq_zero F
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have e : Fintype.card F = 2 * (Fintype.card F / 2) + 1 := by omega
    rw [e] at hq0
    push_cast at hq0
    rw [h, zero_mul, zero_add] at hq0
    exact one_ne_zero hq0
  have h3 : Fintype.card F % 3 ≠ 0 → (3 : F) ≠ 0 := by
    intro hm h
    have e : Fintype.card F = 3 * (Fintype.card F / 3) + Fintype.card F % 3 := by omega
    rw [e] at hq0
    push_cast at hq0
    rw [h, zero_mul, zero_add] at hq0
    have hr : Fintype.card F % 3 = 1 ∨ Fintype.card F % 3 = 2 := by omega
    rcases hr with hr | hr
    · rw [hr] at hq0; simp at hq0
    · rw [hr] at hq0
      have h2' : (2 : F) = 0 := by exact_mod_cast hq0
      have : (3 : F) = 2 + 1 := by norm_num
      rw [this, h2', zero_add] at h
      exact one_ne_zero h
  -- if -3 is a square then 3 ∣ q - 1
  have key : ∀ y : F, y ^ 2 = -3 → (3 : F) ≠ 0 → 3 ∣ Fintype.card F - 1 := by
    intro y hy h3'
    set ω : F := (y - 1) / 2
    have hω : ω ^ 2 + ω + 1 = 0 := by
      simp only [ω]
      field_simp
      linear_combination hy
    have hω0 : ω ≠ 0 := by
      intro h; rw [h] at hω; simp at hω
    have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
    have hω1 : ω ≠ 1 := by
      intro h; rw [h] at hω; apply h3'; linear_combination hω
    let u : Fˣ := Units.mk0 ω hω0
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hu : orderOf u = 3 := by
      apply orderOf_eq_prime
      · ext; simp [u, hω3]
      · intro h; apply hω1; have := congrArg Units.val h; simpa [u] using this
    have := orderOf_dvd_card (x := u)
    rw [hu, Fintype.card_units] at this
    exact this
  constructor
  · intro hm x hx
    have h3' := h3 (by omega)
    have hy : (3 * x) ^ 2 = -3 := by linear_combination 3 * hx
    have := key (3 * x) hy h3'
    omega
  · intro hm
    have h3' := h3 (by omega)
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hcard : 3 ∣ Fintype.card Fˣ := by rw [Fintype.card_units]; omega
    obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 hcard
    set ω : F := (u : F)
    have hω3 : ω ^ 3 = 1 := by
      have := pow_orderOf_eq_one u
      rw [hu] at this
      have := congrArg Units.val this
      simpa [ω] using this
    have hω1 : ω ≠ 1 := by
      intro h
      have : u = 1 := Units.ext (by simpa [ω] using h)
      rw [this, orderOf_one] at hu
      norm_num at hu
    have hω : ω ^ 2 + ω + 1 = 0 := by
      have : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (sub_eq_zero.1 h) hω1
      · exact h
    set y : F := 2 * ω + 1
    have hy : y ^ 2 = -3 := by simp only [y]; linear_combination 4 * hω
    have hy0 : y ≠ 0 := by
      intro h; rw [h] at hy
      apply h3'; linear_combination hy
    rw [Finset.card_eq_two]
    refine ⟨y / 3, -y / 3, ?_, ?_⟩
    · intro h
      have : y = -y := by
        rw [div_eq_div_iff h3' h3'] at h
        exact mul_right_cancel₀ h3' h
      apply hy0
      have h2y : 2 * y = 0 := by linear_combination this
      rcases mul_eq_zero.1 h2y with h' | h'
      · exact absurd h' h2
      · exact h'
    · ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hx
        have : (3 * x) ^ 2 = y ^ 2 := by linear_combination 3 * hx - hy
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with h | h
        · left; field_simp; linear_combination h
        · right; field_simp; linear_combination h
      · rintro (h | h)
        · rw [h]; field_simp; linear_combination hy
        · rw [h]; field_simp; linear_combination hy
