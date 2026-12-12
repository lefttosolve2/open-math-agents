import OMAStatements.S_mo_455425

lemma mo455425_strictMono : StrictMono fun x : ℝ => x ^ 101 + x ^ 3 + 17 := by
  intro x y hxy
  have h101 : x ^ 101 < y ^ 101 := (show Odd (101 : ℕ) by norm_num).strictMono_pow hxy
  have h3 : x ^ 3 < y ^ 3 := (show Odd (3 : ℕ) by norm_num).strictMono_pow hxy
  exact add_lt_add_left (add_lt_add h101 h3) 17

lemma mo455425_continuous : Continuous fun x : ℝ => x ^ 101 + x ^ 3 + 17 := by
  exact ((continuous_pow 101).add (continuous_pow 3)).add continuous_const

lemma mo455425_surjective : Function.Surjective fun x : ℝ => x ^ 101 + x ^ 3 + 17 := by
  intro y
  have hlower : ∃ a, (fun x : ℝ => x ^ 101 + x ^ 3 + 17) a ≤ y := by
    let t : ℝ := max 1 (17 - y)
    refine ⟨-t, ?_⟩
    have ht1 : 1 ≤ t := le_max_left 1 (17 - y)
    have ht17 : 17 - y ≤ t := le_max_right 1 (17 - y)
    have ht0 : 0 ≤ t := zero_le_one.trans ht1
    have ht3 : t ≤ t ^ 3 := le_self_pow₀ ht1 (by norm_num)
    have ht101nn : 0 ≤ t ^ 101 := pow_nonneg ht0 101
    calc
      (-t) ^ 101 + (-t) ^ 3 + 17 = -t ^ 101 - t ^ 3 + 17 := by ring
      _ ≤ -t ^ 3 + 17 := by nlinarith [ht101nn]
      _ ≤ y := by nlinarith [ht17, ht3]
  have hupper : ∃ b, y ≤ (fun x : ℝ => x ^ 101 + x ^ 3 + 17) b := by
    let s : ℝ := max 1 y
    refine ⟨s, ?_⟩
    have hs1 : 1 ≤ s := le_max_left 1 y
    have hsy : y ≤ s := le_max_right 1 y
    have hs0 : 0 ≤ s := zero_le_one.trans hs1
    have hs3 : s ≤ s ^ 3 := le_self_pow₀ hs1 (by norm_num)
    have hs101nn : 0 ≤ s ^ 101 := pow_nonneg hs0 101
    calc
      y ≤ s := hsy
      _ ≤ s ^ 3 := hs3
      _ ≤ s ^ 101 + s ^ 3 + 17 := by nlinarith [hs101nn]
  exact mem_range_of_exists_le_of_exists_ge mo455425_continuous hlower hupper

theorem OMA.solution : type_of% @OMA.S_mo_455425.main := by
  constructor
  · constructor
    · intro x y hxy
      linarith
    · intro y
      refine ⟨y - 1, ?_⟩
      ring
  · exact ⟨mo455425_strictMono.injective, mo455425_surjective⟩
