import OMAStatements.S_mo_169218

namespace HN169218

/-- If `1/c + 1/d = k` with `0 < c ≤ d`, then `k * c ≤ 2`. -/
lemma pair_bound {c d : ℕ} (hc : 0 < c) (hcd : c ≤ d) {k : ℚ}
    (h : (1 : ℚ) / c + 1 / d = k) : k * (c : ℚ) ≤ 2 := by
  have hc' : (0 : ℚ) < (c : ℚ) := by exact_mod_cast hc
  have hd' : (0 : ℚ) < (d : ℚ) := by
    have : 0 < d := by omega
    exact_mod_cast this
  have hle : (1 : ℚ) / (d : ℚ) ≤ 1 / (c : ℚ) := by
    apply one_div_le_one_div_of_le hc'
    exact_mod_cast hcd
  have h2 : k ≤ 2 / (c : ℚ) := by
    rw [← h]
    have : (2 : ℚ) / (c : ℚ) = 1 / c + 1 / c := by ring
    rw [this]
    linarith
  calc k * (c : ℚ) ≤ (2 / (c : ℚ)) * (c : ℚ) := by
        apply mul_le_mul_of_nonneg_right h2 (le_of_lt hc')
    _ = 2 := by field_simp

/-- If `1/b + 1/c + 1/d = k` with `0 < b ≤ c ≤ d`, then `k * b ≤ 3`. -/
lemma triple_bound {b c d : ℕ} (hb : 0 < b) (hbc : b ≤ c) (hcd : c ≤ d) {k : ℚ}
    (h : (1 : ℚ) / b + 1 / c + 1 / d = k) : k * (b : ℚ) ≤ 3 := by
  have hb' : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  have hc' : (0 : ℚ) < (c : ℚ) := by
    have : 0 < c := by omega
    exact_mod_cast this
  have hd' : (0 : ℚ) < (d : ℚ) := by
    have : 0 < d := by omega
    exact_mod_cast this
  have h1 : (1 : ℚ) / (c : ℚ) ≤ 1 / (b : ℚ) := by
    apply one_div_le_one_div_of_le hb'; exact_mod_cast hbc
  have h2 : (1 : ℚ) / (d : ℚ) ≤ 1 / (b : ℚ) := by
    apply one_div_le_one_div_of_le hb'; exact_mod_cast (hbc.trans hcd)
  have h3 : k ≤ 3 / (b : ℚ) := by
    rw [← h]
    have : (3 : ℚ) / (b : ℚ) = 1 / b + 1 / b + 1 / b := by ring
    rw [this]
    linarith
  calc k * (b : ℚ) ≤ (3 / (b : ℚ)) * (b : ℚ) := by
        apply mul_le_mul_of_nonneg_right h3 (le_of_lt hb')
    _ = 3 := by field_simp

/-- `pair_bound` with rational `p/q`: `p * c ≤ 2 * q`. -/
lemma pair_bound_nat {c d : ℕ} (hc : 0 < c) (hcd : c ≤ d) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : (1 : ℚ) / c + 1 / d = (p : ℚ) / q) : p * c ≤ 2 * q := by
  have hq' : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq
  have h1 := pair_bound hc hcd h
  have hmul : (q : ℚ) * ((p : ℚ) / (q : ℚ) * (c : ℚ)) ≤ (q : ℚ) * 2 := by
    apply mul_le_mul_of_nonneg_left h1 (le_of_lt hq')
  have hsimp : (q : ℚ) * ((p : ℚ) / (q : ℚ) * (c : ℚ)) = (p : ℚ) * (c : ℚ) := by
    field_simp
  rw [hsimp] at hmul
  have hfin : ((p * c : ℕ) : ℚ) ≤ ((2 * q : ℕ) : ℚ) := by push_cast; linarith
  exact_mod_cast hfin

/-- `triple_bound` with rational `p/q`: `p * b ≤ 3 * q`. -/
lemma triple_bound_nat {b c d : ℕ} (hb : 0 < b) (hbc : b ≤ c) (hcd : c ≤ d) {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q)
    (h : (1 : ℚ) / b + 1 / c + 1 / d = (p : ℚ) / q) : p * b ≤ 3 * q := by
  have hq' : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq
  have h1 := triple_bound hb hbc hcd h
  have hmul : (q : ℚ) * ((p : ℚ) / (q : ℚ) * (b : ℚ)) ≤ (q : ℚ) * 3 := by
    apply mul_le_mul_of_nonneg_left h1 (le_of_lt hq')
  have hsimp : (q : ℚ) * ((p : ℚ) / (q : ℚ) * (b : ℚ)) = (p : ℚ) * (b : ℚ) := by
    field_simp
  rw [hsimp] at hmul
  have hfin : ((p * b : ℕ) : ℚ) ≤ ((3 * q : ℕ) : ℚ) := by push_cast; linarith
  exact_mod_cast hfin

/-- In `S3`, the first entry is at most three. -/
lemma S3_bound {a b c : ℕ} (ha : 0 < a) (hb : a ≤ b) (hc : b ≤ c)
    (heq : (1 : ℚ) / a + 1 / b + 1 / c = 1) : a ≤ 3 := by
  have haq : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
  have hbq : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (by omega : 0 < b)
  have h1 : (1 : ℚ) / (a : ℚ) ≥ 1 / (b : ℚ) := by
    apply one_div_le_one_div_of_le haq
    exact_mod_cast hb
  have h2 : (1 : ℚ) / (b : ℚ) ≥ 1 / (c : ℚ) := by
    apply one_div_le_one_div_of_le hbq
    exact_mod_cast hc
  have hadd : (3 : ℚ) / (a : ℚ) ≥ 1 := by
    calc (3 : ℚ) / (a : ℚ) = 1 / a + 1 / a + 1 / a := by ring
      _ ≥ 1 / a + 1 / b + 1 / c := by linarith
      _ = 1 := heq
  have hle : (a : ℚ) ≤ 3 := by
    have h := (le_div_iff₀ haq).1 hadd
    linarith
  exact_mod_cast hle

/-- In `S4`, the first entry is at most four. -/
lemma S4_bound {a b c d : ℕ} (ha : 0 < a) (hb : a ≤ b) (hc : b ≤ c) (hd : c ≤ d)
    (heq : (1 : ℚ) / a + 1 / b + 1 / c + 1 / d = 1) : a ≤ 4 := by
  have haq : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
  have hbq : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (by omega : 0 < b)
  have hcq : (0 : ℚ) < (c : ℚ) := by exact_mod_cast (by omega : 0 < c)
  have h1 : (1 : ℚ) / (a : ℚ) ≥ 1 / (b : ℚ) := by
    apply one_div_le_one_div_of_le haq
    exact_mod_cast hb
  have h2 : (1 : ℚ) / (b : ℚ) ≥ 1 / (c : ℚ) := by
    apply one_div_le_one_div_of_le hbq
    exact_mod_cast hc
  have h3 : (1 : ℚ) / (c : ℚ) ≥ 1 / (d : ℚ) := by
    apply one_div_le_one_div_of_le hcq
    exact_mod_cast hd
  have hadd : (4 : ℚ) / (a : ℚ) ≥ 1 := by
    calc (4 : ℚ) / (a : ℚ) = 1 / a + 1 / a + 1 / a + 1 / a := by ring
      _ ≥ 1 / a + 1 / b + 1 / c + 1 / d := by linarith
      _ = 1 := heq
  have hle : (a : ℚ) ≤ 4 := by
    have h := (le_div_iff₀ haq).1 hadd
    linarith
  exact_mod_cast hle

end HN169218

namespace HN169218

/-- Enumeration of `S3`. -/
lemma mem_S3_iff (t : ℕ × ℕ × ℕ) :
    t ∈ OMA.S_mo_169218.S3 ↔ t = (2, 3, 6) ∨ t = (2, 4, 4) ∨ t = (3, 3, 3) := by
  constructor
  · rintro h
    obtain ⟨a, b, c⟩ := t
    obtain ⟨ha0, hb0, hc0, heq0⟩ := h
    have ha : 0 < a := by simpa using ha0
    have hb : a ≤ b := by simpa using hb0
    have hc : b ≤ c := by simpa using hc0
    have heq : (1 : ℚ) / (a : ℕ) + 1 / (b : ℕ) + 1 / (c : ℕ) = 1 := by simpa using heq0
    have hb1 : 0 < b := by omega
    have hc1 : 0 < c := by omega
    have ha3 : a ≤ 3 := S3_bound ha hb hc heq
    interval_cases h1 : a <;> push_cast at *
    · exfalso
      have p1 : (0 : ℚ) < 1 / (b : ℚ) := by
        apply div_pos one_pos; exact_mod_cast hb1
      have p2 : (0 : ℚ) < 1 / (c : ℚ) := by
        apply div_pos one_pos; exact_mod_cast hc1
      linarith
    · have he : (1 : ℚ) / (b : ℕ) + 1 / (c : ℕ) = (1 : ℚ) / 2 := by linarith
      have hbub : b ≤ 4 := by
        have h := pair_bound_nat (c := b) (d := c) hb1 hc (p := 1) (q := 2)
          (by norm_num) (by norm_num) he
        omega
      interval_cases h2 : b <;> push_cast at *
      · exfalso
        have p2 : (0 : ℚ) < 1 / (c : ℚ) := by
          apply div_pos one_pos; exact_mod_cast hc1
        linarith
      · have hc6 : c = 6 := by
          have hq : (c : ℚ) = 6 := by
            have hcne : ((c : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
            norm_num at he
            field_simp at he
            linarith
          exact_mod_cast hq
        try rw [h1]
        try rw [h2]
        try rw [hc6]
        simp
      · have hc4 : c = 4 := by
          have hq : (c : ℚ) = 4 := by
            have hcne : ((c : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
            norm_num at he
            field_simp at he
            linarith
          exact_mod_cast hq
        try rw [h1]
        try rw [h2]
        try rw [hc4]
        simp
    · have he : (1 : ℚ) / (b : ℕ) + 1 / (c : ℕ) = (2 : ℚ) / 3 := by linarith
      have hb3 : b ≤ 3 := by
        have h := pair_bound_nat (c := b) (d := c) hb1 hc (p := 2) (q := 3)
          (by norm_num) (by norm_num) he
        omega
      have hb3e : b = 3 := by omega
      rw [hb3e] at he
      push_cast at he
      have hc3 : c = 3 := by
        have hq : (c : ℚ) = 3 := by
          have hcne : ((c : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
          norm_num at he
          field_simp at he
          linarith
        exact_mod_cast hq
      try rw [h1]
      try rw [hb3e]
      try rw [hc3]
      simp
  · rintro (rfl | rfl | rfl) <;> norm_num [OMA.S_mo_169218.S3]

/-- Enumeration of `S4`. -/
lemma mem_S4_iff (t : ℕ × ℕ × ℕ × ℕ) :
    t ∈ OMA.S_mo_169218.S4 ↔
      t = (2, 3, 7, 42) ∨ t = (2, 3, 8, 24) ∨ t = (2, 3, 9, 18) ∨ t = (2, 3, 10, 15) ∨
      t = (2, 3, 12, 12) ∨ t = (2, 4, 5, 20) ∨ t = (2, 4, 6, 12) ∨ t = (2, 4, 8, 8) ∨
      t = (2, 5, 5, 10) ∨ t = (2, 6, 6, 6) ∨ t = (3, 3, 4, 12) ∨ t = (3, 3, 6, 6) ∨
      t = (3, 4, 4, 6) ∨ t = (4, 4, 4, 4) := by
  constructor
  · rintro h
    obtain ⟨a, b, c, d⟩ := t
    obtain ⟨ha0, hb0, hc0, hd0, heq0⟩ := h
    have ha : 0 < a := by simpa using ha0
    have hb : a ≤ b := by simpa using hb0
    have hc : b ≤ c := by simpa using hc0
    have hd : c ≤ d := by simpa using hd0
    have heq : (1 : ℚ) / (a : ℕ) + 1 / (b : ℕ) + 1 / (c : ℕ) + 1 / (d : ℕ) = 1 := by
      simpa using heq0
    have hb1 : 0 < b := by omega
    have hc1 : 0 < c := by omega
    have hd1 : 0 < d := by omega
    have ha4 : a ≤ 4 := S4_bound ha hb hc hd heq
    interval_cases h1 : a <;> push_cast at *
    · exfalso
      have p1 : (0 : ℚ) < 1 / (b : ℚ) := by
        apply div_pos one_pos; exact_mod_cast hb1
      have p2 : (0 : ℚ) < 1 / (c : ℚ) := by
        apply div_pos one_pos; exact_mod_cast hc1
      have p3 : (0 : ℚ) < 1 / (d : ℚ) := by
        apply div_pos one_pos; exact_mod_cast hd1
      linarith
    · have he : (1 : ℚ) / (b : ℕ) + 1 / (c : ℕ) + 1 / (d : ℕ) = (1 : ℚ) / 2 := by linarith
      have hbub : b ≤ 6 := by
        have h := triple_bound_nat (b := b) (c := c) (d := d) hb1 hc hd (p := 1) (q := 2)
          (by norm_num) (by norm_num) he
        omega
      interval_cases h2 : b <;> push_cast at *
      · exfalso
        have p2 : (0 : ℚ) < 1 / (c : ℚ) := by
          apply div_pos one_pos; exact_mod_cast hc1
        have p3 : (0 : ℚ) < 1 / (d : ℚ) := by
          apply div_pos one_pos; exact_mod_cast hd1
        linarith
      · -- b = 3
        have he2 : (1 : ℚ) / (c : ℕ) + 1 / (d : ℕ) = (1 : ℚ) / 6 := by linarith
        have hcub : c ≤ 12 := by
          have h := pair_bound_nat (c := c) (d := d) hc1 hd (p := 1) (q := 6)
            (by norm_num) (by norm_num) he2
          omega
        interval_cases h3 : c; push_cast at *
        · exfalso
          have p3 : (0 : ℚ) < 1 / (d : ℚ) := by
            apply div_pos one_pos; exact_mod_cast hd1
          linarith
        · exfalso
          have p3 : (0 : ℚ) < 1 / (d : ℚ) := by
            apply div_pos one_pos; exact_mod_cast hd1
          linarith
        · exfalso
          have p3 : (0 : ℚ) < 1 / (d : ℚ) := by
            apply div_pos one_pos; exact_mod_cast hd1
          linarith
        · exfalso
          have p3 : (0 : ℚ) < 1 / (d : ℚ) := by
            apply div_pos one_pos; exact_mod_cast hd1
          linarith
        · have hd42 : d = 42 := by
            have hq : (d : ℚ) = 42 := by
              have hdne : ((d : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
              norm_num at he2
              field_simp at he2
              linarith
            exact_mod_cast hq
          try rw [h1]
          try rw [h2]
          try rw [h3]
          try rw [hd42]
          simp
        · have hd24 : d = 24 := by
            have hq : (d : ℚ) = 24 := by
              have hdne : ((d : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
              norm_num at he2
              field_simp at he2
              linarith
            exact_mod_cast hq
          try rw [h1]
          try rw [h2]
          try rw [h3]
          try rw [hd24]
          simp
        · have hd18 : d = 18 := by
            have hq : (d : ℚ) = 18 := by
              have hdne : ((d : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
              norm_num at he2
              field_simp at he2
              linarith
            exact_mod_cast hq
          try rw [h1]
          try rw [h2]
          try rw [h3]
          try rw [hd18]
          simp
        · have hd15 : d = 15 := by
            have hq : (d : ℚ) = 15 := by
              have hdne : ((d : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
              norm_num at he2
              field_simp at he2
              linarith
            exact_mod_cast hq
          try rw [h1]
          try rw [h2]
          try rw [h3]
          try rw [hd15]
          simp
        · exfalso
          have hq : (d : ℚ) = 66 / 5 := by
            have hdne : ((d : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
            norm_num at he2
            field_simp at he2
            linarith
          have h5 : (5 : ℚ) * (d : ℚ) = 66 := by linarith
          have h5n : 5 * d = 66 := by exact_mod_cast h5
          omega
        · have hd12 : d = 12 := by
            have hq : (d : ℚ) = 12 := by
              have hdne : ((d : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
              norm_num at he2
              field_simp at he2
              linarith
            exact_mod_cast hq
          try rw [h1]
          try rw [h2]
          try rw [h3]
          try rw [hd12]
          simp
      · -- b = 4
        have he2 : (1 : ℚ) / (c : ℕ) + 1 / (d : ℕ) = (1 : ℚ) / 4 := by linarith
        have hcub : c ≤ 8 := by
          have h := pair_bound_nat (c := c) (d := d) hc1 hd (p := 1) (q := 4)
            (by norm_num) (by norm_num) he2
          omega
        interval_cases h3 : c; push_cast at *
        · exfalso
          have p3 : (0 : ℚ) < 1 / (d : ℚ) := by
            apply div_pos one_pos; exact_mod_cast hd1
          linarith
        · have hd20 : d = 20 := by
            have hq : (d : ℚ) = 20 := by
              have hdne : ((d : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
              norm_num at he2
              field_simp at he2
              linarith
            exact_mod_cast hq
          try rw [h1]
          try rw [h2]
          try rw [h3]
          try rw [hd20]
          simp
        · have hd12 : d = 12 := by
            have hq : (d : ℚ) = 12 := by
              have hdne : ((d : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
              norm_num at he2
              field_simp at he2
              linarith
            exact_mod_cast hq
          try rw [h1]
          try rw [h2]
          try rw [h3]
          try rw [hd12]
          simp
        · exfalso
          have hq : (d : ℚ) = 28 / 3 := by
            have hdne : ((d : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
            norm_num at he2
            field_simp at he2
            linarith
          have h3' : (3 : ℚ) * (d : ℚ) = 28 := by linarith
          have h3n : 3 * d = 28 := by exact_mod_cast h3'
          omega
        · have hd8 : d = 8 := by
            have hq : (d : ℚ) = 8 := by
              have hdne : ((d : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
              norm_num at he2
              field_simp at he2
              linarith
            exact_mod_cast hq
          try rw [h1]
          try rw [h2]
          try rw [h3]
          try rw [hd8]
          simp
      · -- b = 5
        have he2 : (1 : ℚ) / (c : ℕ) + 1 / (d : ℕ) = (3 : ℚ) / 10 := by linarith
        have hcub : c ≤ 6 := by
          have h := pair_bound_nat (c := c) (d := d) hc1 hd (p := 3) (q := 10)
            (by norm_num) (by norm_num) he2
          omega
        interval_cases h3 : c; push_cast at *
        · have hd10 : d = 10 := by
            have hq : (d : ℚ) = 10 := by
              have hdne : ((d : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
              norm_num at he2
              field_simp at he2
              linarith
            exact_mod_cast hq
          try rw [h1]
          try rw [h2]
          try rw [h3]
          try rw [hd10]
          simp
        · exfalso
          have hq : (d : ℚ) = 15 / 2 := by
            have hdne : ((d : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
            norm_num at he2
            field_simp at he2
            linarith
          have h2' : (2 : ℚ) * (d : ℚ) = 15 := by linarith
          have h2n : 2 * d = 15 := by exact_mod_cast h2'
          omega
      · -- b = 6
        have he2 : (1 : ℚ) / (c : ℕ) + 1 / (d : ℕ) = (1 : ℚ) / 3 := by linarith
        have hcub : c ≤ 6 := by
          have h := pair_bound_nat (c := c) (d := d) hc1 hd (p := 1) (q := 3)
            (by norm_num) (by norm_num) he2
          omega
        interval_cases h3 : c; push_cast at *
        · have hd6 : d = 6 := by
            have hq : (d : ℚ) = 6 := by
              have hdne : ((d : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
              norm_num at he2
              field_simp at he2
              linarith
            exact_mod_cast hq
          try rw [h1]
          try rw [h2]
          try rw [h3]
          try rw [hd6]
          simp
    · -- a = 3
      have he : (1 : ℚ) / (b : ℕ) + 1 / (c : ℕ) + 1 / (d : ℕ) = (2 : ℚ) / 3 := by linarith
      have hbub : b ≤ 4 := by
        have h := triple_bound_nat (b := b) (c := c) (d := d) hb1 hc hd (p := 2) (q := 3)
          (by norm_num) (by norm_num) he
        omega
      interval_cases h2 : b <;> push_cast at *
      · -- b = 3
        have he2 : (1 : ℚ) / (c : ℕ) + 1 / (d : ℕ) = (1 : ℚ) / 3 := by linarith
        have hcub : c ≤ 6 := by
          have h := pair_bound_nat (c := c) (d := d) hc1 hd (p := 1) (q := 3)
            (by norm_num) (by norm_num) he2
          omega
        interval_cases h3 : c; push_cast at *
        · exfalso
          have p3 : (0 : ℚ) < 1 / (d : ℚ) := by
            apply div_pos one_pos; exact_mod_cast hd1
          linarith
        · have hd12 : d = 12 := by
            have hq : (d : ℚ) = 12 := by
              have hdne : ((d : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
              norm_num at he2
              field_simp at he2
              linarith
            exact_mod_cast hq
          try rw [h1]
          try rw [h2]
          try rw [h3]
          try rw [hd12]
          simp
        · exfalso
          have hq : (d : ℚ) = 15 / 2 := by
            have hdne : ((d : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
            norm_num at he2
            field_simp at he2
            linarith
          have h2' : (2 : ℚ) * (d : ℚ) = 15 := by linarith
          have h2n : 2 * d = 15 := by exact_mod_cast h2'
          omega
        · have hd6 : d = 6 := by
            have hq : (d : ℚ) = 6 := by
              have hdne : ((d : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
              norm_num at he2
              field_simp at he2
              linarith
            exact_mod_cast hq
          try rw [h1]
          try rw [h2]
          try rw [h3]
          try rw [hd6]
          simp
      · -- b = 4
        have he2 : (1 : ℚ) / (c : ℕ) + 1 / (d : ℕ) = (5 : ℚ) / 12 := by linarith
        have hcub : c ≤ 4 := by
          have h := pair_bound_nat (c := c) (d := d) hc1 hd (p := 5) (q := 12)
            (by norm_num) (by norm_num) he2
          omega
        interval_cases h3 : c; push_cast at *
        · have hd6 : d = 6 := by
            have hq : (d : ℚ) = 6 := by
              have hdne : ((d : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
              norm_num at he2
              field_simp at he2
              linarith
            exact_mod_cast hq
          try rw [h1]
          try rw [h2]
          try rw [h3]
          try rw [hd6]
          simp
    · -- a = 4
      have he : (1 : ℚ) / (b : ℕ) + 1 / (c : ℕ) + 1 / (d : ℕ) = (3 : ℚ) / 4 := by linarith
      have hbub : b ≤ 4 := by
        have h := triple_bound_nat (b := b) (c := c) (d := d) hb1 hc hd (p := 3) (q := 4)
          (by norm_num) (by norm_num) he
        omega
      have hb4e : b = 4 := by omega
      rw [hb4e] at he
      push_cast at he
      have he2 : (1 : ℚ) / (c : ℕ) + 1 / (d : ℕ) = (1 : ℚ) / 2 := by linarith
      have hcub : c ≤ 4 := by
        have h := pair_bound_nat (c := c) (d := d) hc1 hd (p := 1) (q := 2)
          (by norm_num) (by norm_num) he2
        omega
      have hc4e : c = 4 := by omega
      rw [hc4e] at he2
      push_cast at he2
      have hd4 : d = 4 := by
        have hq : (d : ℚ) = 4 := by
          have hdne : ((d : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
          norm_num at he2
          field_simp at he2
          linarith
        exact_mod_cast hq
      try rw [h1]
      try rw [hb4e]
      try rw [hc4e]
      try rw [hd4]
      simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    <;> norm_num [OMA.S_mo_169218.S4]

end HN169218

theorem OMA.solution : type_of% @OMA.S_mo_169218.main := by
  have hS3 : OMA.S_mo_169218.S3 =
      ↑({(2, 3, 6), (2, 4, 4), (3, 3, 3)} : Finset (ℕ × ℕ × ℕ)) := by
    ext t
    rw [HN169218.mem_S3_iff]
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
  have hS4 : OMA.S_mo_169218.S4 =
      ↑({(2, 3, 7, 42), (2, 3, 8, 24), (2, 3, 9, 18), (2, 3, 10, 15), (2, 3, 12, 12),
        (2, 4, 5, 20), (2, 4, 6, 12), (2, 4, 8, 8), (2, 5, 5, 10), (2, 6, 6, 6),
        (3, 3, 4, 12), (3, 3, 6, 6), (3, 4, 4, 6), (4, 4, 4, 4)} : Finset (ℕ × ℕ × ℕ × ℕ)) := by
    ext t
    rw [HN169218.mem_S4_iff]
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
  have c3 : ({(2, 3, 6), (2, 4, 4), (3, 3, 3)} : Finset (ℕ × ℕ × ℕ)).card = 3 := by decide
  have c4 : ({(2, 3, 7, 42), (2, 3, 8, 24), (2, 3, 9, 18), (2, 3, 10, 15), (2, 3, 12, 12),
      (2, 4, 5, 20), (2, 4, 6, 12), (2, 4, 8, 8), (2, 5, 5, 10), (2, 6, 6, 6),
      (3, 3, 4, 12), (3, 3, 6, 6), (3, 4, 4, 6), (4, 4, 4, 4)} :
      Finset (ℕ × ℕ × ℕ × ℕ)).card = 14 := by decide
  constructor
  · rw [hS3, Set.ncard_coe_finset, c3]
  · rw [hS4, Set.ncard_coe_finset, c4]
