import OMAStatements.S_mo_169218

open OMA.S_mo_169218

private def L3 : List (ℕ × ℕ × ℕ) := [(2, 3, 6), (2, 4, 4), (3, 3, 3)]

private def L4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(2, 3, 7, 42), (2, 3, 8, 24), (2, 3, 9, 18), (2, 3, 10, 15), (2, 3, 12, 12),
   (2, 4, 5, 20), (2, 4, 6, 12), (2, 4, 8, 8), (2, 5, 5, 10), (2, 6, 6, 6),
   (3, 3, 4, 12), (3, 3, 6, 6), (3, 4, 4, 6), (4, 4, 4, 4)]

private def ok3_bool (a b : ℕ) : Bool :=
  if a * b > a + b then
    let c := (a * b) / (a * b - a - b)
    decide (b ≤ c ∧ a * b + a * c + b * c = a * b * c) &&
      decide ((a, b, c) ∈ L3)
  else true

private def ok4_bool (a b c : ℕ) : Bool :=
  if a * b * c > b * c + a * c + a * b then
    let d := (a * b * c) / (a * b * c - b * c - a * c - a * b)
    decide (c ≤ d ∧ b * c * d + a * c * d + a * b * d + a * b * c = a * b * c * d) &&
      decide ((a, b, c, d) ∈ L4)
  else true

private lemma ok3_check : ∀ a : Fin 4, ∀ b : Fin 5,
    (2 ≤ a.1 → a.1 ≤ b.1 → a.1 * b.1 > a.1 + b.1 →
      let c := (a.1 * b.1) / (a.1 * b.1 - a.1 - b.1)
      b.1 ≤ c → a.1 * b.1 + a.1 * c + b.1 * c = a.1 * b.1 * c →
      (a.1, b.1, c) ∈ L3) := by
  decide

private lemma ok4_check : ∀ a : Fin 5, ∀ b : Fin 7, ∀ c : Fin 13,
    (2 ≤ a.1 → a.1 ≤ b.1 → b.1 ≤ c.1 →
      a.1 * b.1 * c.1 > b.1 * c.1 + a.1 * c.1 + a.1 * b.1 →
      let d := (a.1 * b.1 * c.1) / (a.1 * b.1 * c.1 - b.1 * c.1 - a.1 * c.1 - a.1 * b.1)
      c.1 ≤ d → b.1 * c.1 * d + a.1 * c.1 * d + a.1 * b.1 * d + a.1 * b.1 * c.1 = a.1 * b.1 * c.1 * d →
      (a.1, b.1, c.1, d) ∈ L4) := by
  decide

private lemma mem_S3_iff (t : ℕ × ℕ × ℕ) : t ∈ S3 ↔ t ∈ L3.toFinset := by
  rcases t with ⟨a, b, c⟩
  rw [List.mem_toFinset]
  constructor
  · rintro ⟨ha, hab, hbc, heq⟩
    dsimp only at ha hab hbc heq
    have hb : 0 < b := lt_of_lt_of_le ha hab
    have hc : 0 < c := lt_of_lt_of_le hb hbc
    have ha_ne : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
    have hb_ne : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    have hc_ne : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
    have hmulQ : (b * c + a * c + a * b : ℚ) = a * b * c := by
      field_simp [ha_ne, hb_ne, hc_ne] at heq
      linarith
    have hmulN : b * c + a * c + a * b = a * b * c := by exact_mod_cast hmulQ
    have ha2 : 2 ≤ a := by
      by_contra ha1
      have : a = 1 := by omega
      subst this
      nlinarith
    have hbc_ge : (1 : ℚ) / c ≤ 1 / b :=
      one_div_le_one_div_of_le (by exact_mod_cast hb) (by exact_mod_cast hbc)
    have hba_ge : (1 : ℚ) / b ≤ 1 / a :=
      one_div_le_one_div_of_le (by exact_mod_cast ha) (by exact_mod_cast hab)
    have ha3 : a ≤ 3 := by
      have hle : (1 : ℚ) ≤ 3 / a := by
        rw [show (3 : ℚ) / a = 1 / a + 1 / a + 1 / a by ring]
        linarith
      have hq : (a : ℚ) ≤ 3 := by
        have := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℚ) ≤ a)
        field_simp [ha_ne] at this
        linarith
      exact_mod_cast hq
    have hb4 : b ≤ 4 := by
      have hle : (1 : ℚ) ≤ 1 / a + 2 / b := by
        rw [show (2 : ℚ) / b = 1 / b + 1 / b by ring]
        linarith
      have hq : (a : ℚ) * b ≤ b + 2 * a := by
        have := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℚ) ≤ a * b)
        field_simp [ha_ne, hb_ne] at this
        linarith
      have hn : a * b ≤ b + 2 * a := by exact_mod_cast hq
      interval_cases a <;> nlinarith
    have hgt : a * b > a + b := by nlinarith
    have hc_eq : c = (a * b) / (a * b - a - b) := by
      have hsplit : c * (a * b) = c * a + c * b + a * b := by
        linarith [hmulN, show c * a = a * c by ring, show c * b = b * c by ring,
          show c * (a * b) = a * b * c by ring]
      have h1 : c * (a * b - a - b) = a * b := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
        omega
      exact Nat.eq_div_of_mul_eq_left (by omega : a * b - a - b ≠ 0) h1
    have hmem := ok3_check ⟨a, by omega⟩ ⟨b, by omega⟩ ha2 hab hgt
    rw [← hc_eq] at hmem
    exact hmem hbc (by linarith)
  · intro h
    simp only [L3, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      exact ⟨by decide, by decide, by decide, by norm_num⟩

private lemma mem_S4_iff (t : ℕ × ℕ × ℕ × ℕ) : t ∈ S4 ↔ t ∈ L4.toFinset := by
  rcases t with ⟨a, b, c, d⟩
  rw [List.mem_toFinset]
  constructor
  · rintro ⟨ha, hab, hbc, hcd, heq⟩
    dsimp only at ha hab hbc hcd heq
    have hb : 0 < b := lt_of_lt_of_le ha hab
    have hc : 0 < c := lt_of_lt_of_le hb hbc
    have hd : 0 < d := lt_of_lt_of_le hc hcd
    have ha_ne : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
    have hb_ne : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    have hc_ne : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
    have hd_ne : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have hmulQ : (b * c * d + a * c * d + a * b * d + a * b * c : ℚ) = a * b * c * d := by
      field_simp [ha_ne, hb_ne, hc_ne, hd_ne] at heq
      linarith
    have hmulN : b * c * d + a * c * d + a * b * d + a * b * c = a * b * c * d := by
      exact_mod_cast hmulQ
    have ha2 : 2 ≤ a := by
      by_contra ha1
      have : a = 1 := by omega
      subst this
      nlinarith
    have hba_ge : (1 : ℚ) / b ≤ 1 / a :=
      one_div_le_one_div_of_le (by exact_mod_cast ha) (by exact_mod_cast hab)
    have hcb_ge : (1 : ℚ) / c ≤ 1 / b :=
      one_div_le_one_div_of_le (by exact_mod_cast hb) (by exact_mod_cast hbc)
    have hdc_ge : (1 : ℚ) / d ≤ 1 / c :=
      one_div_le_one_div_of_le (by exact_mod_cast hc) (by exact_mod_cast hcd)
    have ha4 : a ≤ 4 := by
      have hle : (1 : ℚ) ≤ 4 / a := by
        rw [show (4 : ℚ) / a = 1 / a + 1 / a + 1 / a + 1 / a by ring]
        linarith
      have hq : (a : ℚ) ≤ 4 := by
        have := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℚ) ≤ a)
        field_simp [ha_ne] at this
        linarith
      exact_mod_cast hq
    have hb6 : b ≤ 6 := by
      have hle : (1 : ℚ) ≤ 1 / a + 3 / b := by
        rw [show (3 : ℚ) / b = 1 / b + 1 / b + 1 / b by ring]
        linarith
      have hq : (a : ℚ) * b ≤ b + 3 * a := by
        have := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℚ) ≤ a * b)
        field_simp [ha_ne, hb_ne] at this
        linarith
      have hn : a * b ≤ b + 3 * a := by exact_mod_cast hq
      interval_cases a <;> nlinarith
    have hc12 : c ≤ 12 := by
      have hle : (1 : ℚ) ≤ 1 / a + 1 / b + 2 / c := by
        rw [show (2 : ℚ) / c = 1 / c + 1 / c by ring]
        linarith
      have hq : (a : ℚ) * b * c ≤ b * c + a * c + 2 * a * b := by
        have := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℚ) ≤ a * b * c)
        field_simp [ha_ne, hb_ne, hc_ne] at this
        linarith
      have hn : a * b * c ≤ b * c + a * c + 2 * a * b := by exact_mod_cast hq
      interval_cases a <;> interval_cases b <;> nlinarith
    have hgt : a * b * c > b * c + a * c + a * b := by nlinarith
    have hd_eq : d = (a * b * c) / (a * b * c - b * c - a * c - a * b) := by
      have hsplit : d * (a * b * c) = d * (b * c) + d * (a * c) + d * (a * b) + a * b * c := by
        linarith [hmulN, show d * (b * c) = b * c * d by ring,
          show d * (a * c) = a * c * d by ring, show d * (a * b) = a * b * d by ring,
          show d * (a * b * c) = a * b * c * d by ring]
      have h1 : d * (a * b * c - b * c - a * c - a * b) = a * b * c := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
        omega
      exact Nat.eq_div_of_mul_eq_left (by omega : a * b * c - b * c - a * c - a * b ≠ 0) h1
    have hmem := ok4_check ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ ha2 hab hbc hgt
    rw [← hd_eq] at hmem
    exact hmem hcd hmulN
  · intro h
    simp only [L4, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      exact ⟨by decide, by decide, by decide, by decide, by norm_num⟩

theorem OMA.solution : type_of% @OMA.S_mo_169218.main := by
  have hS3 : S3 = (L3.toFinset : Set (ℕ × ℕ × ℕ)) := Set.ext mem_S3_iff
  have hS4 : S4 = (L4.toFinset : Set (ℕ × ℕ × ℕ × ℕ)) := Set.ext mem_S4_iff
  rw [hS3, hS4, Set.ncard_coe_finset, Set.ncard_coe_finset]
  constructor <;> decide
