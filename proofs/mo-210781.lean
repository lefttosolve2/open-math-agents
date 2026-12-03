import OMAStatements.S_mo_210781
import Mathlib

open OMA.S_mo_210781

/-- Foot of the perpendicular from `(x, y)` onto the ray through `(a, b)`. -/
theorem OMA.proj210781 (a b x y : ℝ) (hs : 0 < a ^ 2 + b ^ 2) :
    ((x * a + y * b) / (a ^ 2 + b ^ 2) * a) ^ 2 + ((x * a + y * b) / (a ^ 2 + b ^ 2) * b) ^ 2
        = (x * a + y * b) ^ 2 / (a ^ 2 + b ^ 2) ∧
    (x - (x * a + y * b) / (a ^ 2 + b ^ 2) * a) ^ 2
      + (y - (x * a + y * b) / (a ^ 2 + b ^ 2) * b) ^ 2
        = (x * b - y * a) ^ 2 / (a ^ 2 + b ^ 2) := by
  obtain ⟨s, hsd⟩ : ∃ s : ℝ, s = a ^ 2 + b ^ 2 := ⟨_, rfl⟩
  rw [← hsd] at hs ⊢
  have h := hs.ne'
  constructor
  · field_simp
    rw [hsd]
  · field_simp
    rw [hsd]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_210781.main := by
  intro R ε hR hε
  constructor
  · intro hB
    have key1 : ∀ p q : ℕ, p.Prime → q.Prime → (p ≠ 2 ∨ q ≠ 2) →
        1 ≤ ((p : ℝ) - 2) ^ 2 + ((q : ℝ) - 2) ^ 2 := by
      intro p q hp hq hne
      rcases hne with h | h
      · have h3 : 3 ≤ p := by
          have := hp.two_le
          omega
        have h3' : (3 : ℝ) ≤ p := by exact_mod_cast h3
        nlinarith [sq_nonneg ((q : ℝ) - 2)]
      · have h3 : 3 ≤ q := by
          have := hq.two_le
          omega
        have h3' : (3 : ℝ) ≤ q := by exact_mod_cast h3
        nlinarith [sq_nonneg ((p : ℝ) - 2)]
    have h1R : 1 ≤ R := by
      obtain ⟨p, q, hp, hq, hne, hRR, -⟩ := hB 1 0 zero_le_one le_rfl (by norm_num)
      have := key1 p q hp hq hne
      nlinarith
    refine ⟨h1R, ?_⟩
    split_ifs with hlt
    · obtain ⟨p, q, hp, hq, hne, hRR, t, ht, -, hd⟩ :=
        hB 1 1 zero_le_one zero_le_one (by norm_num)
      have hpq : p ≠ q := by
        rintro rfl
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
        have h3 : (p : ℝ) < 3 := by nlinarith
        have h3' : p < 3 := by exact_mod_cast h3
        have h2 := hp.two_le
        have hp2' : p = 2 := by omega
        rcases hne with h | h <;> exact h hp2'
      have hsq : (1 : ℝ) ≤ ((p : ℝ) - q) ^ 2 := by
        rcases lt_or_gt_of_ne hpq with h | h
        · have h' : (p : ℝ) + 1 ≤ q := by exact_mod_cast h
          nlinarith
        · have h' : (q : ℝ) + 1 ≤ p := by exact_mod_cast h
          nlinarith
      nlinarith [sq_nonneg (((p : ℝ) - 2 - t * 1) + ((q : ℝ) - 2 - t * 1))]
    · obtain ⟨p, q, hp, hq, hne, hRR, t, ht, -, hd⟩ :=
        hB 2 1 (by norm_num) zero_le_one (by norm_num)
      have hz : (p : ℤ) + 2 - 2 * q ≠ 0 := by
        intro h
        rcases hp.eq_two_or_odd with h2 | hodd
        · have hq2 : q = 2 := by omega
          rcases hne with h' | h'
          · exact h' h2
          · exact h' hq2
        · omega
      have hsqZ : (1 : ℤ) ≤ ((p : ℤ) + 2 - 2 * q) ^ 2 := by
        rcases lt_or_gt_of_ne hz with h | h
        · nlinarith
        · nlinarith
      have hsq : (1 : ℝ) ≤ ((p : ℝ) + 2 - 2 * q) ^ 2 := by exact_mod_cast hsqZ
      nlinarith [sq_nonneg (2 * ((p : ℝ) - 2 - t * 2) + ((q : ℝ) - 2 - t * 1))]
  · rintro ⟨h1, hth⟩ a b ha hb hab
    have hs : 0 < a ^ 2 + b ^ 2 := by
      have h0 : 0 < (a + b) ^ 2 := by positivity
      nlinarith [sq_nonneg (a - b)]
    have hR1 : 1 ≤ R ^ 2 := by nlinarith
    have e3 : ((3 : ℕ) : ℝ) - 2 = 1 := by norm_num
    have e2 : ((2 : ℕ) : ℝ) - 2 = 0 := by norm_num
    have hs1 : a ^ 2 + b ^ 2 ≤ R ^ 2 * (a ^ 2 + b ^ 2) := by nlinarith
    by_cases hR2 : R ^ 2 < 2
    · rw [if_pos hR2] at hth
      have hεs := mul_le_mul_of_nonneg_right hth hs.le
      rcases le_total b a with hba | hab'
      · refine ⟨3, 2, Nat.prime_three, Nat.prime_two, Or.inl (by norm_num), ?_,
          (1 * a + 0 * b) / (a ^ 2 + b ^ 2), ?_, ?_, ?_⟩
        · rw [e3, e2]
          nlinarith
        · exact div_nonneg (by linarith) hs.le
        · rw [(OMA.proj210781 a b 1 0 hs).1, div_le_iff₀ hs]
          nlinarith [sq_nonneg b]
        · rw [e3, e2, (OMA.proj210781 a b 1 0 hs).2, div_le_iff₀ hs]
          nlinarith [mul_self_le_mul_self hb hba]
      · refine ⟨2, 3, Nat.prime_two, Nat.prime_three, Or.inr (by norm_num), ?_,
          (0 * a + 1 * b) / (a ^ 2 + b ^ 2), ?_, ?_, ?_⟩
        · rw [e3, e2]
          nlinarith
        · exact div_nonneg (by linarith) hs.le
        · rw [(OMA.proj210781 a b 0 1 hs).1, div_le_iff₀ hs]
          nlinarith [sq_nonneg a]
        · rw [e3, e2, (OMA.proj210781 a b 0 1 hs).2, div_le_iff₀ hs]
          nlinarith [mul_self_le_mul_self ha hab']
    · rw [if_neg hR2] at hth
      have hR2' : 2 ≤ R ^ 2 := not_lt.1 hR2
      have hεs := mul_le_mul_of_nonneg_right hth hs.le
      by_cases c1 : 2 * b ≤ a
      · refine ⟨3, 2, Nat.prime_three, Nat.prime_two, Or.inl (by norm_num), ?_,
          (1 * a + 0 * b) / (a ^ 2 + b ^ 2), ?_, ?_, ?_⟩
        · rw [e3, e2]
          nlinarith
        · exact div_nonneg (by linarith) hs.le
        · rw [(OMA.proj210781 a b 1 0 hs).1, div_le_iff₀ hs]
          nlinarith [sq_nonneg b]
        · rw [e3, e2, (OMA.proj210781 a b 1 0 hs).2, div_le_iff₀ hs]
          nlinarith [mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ 2 * b) c1]
      · by_cases c2 : 2 * a ≤ b
        · refine ⟨2, 3, Nat.prime_two, Nat.prime_three, Or.inr (by norm_num), ?_,
            (0 * a + 1 * b) / (a ^ 2 + b ^ 2), ?_, ?_, ?_⟩
          · rw [e3, e2]
            nlinarith
          · exact div_nonneg (by linarith) hs.le
          · rw [(OMA.proj210781 a b 0 1 hs).1, div_le_iff₀ hs]
            nlinarith [sq_nonneg a]
          · rw [e3, e2, (OMA.proj210781 a b 0 1 hs).2, div_le_iff₀ hs]
            nlinarith [mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ 2 * a) c2]
        · have c1' : a < 2 * b := not_le.1 c1
          have c2' : b < 2 * a := not_le.1 c2
          refine ⟨3, 3, Nat.prime_three, Nat.prime_three, Or.inl (by norm_num), ?_,
            (1 * a + 1 * b) / (a ^ 2 + b ^ 2), ?_, ?_, ?_⟩
          · rw [e3]
            nlinarith
          · exact div_nonneg (by linarith) hs.le
          · rw [(OMA.proj210781 a b 1 1 hs).1, div_le_iff₀ hs]
            nlinarith [sq_nonneg (a - b), mul_le_mul_of_nonneg_right hR2' hs.le]
          · rw [e3, (OMA.proj210781 a b 1 1 hs).2, div_le_iff₀ hs]
            nlinarith [mul_pos (sub_pos.2 c1') (sub_pos.2 c2')]
