import OMAStatements.S_mo_210781
import Mathlib

open OMA.S_mo_210781

namespace OMA.Aux210781

/-- Orthogonal projection of (x, y) onto the ray through (a, b). -/
lemma proj (a b x y R ε : ℝ) (hS : 0 < a ^ 2 + b ^ 2) (hc0 : 0 ≤ x * a + y * b)
    (h1 : (x * a + y * b) ^ 2 ≤ R ^ 2 * (a ^ 2 + b ^ 2))
    (h2 : (x ^ 2 + y ^ 2) * (a ^ 2 + b ^ 2) - (x * a + y * b) ^ 2 ≤ ε ^ 2 * (a ^ 2 + b ^ 2)) :
    ∃ t : ℝ, 0 ≤ t ∧ (t * a) ^ 2 + (t * b) ^ 2 ≤ R ^ 2 ∧
      (x - t * a) ^ 2 + (y - t * b) ^ 2 ≤ ε ^ 2 := by
  refine ⟨(x * a + y * b) / (a ^ 2 + b ^ 2), div_nonneg hc0 hS.le, ?_, ?_⟩
  · have e : ((x * a + y * b) / (a ^ 2 + b ^ 2) * a) ^ 2 +
        ((x * a + y * b) / (a ^ 2 + b ^ 2) * b) ^ 2 =
        (x * a + y * b) ^ 2 / (a ^ 2 + b ^ 2) := by
      field_simp
    rw [e, div_le_iff₀ hS]; exact h1
  · have e : (x - (x * a + y * b) / (a ^ 2 + b ^ 2) * a) ^ 2 +
        (y - (x * a + y * b) / (a ^ 2 + b ^ 2) * b) ^ 2 =
        ((x ^ 2 + y ^ 2) * (a ^ 2 + b ^ 2) - (x * a + y * b) ^ 2) / (a ^ 2 + b ^ 2) := by
      field_simp
      ring
    rw [e, div_le_iff₀ hS]; exact h2

lemma p_ne (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ 2 ∨ q ≠ 2) :
    (p : ℤ) - 2 * q + 2 ≠ 0 := by
  intro h
  have hq2 := hq.two_le
  have hpq : p = 2 * (q - 1) := by omega
  have h2 : 2 ∣ p := ⟨q - 1, hpq⟩
  rcases hp.eq_one_or_self_of_dvd 2 h2 with h | h
  · omega
  · omega

end OMA.Aux210781

open OMA.Aux210781 in
/-- Directions (a, b) in the closed first quadrant. Points (p - 2, q - 2) with p, q in {2, 3}
already block every direction at the stated thresholds (projection onto the ray), and the
directions (1, 1) (when R^2 < 2) and (2, 1) (when R^2 >= 2) show the thresholds are sharp:
5 * dist^2 = (x - 2 y)^2 + (2 x + y - 5 t)^2 and x - 2 y = p - 2 q + 2 is a nonzero integer. -/
theorem OMA.solution : type_of% @OMA.S_mo_210781.main := by
  intro R ε hR hε
  constructor
  · intro hB
    have hR1 : 1 ≤ R := by
      obtain ⟨p, q, hp, hq, hne, hpq, -⟩ := hB 1 0 (by norm_num) le_rfl (by norm_num)
      have hp2 := hp.two_le
      have hq2 := hq.two_le
      have key : (1 : ℝ) ≤ ((p : ℝ) - 2) ^ 2 + ((q : ℝ) - 2) ^ 2 := by
        rcases hne with h | h
        · have : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
          nlinarith [sq_nonneg ((q : ℝ) - 2)]
        · have : (3 : ℝ) ≤ q := by exact_mod_cast (show 3 ≤ q by omega)
          nlinarith [sq_nonneg ((p : ℝ) - 2)]
      nlinarith
    refine ⟨hR1, ?_⟩
    split_ifs with h2
    · obtain ⟨p, q, hp, hq, hne, hpq, t, -, -, hd⟩ := hB 1 1 (by norm_num) (by norm_num) (by norm_num)
      have hp2 := hp.two_le
      have hq2 := hq.two_le
      have hpq' : p ≠ q := by
        rintro rfl
        have : ((p : ℝ) - 2) ^ 2 < 1 := by nlinarith
        have : (p : ℝ) < 3 := by nlinarith
        have : p < 3 := by exact_mod_cast this
        omega
      have hd1 : (1 : ℝ) ≤ ((p : ℝ) - q) ^ 2 := by
        rcases lt_or_gt_of_ne hpq' with h | h
        · have : (p : ℝ) + 1 ≤ q := by exact_mod_cast h
          nlinarith
        · have : (q : ℝ) + 1 ≤ p := by exact_mod_cast h
          nlinarith
      nlinarith [sq_nonneg ((p : ℝ) - 2 + ((q : ℝ) - 2) - 2 * t)]
    · obtain ⟨p, q, hp, hq, hne, hpq, t, -, -, hd⟩ := hB 2 1 (by norm_num) (by norm_num) (by norm_num)
      have h0 := p_ne p q hp hq hne
      have hd1 : (1 : ℝ) ≤ ((p : ℝ) - 2 * q + 2) ^ 2 := by
        have : (1 : ℤ) ≤ ((p : ℤ) - 2 * q + 2) ^ 2 := by
          rcases lt_or_gt_of_ne h0 with h | h <;> nlinarith
        exact_mod_cast this
      nlinarith [sq_nonneg (2 * ((p : ℝ) - 2) + ((q : ℝ) - 2) - 5 * t)]
  · rintro ⟨hR1, hc⟩ a b ha hb hab
    have hS : 0 < a ^ 2 + b ^ 2 := by
      rcases lt_or_eq_of_le ha with h | h
      · positivity
      · subst h; simp at hab; positivity
    have hR2 : 1 ≤ R ^ 2 := by nlinarith
    split_ifs at hc with h2
    · have hcS := mul_le_mul_of_nonneg_right hc hS.le
      have hRS := mul_le_mul_of_nonneg_right hR2 hS.le
      rcases le_total b a with hba | hba
      · have hb2 : 2 * b ^ 2 ≤ a ^ 2 + b ^ 2 := by nlinarith
        refine ⟨3, 2, Nat.prime_three, Nat.prime_two, Or.inl (by norm_num), by push_cast; nlinarith, ?_⟩
        exact proj a b (((3 : ℕ) : ℝ) - 2) (((2 : ℕ) : ℝ) - 2) R ε hS
          (by norm_num; linarith) (by norm_num; nlinarith) (by norm_num; nlinarith)
      · have hb2 : 2 * a ^ 2 ≤ a ^ 2 + b ^ 2 := by nlinarith
        refine ⟨2, 3, Nat.prime_two, Nat.prime_three, Or.inr (by norm_num), by push_cast; nlinarith, ?_⟩
        exact proj a b (((2 : ℕ) : ℝ) - 2) (((3 : ℕ) : ℝ) - 2) R ε hS
          (by norm_num; linarith) (by norm_num; nlinarith) (by norm_num; nlinarith)
    · push_neg at h2
      have hcS := mul_le_mul_of_nonneg_right hc hS.le
      have hRS := mul_le_mul_of_nonneg_right hR2 hS.le
      have hRS2 := mul_le_mul_of_nonneg_right h2 hS.le
      by_cases c1 : 2 * b ≤ a
      · have hb2 : 5 * b ^ 2 ≤ a ^ 2 + b ^ 2 := by nlinarith
        refine ⟨3, 2, Nat.prime_three, Nat.prime_two, Or.inl (by norm_num), by push_cast; nlinarith, ?_⟩
        exact proj a b (((3 : ℕ) : ℝ) - 2) (((2 : ℕ) : ℝ) - 2) R ε hS
          (by norm_num; linarith) (by norm_num; nlinarith) (by norm_num; nlinarith)
      by_cases c2 : 2 * a ≤ b
      · have hb2 : 5 * a ^ 2 ≤ a ^ 2 + b ^ 2 := by nlinarith
        refine ⟨2, 3, Nat.prime_two, Nat.prime_three, Or.inr (by norm_num), by push_cast; nlinarith, ?_⟩
        exact proj a b (((2 : ℕ) : ℝ) - 2) (((3 : ℕ) : ℝ) - 2) R ε hS
          (by norm_num; linarith) (by norm_num; nlinarith) (by norm_num; nlinarith)
      push_neg at c1 c2
      have hb2 : 5 * (a - b) ^ 2 ≤ a ^ 2 + b ^ 2 := by nlinarith
      have hab2 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
      refine ⟨3, 3, Nat.prime_three, Nat.prime_three, Or.inl (by norm_num), by push_cast; nlinarith, ?_⟩
      exact proj a b (((3 : ℕ) : ℝ) - 2) (((3 : ℕ) : ℝ) - 2) R ε hS
        (by norm_num; linarith) (by norm_num; nlinarith) (by norm_num; nlinarith)
