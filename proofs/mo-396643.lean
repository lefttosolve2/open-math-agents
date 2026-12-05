import OMAStatements.S_mo_396643

namespace MO396643Proof

open OMA.S_mo_396643

lemma cpos {a : ℕ} (ha : 0 < a) : (0 : ℝ) < a := Nat.cast_pos.2 ha

lemma k1_self {a : ℕ} (ha : 0 < a) : k1 a a = 1 := by
  unfold k1
  rw [Nat.gcd_self, ← two_mul]
  exact div_self (mul_ne_zero two_ne_zero (cpos ha).ne')

lemma k2_self {a : ℕ} (ha : 0 < a) : k2 a a = 1 := by
  unfold k2
  rw [Nat.gcd_self, pow_two]
  exact div_self (mul_ne_zero (cpos ha).ne' (cpos ha).ne')

theorem sim1 : ScaleSimilarity k1 := by
  refine ⟨fun a b _ _ => ?_, fun a b _ _ => ?_, fun a b ha hb => ?_, fun a b ha hb => ?_,
    fun a ha => k1_self ha, fun a b c ha hb hc => ?_⟩
  · exact div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _))
      (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · unfold k1; rw [Nat.gcd_comm, add_comm]
  · have h1 : ((Nat.gcd a b : ℕ) : ℝ) ≤ a := by exact_mod_cast Nat.gcd_le_left b ha
    have h2 : ((Nat.gcd a b : ℕ) : ℝ) ≤ b := by exact_mod_cast Nat.gcd_le_right (m := a) hb
    rw [k1_self ha, k1, div_le_one (add_pos (cpos ha) (cpos hb)), two_mul]
    exact add_le_add h1 h2
  · rw [k1_self ha, k1, div_eq_one_iff_eq (add_pos (cpos ha) (cpos hb)).ne']
    constructor
    · intro h
      have h' : 2 * Nat.gcd a b = a + b := by exact_mod_cast h
      have := Nat.gcd_le_left b ha
      have := Nat.gcd_le_right (m := a) hb
      omega
    · rintro rfl
      rw [Nat.gcd_self, two_mul]
  · have hc0 : (c : ℝ) ≠ 0 := (cpos hc).ne'
    simp only [k1, Nat.gcd_mul_right, Nat.cast_mul]
    rw [← mul_assoc, ← add_mul, mul_div_mul_right _ _ hc0]

theorem sim2 : ScaleSimilarity k2 := by
  refine ⟨fun a b _ _ => ?_, fun a b _ _ => ?_, fun a b ha hb => ?_, fun a b ha hb => ?_,
    fun a ha => k2_self ha, fun a b c ha hb hc => ?_⟩
  · exact div_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · unfold k2; rw [Nat.gcd_comm, mul_comm (b : ℝ)]
  · have h1 : ((Nat.gcd a b : ℕ) : ℝ) ≤ a := by exact_mod_cast Nat.gcd_le_left b ha
    have h2 : ((Nat.gcd a b : ℕ) : ℝ) ≤ b := by exact_mod_cast Nat.gcd_le_right (m := a) hb
    rw [k2_self ha, k2, div_le_one (mul_pos (cpos ha) (cpos hb)), pow_two]
    exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · rw [k2_self ha, k2, div_eq_one_iff_eq (mul_pos (cpos ha) (cpos hb)).ne']
    constructor
    · intro h
      have h' : Nat.gcd a b * Nat.gcd a b = a * b := by
        rw [← pow_two]; exact_mod_cast h
      have g1 := Nat.gcd_le_left b ha
      have g2 := Nat.gcd_le_right (m := a) hb
      have gp := Nat.gcd_pos_of_pos_left b ha
      have ea : Nat.gcd a b = a := by
        by_contra hne
        have hlt : Nat.gcd a b < a := lt_of_le_of_ne g1 hne
        have := Nat.mul_lt_mul_of_lt_of_le hlt g2 hb
        omega
      have eb : Nat.gcd a b = b := by
        by_contra hne
        have hlt : Nat.gcd a b < b := lt_of_le_of_ne g2 hne
        have := Nat.mul_lt_mul_of_le_of_lt g1 hlt ha
        omega
      omega
    · rintro rfl
      rw [Nat.gcd_self, pow_two]
  · have hc0 : (c : ℝ) * c ≠ 0 := mul_ne_zero (cpos hc).ne' (cpos hc).ne'
    simp only [k2, Nat.gcd_mul_right, Nat.cast_mul]
    rw [mul_pow, pow_two (c : ℝ), mul_mul_mul_comm, mul_div_mul_right _ _ hc0]

end MO396643Proof

theorem OMA.solution : type_of% @OMA.S_mo_396643.main := ⟨MO396643Proof.sim1, MO396643Proof.sim2⟩
