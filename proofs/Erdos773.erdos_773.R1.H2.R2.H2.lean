import OMAReductions.R_Erdos773_erdos_773_R1_H2_R2

-- Step Erdos773.erdos_773.R1.H2.R2.H2: hypothesis H2 of reduction Erdos773.erdos_773.R1.H2.R2
-- Credit: @edjez

namespace OMA.P773H2

-- In a short interval [L, L+r] with r^2 < 4L + 2r, sums of two squares determine the unordered pair.
lemma sq_sum_unique (L r a b c d : ℤ) (hL : 0 ≤ L) (hr : r ^ 2 < 4 * L + 2 * r)
    (ha : L ≤ a ∧ a ≤ L + r) (hb : L ≤ b ∧ b ≤ L + r)
    (hc : L ≤ c ∧ c ≤ L + r) (hd : L ≤ d ∧ d ≤ L + r)
    (heq : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨hc1, hc2⟩ := hc
  obtain ⟨hd1, hd2⟩ := hd
  have h2L : 0 ≤ 2 * L + r := by linarith
  rcases lt_trichotomy (a + b) (c + d) with h | h | h
  · exfalso
    have hs : 0 ≤ c + d - (a + b) - 1 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr ha2),
      mul_nonneg (sub_nonneg.mpr hb1) (sub_nonneg.mpr hb2),
      sq_nonneg (c - d), sq_nonneg (c + d - (2 * L + r)), mul_nonneg h2L hs]
  · have hb' : b = c + d - a := by linarith
    subst hb'
    have h0 : (a - c) * (a - d) = 0 := by nlinarith
    rcases mul_eq_zero.mp h0 with h1 | h1
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  · exfalso
    have hs : 0 ≤ a + b - (c + d) - 1 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr hc2),
      mul_nonneg (sub_nonneg.mpr hd1) (sub_nonneg.mpr hd2),
      sq_nonneg (a - b), sq_nonneg (a + b - (2 * L + r)), mul_nonneg h2L hs]

end OMA.P773H2

theorem OMA.solution : OMA.R_Erdos773_erdos_773_R1_H2_R2.H2 := by
  intro ε hε
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hN2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  set N : ℕ := 2 ^ k with hN
  set r : ℕ := Nat.sqrt N with hrdef
  have hrr : r * r ≤ N := Nat.sqrt_le N
  have hrN : r < N := Nat.sqrt_lt_self (by omega)
  have hr1 : 1 ≤ r := Nat.sqrt_pos.mpr (by omega)
  refine ⟨Finset.Icc (N - r) N, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_Icc] at hx ⊢
    omega
  · have hcard : (Finset.Icc (N - r) N).card = r + 1 := by
      rw [Nat.card_Icc]; omega
    rw [hcard]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    calc ((N : ℕ) : ℝ) ^ (1 - ε) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = Real.sqrt (N : ℝ) := (Real.sqrt_eq_rpow _).symm
      _ ≤ ((r + 1 : ℕ) : ℝ) := by
          push_cast
          exact le_of_lt (Real.real_sqrt_lt_nat_sqrt_succ)
  · intro a ha b hb c hc d hd h
    simp only [Finset.mem_Icc] at ha hb hc hd
    have hZ : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (c : ℤ) ^ 2 + (d : ℤ) ^ 2 := by exact_mod_cast h
    have hrZ : (r : ℤ) * r ≤ N := by exact_mod_cast hrr
    have hr1Z : (1 : ℤ) ≤ r := by exact_mod_cast hr1
    have hLZ : ((N - r : ℕ) : ℤ) = (N : ℤ) - r := by push_cast [Nat.cast_sub hrN.le]; ring
    have key := OMA.P773H2.sq_sum_unique ((N : ℤ) - r) (r : ℤ) a b c d
      (by omega) (by nlinarith) (by omega) (by omega) (by omega) (by omega) hZ
    omega
