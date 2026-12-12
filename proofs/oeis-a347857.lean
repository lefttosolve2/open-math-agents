import OMAStatements.S_oeis_a347857
import Mathlib

namespace OMA.P_oeis_a347857

/-! Based on the Legendre formula and floor comparisons of the previous
proof on main. Evaluate all integral gamma arguments by a single rule,
and both odd double factorials by the same quotient identity. -/
open Nat

lemma K (a x q c d : ℕ) (h : c * d = 60 := by norm_num) (ha : a = c * x / 2 := by omega) :
    a / q = 60 * x / (2 * q) / d := by
  rw [ha, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← h, show c * d * x = c * x * d by ring,
    Nat.mul_div_mul_right _ _ (Nat.pos_of_ne_zero (by rintro rfl; simp at h))]

lemma fact_val (p n B : ℕ) (hp : p.Prime) (h : n < B) :
    (n !).factorization p = ∑ i ∈ Finset.Ico 1 B, n / p ^ i := by
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp]
  exact padicValNat_factorial (lt_of_le_of_lt (Nat.log_le_self _ _) h)

lemma fmul (a b p : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).factorization p = a.factorization p + b.factorization p := by
  rw [Nat.factorization_mul ha hb]; rfl

lemma dvd {a b c d e : ℕ} (hd : a ≤ d ∧ b ≤ d ∧ c ≤ d ∧ e ≤ d)
    (h : ∀ q, a / q + b / q + c / q ≤ d / q + e / q) : a ! * b ! * c ! ∣ d ! * e ! := by
  have f := Nat.factorial_ne_zero
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  · rw [fmul _ _ p (mul_ne_zero (f _) (f _)) (f _), fmul _ _ p (f _) (f _), fmul _ _ p (f _) (f _),
      fact_val p a (d + 1) hp (by omega), fact_val p b (d + 1) hp (by omega),
      fact_val p c (d + 1) hp (by omega), fact_val p d (d + 1) hp (by omega),
      fact_val p e (d + 1) hp (by omega)]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => h _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma dvd_even (m : ℕ) :
    (6 * m)! * (4 * m)! * (5 * m)! ∣ (12 * m)! * (3 * m)! :=
  dvd (by omega) fun q => by
    have := K (6 * m) (2 * m) q 6 10; have := K (4 * m) (2 * m) q 4 15
    have := K (5 * m) (2 * m) q 5 12; have := K (12 * m) (2 * m) q 12 5
    have := K (3 * m) (2 * m) q 3 20; omega

lemma dvd_odd (k : ℕ) :
    (3 * k + 1)! * (4 * k + 2)! * (10 * k + 5)! ∣ (12 * k + 6)! * (5 * k + 2)! :=
  dvd (by omega) fun q => by
    have := K (3 * k + 1) (2 * k + 1) q 3 20; have := K (4 * k + 2) (2 * k + 1) q 4 15
    have := K (10 * k + 5) (2 * k + 1) q 10 6; have := K (12 * k + 6) (2 * k + 1) q 12 5
    have := K (5 * k + 2) (2 * k + 1) q 5 12; omega

lemma odd_double (j n : ℕ) (h : 2 * j + 1 = n) :
    ((2 * j + 1)‼ : ℝ) = (n ! : ℝ) / (2 ^ j * (j ! : ℝ)) := by
  subst n
  rw [factorial_eq_mul_doubleFactorial, doubleFactorial_two_mul]
  push_cast
  field_simp

lemma gamma (x : ℝ) (n : ℕ) (h : x = n) : Real.Gamma (x + 1) = (n ! : ℝ) := by
  rw [h, Real.Gamma_nat_eq_factorial]

lemma half (x : ℝ) (n : ℕ) (h : x = n + 1 / 2) :
    Real.Gamma (x + 1) = Real.Gamma (n + 1 + 1 / 2) := by rw [h]; ring_nf

lemma a_even (m : ℕ) : ∃ z : ℤ, OMA.S_oeis_a347857.a (2 * m) = (z : ℝ) := by
  obtain ⟨c, hc⟩ := dvd_even m
  refine ⟨(c : ℤ), ?_⟩
  unfold OMA.S_oeis_a347857.a
  rw [gamma _ (12*m) (by push_cast; ring), gamma _ (3*m) (by push_cast; ring),
    gamma _ (6*m) (by push_cast; ring), gamma _ (4*m) (by push_cast; ring),
    gamma _ (5*m) (by push_cast; ring)]
  have hc' := congrArg (Nat.cast : ℕ → ℝ) hc
  rw [div_eq_iff (by positivity)]
  push_cast at hc' ⊢
  rw [hc']; ring

lemma a_odd (k : ℕ) : ∃ z : ℤ, OMA.S_oeis_a347857.a (2 * k + 1) = (z : ℝ) := by
  obtain ⟨c, hc⟩ := dvd_odd k
  refine ⟨(2 ^ (4 * k + 2) * c : ℕ), ?_⟩
  unfold OMA.S_oeis_a347857.a
  rw [gamma _ (12*k+6) (by push_cast; ring), half _ (3*k+1) (by push_cast; ring),
    Real.Gamma_nat_add_one_add_half, gamma _ (6*k+3) (by push_cast; ring),
    gamma _ (4*k+2) (by push_cast; ring), half _ (5*k+2) (by push_cast; ring),
    Real.Gamma_nat_add_one_add_half, odd_double _ (6*k+3) (by ring),
    odd_double _ (10*k+5) (by ring)]
  have hcr : (c : ℝ) = ((((12 * k + 6)! * (5 * k + 2)! : ℕ) : ℝ)) /
      ((((3 * k + 1)! * (4 * k + 2)! * (10 * k + 5)! : ℕ) : ℝ)) := by
    rw [eq_div_iff (by positivity), hc]; push_cast; ring
  have hs : √Real.pi ≠ 0 := by positivity
  push_cast at hcr ⊢
  rw [hcr]
  field_simp
  ring

end OMA.P_oeis_a347857

theorem OMA.solution : type_of% @OMA.S_oeis_a347857.main := by
  intro n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact OMA.P_oeis_a347857.a_even m
  · exact OMA.P_oeis_a347857.a_odd m
