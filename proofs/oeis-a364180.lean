import OMAStatements.S_oeis_a364180
import Mathlib

open Nat

private lemma floors (n q : ℕ) :
    (10 * n / q + 7 * n / q + 4 * n / q ≤ 20 * n / q + n / q) ∧
    (n / q + 10 * n / q + 14 * n / q + 4 * n / q ≤ 20 * n / q + 2 * n / q + 7 * n / q) := by
  have s (a b : ℕ) (h : 0 < b) (e : a * b = 140) : a * n / q = 140 * n / q / b := by
    rw [← e, Nat.div_div_eq_div_mul, show a * b * n = a * n * b by ring,
      Nat.mul_div_mul_right _ _ h]
  rw [← one_mul n, s 1 140 (by decide) rfl]
  simp only [one_mul]
  rw [s 10 14 (by decide) rfl, s 7 20 (by decide) rfl, s 4 35 (by decide) rfl,
    s 20 7 (by decide) rfl, s 14 10 (by decide) rfl, s 2 70 (by decide) rfl]
  generalize 140 * n / q = j
  have small : ∀ r : Fin 140,
      (r.val / 14 + r.val / 20 + r.val / 35 ≤ r.val / 7 + r.val / 140) ∧
      (r.val / 140 + r.val / 14 + r.val / 10 + r.val / 35 ≤ r.val / 7 + r.val / 70 + r.val / 20) := by decide
  obtain ⟨ha, hb⟩ := small ⟨j % 140, Nat.mod_lt _ (by decide)⟩
  dsimp at ha hb
  constructor <;> omega

private lemma floor_odd (k q : ℕ) :
    k / q + (10 * k + 5) / q + (14 * k + 7) / q + (4 * k + 2) / q ≤
      (20 * k + 10) / q + (2 * k + 1) / q + (7 * k + 3) / q := by
  have h := (floors (2 * k + 1) (2 * q)).2
  simp only [← Nat.div_div_eq_div_mul] at h
  convert h using 1 <;> congr 5 <;> omega

private lemma fact_val (p n B : ℕ) (hp : p.Prime) (h : n < B) :
    (n !).factorization p = ∑ i ∈ Finset.Ico 1 B, n / p ^ i := by
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp]
  exact padicValNat_factorial (lt_of_le_of_lt (Nat.log_le_self _ _) h)

private lemma dvd_even (m : ℕ) :
    (10 * m)! * (7 * m)! * (4 * m)! ∣ (20 * m)! * m ! := by
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  · simp (disch := positivity) only [Nat.factorization_mul, Finsupp.add_apply]
    simp (disch := omega) only [fact_val p _ (20 * m + 1) hp, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => (floors m (p ^ i)).1)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma dvd_odd (k : ℕ) :
    k ! * (10 * k + 5)! * (14 * k + 7)! * (4 * k + 2)! ∣ (20 * k + 10)! * (2 * k + 1)! * (7 * k + 3)! := by
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  · simp (disch := positivity) only [Nat.factorization_mul, Finsupp.add_apply]
    simp (disch := omega) only [fact_val p _ (20 * k + 11) hp, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => floor_odd k (p ^ i))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma double_odd (j : ℕ) : ((2 * j + 1)‼ : ℝ) = ((2 * j + 1)! : ℝ) / (2^j * j !) := by
  rw [Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul]
  push_cast
  field_simp

private lemma a_even (m : ℕ) : ∃ z : ℤ, OMA.S_oeis_a364180.a (2 * m) = (z : ℝ) := by
  obtain ⟨c, hc⟩ := dvd_even m
  refine ⟨(c : ℤ), ?_⟩
  unfold OMA.S_oeis_a364180.a
  have e0 : (10 * ((2 * m : ℕ) : ℝ) + 1) = ((20 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e1 : (((2 * m : ℕ) : ℝ) / 2 + 1) = ((m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e2 : (5 * ((2 * m : ℕ) : ℝ) + 1) = ((10 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e3 : (7 * ((2 * m : ℕ) : ℝ) / 2 + 1) = ((7 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e4 : (2 * ((2 * m : ℕ) : ℝ) + 1) = ((4 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [e0, e1, e2, e3, e4]
  simp only [Real.Gamma_nat_eq_factorial]
  have hc' : ((((20 * m)! * m ! : ℕ) : ℝ)) =
      ((((10 * m)! * (7 * m)! * (4 * m)! * c : ℕ) : ℝ)) := by rw [hc]
  rw [div_eq_iff (by positivity)]
  push_cast at hc' ⊢
  rw [hc']; ring

private lemma a_odd (k : ℕ) : ∃ z : ℤ, OMA.S_oeis_a364180.a (2 * k + 1) = (z : ℝ) := by
  obtain ⟨c, hc⟩ := dvd_odd k
  refine ⟨(2 ^ (12 * k + 6) * c : ℕ), ?_⟩
  unfold OMA.S_oeis_a364180.a
  have e0 : (10 * ((2 * k + 1 : ℕ) : ℝ) + 1) = ((20 * k + 10 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have e1 : (((2 * k + 1 : ℕ) : ℝ) / 2 + 1) = ((k : ℕ) : ℝ) + 1 + 1 / 2 := by
    push_cast; ring
  have e2 : (5 * ((2 * k + 1 : ℕ) : ℝ) + 1) = ((10 * k + 5 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have e3 : (7 * ((2 * k + 1 : ℕ) : ℝ) / 2 + 1) = ((7 * k + 3 : ℕ) : ℝ) + 1 + 1 / 2 := by
    push_cast; ring
  have e4 : (2 * ((2 * k + 1 : ℕ) : ℝ) + 1) = ((4 * k + 2 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  rw [e0, e1, e2, e3, e4, Real.Gamma_nat_add_one_add_half, Real.Gamma_nat_add_one_add_half]
  simp only [Real.Gamma_nat_eq_factorial]
  rw [double_odd k, double_odd (7 * k + 3), show 2 * (7 * k + 3) + 1 = 14 * k + 7 by ring]
  have hcr : (c : ℝ) = ((((20 * k + 10)! * (2 * k + 1)! * (7 * k + 3)! : ℕ) : ℝ)) /
      (((k ! * (10 * k + 5)! * (14 * k + 7)! * (4 * k + 2)! : ℕ) : ℝ)) := by
    rw [eq_div_iff (by positivity), hc]; push_cast; ring
  have hs : √Real.pi ≠ 0 := by positivity
  push_cast at hcr ⊢
  rw [hcr]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a364180.main := by
  intro n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact a_even m
  · exact a_odd m
