import OMAStatements.S_oeis_a364182
import Mathlib

namespace OMA.P_oeis_a364182

open Nat

private lemma floors (n q : ℕ) :
    (12*n/q + 8*n/q + 5*n/q ≤ 24*n/q + n/q) ∧
    (n/q + 12*n/q + 8*n/q + 10*n/q ≤ 24*n/q + 2*n/q + 5*n/q) := by
  have scale (a b : ℕ) (h : 0 < b := by decide) (e : a*b = 120 := by decide) :
      a*n/q = 120*n/q/b := by
    rw [← e, Nat.div_div_eq_div_mul, show a*b*n = a*n*b by ring,
      Nat.mul_div_mul_right _ _ h]
  rw [← one_mul n, scale 1 120]
  simp only [one_mul]
  rw [scale 12 10, scale 8 15, scale 5 24, scale 24 5, scale 10 12, scale 2 60]
  generalize 120*n/q = j
  have small : ∀ r : Fin 120,
      (r.val/10 + r.val/15 + r.val/24 ≤ r.val/5 + r.val/120) ∧
      (r.val/120 + r.val/10 + r.val/15 + r.val/12 ≤ r.val/5 + r.val/60 + r.val/24) := by decide
  obtain ⟨ha, hb⟩ := small ⟨j%120, Nat.mod_lt _ (by decide)⟩
  dsimp at ha hb
  constructor <;> omega

private lemma floor_odd (k q : ℕ) :
    k/q + (12*k+6)/q + (8*k+4)/q + (10*k+5)/q ≤ (24*k+12)/q + (2*k+1)/q + (5*k+2)/q := by
  have h := (floors (2*k+1) (2*q)).2
  simp only [← Nat.div_div_eq_div_mul] at h
  convert h using 1 <;> congr 5 <;> omega

lemma fact_val (p n B : ℕ) (hp : p.Prime) (h : n < B) :
    (n !).factorization p = ∑ i ∈ Finset.Ico 1 B, n / p ^ i := by
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp]
  exact padicValNat_factorial (lt_of_le_of_lt (Nat.log_le_self _ _) h)

lemma dvd_even (m : ℕ) :
    (12 * m)! * (8 * m)! * (5 * m)! ∣ (24 * m)! * (m)! := by
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  · simp (disch := positivity) only [Nat.factorization_mul, Finsupp.add_apply]
    simp (disch := omega) only [fact_val p _ (24 * m + 1) hp, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => (floors m (p ^ i)).1)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma dvd_odd (k : ℕ) :
    (k)! * (12 * k + 6)! * (8 * k + 4)! * (10 * k + 5)! ∣ (24 * k + 12)! * (2 * k + 1)! * (5 * k + 2)! := by
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  · simp (disch := positivity) only [Nat.factorization_mul, Finsupp.add_apply]
    simp (disch := omega) only [fact_val p _ (24 * k + 13) hp, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => floor_odd k (p ^ i))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma double_odd (j : ℕ) :
    ((2*j+1)‼ : ℝ) = ((2*j+1)! : ℝ) / (2^j * j !) := by
  rw [Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul]
  push_cast
  field_simp

private lemma a_even (m : ℕ) : ∃ z : ℤ, OMA.S_oeis_a364182.a (2*m) = z := by
  obtain ⟨c, hc⟩ := dvd_even m
  refine ⟨(c : ℕ), ?_⟩
  unfold OMA.S_oeis_a364182.a
  calc
    _ = ((24*m)! : ℝ) * m ! / (((12*m)! : ℝ) * (8*m)! * (5*m)!) := by
      simp only [← Real.Gamma_nat_eq_factorial]
      repeat first | rfl | (push_cast; ring1) | congr 1
    _ = _ := by
      rw [div_eq_iff (by positivity)]
      exact_mod_cast hc.trans (Nat.mul_comm _ _)

private lemma a_odd (k : ℕ) : ∃ z : ℤ, OMA.S_oeis_a364182.a (2*k+1) = z := by
  obtain ⟨c, hc⟩ := dvd_odd k
  refine ⟨(2 ^ (8*k+4) * c : ℕ), ?_⟩
  unfold OMA.S_oeis_a364182.a
  calc
    _ = ((24*k+12)! : ℝ) * Real.Gamma (k+1+1/2) /
        (((12*k+6)! : ℝ) * (8*k+4)! * Real.Gamma ((5*k+2 : ℕ)+1+1/2)) := by
      simp only [← Real.Gamma_nat_eq_factorial]
      repeat first | rfl | (push_cast; ring1) | congr 1
    _ = _ := by
      rw [Real.Gamma_nat_add_one_add_half, Real.Gamma_nat_add_one_add_half, double_odd,
        double_odd, show 2*(5*k+2)+1 = 10*k+5 by ring]
      have hcr : (c : ℝ) = (((24*k+12)! * (2*k+1)! * (5*k+2)! : ℕ) : ℝ) /
          ((k ! * (12*k+6)! * (8*k+4)! * (10*k+5)! : ℕ) : ℝ) := by
        rw [eq_div_iff (by positivity), hc]; push_cast; ring
      have hs : √Real.pi ≠ 0 := by positivity
      push_cast at hcr ⊢
      rw [hcr]
      field_simp
      ring

end OMA.P_oeis_a364182

open OMA.P_oeis_a364182 in
theorem OMA.solution : type_of% @OMA.S_oeis_a364182.main := by
  intro n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact a_even m
  · exact a_odd m
