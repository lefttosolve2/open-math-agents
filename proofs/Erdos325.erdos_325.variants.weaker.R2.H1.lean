import OMAReductions.R_Erdos325_erdos_325_variants_weaker_R2
import Mathlib

/-! Step H1 of Erdos325.erdos_325.variants.weaker.R2: take j with 1 / j < ε. From
x ^ (3 * j) ≤ C ^ (j * k) * g x ^ (j * k) * x ^ k, with t = x ^ (3 / k - 1 / j) we have
t ^ (j * k) * x ^ k = x ^ (3 * j), so t ≤ C * g x, and x ^ (3 / k - ε) ≤ t for x ≥ 1. -/

namespace E325wR2H1

lemma bridge (g : ℕ → ℕ) (k : ℕ) (hk : 3 ≤ k)
    (h : ∀ j : ℕ, 0 < j → ∃ C N : ℕ, ∀ x : ℕ, N ≤ x →
      x ^ (3 * j) ≤ C ^ (j * k) * g x ^ (j * k) * x ^ k)
    (ε : ℝ) (hε : 0 < ε) :
    (fun x : ℕ => (x : ℝ) ^ ((3 / k : ℝ) - ε)) =O[Filter.atTop] (fun x : ℕ => (g x : ℝ)) := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hk0 : k ≠ 0 := by omega
  have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
  have hjr : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hjk0 : (n + 1) * k ≠ 0 := Nat.mul_ne_zero (by omega) hk0
  obtain ⟨C, N, hC⟩ := h (n + 1) (by omega)
  refine Asymptotics.IsBigO.of_bound (C : ℝ) ?_
  filter_upwards [Filter.eventually_ge_atTop N, Filter.eventually_ge_atTop 1] with x hx hx1
  have hx1' : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
  have hx0 : (0 : ℝ) < (x : ℝ) := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  set t : ℝ := (x : ℝ) ^ ((3 / k : ℝ) - 1 / ((n : ℝ) + 1)) with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg hx0.le _
  have h1 : t ^ ((n + 1) * k) * (x : ℝ) ^ k = (x : ℝ) ^ (3 * (n + 1)) := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_natCast (x : ℝ) k,
      ← Real.rpow_add hx0, ← Real.rpow_natCast (x : ℝ) (3 * (n + 1))]
    congr 1
    push_cast
    field_simp
    ring
  have h2 : (x : ℝ) ^ (3 * (n + 1)) ≤ ((C : ℝ) * (g x : ℝ)) ^ ((n + 1) * k) * (x : ℝ) ^ k := by
    rw [mul_pow]
    exact_mod_cast hC x hx
  have hxk : (0 : ℝ) < (x : ℝ) ^ k := pow_pos hx0 k
  have h3 : t ^ ((n + 1) * k) ≤ ((C : ℝ) * (g x : ℝ)) ^ ((n + 1) * k) :=
    le_of_mul_le_mul_right (h1.le.trans h2) hxk
  have h4 : (0 : ℝ) ≤ (C : ℝ) * (g x : ℝ) := by positivity
  have h5 := le_of_pow_le_pow_left₀ hjk0 h4 h3
  have h6 : (x : ℝ) ^ ((3 / k : ℝ) - ε) ≤ t := by
    apply Real.rpow_le_rpow_of_exponent_le hx1'
    linarith
  exact h6.trans h5

end E325wR2H1

theorem OMA.solution : OMA.R_Erdos325_erdos_325_variants_weaker_R2.H1 := by
  intro h ε hε k hk
  exact E325wR2H1.bridge (fun x => Erdos325.cardIsSumThreePowerBelow k x) k hk (h k hk) ε hε
