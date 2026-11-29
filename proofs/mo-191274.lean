import OMAStatements.S_mo_191274
import Mathlib

open Filter Finset OMA.S_mo_191274

private theorem prime_bound (i : ℕ) : (2 : ℝ) ≤ p i := by
  have hi : Nat.Prime (Nat.nth Nat.Prime i) :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  unfold p
  exact_mod_cast hi.two_le

private theorem b_pos (i : ℕ) : 0 < b i := by
  unfold b
  split <;> omega

private theorem prime_power_bound (i j : ℕ) (hj : 0 < j) : 2 ≤ p i ^ j := by
  exact (prime_bound i).trans (le_self_pow₀ (by linarith [prime_bound i]) hj.ne')

private theorem a_lower (m : ℕ) : (2 : ℝ) ^ m ≤ a m := by
  unfold a
  simpa using Finset.prod_le_prod
    (s := range m) (f := fun _ => (2 : ℝ)) (g := fun i => p i ^ b i)
    (fun _ _ => by norm_num) (fun i _ => prime_power_bound i (b i) (b_pos i))

private theorem rhs_lower (m : ℕ) (hm : 0 < m) (inc : Option ℕ) : 1 ≤ rhs m inc := by
  have hP : 0 < product m inc := by
    unfold product
    apply Finset.prod_pos
    intro i _
    have h := prime_power_bound i (b i + 1 + if inc = some i then 1 else 0) (by omega)
    linarith
  have hmul : (1 / (m : ℝ)) * (m : ℝ) = 1 := by
    field_simp
  have hpow : (product m inc ^ (1 / (m : ℝ))) ^ m = product m inc := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hP.le, hmul, Real.rpow_one]
  unfold rhs
  apply (le_div_iff₀ hP).2
  rw [one_mul]
  calc
    product m inc = (product m inc ^ (1 / (m : ℝ))) ^ m := hpow.symm
    _ ≤ (1 + product m inc ^ (1 / (m : ℝ))) ^ m :=
      pow_le_pow_left₀ (by positivity) (by linarith) _

private theorem denominator_bound (m : ℕ) (C : ℝ)
    (h : Real.exp C ≤ (m : ℝ) * Real.log 2) (i : ℕ) :
    C ≤ Real.log (Real.log (a m) + Real.log (p i)) := by
  have hp : 0 ≤ Real.log (p i) := Real.log_nonneg (by linarith [prime_bound i])
  have ha := Real.log_le_log (show 0 < (2 : ℝ) ^ m by positivity) (a_lower m)
  rw [Real.log_pow] at ha
  have hle : Real.exp C ≤ Real.log (a m) + Real.log (p i) := by linarith
  simpa using Real.log_le_log (Real.exp_pos C) hle

theorem OMA.solution : type_of% @OMA.S_mo_191274.main := by
  intro c m hm _ _
  let C := 2 * max c 0 + 1
  have hC : 0 < C := by dsimp [C]; linarith [le_max_right c 0]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp C / Real.log 2)
  have hden (j : ℕ) (hj : N ≤ j) (i : ℕ) :
      C ≤ Real.log (Real.log (a j) + Real.log (p i)) := by
    apply denominator_bound
    apply (div_le_iff₀ hlog).mp
    exact hN.le.trans (by exact_mod_cast hj)
  filter_upwards [hm.eventually_ge_atTop (max N 1)] with n hn
  have hnN : N ≤ m n := (le_max_left N 1).trans hn
  have hn1 : 0 < m n := (le_max_right N 1).trans hn
  intro q _ _
  constructor
  · apply lt_of_lt_of_le _ (rhs_lower _ hn1 _)
    apply (div_lt_iff₀ (hC.trans_le (hden (m n) hnN q))).2
    dsimp [C] at *
    linarith [hden (m n) hnN q, le_max_left c 0, le_max_right c 0]
  · apply lt_of_lt_of_le _ (rhs_lower _ (Nat.succ_pos _) _)
    apply (div_lt_iff₀ (hC.trans_le (hden (m n) hnN (m n)))).2
    have hp := prime_bound (m n)
    have hpr : 0 ≤ p (m n) / (p (m n) - 1) :=
      div_nonneg (by linarith) (by linarith)
    have hpr' : p (m n) / (p (m n) - 1) ≤ 2 :=
      (div_le_iff₀ (by linarith)).2 (by linarith)
    have hb : (p (m n) / (p (m n) - 1)) * c ≤ 2 * max c 0 :=
      (mul_le_mul_of_nonneg_left (le_max_left c 0) hpr).trans
        (mul_le_mul_of_nonneg_right hpr' (le_max_right c 0))
    dsimp [C] at *
    linarith [hden (m n) hnN (m n)]
