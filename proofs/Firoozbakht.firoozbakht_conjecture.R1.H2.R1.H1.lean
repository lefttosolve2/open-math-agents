import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_R1_H2_R1
import Mathlib.Tactic
-- Step Firoozbakht.firoozbakht_conjecture.R1.H2.R1.H1: hypothesis H1 of reduction Firoozbakht.firoozbakht_conjecture.R1.H2.R1
-- Credit: @ehsanmok
-- With a = p_(n+1), b = p_n: a^(1/(n+2)) = (a^(n+1))^(1/((n+1)(n+2))) and b^(1/(n+1)) = (b^(n+2))^(1/((n+1)(n+2)))
-- (Real.rpow_mul), so the hypothesis a^(n+1) < b^(n+2) gives the claim by monotonicity of x ^ r for r > 0.

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_R1_H2_R1.H1 := by
  intro h n hn
  have hP : (fun p : ℕ => _root_.Prime p) = Nat.Prime := funext fun _ => propext Nat.prime_iff.symm
  unfold Firoozbakht.firoozbakhtSeq
  have key := h n hn
  simp only [hP]
  have ha : (0 : ℝ) ≤ ((n + 1).nth Nat.Prime : ℕ) := Nat.cast_nonneg _
  have hb : (0 : ℝ) ≤ (n.nth Nat.Prime : ℕ) := Nat.cast_nonneg _
  have hk : (((n + 1).nth Nat.Prime : ℕ) : ℝ) ^ (n + 1) < ((n.nth Nat.Prime : ℕ) : ℝ) ^ (n + 2) := by
    exact_mod_cast key
  have hr : (0 : ℝ) < 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by positivity
  have e1 : (((n + 1).nth Nat.Prime : ℕ) : ℝ) ^ (1 / (((n + 1 : ℕ) : ℝ) + 1)) =
      ((((n + 1).nth Nat.Prime : ℕ) : ℝ) ^ (n + 1)) ^ (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
    congr 1
    push_cast
    field_simp
    ring
  have e2 : ((n.nth Nat.Prime : ℕ) : ℝ) ^ (1 / ((n : ℝ) + 1)) =
      (((n.nth Nat.Prime : ℕ) : ℝ) ^ (n + 2)) ^ (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb]
    congr 1
    push_cast
    field_simp
  rw [e1, e2]
  exact Real.rpow_lt_rpow (by positivity) hk hr
