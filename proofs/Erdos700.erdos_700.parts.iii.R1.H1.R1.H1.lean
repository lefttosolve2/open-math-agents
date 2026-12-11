import OMAReductions.R_Erdos700_erdos_700_parts_iii_R1_H1_R1

-- Step Erdos700.erdos_700.parts.iii.R1.H1.R1.H1
-- Credit: @MacChan1203

/-!
Let x = log n and let w count the prime factors of the squarefree composite n.
The flat condition gives x ≤ w A log x. Using log x ≤ 2 √x gives
√x ≤ 2 A w. Since w ≥ 2, a fixed power of w absorbs the constant and rounding
A up to an integer gives a single exponent valid for all n in this range.
-/

open Erdos700 OMA.R_Erdos700_erdos_700_parts_iii_R1

theorem OMA.solution : OMA.R_Erdos700_erdos_700_parts_iii_R1_H1_R1.H1 := by
  intro A hA
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2*A) (show (1:ℝ) < 2 by norm_num)
  obtain ⟨t, ht⟩ := exists_nat_gt A
  refine ⟨((m+1)*2)*t, ?_⟩
  intro n hnp hn hs hq
  let w : ℝ := n.primeFactors.card
  have hw : 2 ≤ w := by
    have pos := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hn)
    have ne : n.primeFactors.card ≠ 1 := by
      intro eq
      obtain ⟨p,hp⟩ := Finset.card_eq_one.mp eq
      have hpr := Nat.prime_of_mem_primeFactors (show p ∈ n.primeFactors by simp [hp])
      have he := Nat.prod_primeFactors_of_squarefree hs
      rw [hp, Finset.prod_singleton] at he
      exact hnp (he ▸ hpr)
    unfold w
    exact_mod_cast (show 2 ≤ n.primeFactors.card by omega)
  have hc : n ≤ Q n ^ n.primeFactors.card := calc
    _ = ∏ p ∈ n.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hs).symm
    _ ≤ ∏ _p ∈ n.primeFactors, Q n := Finset.prod_le_prod' fun _ h =>
      (prime_le_component h).trans (component_le_Q h)
    _ = _ := Finset.prod_const _
  let x := Real.log n
  have nx : (1:ℝ) < n := by exact_mod_cast hn
  have hx : 0 < x := Real.log_pos nx
  have ha : 0 < A := by linarith
  have first : x ≤ w * (A * Real.log x) := by
    have hh : (n:ℝ) ≤ (Q n:ℝ) ^ n.primeFactors.card := by exact_mod_cast hc
    have hlog := Real.log_le_log (by linarith : (0:ℝ) < n) hh
    rw [Real.log_pow] at hlog
    have hqpos : (0:ℝ) < Q n := by exact_mod_cast (show 0 < Q n from
      lt_of_lt_of_le (by decide) (two_le_Q hn))
    have h2 := Real.log_le_log hqpos hq.le
    rw [Real.log_rpow hx] at h2
    exact hlog.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have small : Real.log x ≤ 2 * Real.sqrt x := by
    have h := Real.log_le_rpow_div hx.le (by norm_num : (0:ℝ) < 1/2)
    rw [← Real.sqrt_eq_rpow] at h
    linarith
  have bound : Real.sqrt x ≤ w ^ (m+1) := by
    have hmw : 2*A ≤ w ^ m := hm.le.trans (pow_le_pow_left₀ (by norm_num) hw m)
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.2 hx)
    calc
      _ = x := Real.mul_self_sqrt hx.le
      _ ≤ w * (A * (2 * Real.sqrt x)) := first.trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left small ha.le) (by linarith))
      _ = 2*A * w * Real.sqrt x := by ring
      _ ≤ w ^ (m+1) * Real.sqrt x := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hmw (by linarith)) (Real.sqrt_nonneg _)
  have hb : x ≤ w ^ ((m+1)*2) := by
    rw [pow_mul]
    exact (Real.sq_sqrt hx.le).symm.le.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) bound 2)
  calc
    x ^ A ≤ (w ^ ((m+1)*2)) ^ A := Real.rpow_le_rpow hx.le hb ha.le
    _ ≤ (w ^ ((m+1)*2)) ^ (t : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by linarith)) ht.le
    _ = w ^ (((m+1)*2)*t) := by rw [Real.rpow_natCast, pow_mul w ((m+1)*2)]
