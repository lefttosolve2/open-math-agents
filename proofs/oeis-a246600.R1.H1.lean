import OMAReductions.R_oeis_a246600_R1

-- Reused from the merged proof file proofs/oeis-a246600.lean of this repository (Apache 2.0): that file proves the
-- target of this reduction, and this step is a direct consequence of it.

/-!
# Mean number of divisors whose binary ones occur in the dividend

We prove Amiram Eldar's 2023 conjecture for OEIS A246600. The average
converges to one plus the sum of the divisor weights, and that series
converges. The term one comes from the diagonal with multiplier one.

This step is the convergence of the weight series. The reciprocal-popcount
mass of the h-bit words is (3/2)^h, so the weights on each dyadic interval
are bounded by a geometric majorant.

Source: https://oeis.org/A246600
Sequence: N. J. A. Sloane. Mean-value conjecture: Amiram Eldar.
-/

/- The total reciprocal-popcount mass of all h-bit words is (3/2)^h.
This gives a summable geometric majorant for the weights on dyadic intervals. -/

namespace A246600Summability
open Finset OMA.S_oeis_a246600

private noncomputable def mass (d : ℕ) : ℝ := (1/2:ℝ)^d.bitIndices.length

private theorem mass_nonneg (d : ℕ) : 0 ≤ mass d := by unfold mass; positivity

private theorem even_odd (n : ℕ) :
    ∑ i ∈ range (2*n), mass i = ∑ j ∈ range n, (mass (2*j)+mass (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,sum_range_succ,sum_range_succ,sum_range_succ,ih,add_assoc]

theorem mass_range (h : ℕ) : ∑ i ∈ range (2^h), mass i = (3/2:ℝ)^h := by
  induction h with
  | zero => simp [mass]
  | succ h ih =>
    rw [pow_succ',even_odd,show (3/2:ℝ)^(h+1)=(3/2)*(3/2)^h by ring,← ih,mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [mass,Nat.bitIndices_two_mul,Nat.bitIndices_two_mul_add_one,
      List.length_map,List.length_cons,pow_succ]
    ring

private theorem mass_interval (h : ℕ) :
    ∑ i ∈ Ico (2^h) (2^(h+1)), mass i = (1/2:ℝ)*(3/2)^h := by
  have he : (2:ℕ)^h ≤ 2^(h+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have eq := sum_range_add_sum_Ico mass he
  rw [mass_range,mass_range,pow_succ (3/2:ℝ) h] at eq
  linarith

theorem weight_nonneg (d : ℕ) : 0 ≤ weight d := by unfold weight; positivity

theorem weight_interval (h : ℕ) :
    ∑ d ∈ Ico (2^h) (2^(h+1)), weight d ≤ (1/2:ℝ)*(3/4)^h := by
  calc
    _ ≤ ∑ d ∈ Ico (2^h) (2^(h+1)), (1/(2:ℝ)^h)*mass d := by
      apply sum_le_sum
      intro d hd
      have hle : (2:ℝ)^h ≤ (d:ℝ) := by exact_mod_cast (mem_Ico.mp hd).1
      have hr : 0 < (2:ℝ)^h := by positivity
      have hb : 1/(d:ℝ) ≤ 1/(2:ℝ)^h := one_div_le_one_div_of_le hr hle
      have hm := mul_le_mul_of_nonneg_right hb (mass_nonneg d)
      simpa only [weight,mass,one_div,mul_inv_rev, inv_pow, mul_comm] using hm
    _ = _ := by
      rw [← mul_sum,mass_interval]
      calc
        _ = (1/2:ℝ)*((1/2)^h*(3/2)^h) := by rw [div_pow (1:ℝ) 2 h,one_pow]; ring
        _ = _ := by rw [←mul_pow]; norm_num

private theorem dyadic_partial (h : ℕ) :
    ∑ d ∈ range (2^h), weight d ≤ 2*(1-(3/4:ℝ)^h) := by
  induction h with
  | zero => simp [weight]
  | succ h ih =>
    have he : (2:ℕ)^h ≤ 2^(h+1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [← sum_range_add_sum_Ico weight he,pow_succ (3/4:ℝ) h]
    linarith [weight_interval h]

/-- The desired series of weights on the positive integers converges. -/
theorem weight_summable : Summable (fun k : ℕ => weight (k+1)) := by
  apply summable_of_sum_range_le (c:=2) (fun _ => weight_nonneg _)
  intro n
  have hzero : weight 0 = 0 := by simp [weight]
  have e : ∑ i ∈ range (n+1), weight i = ∑ i ∈ range n, weight (i+1) := by
    rw [sum_range_succ',hzero,add_zero]
  rw [←e]
  have he : n+1 ≤ (2:ℕ)^(n+1) := (n+1).lt_two_pow_self.le
  have hsub := sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr he)
    (fun i _ _ => weight_nonneg i)
  have pos : 0 ≤ (3/4:ℝ)^(n+1) := by positivity
  exact hsub.trans ((dyadic_partial (n+1)).trans (by linarith))

end A246600Summability

theorem OMA.solution : OMA.R_oeis_a246600_R1.H1 :=
  A246600Summability.weight_summable
