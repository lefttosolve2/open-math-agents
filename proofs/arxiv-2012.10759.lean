import OMAStatements.S_arxiv_2012_10759

namespace OMA.S_arxiv_2012_10759

open scoped BigOperators

theorem chord_pos_on_Ico {n j : ℕ} (hj : j ∈ Finset.Ico 1 n) : 0 < chord n j := by
  obtain ⟨hj₁, hjn⟩ := Finset.mem_Ico.mp hj
  have hj₀ : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hjnR : (j : ℝ) < n := by exact_mod_cast hjn
  have hangle₀ : 0 < halfAngle n j :=
    div_pos (mul_pos Real.pi_pos hj₀) hn₀
  have hangleπ : halfAngle n j < Real.pi :=
    (div_lt_iff₀ hn₀).2 (mul_lt_mul_of_pos_left hjnR Real.pi_pos)
  exact mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi hangle₀ hangleπ)

theorem force_term_hasDerivAt (n k j : ℕ) (t : ℝ) (i : Fin 3) (hc : 0 < chord n j) :
    HasDerivAt (fun a => numerator n k j t a i /
      Real.sqrt (chord n j ^ 2 + (a * verticalDifference n k j t) ^ 2) ^ 3)
      ((if i = 2 then verticalDifference n k j t else 0) / chord n j ^ 3) 0 := by
  let c := chord n j
  let d := verticalDifference n k j t
  let q : ℝ → ℝ := fun a => c ^ 2 + (a * d) ^ 2
  let g : ℝ → ℝ := fun a => Real.sqrt (q a) ^ 3
  have hq₀ : q 0 = c ^ 2 := by simp [q]
  have hg₀ : g 0 = c ^ 3 := by
    change Real.sqrt (q 0) ^ 3 = c ^ 3
    rw [hq₀, Real.sqrt_sq hc.le]
  have hlinear : HasDerivAt (fun a : ℝ => a * d) d 0 := hasDerivAt_mul_const d
  have hq : HasDerivAt q 0 0 := by
    simpa [q] using (hlinear.fun_pow 2).const_add (c ^ 2)
  have hq_ne : q 0 ≠ 0 := hq₀ ▸ pow_ne_zero 2 hc.ne'
  have hsqrt : HasDerivAt (fun a => Real.sqrt (q a)) 0 0 := by
    simpa only [zero_div] using hq.sqrt hq_ne
  have hg : HasDerivAt g 0 0 := by
    simpa only [mul_zero] using hsqrt.fun_pow 3
  have hnum : HasDerivAt (fun a => numerator n k j t a i) (if i = 2 then d else 0) 0 := by
    fin_cases i <;> norm_num [numerator] <;>
      first | exact hasDerivAt_const 0 _ | exact hlinear
  have hg_ne : g 0 ≠ 0 := hg₀ ▸ pow_ne_zero 3 hc.ne'
  have hquot := hnum.fun_div hg hg_ne
  rw [mul_zero, sub_zero, pow_two, mul_div_mul_right _ _ hg_ne, hg₀] at hquot
  exact hquot

theorem halfAngle_reflect {n j : ℕ} (hj : j ≤ n) (hn : n ≠ 0) :
    halfAngle n (n - j) = Real.pi - halfAngle n j := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [halfAngle, Nat.cast_sub hj, mul_sub, sub_div, mul_div_cancel_right₀ _ hnR]

theorem sum_delay_sin_zero (n k : ℕ) :
    (∑ j ∈ Finset.Ico 1 n, Real.sin (delay n k j) / chord n j ^ 3) = 0 := by
  let f : ℕ → ℝ := fun j => Real.sin (delay n k j) / chord n j ^ 3
  change (∑ j ∈ Finset.Ico 1 n, f j) = 0
  have hreflect : (∑ j ∈ Finset.Ico 1 n, f (n - j)) = ∑ j ∈ Finset.Ico 1 n, f j := by
    simpa using Finset.sum_Ico_reflect f 1 (m := n) (n := n) (Nat.le_succ n)
  have hneg : ∀ j ∈ Finset.Ico 1 n, f (n - j) = -f j := by
    intro j hj
    have hjn := (Finset.mem_Ico.mp hj).2
    have hn : n ≠ 0 := by omega
    have hangle := halfAngle_reflect hjn.le hn
    have hdelay : delay n k (n - j) = -delay n k j + (k : ℝ) * (2 * Real.pi) := by
      simp only [delay, hangle]
      ring
    have hchord : chord n (n - j) = chord n j := by
      simp only [chord, hangle, Real.sin_pi_sub]
    simp only [f, hdelay, hchord, Real.sin_add_nat_mul_two_pi, Real.sin_neg, neg_div]
  rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib] at hreflect
  linarith

theorem sum_verticalDifference (n k : ℕ) (t : ℝ) :
    (∑ j ∈ Finset.Ico 1 n, verticalDifference n k j t / chord n j ^ 3) =
      sk n k * Real.sin t := by
  calc
    _ = ∑ j ∈ Finset.Ico 1 n,
        (((1 / 4) * (Real.sin (k * halfAngle n j) ^ 2 / Real.sin (halfAngle n j) ^ 3)) *
          Real.sin t - (Real.sin (delay n k j) / chord n j ^ 3) * Real.cos t) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have harg : delay n k j = 2 * ((k : ℝ) * halfAngle n j) := by
        unfold delay
        ring
      have hcoef : (1 - Real.cos (delay n k j)) / chord n j ^ 3 =
          (1 / 4) * (Real.sin (k * halfAngle n j) ^ 2 / Real.sin (halfAngle n j) ^ 3) := by
        rw [harg, Real.cos_two_mul_eq_one_sub, sub_sub_cancel, chord, mul_pow,
          div_mul_eq_div_div]
        ring
      rw [← hcoef, verticalDifference, Real.sin_add]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum,
        sum_delay_sin_zero, zero_mul, sub_zero, sk]

end OMA.S_arxiv_2012_10759

open OMA.S_arxiv_2012_10759
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_10759.main := by
  intro n k t i _
  have h : HasDerivAt (fun a => verticalForce n k t a i)
      (∑ j ∈ Finset.Ico 1 n, (if i = 2 then verticalDifference n k j t else 0) /
        chord n j ^ 3) 0 :=
    HasDerivAt.fun_sum fun j hj => force_term_hasDerivAt n k j t i (chord_pos_on_Ico hj)
  by_cases hi : i = 2
  · simpa only [hi, if_true, sum_verticalDifference] using h
  · simpa [hi] using h
