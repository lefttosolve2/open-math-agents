import OMAReductions.R_oeis_a361190_R1

-- Step oeis-a361190.R1.H1: hypothesis H1 of reduction oeis-a361190.R1
-- Credit: @haiyu-nb
-- H1 := forall n, (sum over valid 4n-step excursions of the tilted weight
--       prod_i ![1/4, 1/4, 1/2] (w i)) = a n / 2^(6n)
--
-- Proof: every step of the walk is NE = (1,1), SE = (1,-1) or W = (-1,0), whose
-- tilted weights are 1/4, 1/4 and 1/2.  Writing x for the first coordinate of a
-- step, the weight of a single step is 2^(-(3+x)/2), because x = 1 for NE and SE
-- and x = -1 for W.  Hence the weight of a word is 2^(-(12n + X)/2) where X is the
-- first coordinate of the endpoint, and X = 0 for the excursions counted by a n.
-- So every excursion carries the same weight 2^(-6n) and the tilted sum is
-- a n times that constant.

open Finset

namespace Step361190

open OMA.S_oeis_a361190

/-- The tilted weight of a single step, written as a power of two in the first
coordinate of the step. -/
lemma wgt_eq (c : Fin 3) :
    (![1 / 4, 1 / 4, 1 / 2] : Fin 3 → ℝ) c = (2 : ℝ) ^ (-(3 + ((step c).1 : ℝ)) / 2) := by
  fin_cases c <;> norm_num [step]

/-- The tilted excursion sum of length `4 n` is `a n / 2 ^ (6 n)`. -/
theorem tilted (n : ℕ) :
    (Finset.univ.filter (fun w : Fin (4 * n) → Fin 3 =>
        (∀ k ≤ 4 * n, 0 ≤ (pos w k).2 ∧ (pos w k).2 ≤ (pos w k).1) ∧
          pos w (4 * n) = (0, 0))).sum (fun w =>
          ∏ i, (![1 / 4, 1 / 4, 1 / 2] : Fin 3 → ℝ) (w i)) =
      (a n : ℝ) / (2 : ℝ) ^ (6 * n) := by
  set F := Finset.univ.filter (fun w : Fin (4 * n) → Fin 3 =>
        (∀ k ≤ 4 * n, 0 ≤ (pos w k).2 ∧ (pos w k).2 ≤ (pos w k).1) ∧
          pos w (4 * n) = (0, 0)) with hF
  have hterm : ∀ w ∈ F,
      (∏ i, (![1 / 4, 1 / 4, 1 / 2] : Fin 3 → ℝ) (w i)) = (2 : ℝ) ^ (-(6 * (n : ℝ))) := by
    intro w hw
    rw [hF] at hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨-, hret⟩ := hw
    have hfst : (pos w (4 * n)).1 = ∑ i : Fin (4 * n), ((step (w i)).1 : ℤ) := by
      simp only [pos]
      rw [Prod.fst_sum]
      simp
    have hxZ : (∑ i : Fin (4 * n), ((step (w i)).1 : ℤ)) = 0 := by
      rw [← hfst, hret]
    have hxR : (∑ i : Fin (4 * n), ((step (w i)).1 : ℝ)) = 0 := by
      have h2 : (((∑ i : Fin (4 * n), ((step (w i)).1 : ℤ)) : ℤ) : ℝ) = 0 := by
        rw [hxZ]
        norm_num
      simpa using h2
    have hprod : (∏ i : Fin (4 * n), (![1 / 4, 1 / 4, 1 / 2] : Fin 3 → ℝ) (w i))
        = (2 : ℝ) ^ (∑ i : Fin (4 * n), (-(3 + ((step (w i)).1 : ℝ)) / 2)) := by
      rw [Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact Finset.prod_congr rfl (fun i _ => wgt_eq (w i))
    have hexp : (∑ i : Fin (4 * n), (-(3 + ((step (w i)).1 : ℝ)) / 2)) = -(6 * (n : ℝ)) := by
      rw [← Finset.sum_div]
      have hinner : (∑ i : Fin (4 * n), -(3 + ((step (w i)).1 : ℝ))) = -(12 * (n : ℝ)) := by
        rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, hxR, add_zero]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
      rw [hinner]
      ring
    rw [hprod, hexp]
  have hsum : (∑ w ∈ F, (∏ i, (![1 / 4, 1 / 4, 1 / 2] : Fin 3 → ℝ) (w i)))
      = (F.card : ℝ) * (2 : ℝ) ^ (-(6 * (n : ℝ))) := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_const]
    simp
  have ha : (a n : ℝ) = (F.card : ℝ) := rfl
  have h6 : (2 : ℝ) ^ (6 * n) = (2 : ℝ) ^ (6 * (n : ℝ)) := by
    rw [← Real.rpow_natCast (2 : ℝ) (6 * n)]
    congr 1
    push_cast
    ring
  rw [hsum, ha, h6, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv]

end Step361190

theorem OMA.solution : OMA.R_oeis_a361190_R1.H1 := fun n => Step361190.tilted n
