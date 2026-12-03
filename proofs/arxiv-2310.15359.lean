import OMAStatements.S_arxiv_2310_15359
import Mathlib

open Finset OMA.S_arxiv_2310_15359

lemma OMA.P2310.ite_deriv (p : Prop) [Decidable p] :
    HasDerivAt (fun t : ℝ => if p then t else 0) (if p then 1 else 0) 0 := by
  split_ifs
  · exact hasDerivAt_id 0
  · exact hasDerivAt_const 0 0

lemma OMA.P2310.term (ν : ℝ) (hν : 0 < ν) (a b : ℝ) (p q : Prop) [Decidable p] [Decidable q] :
    HasDerivAt (fun t : ℝ => smoothAbs ν ((a + if p then t else 0) - (b + if q then t else 0)))
      (smoothSlope ν (a - b) * ((if p then 1 else 0) - (if q then 1 else 0))) 0 := by
  have hg : HasDerivAt (fun t : ℝ => (a + if p then t else 0) - (b + if q then t else 0))
      ((if p then 1 else 0) - (if q then 1 else 0)) 0 :=
    ((OMA.P2310.ite_deriv p).const_add a).sub ((OMA.P2310.ite_deriv q).const_add b)
  have hg0 : ((a + if p then (0 : ℝ) else 0) - (b + if q then (0 : ℝ) else 0)) = a - b := by
    split_ifs <;> ring
  have hsq := (hg.pow 2).add_const (ν ^ 2)
  have hpos : ((a + if p then (0 : ℝ) else 0) - (b + if q then (0 : ℝ) else 0)) ^ 2 + ν ^ 2 ≠ 0 := by
    positivity
  have hs := hsq.sqrt hpos
  unfold smoothAbs smoothSlope
  convert hs using 1
  · funext t
    rfl
  · simp only [Pi.pow_apply]
    rw [hg0]
    simp only [smoothAbs]
    have hne : Real.sqrt ((a - b) ^ 2 + ν ^ 2) ≠ 0 := by positivity
    field_simp
    push_cast
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_15359.main := by
  intro R _ _ n ν hν u r₀ k hk
  unfold totalVariation
  have h := HasDerivAt.fun_sum (u := univ) (x := (0 : ℝ))
    (A := fun r t => ∑ j ∈ range n, smoothAbs ν
      ((u r (j + 1) + if r = r₀ ∧ j + 1 = k then t else 0) -
        (u r j + if r = r₀ ∧ j = k then t else 0)))
    (fun r _ => HasDerivAt.fun_sum (fun j _ =>
      OMA.P2310.term ν hν (u r (j + 1)) (u r j) (r = r₀ ∧ j + 1 = k) (r = r₀ ∧ j = k)))
  refine h.congr_deriv ?_
  rw [sum_eq_single r₀]
  · simp only [true_and, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib]
    rw [sum_ite_eq' (range n) k]
    congr 1
    · rcases k with _ | m
      · simp
      · have : ∑ j ∈ range n, (if j + 1 = m + 1 then smoothSlope ν (u r₀ (j + 1) - u r₀ j) else 0)
            = ∑ j ∈ range n, (if j = m then smoothSlope ν (u r₀ (j + 1) - u r₀ j) else 0) := by
          apply sum_congr rfl
          intro j _
          simp only [Nat.add_right_cancel_iff]
        rw [this, sum_ite_eq' (range n) m, if_pos (mem_range.2 (by omega))]
        simp
    · simp [mem_range]
  · intro r _ hr
    simp [hr]
  · intro h
    exact absurd (mem_univ r₀) h
