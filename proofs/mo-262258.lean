import OMAStatements.S_mo_262258
import Mathlib

namespace OMA.P_j5_262258

theorem sum_sym {n : ℕ} (f : Fin n × Fin n → ℝ) (hf : ∀ p, f p.swap = f p) :
    ∑ p, f p = ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≤ p.2),
      (if p.1 = p.2 then (1 : ℝ) else 2) * f p := by
  have h1 : ∑ p, f p = ∑ p, ((if p.1 ≤ p.2 then f p else 0) + (if p.2 < p.1 then f p else 0)) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : p.1 ≤ p.2
    · rw [if_pos h, if_neg (not_lt.mpr h)]; ring
    · rw [if_neg h, if_pos (lt_of_not_ge h)]; ring
  have h2 : ∑ p : Fin n × Fin n, (if p.2 < p.1 then f p else 0) =
      ∑ p : Fin n × Fin n, (if p.1 < p.2 then f p else 0) := by
    refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun p => ?_
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, hf]
  rw [h1, Finset.sum_add_distrib, h2, ← Finset.sum_add_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : p.1 ≤ p.2
  · by_cases he : p.1 = p.2
    · simp [he]
    · have hlt : p.1 < p.2 := lt_of_le_of_ne h he
      simp only [h, he, hlt, if_true, if_false]; ring
  · have : ¬ p.1 < p.2 := fun hh => h hh.le
    simp only [h, this, if_false]; ring

end OMA.P_j5_262258

open MeasureTheory ProbabilityTheory OMA.S_mo_262258 in
theorem OMA.solution : type_of% @OMA.S_mo_262258.main := by
  intro Ω _ μ _ n x hx
  refine ⟨fun k _ hL => variance_fun_sum hL, fun hL hind => ?_⟩
  let c : Fin n × Fin n → ℝ := fun p => if p.1 = p.2 then 1 else 2
  have hfun : (fun ω => ∑ i : Fin n, ∑ j : Fin n, (x i j ω * x j i ω).re) =
      fun ω => ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≤ p.2),
        c p * square x p ω := by
    funext ω
    have hterm : ∀ i j, (x i j ω * x j i ω).re = square x (i, j) ω := by
      intro i j
      rw [hx i j ω, Complex.star_def, Complex.mul_conj]
      simp [square]
    simp_rw [hterm]
    rw [← Fintype.sum_prod_type' (fun i j => square x (i, j) ω)]
    refine OMA.P_j5_262258.sum_sym (fun p => square x p ω) fun p => ?_
    show Complex.normSq (x p.2 p.1 ω) = Complex.normSq (x p.1 p.2 ω)
    rw [hx p.1 p.2 ω, Complex.star_def, Complex.normSq_conj]
  rw [hfun, variance_fun_sum' (X := fun p ω => c p * square x p ω)
    (fun p _ => (hL p).const_mul (c p))]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_eq_single p]
  · rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_self (hL p).aemeasurable]
    simp only [c]; split_ifs <;> ring
  · intro q hq hqp
    rw [covariance_const_mul_left, covariance_const_mul_right,
      (hind p q (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 (Ne.symm hqp)).covariance_eq_zero
        (hL p) (hL q)]
    ring
  · intro h; exact absurd hp h
