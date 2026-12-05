import OMAStatements.S_mo_316816
import Mathlib

open Filter Asymptotics

namespace OMA.S_mo_316816

lemma node_injective (T : ℕ) : Function.Injective (node : Fin (T + 1) → ℝ) := by
  intro i j h
  unfold node at h
  have h2 := inv_injective h
  have h3 : i.val + 1 = j.val + 1 := by exact_mod_cast h2
  exact Fin.ext (by omega)

/-- Lagrange exactness: the weights annihilate the monomials of degree `1 ≤ t ≤ T`
and sum to one. -/
lemma weight_moment (T : ℕ) (t : Fin (T + 1)) :
    ∑ i : Fin (T + 1), weight i * node i ^ t.val = if t.val = 0 then 1 else 0 := by
  have hdeg : ((Polynomial.X : Polynomial ℝ) ^ t.val).degree
      < ((Finset.univ : Finset (Fin (T + 1))).card : WithBot ℕ) := by
    rw [Polynomial.degree_X_pow]
    simp only [Finset.card_univ, Fintype.card_fin]
    exact_mod_cast t.isLt
  have h := Lagrange.eq_interpolate (s := Finset.univ) (v := node)
    ((node_injective T).injOn) hdeg
  have h2 := congrArg (Polynomial.eval 0) h
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at h2
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    at h2
  rw [zero_pow_eq] at h2
  rw [h2]
  apply Finset.sum_congr rfl
  intro i _
  unfold weight
  ring

end OMA.S_mo_316816

open OMA.S_mo_316816 in
theorem OMA.solution : type_of% @OMA.S_mo_316816.main := by
  intro T b c h
  have key : ∀ g : ℕ, (∑ i : Fin (T + 1), weight i * b (g ^ (i.val + 1))) - c 0
      = ∑ i : Fin (T + 1), weight i * (b (g ^ (i.val + 1))
          - ∑ t : Fin (T + 1), c t * (Real.log ((g ^ (i.val + 1) : ℕ) : ℝ))⁻¹ ^ t.val) := by
    intro g
    have h1 : ∀ i : Fin (T + 1), ∀ t : Fin (T + 1),
        (Real.log ((g ^ (i.val + 1) : ℕ) : ℝ))⁻¹ ^ t.val
          = node i ^ t.val * (Real.log (g : ℝ))⁻¹ ^ t.val := by
      intro i t
      rw [Nat.cast_pow, Real.log_pow, mul_inv, mul_pow]
      rfl
    have h3 : ∀ t : Fin (T + 1),
        ∑ i : Fin (T + 1), weight i * (c t * (node i ^ t.val * (Real.log (g : ℝ))⁻¹ ^ t.val))
          = c t * (Real.log (g : ℝ))⁻¹ ^ t.val * (if t.val = 0 then 1 else 0) := by
      intro t
      rw [← weight_moment T t, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    simp only [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [h3]
    rw [Finset.sum_eq_single (0 : Fin (T + 1))]
    · simp
    · intro t _ ht
      have : t.val ≠ 0 := fun h0 => ht (Fin.ext h0)
      simp [this]
    · simp
  have hO : ∀ i : Fin (T + 1),
      (fun g : ℕ => weight i * (b (g ^ (i.val + 1))
          - ∑ t : Fin (T + 1), c t * (Real.log ((g ^ (i.val + 1) : ℕ) : ℝ))⁻¹ ^ t.val))
        =O[atTop] (fun g : ℕ => (g : ℝ)⁻¹) := by
    intro i
    have ht : Tendsto (fun g : ℕ => g ^ (i.val + 1)) atTop atTop :=
      tendsto_pow_atTop (Nat.succ_ne_zero _)
    have h1 := h.comp_tendsto ht
    have h2 : (fun g : ℕ => ((g ^ (i.val + 1) : ℕ) : ℝ)⁻¹)
        =O[atTop] (fun g : ℕ => (g : ℝ)⁻¹) := by
      apply IsBigO.of_bound 1
      filter_upwards [eventually_ge_atTop 1] with g hg
      have hg' : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
      have hpos : (0 : ℝ) < (g : ℝ) := by linarith
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, Nat.cast_pow,
        abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      apply inv_anti₀ hpos
      calc (g : ℝ) = (g : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (g : ℝ) ^ (i.val + 1) := pow_le_pow_right₀ hg' (by omega)
    exact (h1.trans h2).const_mul_left _
  have hsum := IsBigO.sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin (T + 1)))) => hO i)
  refine hsum.congr_left ?_
  intro g
  rw [Finset.sum_apply]
  exact (key g).symm
