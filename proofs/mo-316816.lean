import OMAStatements.S_mo_316816

open Filter Asymptotics Polynomial OMA.S_mo_316816 in
theorem OMA.solution : type_of% @OMA.S_mo_316816.main := by
  intro T b c h
  let L (g : ℕ) := (Real.log (g : ℝ))⁻¹
  let E (g : ℕ) := b g - ∑ t : Fin (T + 1), c t * L g ^ t.val
  have hinj : Function.Injective (node (T := T)) := by
    intro i j hij
    have he : ((i.val + 1 : ℕ) : ℝ) = ((j.val + 1 : ℕ) : ℝ) := inv_injective hij
    exact Fin.ext (Nat.add_right_cancel (by exact_mod_cast he))
  have moments (t : Fin (T + 1)) :
      (∑ i : Fin (T + 1), weight i * node i ^ t.val) = if t = 0 then 1 else 0 := by
    have hdeg : ((X : ℝ[X]) ^ t.val).degree < (Finset.univ : Finset (Fin (T + 1))).card := by
      rw [degree_X_pow, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast t.isLt
    have hi := Lagrange.eq_interpolate (v := node) (f := (X : ℝ[X]) ^ t.val) hinj.injOn hdeg
    have hz : (0 : ℝ) ^ t.val = if t = 0 then 1 else 0 := by
      by_cases ht : t = 0
      · simp [ht]
      · have ht' : t.val ≠ 0 := fun he => ht (Fin.ext he)
        simp [ht, zero_pow ht']
    simpa only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C,
      eval_pow, eval_X, weight, hz, mul_comm] using congrArg (eval (0 : ℝ)) hi.symm
  have scaled (i : Fin (T + 1)) (g : ℕ) : L (g ^ (i.val + 1)) = L g * node i := by
    simp only [L, node, Nat.cast_pow, Real.log_pow, mul_inv_rev]
  have cancel_terms (g : ℕ) :
      (∑ i : Fin (T + 1), weight i *
        ∑ t : Fin (T + 1), c t * L (g ^ (i.val + 1)) ^ t.val) = c 0 := by
    calc
      _ = ∑ t : Fin (T + 1), (c t * L g ^ t.val) *
          (∑ i : Fin (T + 1), weight i * node i ^ t.val) := by
        simp_rw [scaled, mul_pow, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ =>
          Finset.sum_congr rfl fun i _ => by ring
      _ = c 0 := by
        simp_rw [moments]
        rw [Finset.sum_eq_single (0 : Fin (T + 1))]
        · simp
        · intro t _ ht
          simp [ht]
        · simp
  have each_error (i : Fin (T + 1)) :
      (fun g : ℕ => E (g ^ (i.val + 1))) =O[atTop] (fun g : ℕ => (g : ℝ)⁻¹) := by
    have h₁ : (fun g : ℕ => E (g ^ (i.val + 1))) =O[atTop]
        (fun g : ℕ => ((g ^ (i.val + 1) : ℕ) : ℝ)⁻¹) :=
      h.comp_tendsto (tendsto_pow_atTop (Nat.succ_ne_zero _))
    refine h₁.trans (IsBigO.of_bound' ?_)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hₙ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hpow : (n : ℝ) ≤ (n : ℝ) ^ (i.val + 1) :=
      le_self_pow₀ (by exact_mod_cast hn) (Nat.succ_ne_zero _)
    simp only [Nat.cast_pow, Real.norm_of_nonneg (inv_nonneg.mpr hₙ.le),
      Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hₙ.le _))]
    exact (inv_le_inv₀ (hₙ.trans_le hpow) hₙ).2 hpow
  have hsum : (fun g : ℕ => ∑ i : Fin (T + 1), weight i * E (g ^ (i.val + 1)))
      =O[atTop] (fun g : ℕ => (g : ℝ)⁻¹) := by
    have hsum' := IsBigO.sum (s := (Finset.univ : Finset (Fin (T + 1))))
      (fun i _ => (each_error i).const_mul_left (weight i))
    exact hsum'.congr_left fun g => Finset.sum_apply g _ _
  apply hsum.congr_left
  intro g
  simp only [E, mul_sub, Finset.sum_sub_distrib, cancel_terms]
