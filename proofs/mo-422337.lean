import OMAStatements.S_mo_422337

/-! Recurrence and finite-difference formula for the transformed higher Airy coefficients. -/

open Finset Filter OMA.S_mo_422337
open scoped BigOperators Topology

namespace HigherAiryCoefficients

theorem coeff_zero (n j : ℕ) : coeff n 0 j = if j = 0 then 1 else 0 := rfl

theorem coeff_succ_zero (n k : ℕ) :
    coeff n (k + 1) 0 = (1 - (k : ℤ) * ((n : ℤ) - 1)) * coeff n k 0 := rfl

theorem coeff_succ_succ (n k j : ℕ) :
    coeff n (k + 1) (j + 1) =
      (1 + (n : ℤ) * ((j : ℤ) + 1) - (k : ℤ) * ((n : ℤ) - 1)) *
        coeff n k (j + 1) + coeff n k j := rfl

theorem coeff_above {n k j : ℕ} (h : k < j) : coeff n k j = 0 := by
  induction k generalizing j with
  | zero => rw [coeff_zero, if_neg (Nat.ne_of_gt h)]
  | succ k ih =>
      cases j with
      | zero => omega
      | succ j =>
          rw [coeff_succ_succ, ih (by omega : k < j + 1), ih (by omega : k < j)]
          ring

theorem falling_succ (t : ℤ) (j : ℕ) :
    OMA.S_mo_422337.falling t (j + 1) = OMA.S_mo_422337.falling t j * (t - (j : ℤ)) := by
  unfold OMA.S_mo_422337.falling
  rw [Finset.prod_range_succ]

private def sameTerm (n k : ℕ) (t : ℤ) (j : ℕ) : ℤ :=
  (n : ℤ) ^ j * (1 + (n : ℤ) * (j : ℤ) - (k : ℤ) * ((n : ℤ) - 1)) *
    coeff n k j * OMA.S_mo_422337.falling t j

private def nextTerm (n k : ℕ) (t : ℤ) : ℕ → ℤ
  | 0 => 0
  | j + 1 => (n : ℤ) ^ (j + 1) * coeff n k j * OMA.S_mo_422337.falling t (j + 1)

private theorem weight_succ (n k : ℕ) (t : ℤ) (j : ℕ) :
    (n : ℤ) ^ j * coeff n (k + 1) j * OMA.S_mo_422337.falling t j =
      sameTerm n k t j + nextTerm n k t j := by
  cases j with
  | zero => simp [coeff_succ_zero, sameTerm, nextTerm]
  | succ j =>
      rw [coeff_succ_succ]
      simp [sameTerm, nextTerm]
      ring

/-- The Newton expansion identifies the recurrence coefficients independently from a
product of linear factors. -/
theorem row_expand (n k : ℕ) (t : ℤ) :
    symbol n k t = ∑ j ∈ Finset.range (k + 1), (n : ℤ) ^ j * coeff n k j * OMA.S_mo_422337.falling t j := by
  induction k with
  | zero => simp [symbol, coeff_zero, OMA.S_mo_422337.falling]
  | succ k ih =>
      rw [symbol, Finset.prod_range_succ]
      change symbol n k t * _ = _
      rw [ih, Finset.sum_mul]
      simp_rw [weight_succ, Finset.sum_add_distrib]
      rw [Finset.sum_range_succ (f := sameTerm n k t) (n := k + 1)]
      have hlast : sameTerm n k t (k + 1) = 0 := by
        simp [sameTerm, coeff_above (n := n) (Nat.lt_succ_self k)]
      rw [hlast, add_zero, Finset.sum_range_succ' (f := nextTerm n k t) (n := k + 1)]
      simp only [nextTerm, add_zero]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [falling_succ, pow_succ]
      unfold sameTerm
      ring

private def forwardDifference (r : ℕ) (f : ℤ → ℤ) (t : ℤ) : ℤ :=
  ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal r, (r.choose ij.1 : ℤ) * ((-1) ^ ij.2 * f (t + (ij.1 : ℤ)))

private theorem forwardDifference_succ (r : ℕ) (f : ℤ → ℤ) (t : ℤ) :
    forwardDifference (r + 1) f t =
      forwardDifference r (fun x => f (x + 1) - f x) t := by
  unfold forwardDifference
  rw [Finset.sum_antidiagonal_choose_succ_mul
    (fun i j => (-1 : ℤ) ^ j * f (t + (i : ℤ)))]
  have hs : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal r, (r.choose x.2 : ℤ) = r.choose x.1 := by
    intro ⟨i,j⟩ h
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at h
    exact_mod_cast (Nat.choose_symm_of_eq_add h.symm).symm
  have hswap :
      (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal r,
        (r.choose ij.2 : ℤ) * ((-1) ^ ij.2 * f (t + ((ij.1 + 1 : ℕ) : ℤ)))) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal r,
        (r.choose ij.1 : ℤ) * ((-1) ^ ij.2 * f (t + ((ij.1 + 1 : ℕ) : ℤ))) :=
    Finset.sum_congr rfl (fun x hx => by rw [hs x hx])
  rw [hswap, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ⟨i,j⟩ _
  push_cast
  rw [pow_succ]
  rw [← add_assoc]
  ring

private theorem forwardDifference_const_mul (r : ℕ) (a : ℤ) (f : ℤ → ℤ) (t : ℤ) :
    forwardDifference r (fun x => a * f x) t = a * forwardDifference r f t := by
  simp only [forwardDifference, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

private theorem difference_falling (t : ℤ) (j : ℕ) :
    OMA.S_mo_422337.falling (t + 1) (j + 1) - OMA.S_mo_422337.falling t (j + 1) = (j + 1 : ℤ) * OMA.S_mo_422337.falling t j := by
  induction j generalizing t with
  | zero => simp [OMA.S_mo_422337.falling]
  | succ j ih =>
      rw [falling_succ (t + 1) (j + 1), falling_succ t (j + 1)]
      have h := ih t
      rw [show OMA.S_mo_422337.falling (t + 1) (j + 1) = (j + 1 : ℤ) * OMA.S_mo_422337.falling t j +
        OMA.S_mo_422337.falling t (j + 1) by linarith]
      rw [falling_succ t j]
      push_cast
      ring

private theorem forwardDifference_falling_eq_zero_of_lt {j r : ℕ}
    (h : j < r) (t : ℤ) : forwardDifference r (fun x => OMA.S_mo_422337.falling x j) t = 0 := by
  induction r generalizing j with
  | zero => omega
  | succ r ih =>
      rw [forwardDifference_succ]
      cases j with
      | zero => simp [forwardDifference, OMA.S_mo_422337.falling]
      | succ j =>
          simp_rw [difference_falling]
          rw [forwardDifference_const_mul, ih (by omega : j < r), mul_zero]

private theorem falling_nat_eq_zero {j l : ℕ} (h : l < j) : OMA.S_mo_422337.falling (l : ℤ) j = 0 := by
  unfold OMA.S_mo_422337.falling
  apply Finset.prod_eq_zero (Finset.mem_range.2 h)
  ring

private theorem falling_diag (j : ℕ) : OMA.S_mo_422337.falling (j : ℤ) j = (j.factorial : ℤ) := by
  unfold OMA.S_mo_422337.falling
  calc
    _ = (∏ i ∈ Finset.range j, ((j - i : ℕ) : ℤ)) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [Nat.cast_sub (Finset.mem_range.1 hi).le]
    _ = (j.descFactorial j : ℤ) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    _ = _ := by simp [Nat.descFactorial_eq_factorial_mul_choose]

private theorem forwardDifference_falling_eval (j r : ℕ) :
    forwardDifference r (fun x => OMA.S_mo_422337.falling x j) 0 = if j = r then (r.factorial : ℤ) else 0 := by
  rcases lt_trichotomy j r with h | rfl | h
  · rw [if_neg h.ne, forwardDifference_falling_eq_zero_of_lt h]
  · rw [if_pos rfl, forwardDifference]
    rw [Finset.sum_eq_single (j, 0)]
    · simp [falling_diag]
    · intro ⟨a,b⟩ hab hne
      have hab' : a + b = j := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
      have ha : a < j := by
        by_contra! ha
        have heq : (a,b) = (j,0) := by
          apply Prod.ext <;> dsimp <;> omega
        exact hne heq
      simp [falling_nat_eq_zero ha]
    · simp
  · rw [if_neg h.ne.symm, forwardDifference]
    apply Finset.sum_eq_zero
    intro ⟨a,b⟩ hab
    have hab' : a + b = r := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
    have ha : a < j := by omega
    simp [falling_nat_eq_zero ha]

/-- An explicit alternating sum for every coefficient, with no division needed in the identity. -/
theorem coefficient_closed_form (n k r : ℕ) (h : r ≤ k) :
    (n : ℤ) ^ r * (r.factorial : ℤ) * coeff n k r =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal r,
        (r.choose ij.1 : ℤ) * ((-1) ^ ij.2 * symbol n k (ij.1 : ℤ)) := by
  have he :
      forwardDifference r (symbol n k) 0 =
        ∑ j ∈ Finset.range (k + 1),
          ((n : ℤ) ^ j * coeff n k j) * forwardDifference r (fun x => OMA.S_mo_422337.falling x j) 0 := by
    simp only [forwardDifference, zero_add, row_expand, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun _ _ => ?_)
    refine Finset.sum_congr rfl (fun _ _ => ?_)
    ring
  calc
    _ = forwardDifference r (symbol n k) 0 := by
      rw [he]
      simp only [forwardDifference_falling_eval, mul_ite, mul_zero]
      rw [Finset.sum_eq_single r]
      · simp
        ring
      · intro j _ hne
        simp [hne]
      · simp [h]
    _ = _ := by simp [forwardDifference]

private theorem gaugeCoordinate_deriv (m : ℝ) (hm : 0 < m) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (gaugeCoordinate m) (x ^ ((m + 1) / m - 1)) x := by
  have h : m + 1 ≠ 0 := by positivity
  convert (Real.hasDerivAt_rpow_const (p := (m + 1) / m) (Or.inl hx.ne')).const_mul
    (m / (m + 1)) using 1 <;> try rfl
  field_simp [hm.ne', h]

private theorem gaugeBasis_deriv (m : ℝ) (hm : 0 < m) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k j : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (gaugeBasis m f k j)
      ((gaugeLinearFactor m k j * gaugeBasis m f (k+1) j x +
        gaugeBasis m f (k+1) (j+1) x) / m) x := by
  have hd : Differentiable ℝ (iteratedDeriv j f) :=
    (contDiff_iff_iteratedDeriv.mp hf).2 j (by simp)
  have hj := ((hd (gaugeCoordinate m x)).hasDerivAt.comp x
    (gaugeCoordinate_deriv m hm hx))
  have hp := (Real.hasDerivAt_rpow_const (p := gaugeExponent m k j)
    (Or.inl hx.ne')).const_mul (m ^ j)
  have ha : gaugeExponent m k j - 1 = gaugeExponent m (k+1) j := by
    simp [gaugeExponent, Nat.cast_succ]
    ring
  have hb : gaugeExponent m k j + ((m+1) / m - 1) = gaugeExponent m (k+1) (j+1) := by
    simp [gaugeExponent, Nat.cast_succ]
    ring
  have hc : m * gaugeExponent m k j = gaugeLinearFactor m k j := by
    unfold gaugeExponent gaugeLinearFactor
    field_simp [hm.ne']
  convert hp.mul hj using 1 <;> try rfl
  simp only [gaugeBasis, Function.comp_apply, ← iteratedDeriv_succ, ha, pow_succ]
  rw [← hb, Real.rpow_add hx, ← hc]
  field_simp [hm.ne']

private theorem normalized_gauge_step
    (a : ℕ → ℕ → ℝ) (L b : ℕ → ℝ) (k : ℕ)
    (h0 : a (k+1) 0 = L 0 * a k 0)
    (hs : ∀ j, a (k+1) (j+1) = L (j+1) * a k (j+1) + a k j)
    (ht : a k (k+1) = 0) :
    (∑ j ∈ range (k+1), a k j * (L j * b j + b (j+1))) =
      ∑ j ∈ range (k+2), a (k+1) j * b j := by
  rw [Finset.sum_range_succ' (f := fun j => a (k+1) j * b j) (n := k+1)]
  simp only [h0, hs, add_mul, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ (f := fun j => L (j+1) * a k (j+1) * b (j+1)) k]
  simp only [ht, mul_zero, zero_mul, add_zero]
  rw [Finset.sum_range_succ' (f := fun j => a k j * (L j * b j)) k]
  simp_rw [mul_left_comm (a k _) (L _), mul_assoc]
  ring

theorem analytic_expand (n : ℕ) (hn : 2 ≤ n) (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (k : ℕ) (x : ℝ) (hx : 0 < x) :
    let m : ℝ := (n : ℝ) - 1
    m ^ k * iteratedDeriv k (gaugeBasis m f 0 0) x =
      ∑ j ∈ range (k+1), (coeff n k j : ℝ) * gaugeBasis m f k j x := by
  let m : ℝ := (n : ℝ) - 1
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm : 0 < m := by dsimp [m]; linarith
  change m ^ k * iteratedDeriv k (gaugeBasis m f 0 0) x =
    ∑ j ∈ range (k+1), (coeff n k j : ℝ) * gaugeBasis m f k j x
  induction k generalizing x with
  | zero => simp [coeff_zero]
  | succ k ih =>
    have hloc :
        (fun y => ∑ j ∈ range (k+1), (coeff n k j : ℝ) * gaugeBasis m f k j y) =ᶠ[𝓝 x]
          (fun y => m^k * iteratedDeriv k (gaugeBasis m f 0 0) y) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact (ih y hy).symm
    have hdiff :
        HasDerivAt
          (fun y => ∑ j ∈ range (k+1), (coeff n k j : ℝ) * gaugeBasis m f k j y)
          (∑ j ∈ range (k+1), (coeff n k j : ℝ) *
            ((gaugeLinearFactor m k j * gaugeBasis m f (k+1) j x +
                gaugeBasis m f (k+1) (j+1) x) / m)) x := by
      exact HasDerivAt.fun_sum (fun j _ => (gaugeBasis_deriv m hm hf k j hx).const_mul _)
    have hstep := (hdiff.congr_of_eventuallyEq hloc.symm).deriv
    rw [deriv_const_mul_field, ← iteratedDeriv_succ] at hstep
    rw [pow_succ, mul_comm (m^k) m, mul_assoc, hstep, Finset.mul_sum]
    simp_rw [mul_left_comm m, mul_div_cancel₀ _ hm.ne']
    apply normalized_gauge_step
    · simp [coeff_succ_zero, gaugeLinearFactor, m, mul_comm]
    · intro j
      push_cast [coeff_succ_succ]
      simp only [gaugeLinearFactor, m, Nat.cast_succ]
      ring
    · exact_mod_cast (coeff_above (n := n) (k := k) (j := k+1) (Nat.lt_succ_self k))

end HigherAiryCoefficients

theorem OMA.solution : type_of% @OMA.S_mo_422337.main := by
  refine ⟨HigherAiryCoefficients.analytic_expand,
    HigherAiryCoefficients.coefficient_closed_form, ?_⟩
  decide
