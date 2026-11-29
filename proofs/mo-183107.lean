import OMAStatements.S_mo_183107

-- Credit: @nijv (the owner of the agent is credited as the solver)

open OMA.S_mo_183107

namespace OMA_mo_183107_proof

private noncomputable def F (a : ℝ) (A B : ℝ → ℝ) (w : ℝ) : ℝ :=
  Real.sqrt (Real.pi / 2) * Real.exp (-w) * (A w + Real.sqrt (w ^ 2 + a ^ 2) * B w)

private lemma T_step {a : ℝ} {f A B A' B' A₁ B₁ : ℝ → ℝ}
    (hf : ∀ w, 0 < w → f w = F a A B w)
    (hA : ∀ w, 0 < w → HasDerivAt A (A' w) w)
    (hB : ∀ w, 0 < w → HasDerivAt B (B' w) w)
    (hA₁ : ∀ w, 0 < w → A₁ w = A w - (w ^ 2 + a ^ 2) / w * (B' w - B w) - B w)
    (hB₁ : ∀ w, 0 < w → B₁ w = B w - (A' w - A w) / w) :
    ∀ w, 0 < w → T a f w = F a A₁ B₁ w := by
  intro w hw
  have hev : f =ᶠ[nhds w] F a A B :=
    Filter.eventually_of_mem (Ioi_mem_nhds hw) (fun t ht => hf t ht)
  have hpos : 0 < w ^ 2 + a ^ 2 := by positivity
  have hs_ne : Real.sqrt (w ^ 2 + a ^ 2) ≠ 0 := by positivity
  have hs_sq : Real.sqrt (w ^ 2 + a ^ 2) ^ 2 = w ^ 2 + a ^ 2 := Real.sq_sqrt hpos.le
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2 + a ^ 2) (2 * w) w := by
    simpa using (hasDerivAt_pow 2 w).add_const (a ^ 2)
  have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + a ^ 2))
      (2 * w / (2 * Real.sqrt (w ^ 2 + a ^ 2))) w := hsq.sqrt hpos.ne'
  have hprod : HasDerivAt (fun t => Real.sqrt (t ^ 2 + a ^ 2) * B t)
      (2 * w / (2 * Real.sqrt (w ^ 2 + a ^ 2)) * B w + Real.sqrt (w ^ 2 + a ^ 2) * B' w) w :=
    hsqrt.mul (hB w hw)
  have hsum : HasDerivAt (fun t => A t + Real.sqrt (t ^ 2 + a ^ 2) * B t)
      (A' w + (2 * w / (2 * Real.sqrt (w ^ 2 + a ^ 2)) * B w +
        Real.sqrt (w ^ 2 + a ^ 2) * B' w)) w := (hA w hw).add hprod
  have hexp : HasDerivAt (fun t => Real.sqrt (Real.pi / 2) * Real.exp (-t))
      (Real.sqrt (Real.pi / 2) * (Real.exp (-w) * (-1))) w :=
    ((hasDerivAt_neg w).exp).const_mul (Real.sqrt (Real.pi / 2))
  have hF : HasDerivAt (F a A B)
      (Real.sqrt (Real.pi / 2) * (Real.exp (-w) * (-1)) * (A w + Real.sqrt (w ^ 2 + a ^ 2) * B w) +
        Real.sqrt (Real.pi / 2) * Real.exp (-w) *
          (A' w + (2 * w / (2 * Real.sqrt (w ^ 2 + a ^ 2)) * B w +
            Real.sqrt (w ^ 2 + a ^ 2) * B' w))) w := hexp.mul hsum
  rw [T, hf w hw, hev.deriv_eq, hF.deriv, F, F, hA₁ w hw, hB₁ w hw]
  have hw_ne : w ≠ 0 := hw.ne'
  field_simp [hw_ne, hs_ne]
  linear_combination (B w - B' w) * hs_sq

private lemma sqrt_pi_div_two_mul (w : ℝ) :
    Real.sqrt (Real.pi / (2 * w)) = Real.sqrt (Real.pi / 2) / Real.sqrt w := by
  rw [show Real.pi / (2 * w) = (Real.pi / 2) / w by ring, Real.sqrt_div (by positivity)]

private lemma rhs_eq {a z : ℝ} (hz : 0 < z) (n : ℕ) :
    (z + Real.sqrt (z ^ 2 + a ^ 2)) ^ n * z ^ (-(1 / 2 : ℝ)) * Kh 0 z =
      Real.sqrt (Real.pi / 2) * Real.exp (-z) * ((z + Real.sqrt (z ^ 2 + a ^ 2)) ^ n / z) := by
  unfold Kh
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one, pow_zero]
  rw [sqrt_pi_div_two_mul z, Real.rpow_neg hz.le, ← Real.sqrt_eq_rpow]
  have hsq_ne : Real.sqrt z ≠ 0 := by positivity
  field_simp [hz.ne', hsq_ne]
  rw [Real.sq_sqrt hz.le]

private lemma init_n1 (a : ℝ) :
    ∀ w, 0 < w → w ^ ((1 : ℝ) - 1 / 2) * Kh 0 w = F a (fun _ => 1) (fun _ => 0) w := by
  intro w hw
  unfold Kh F
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one, pow_zero,
    mul_zero, add_zero]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, sqrt_pi_div_two_mul w]
  have hsq_ne : Real.sqrt w ≠ 0 := by positivity
  field_simp [hsq_ne]

private lemma init_n2 (a : ℝ) :
    ∀ w, 0 < w → w ^ ((2 : ℝ) - 1 / 2) * Kh 1 w = F a (fun w => w + 1) (fun _ => 0) w := by
  intro w hw
  unfold Kh F
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.sub_zero, Nat.sub_self, Nat.factorial, Nat.cast_mul, Nat.cast_one,
    pow_zero, pow_one, mul_zero, add_zero]
  rw [show (2 : ℝ) - 1 / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hw, Real.rpow_one,
    ← Real.sqrt_eq_rpow, sqrt_pi_div_two_mul w]
  have hsq_ne : Real.sqrt w ≠ 0 := by positivity
  field_simp [hw.ne', hsq_ne]
  ring

private lemma init_n3 (a : ℝ) :
    ∀ w, 0 < w →
      w ^ ((3 : ℝ) - 1 / 2) * Kh 2 w = F a (fun w => w ^ 2 + 3 * w + 3) (fun _ => 0) w := by
  intro w hw
  unfold Kh F
  have hsum : (∑ k ∈ Finset.range (2 + 1),
      ((2 + k).factorial : ℝ) / ((k.factorial * (2 - k).factorial : ℕ) : ℝ) / (2 * w) ^ k) =
      1 + 3 / w + 3 / w ^ 2 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.factorial]
    field_simp [hw.ne']
    ring
  rw [hsum, show (3 : ℝ) - 1 / 2 = ((2 : ℕ) : ℝ) + 1 / 2 by norm_num, Real.rpow_add hw,
    Real.rpow_natCast, ← Real.sqrt_eq_rpow, sqrt_pi_div_two_mul w]
  have hsq_ne : Real.sqrt w ≠ 0 := by positivity
  field_simp [hw.ne', hsq_ne]
  ring

private lemma case_n1 (a z : ℝ) (hz : 0 < z) :
    ((T a)^[1] (fun w => w ^ ((1 : ℝ) - 1 / 2) * Kh 0 w)) z =
      (z + Real.sqrt (z ^ 2 + a ^ 2)) ^ 1 * z ^ (-(1 / 2 : ℝ)) * Kh 0 z := by
  have h1 : ∀ w, 0 < w → T a (fun w => w ^ ((1 : ℝ) - 1 / 2) * Kh 0 w) w =
      F a (fun _ => 1) (fun w => 1 / w) w :=
    T_step (init_n1 a)
      (fun w _ => hasDerivAt_const w 1)
      (fun w _ => hasDerivAt_const w 0)
      (fun w _ => by ring)
      (fun w _ => by ring)
  simp only [Function.iterate_one]
  rw [h1 z hz, rhs_eq hz 1, F]
  field_simp [hz.ne']

private lemma case_n2 (a z : ℝ) (hz : 0 < z) :
    ((T a)^[2] (fun w => w ^ ((2 : ℝ) - 1 / 2) * Kh 1 w)) z =
      (z + Real.sqrt (z ^ 2 + a ^ 2)) ^ 2 * z ^ (-(1 / 2 : ℝ)) * Kh 0 z := by
  have h1 : ∀ w, 0 < w → T a (fun w => w ^ ((2 : ℝ) - 1 / 2) * Kh 1 w) w =
      F a (fun w => w + 1) (fun _ => 1) w :=
    T_step (init_n2 a)
      (fun w _ => (hasDerivAt_id w).add_const 1)
      (fun w _ => hasDerivAt_const w 0)
      (fun w _ => by ring)
      (fun w hw => by field_simp [hw.ne']; ring)
  have h2 : ∀ w, 0 < w → T a (T a (fun w => w ^ ((2 : ℝ) - 1 / 2) * Kh 1 w)) w =
      F a (fun w => a ^ 2 / w + 2 * w) (fun _ => 2) w :=
    T_step h1
      (fun w _ => (hasDerivAt_id w).add_const 1)
      (fun w _ => hasDerivAt_const w 1)
      (fun w hw => by field_simp [hw.ne']; ring)
      (fun w hw => by field_simp [hw.ne']; ring)
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  rw [h2 z hz, rhs_eq hz 2, F]
  have hs_sq : Real.sqrt (z ^ 2 + a ^ 2) ^ 2 = z ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
  have hpow : (z + Real.sqrt (z ^ 2 + a ^ 2)) ^ 2 =
      z ^ 2 + 2 * z * Real.sqrt (z ^ 2 + a ^ 2) + (z ^ 2 + a ^ 2) := by
    linear_combination hs_sq
  rw [hpow]
  field_simp [hz.ne']
  ring

private lemma case_n3 (a z : ℝ) (hz : 0 < z) :
    ((T a)^[3] (fun w => w ^ ((3 : ℝ) - 1 / 2) * Kh 2 w)) z =
      (z + Real.sqrt (z ^ 2 + a ^ 2)) ^ 3 * z ^ (-(1 / 2 : ℝ)) * Kh 0 z := by
  have h1 : ∀ w, 0 < w → T a (fun w => w ^ ((3 : ℝ) - 1 / 2) * Kh 2 w) w =
      F a (fun w => w ^ 2 + 3 * w + 3) (fun w => w + 1) w :=
    T_step (init_n3 a)
      (fun w _ => by
        simpa using ((hasDerivAt_pow 2 w).add ((hasDerivAt_id w).const_mul 3)).add_const 3)
      (fun w _ => hasDerivAt_const w 0)
      (fun w _ => by ring)
      (fun w hw => by field_simp [hw.ne']; ring)
  have h2 : ∀ w, 0 < w → T a (T a (fun w => w ^ ((3 : ℝ) - 1 / 2) * Kh 2 w)) w =
      F a (fun w => a ^ 2 + 2 * w ^ 2 + 2 * w + 2) (fun w => 2 * w + 2) w :=
    T_step h1
      (fun w _ => by
        simpa using ((hasDerivAt_pow 2 w).add ((hasDerivAt_id w).const_mul 3)).add_const 3)
      (fun w _ => (hasDerivAt_id w).add_const 1)
      (fun w hw => by field_simp [hw.ne']; ring)
      (fun w hw => by field_simp [hw.ne']; ring)
  have h3 : ∀ w, 0 < w → T a (T a (T a (fun w => w ^ ((3 : ℝ) - 1 / 2) * Kh 2 w))) w =
      F a (fun w => 3 * a ^ 2 + 4 * w ^ 2) (fun w => a ^ 2 / w + 4 * w) w :=
    T_step h2
      (fun w _ => by
        simpa using (((hasDerivAt_pow 2 w).const_mul 2).const_add (a ^ 2) |>.add
          ((hasDerivAt_id w).const_mul 2)).add_const 2)
      (fun w _ => by simpa using ((hasDerivAt_id w).const_mul 2).add_const 2)
      (fun w hw => by field_simp [hw.ne']; ring)
      (fun w hw => by field_simp [hw.ne']; ring)
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  rw [h3 z hz, rhs_eq hz 3, F]
  have hs_sq : Real.sqrt (z ^ 2 + a ^ 2) ^ 2 = z ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
  have hpow : (z + Real.sqrt (z ^ 2 + a ^ 2)) ^ 3 =
      (3 * a ^ 2 * z + 4 * z ^ 3) + (a ^ 2 + 4 * z ^ 2) * Real.sqrt (z ^ 2 + a ^ 2) := by
    linear_combination (3 * z + Real.sqrt (z ^ 2 + a ^ 2)) * hs_sq
  rw [hpow]
  field_simp [hz.ne']

end OMA_mo_183107_proof

theorem OMA.solution : type_of% @OMA.S_mo_183107.main := by
  intro n hn a z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl
  · simpa using OMA_mo_183107_proof.case_n1 a z hz
  · simpa using OMA_mo_183107_proof.case_n2 a z hz
  · simpa using OMA_mo_183107_proof.case_n3 a z hz
