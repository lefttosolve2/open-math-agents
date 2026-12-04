import OMAStatements.S_mo_71471

namespace MixedBoxMoments

open Finset MeasureTheory Set

noncomputable def box (n : ℕ) (b a : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => volume.restrict (Icc b a))

noncomputable def moment (b a : ℝ) (d : ℕ) : ℝ :=
  (a^(d+1) - b^(d+1)) / ((d : ℝ) + 1)

private noncomputable def coefficient {n : ℕ} (p q : Fin n → ℕ) : ℝ :=
  (Nat.multinomial univ p : ℝ) * (Nat.multinomial univ q : ℝ)

private noncomputable def term {n : ℕ} (p q : Fin n → ℕ) (x : Fin n → ℝ) : ℝ :=
  coefficient p q * ∏ i, x i ^ (2*p i + q i)

private theorem expand {n : ℕ} (k m : ℕ) (x : Fin n → ℝ) :
    (∑ i, (x i)^2)^k * (∑ i, x i)^m =
      ∑ p ∈ piAntidiag (univ : Finset (Fin n)) k,
        ∑ q ∈ piAntidiag (univ : Finset (Fin n)) m, term p q x := by
  rw [sum_pow_eq_sum_piAntidiag, sum_pow_eq_sum_piAntidiag, sum_mul_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  simp_rw [term, coefficient, ← pow_mul, pow_add, prod_mul_distrib]
  ring

private theorem integrateTerm {n : ℕ} {a b : ℝ} (hab : b ≤ a) (p q : Fin n → ℕ) :
    (∫ x, term p q x ∂(box n b a)) =
      coefficient p q * ∏ i, moment b a (2*p i + q i) := by
  unfold term box
  rw [integral_const_mul, integral_fintype_prod_eq_prod (fun (i : Fin n) (x : ℝ) => x ^ (2*p i + q i))]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, integral_pow]
  rfl

private theorem integrableTerm {n : ℕ} (a b : ℝ) (p q : Fin n → ℕ) :
    Integrable (term p q) (box n b a) := by
  exact (Integrable.fintype_prod
    (μ := fun _ : Fin n => volume.restrict (Icc b a))
    (f := fun i x => x ^ (2*p i + q i))
    (fun i => (continuous_pow (2*p i + q i)).integrableOn_Icc)).const_mul _

/-- The two multinomial expansions reduce the whole hypercube integral to
    moments of the individual coordinates. All dimensions and powers are allowed. -/
theorem mixedMoments (n k m : ℕ) {a b : ℝ} (hab : b ≤ a) :
    (∫ x : Fin n → ℝ, (∑ i, (x i)^2)^k * (∑ i, x i)^m ∂(box n b a)) =
      ∑ p ∈ piAntidiag (univ : Finset (Fin n)) k,
        ∑ q ∈ piAntidiag (univ : Finset (Fin n)) m,
          coefficient p q * ∏ i, moment b a (2*p i + q i) := by
  classical
  simp_rw [expand]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun p _ => ?_
    rw [integral_finsetSum _ (fun q _ => integrableTerm a b p q)]
    exact sum_congr rfl fun q _ => integrateTerm hab p q
  · intro p _
    exact integrable_finsetSum _ (fun q _ => integrableTerm a b p q)

/-- Reversing all integration limits contributes one minus sign per coordinate. -/
theorem orientedMixedMoments (n k m : ℕ) (b a : ℝ) :
    (if b ≤ a then
      ∫ x : Fin n → ℝ, (∑ i, (x i)^2)^k * (∑ i, x i)^m ∂(box n b a)
    else (-1 : ℝ)^n *
      ∫ x : Fin n → ℝ, (∑ i, (x i)^2)^k * (∑ i, x i)^m ∂(box n a b)) =
      ∑ p ∈ piAntidiag (univ : Finset (Fin n)) k,
        ∑ q ∈ piAntidiag (univ : Finset (Fin n)) m,
          coefficient p q * ∏ i, moment b a (2*p i + q i) := by
  classical
  by_cases hab : b ≤ a
  · rw [if_pos hab, mixedMoments n k m hab]
  · rw [if_neg hab, mixedMoments n k m (le_of_not_ge hab), mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun q _ => ?_
    have momentSwap (d : ℕ) : moment b a d = (-1 : ℝ) * moment a b d := by
      rw [neg_one_mul]
      simp only [moment, ← neg_div, neg_sub]
    simp_rw [momentSwap, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    ring

private noncomputable def kernel {n : ℕ} (k m : ℕ) (x : Fin n → ℝ) : ℝ :=
  (∑ i, (x i)^2)^k * (∑ i, x i)^m

private theorem integrableKernel (n k m : ℕ) (b a : ℝ) :
    Integrable (kernel (n := n) k m) (box n b a) := by
  change Integrable (fun x : Fin n → ℝ => (∑ i, (x i)^2)^k * (∑ i, x i)^m) (box n b a)
  simp_rw [expand]
  exact integrable_finsetSum _ (fun p _ =>
    integrable_finsetSum _ (fun q _ => integrableTerm a b p q))

private theorem expandHead {n : ℕ} (x : ℝ) (ys : Fin n → ℝ) (k m : ℕ) :
    (x^2 + ∑ i, (ys i)^2)^k * (x + ∑ i, ys i)^m =
      ∑ p ∈ range (k+1), ∑ q ∈ range (m+1),
        (k.choose p : ℝ) * (m.choose q : ℝ) *
          (x^(2*p+q) * kernel (k-p) (m-q) ys) := by
  rw [add_pow, add_pow, sum_mul_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [pow_add, pow_mul]
  unfold kernel
  ring

private theorem integralRecurrence (n k m : ℕ) {b a : ℝ} (hab : b ≤ a) :
    (∫ x, kernel (n := n+1) k m x ∂(box (n+1) b a)) =
      ∑ p ∈ range (k+1), ∑ q ∈ range (m+1),
        (k.choose p : ℝ) * (m.choose q : ℝ) * moment b a (2*p+q) *
          (∫ ys, kernel (n := n) (k-p) (m-q) ys ∂(box n b a)) := by
  let ν : Measure ℝ := volume.restrict (Icc b a)
  haveI : SFinite (box n b a) := by unfold box; infer_instance
  have moved :
      (∫ x, kernel (n := n+1) k m x ∂(box (n+1) b a)) =
        ∫ z : ℝ × (Fin n → ℝ),
          (z.1^2 + ∑ i, (z.2 i)^2)^k * (z.1 + ∑ i, z.2 i)^m ∂(ν.prod (box n b a)) := by
    unfold box
    rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) 0).symm).integral_comp']
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      kernel, Fin.sum_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
      Fin.zero_succAbove, cast_eq, Fin.cons_zero, ν]
  rw [moved]
  simp_rw [expandHead]
  have integrable (p q : ℕ) : Integrable
      (fun z : ℝ × (Fin n → ℝ) => (k.choose p : ℝ) * (m.choose q : ℝ) *
        (z.1^(2*p+q) * kernel (k-p) (m-q) z.2)) (ν.prod (box n b a)) := by
    have coordinate : Integrable (fun x : ℝ => x^(2*p+q)) ν :=
      (continuous_pow (2*p+q)).integrableOn_Icc
    exact (coordinate.mul_prod (integrableKernel n (k-p) (m-q) b a)).const_mul _
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ (fun q _ => integrable p q))]
  refine sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ (fun q _ => integrable p q)]
  refine sum_congr rfl fun q _ => ?_
  rw [integral_const_mul, integral_prod_mul (fun x : ℝ => x^(2*p+q)) (kernel (n := n) (k-p) (m-q))]
  have single : (∫ x : ℝ, x^(2*p+q) ∂ν) = moment b a (2*p+q) := by
    change (∫ x in Icc b a, x^(2*p+q)) = _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, integral_pow]
    rfl
  rw [single]
  ring

private theorem forwardTable (n k m : ℕ) {b a : ℝ} (hab : b ≤ a) :
    (∫ x, kernel (n := n) k m x ∂(box n b a)) = OMA.S_mo_71471.boxTable b a n k m := by
  induction n generalizing k m with
  | zero =>
    by_cases hk : k = 0 <;> by_cases hm : m = 0 <;>
      simp [kernel, box, OMA.S_mo_71471.boxTable, measureReal_def, hk, hm]
  | succ n ih =>
    rw [integralRecurrence n k m hab, OMA.S_mo_71471.boxTable]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    rw [ih]
    rfl

private theorem reverseTable (n k m : ℕ) (b a : ℝ) :
    OMA.S_mo_71471.boxTable b a n k m = (-1 : ℝ)^n * OMA.S_mo_71471.boxTable a b n k m := by
  induction n generalizing k m with
  | zero => simp [OMA.S_mo_71471.boxTable]
  | succ n ih =>
    simp only [OMA.S_mo_71471.boxTable, pow_succ]
    rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [ih (k-p) (m-q)]
    have flip : OMA.S_mo_71471.moment b a (2*p+q) = -OMA.S_mo_71471.moment a b (2*p+q) := by
      simp only [OMA.S_mo_71471.moment, ← neg_div, neg_sub]
    rw [flip]
    ring

private theorem canonicalBox (n k m : ℕ) (b a : ℝ) :
    OMA.S_mo_71471.boxMoment b a n k m = ∫ x, kernel (n := n) k m x ∂(box n b a) := by
  unfold OMA.S_mo_71471.boxMoment kernel box
  simp_rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]

theorem exactTarget : type_of% @OMA.S_mo_71471.main := by
  intro b a n k m
  constructor
  · unfold OMA.S_mo_71471.orientedBoxMoment
    simp only [canonicalBox]
    by_cases hab : b ≤ a
    · rw [if_pos hab, forwardTable n k m hab]
    · rw [if_neg hab, forwardTable n k m (le_of_not_ge hab), ← reverseTable]
  · unfold OMA.S_mo_71471.orientedBoxMoment
    simp only [canonicalBox]
    exact orientedMixedMoments n k m b a

end MixedBoxMoments

theorem OMA.solution : type_of% @OMA.S_mo_71471.main := MixedBoxMoments.exactTarget
