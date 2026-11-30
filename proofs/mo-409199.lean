import OMAStatements.S_mo_409199
import Mathlib

namespace OMA.P409199
open MeasureTheory OMA.S_mo_409199

lemma coeffMatrix_scale {d n : ℕ} (s : Exponent d n → ℝ) (z : Exponent d n → Fin d → ℝ) :
    coeffMatrix (fun i j => s i * z i j) = Matrix.diagonal (fun i => s i ^ n) * coeffMatrix z := by
  ext i a
  simp only [coeffMatrix, Matrix.of_apply, Matrix.diagonal_mul]
  have : ∏ j, (s i * z i j) ^ (a.val j).val = s i ^ n * ∏ j, z i j ^ (a.val j).val := by
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, a.property]
  rw [this]; ring

lemma det_scale {d n : ℕ} (s : Exponent d n → ℝ) (z : Exponent d n → Fin d → ℝ) :
    (coeffMatrix (fun i j => s i * z i j)).det = (∏ i, s i ^ n) * (coeffMatrix z).det := by
  rw [coeffMatrix_scale, Matrix.det_mul, Matrix.det_diagonal]

lemma exists_poly {d n : ℕ} (v y : Exponent d n → Fin d → ℝ) :
    ∃ Q : Polynomial ℝ, ∀ s : ℝ, Q.eval s = (coeffMatrix (fun i j => v i j + s * y i j)).det := by
  refine ⟨(Matrix.of fun i a => Polynomial.C (coeffFactor a) *
    ∏ j, (Polynomial.C (v i j) + Polynomial.X * Polynomial.C (y i j)) ^ (a.val j).val :
      Matrix (Exponent d n) (Exponent d n) (Polynomial ℝ)).det, fun s => ?_⟩
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i a
  simp [coeffMatrix, Polynomial.eval_prod]
  exact Or.inl (Finset.prod_congr rfl fun j _ => by ring)

lemma coeffFactor_ne {d n : ℕ} (a : Exponent d n) : coeffFactor a ≠ 0 := by
  unfold coeffFactor
  have h1 : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  have h2 : (0 : ℝ) < ((∏ j, (a.val j).val.factorial : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos (fun j _ => Nat.factorial_pos _)
  exact (div_pos h1 h2).ne'

lemma exists_ne (d n : ℕ) : ∃ v : Exponent d n → Fin d → ℝ, (coeffMatrix v).det ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  let M : Matrix (Exponent d n) (Exponent d n) (MvPolynomial (Exponent d n × Fin d) ℝ) :=
    Matrix.of fun i a => MvPolynomial.C (coeffFactor a) * ∏ j, MvPolynomial.X (i, j) ^ (a.val j).val
  have h0 : M.det = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [RingHom.map_det, map_zero]
    rw [← hcon (fun i j => x (i, j))]
    congr 1
    ext i a
    simp [M, coeffMatrix]
  let m : Equiv.Perm (Exponent d n) → (Exponent d n × Fin d →₀ ℕ) :=
    fun σ => ∑ i, ∑ j, Finsupp.single (σ i, j) ((i.val j).val)
  have hterm : ∀ σ : Equiv.Perm (Exponent d n),
      ∏ i, M (σ i) i = MvPolynomial.monomial (m σ) (∏ i : Exponent d n, coeffFactor i) := by
    intro σ
    simp only [M, Matrix.of_apply, m]
    rw [Finset.prod_mul_distrib, ← map_prod]
    simp_rw [MvPolynomial.X_pow_eq_monomial, ← MvPolynomial.monomial_sum_one]
    rw [MvPolynomial.C_mul_monomial, mul_one]
  have hm : ∀ (σ : Equiv.Perm (Exponent d n)) k j, m σ (σ k, j) = (k.val j).val := by
    intro σ k j
    simp only [m, Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single k, Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      simp [Finsupp.single_apply, hj']
    · simp
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro j' _
      simp [Finsupp.single_apply, hi]
    · simp
  have hinj : ∀ σ : Equiv.Perm (Exponent d n), m σ = m 1 → σ = 1 := by
    intro σ h
    ext k : 1
    have : ∀ j, (k.val j).val = ((σ k).val j).val := by
      intro j
      rw [← hm σ k j, h]
      exact hm 1 (σ k) j
    simp only [Equiv.Perm.coe_one, id_eq]
    apply Subtype.ext
    funext j
    exact Fin.ext (this j).symm
  have hc : MvPolynomial.coeff (m 1) M.det = ∏ i : Exponent d n, coeffFactor i := by
    rw [Matrix.det_apply', MvPolynomial.coeff_sum, Finset.sum_eq_single 1]
    · rw [hterm]; simp
    · intro σ _ hσ
      rw [hterm]
      have : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Exponent d n × Fin d) ℝ)
          = MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℝ) := by simp
      rw [this, MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial, if_neg]
      exact fun h => hσ (hinj σ h)
    · simp
  rw [h0, MvPolynomial.coeff_zero] at hc
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => coeffFactor_ne i) hc.symm

lemma cont_det (d n : ℕ) : Continuous (fun c : Exponent d n → Fin d → ℝ => (coeffMatrix c).det) := by
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i a
  simp only [coeffMatrix, Matrix.of_apply]
  fun_prop

lemma main_ae (d n : ℕ) : ∀ᵐ z : Exponent d n → Fin d → ℝ, (coeffMatrix z).det ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne d n
  have hs : MeasurableSet {z : Exponent d n → Fin d → ℝ | (coeffMatrix z).det ≠ 0} :=
    (isOpen_ne_fun (cont_det d n) continuous_const).measurableSet
  refine ae_mem_of_ae_add_linearMap_mem
    (LinearMap.toSpanSingleton ℝ (Exponent d n → Fin d → ℝ) v) volume volume hs ?_
  intro y
  obtain ⟨Q, hQ⟩ := exists_poly v y
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    have := hQ 0
    simp at this
    exact hv this.symm
  have hfin : ({0} ∪ (fun t : ℝ => t⁻¹) ⁻¹' (Q.roots.toFinset : Set ℝ)).Finite := by
    apply Set.Finite.union (Set.finite_singleton _)
    exact Set.Finite.preimage (inv_injective.injOn) (Finset.finite_toSet _)
  filter_upwards [hfin.countable.ae_notMem volume] with t ht
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_preimage, Finset.mem_coe,
    Multiset.mem_toFinset, Polynomial.mem_roots hQ0, Polynomial.IsRoot.def, not_or] at ht
  obtain ⟨ht0, ht1⟩ := ht
  show (coeffMatrix (y + (LinearMap.toSpanSingleton ℝ (Exponent d n → Fin d → ℝ) v) t)).det ≠ 0
  have e : (y + (LinearMap.toSpanSingleton ℝ (Exponent d n → Fin d → ℝ) v) t)
      = fun i j => t * (v i j + t⁻¹ * y i j) := by
    funext i j
    simp [LinearMap.toSpanSingleton_apply]
    field_simp
    ring
  rw [e, det_scale (fun _ => t) (fun i j => v i j + t⁻¹ * y i j), ← hQ]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ ht0)) ht1

lemma radial_ne {d n : ℕ} (z : Exponent d n → Fin d → ℝ) (h : (coeffMatrix z).det ≠ 0) :
    (coeffMatrix (radial z)).det ≠ 0 := by
  have e : radial z = fun i j => (Real.sqrt (∑ k, z i k ^ 2))⁻¹ * z i j := by
    funext i j
    simp [radial, div_eq_inv_mul]
  rw [e, det_scale]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => ?_)) h
  intro hp
  apply h
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hp
  have hs : Real.sqrt (∑ k, z i k ^ 2) = 0 := by
    simpa using pow_eq_zero_iff hn |>.mp hp
  have hsum : ∑ k, z i k ^ 2 = 0 := by
    have := Real.sqrt_eq_zero'.mp hs
    exact le_antisymm this (Finset.sum_nonneg (fun k _ => sq_nonneg _))
  have hz : ∀ k, z i k = 0 := by
    intro k
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (z i k))).mp hsum k (Finset.mem_univ k)
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro a
  simp only [coeffMatrix, Matrix.of_apply]
  have : ∃ j, (a.val j).val ≠ 0 := by
    by_contra hall
    push Not at hall
    have := a.property
    simp [hall] at this
    exact hn this.symm
  obtain ⟨j, hj⟩ := this
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hz j]; exact zero_pow hj), mul_zero]

end OMA.P409199

theorem OMA.solution : type_of% @OMA.S_mo_409199.main := by
  intro d n hd orthant
  have hs : MeasurableSet {z : OMA.S_mo_409199.Exponent d n → Fin d → ℝ |
      (OMA.S_mo_409199.coeffMatrix z).det ≠ 0} :=
    (isOpen_ne_fun (OMA.P409199.cont_det d n) continuous_const).measurableSet
  simp only [OMA.S_mo_409199.directionLaw]
  by_cases hm : AEMeasurable (OMA.S_mo_409199.radial (d := d) (n := n))
      ((MeasureTheory.volume (OMA.S_mo_409199.sampleRegion d n orthant))⁻¹ •
        MeasureTheory.volume.restrict (OMA.S_mo_409199.sampleRegion d n orthant))
  · rw [MeasureTheory.ae_map_iff hm hs]
    apply MeasureTheory.Measure.ae_smul_measure
    apply MeasureTheory.ae_restrict_of_ae
    filter_upwards [OMA.P409199.main_ae d n] with z hz
    exact OMA.P409199.radial_ne z hz
  · rw [MeasureTheory.Measure.map_of_not_aemeasurable hm]
    simp
