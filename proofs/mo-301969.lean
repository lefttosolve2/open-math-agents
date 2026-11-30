import OMAStatements.S_mo_301969

lemma mo301969_hypergeom_eq_sum_of_neg_nat {a b c : ℝ} {N : ℕ} (ha : (N : ℝ) = -a) (z : ℝ) :
    ordinaryHypergeometric a b c z =
      ∑ i ∈ Finset.range (N + 1), ordinaryHypergeometricCoefficient a b c i * z ^ i := by
  unfold ordinaryHypergeometric
  rw [FormalMultilinearSeries.sum_of_finite (ordinaryHypergeometricSeries ℝ a b c)
    (n := N + 1) ?_ z]
  · rw [FormalMultilinearSeries.partialSum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ordinaryHypergeometricSeries_apply_eq]
    simp [ordinaryHypergeometricCoefficient, smul_eq_mul]
  · intro q hq
    exact ordinaryHypergeometricSeries_eq_zero_of_neg_nat a b c (Or.inl ha) (by omega)

lemma mo301969_interval_const_pow (r : ℝ) (q : ℕ) :
    ∫ z in 0..1, r * z ^ q = r / (q + 1 : ℝ) := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_301969.main := by
  intro m n k hmn hmk
  have ha1 : ((n - m : ℕ) : ℝ) = -((m : ℝ) - n) := by
    rw [Nat.cast_sub hmn]
    ring
  have ha2 : ((k - (m + 1) : ℕ) : ℝ) = -((m : ℝ) - k + 1) := by
    rw [Nat.cast_sub hmk]
    push_cast
    ring
  have h1 (z : ℝ) :
      ordinaryHypergeometric ((m : ℝ) - n) (m + n + 1 : ℝ) (m + 1 : ℝ) z =
        ∑ i ∈ Finset.range (n - m + 1),
          ordinaryHypergeometricCoefficient ((m : ℝ) - n) (m + n + 1 : ℝ) (m + 1 : ℝ) i *
            z ^ i := by
    exact mo301969_hypergeom_eq_sum_of_neg_nat
      (a := (m : ℝ) - n) (b := (m + n + 1 : ℝ)) (c := (m + 1 : ℝ))
      (N := n - m) ha1 z
  have h2 (z : ℝ) :
      ordinaryHypergeometric ((m : ℝ) - k + 1) (m + k + 2 : ℝ) (m + 2 : ℝ) z =
        ∑ j ∈ Finset.range (k - (m + 1) + 1),
          ordinaryHypergeometricCoefficient ((m : ℝ) - k + 1) (m + k + 2 : ℝ) (m + 2 : ℝ) j *
            z ^ j := by
    exact mo301969_hypergeom_eq_sum_of_neg_nat
      (a := (m : ℝ) - k + 1) (b := (m + k + 2 : ℝ)) (c := (m + 2 : ℝ))
      (N := k - (m + 1)) ha2 z
  calc
    (∫ z : ℝ in 0..1,
        ordinaryHypergeometric ((m : ℝ) - n) (m + n + 1 : ℝ) (m + 1 : ℝ) z *
          ordinaryHypergeometric ((m : ℝ) - k + 1) (m + k + 2 : ℝ) (m + 2 : ℝ) z)
        = ∫ z : ℝ in 0..1,
          ∑ i ∈ Finset.range (n - m + 1), ∑ j ∈ Finset.range (k - (m + 1) + 1),
            (ordinaryHypergeometricCoefficient ((m : ℝ) - n) (m + n + 1 : ℝ) (m + 1 : ℝ) i *
              ordinaryHypergeometricCoefficient ((m : ℝ) - k + 1) (m + k + 2 : ℝ) (m + 2 : ℝ) j) *
              z ^ (i + j) := by
          apply intervalIntegral.integral_congr
          intro z hz
          dsimp only
          rw [h1 z, h2 z, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [pow_add]
          ring
    _ = ∑ i ∈ Finset.range (n - m + 1), ∫ z : ℝ in 0..1,
          ∑ j ∈ Finset.range (k - (m + 1) + 1),
            (ordinaryHypergeometricCoefficient ((m : ℝ) - n) (m + n + 1 : ℝ) (m + 1 : ℝ) i *
              ordinaryHypergeometricCoefficient ((m : ℝ) - k + 1) (m + k + 2 : ℝ) (m + 2 : ℝ) j) *
              z ^ (i + j) := by
          refine intervalIntegral.integral_finsetSum ?_
          intro i hi
          exact (continuous_finsetSum (Finset.range (k - (m + 1) + 1)) fun j hj =>
            continuous_const.mul (continuous_pow (i + j))).intervalIntegrable 0 1
    _ = ∑ i ∈ Finset.range (n - m + 1), ∑ j ∈ Finset.range (k - (m + 1) + 1),
          ∫ z : ℝ in 0..1,
            (ordinaryHypergeometricCoefficient ((m : ℝ) - n) (m + n + 1 : ℝ) (m + 1 : ℝ) i *
              ordinaryHypergeometricCoefficient ((m : ℝ) - k + 1) (m + k + 2 : ℝ) (m + 2 : ℝ) j) *
              z ^ (i + j) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          refine intervalIntegral.integral_finsetSum ?_
          intro j hj
          exact (continuous_const.mul (continuous_pow (i + j))).intervalIntegrable 0 1
    _ = ∑ i ∈ Finset.range (n - m + 1), ∑ j ∈ Finset.range (k - (m + 1) + 1),
          ordinaryHypergeometricCoefficient ((m : ℝ) - n) (m + n + 1 : ℝ) (m + 1 : ℝ) i *
            ordinaryHypergeometricCoefficient ((m : ℝ) - k + 1) (m + k + 2 : ℝ) (m + 2 : ℝ) j /
            (i + j + 1 : ℝ) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          refine Finset.sum_congr rfl fun j hj => ?_
          simpa [Nat.cast_add, add_assoc] using mo301969_interval_const_pow
            (ordinaryHypergeometricCoefficient ((m : ℝ) - n) (m + n + 1 : ℝ) (m + 1 : ℝ) i *
              ordinaryHypergeometricCoefficient ((m : ℝ) - k + 1) (m + k + 2 : ℝ) (m + 2 : ℝ) j)
            (i + j)

