import OMAStatements.S_mo_419174

open OMA.S_mo_419174 MeasureTheory Set
open scoped BigOperators

private noncomputable def g (a : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  x ^ k * Real.exp (-(a / 2) * x ^ 2)

private theorem gi (a : ℝ) (ha : 0 < a) (k : ℕ) : Integrable (g a k) := by
  change Integrable (fun x : ℝ => x ^ k * Real.exp (-(a / 2) * x ^ 2))
  simpa only [g, Real.rpow_natCast] using
    (integrable_rpow_mul_exp_neg_mul_sq (b := a / 2) (s := (k : ℝ))
      (by positivity) (by exact lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg k)))

private theorem gc (a : ℝ) (ha : 0 < a) (k : ℕ) :
    (∫ x, g a k x) = centered a k := by
  have hp : (∫ x in Ioi 0, g a k x) =
      (a / 2) ^ (-((k : ℝ) + 1) / 2) * (1 / 2) *
        Real.Gamma (((k : ℝ) + 1) / 2) := by
    simpa only [g, Real.rpow_natCast, show (2 : ℝ) = (2 : ℕ) by norm_num]
      using (integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (k : ℝ)) (b := a / 2)
        (by norm_num) (by exact lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg k)) (by positivity))
  have hn : (∫ x in Iic 0, g a k x) = (-1 : ℝ)^k * (∫ x in Ioi 0, g a k x) := by
    calc
      _ = ∫ x in Ioi 0, g a k (-x) := by
        simpa only [neg_zero] using (integral_comp_neg_Ioi 0 (g a k)).symm
      _ = ∫ x in Ioi 0, (-1 : ℝ)^k * g a k x := by
        apply integral_congr_ae
        filter_upwards [] with x
        simp only [g, neg_sq]
        rw [show -x = (-1 : ℝ) * x by ring, mul_pow]
        ring
      _ = _ := integral_const_mul _ _
  calc
    _ = (∫ x in Iic 0, g a k x) + ∫ x in Ioi 0, g a k x := by
      rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        (gi a ha k).integrableOn (gi a ha k).integrableOn, Iic_union_Ioi, Measure.restrict_univ]
    _ = _ := by rw [hn, hp, centered]; ring

private noncomputable def m (a b : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-a * x ^ 2 / 2 + b * x) * (-x)^j

private theorem shift (a b : ℝ) (ha : 0 < a) (j : ℕ) (x : ℝ) :
    m a b j (x + b/a) =
      ∑ k ∈ Finset.range (j+1),
        (Real.exp (b^2/(2*a)) * (-1 : ℝ)^j * (b/a)^(j-k) * (j.choose k : ℝ)) *
          g a k x := by
  unfold m
  rw [show -a * (x + b / a) ^ 2 / 2 + b * (x + b / a) =
      b^2/(2*a) + (-(a/2) * x^2) by field_simp; ring]
  rw [Real.exp_add, show -(x+b/a) = (-1:ℝ) * (x+b/a) by ring, mul_pow, add_pow]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  unfold g
  ring

private theorem mi (a b : ℝ) (ha : 0 < a) (j : ℕ) : Integrable (m a b j) := by
  have h : Integrable (fun x : ℝ => m a b j (x+b/a)) := by
    simp_rw [shift a b ha j]
    exact integrable_finsetSum _ fun k _ => (gi a ha k).const_mul _
  exact ((measurePreserving_add_right (volume : Measure ℝ) (b/a)).integrable_comp_emb
    (MeasurableEquiv.addRight (b/a)).measurableEmbedding).mp h

private theorem mc (a b : ℝ) (ha : 0 < a) (j : ℕ) :
    (∫ x, m a b j x) = entry a b j := by
  rw [← integral_add_right_eq_self (m a b j) (b/a)]
  simp_rw [shift a b ha j]
  rw [integral_finsetSum _ (fun k _ => (gi a ha k).const_mul _)]
  simp_rw [integral_const_mul, gc a ha]
  rfl

private theorem detrow {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    M.det = ∑ σ : Equiv.Perm (Fin N),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M i (σ i) := by
  rw [← Matrix.det_transpose M, Matrix.det_apply']
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_419174.main := by
  classical
  intro N a b ha
  have he (x : Fin N → ℝ) :
      Real.exp (∑ i, (-a i * x i ^ 2 / 2 + b i * x i)) *
        (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x i - x j)) =
      ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i, m (a i) (b i) (σ i).val (x i) := by
    rw [Real.exp_sum, ← show (Matrix.vandermonde (fun i => -x i)).det =
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x i - x j) by
          rw [Matrix.det_vandermonde]
          congr 1
          ext i
          apply Finset.prod_congr rfl
          intro j hj
          ring, detrow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ hσ
    rw [← mul_assoc, mul_comm (∏ i, Real.exp _) _, mul_assoc, ← Finset.prod_mul_distrib]
    rfl
  simp_rw [he]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, integral_fintype_prod_volume_eq_prod, mc _ _ (ha _)]
    exact (detrow (fun i j => entry (a i) (b i) j.val)).symm
  · intro σ hσ
    apply Integrable.const_mul
    rw [volume_pi]
    exact Integrable.fintype_prod (fun i => mi (a i) (b i) (ha i) (σ i).val)
