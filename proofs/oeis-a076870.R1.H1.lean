import OMAReductions.R_oeis_a076870_R1

noncomputable section SphericalDesignProof

open MeasureTheory Metric Set Finset MvPolynomial
open scoped Pointwise
open OMA.S_oeis_a076870

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private def sphereHomeo (L : E4 ≃ₗᵢ[ℝ] E4) : S3 ≃ₜ S3 where
  toFun x := ⟨L x.1, by simp [L.norm_map, mem_sphere_zero_iff_norm.mp x.2]⟩
  invFun x := ⟨L.symm x.1, by simp [L.symm.norm_map, mem_sphere_zero_iff_norm.mp x.2]⟩
  left_inv x := Subtype.ext (L.symm_apply_apply x.1)
  right_inv x := Subtype.ext (L.apply_symm_apply x.1)
  continuous_toFun := (L.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (L.symm.continuous.comp continuous_subtype_val).subtype_mk _

private lemma sphereHomeo_measurePreserving (L : E4 ≃ₗᵢ[ℝ] E4) :
    MeasurePreserving (sphereHomeo L) (volume : Measure E4).toSphere (volume : Measure E4).toSphere := by
  refine ⟨(sphereHomeo L).continuous.measurable, ?_⟩
  ext s hs
  rw [(sphereHomeo L).measurableEmbedding.map_apply]
  have hs' : MeasurableSet ((sphereHomeo L) ⁻¹' s) := hs.preimage (sphereHomeo L).continuous.measurable
  rw [Measure.toSphere_apply' volume hs', Measure.toSphere_apply' volume hs]
  congr 1
  have hset : Ioo (0 : ℝ) 1 • (Subtype.val '' ((sphereHomeo L) ⁻¹' s)) =
      L ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext y
    simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨r, hr, _, ⟨x, hx_mem, rfl⟩, rfl⟩
      exact ⟨r, hr, L x.1, ⟨sphereHomeo L x, hx_mem, rfl⟩, (L.map_smul r x.1).symm⟩
    · rintro ⟨r, hr, _, ⟨w, hw_mem, rfl⟩, hwy⟩
      refine ⟨r, hr, L.symm w.1, ⟨(sphereHomeo L).symm w, ?_, rfl⟩, ?_⟩
      · simpa using hw_mem
      · calc
          r • L.symm w.1 = L.symm (r • w.1) := (L.symm.map_smul r w.1).symm
          _ = L.symm (L y) := by rw [hwy]
          _ = y := L.symm_apply_apply y
  have hme : MeasurableEmbedding (L : E4 → E4) := L.toHomeomorph.measurableEmbedding
  rw [hset, ← hme.map_apply, L.measurePreserving.map_eq]

private lemma sphere_average_comp (L : E4 ≃ₗᵢ[ℝ] E4) (g : S3 → ℝ) :
    ⨍ x : S3, g (sphereHomeo L x) ∂(volume : Measure E4).toSphere =
      ⨍ x : S3, g x ∂(volume : Measure E4).toSphere := by
  rw [average_eq, average_eq]
  congr 1
  exact (sphereHomeo_measurePreserving L).integral_comp (sphereHomeo L).measurableEmbedding g

private def flipCoord (i₀ : Fin 4) : E4 ≃ₗᵢ[ℝ] E4 where
  toFun x := WithLp.toLp 2 (fun j => if j = i₀ then -x j else x j)
  map_add' x y := by
    ext j
    simp only [PiLp.add_apply]
    split_ifs <;> ring
  map_smul' c x := by
    ext j
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring
  invFun x := WithLp.toLp 2 (fun j => if j = i₀ then -x j else x j)
  left_inv x := by
    ext j
    change (if j = i₀ then -(if j = i₀ then -x j else x j) else (if j = i₀ then -x j else x j)) = x j
    split_ifs <;> ring
  right_inv x := by
    ext j
    change (if j = i₀ then -(if j = i₀ then -x j else x j) else (if j = i₀ then -x j else x j)) = x j
    split_ifs <;> ring
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    change ‖(if j = i₀ then -x j else x j)‖ ^ 2 = ‖x j‖ ^ 2
    split_ifs <;> simp

private def permCoord (σ : Equiv.Perm (Fin 4)) : E4 ≃ₗᵢ[ℝ] E4 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ

private lemma sphere_neZero : NeZero ((volume : Measure E4).toSphere) :=
  ⟨Measure.toSphere_ne_zero volume⟩

private lemma sphere_compactSpace : CompactSpace S3 :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E4) 1)

private lemma cont_integrable_sphere {g : S3 → ℝ} (hg : Continuous g) :
    Integrable g (volume : Measure E4).toSphere := by
  have := sphere_compactSpace
  exact hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

private lemma cont_coord (i : Fin 4) : Continuous (fun x : S3 => (x : E4) i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).comp continuous_subtype_val

private lemma sphere_avg_const (c : ℝ) :
    ⨍ _ : S3, c ∂(volume : Measure E4).toSphere = c := by
  have := sphere_neZero
  exact average_const _ c

private lemma sphere_avg_coord (i : Fin 4) :
    ⨍ x : S3, (x : E4) i ∂(volume : Measure E4).toSphere = 0 := by
  have h := sphere_average_comp (flipCoord i) (fun x : S3 => (x : E4) i)
  have hflip : (fun x : S3 => ((sphereHomeo (flipCoord i) x : S3) : E4) i) =
      fun x : S3 => -((x : E4) i) := by
    ext x
    simp [sphereHomeo, flipCoord]
  rw [hflip, average_neg] at h
  linarith

private lemma sphere_avg_mul_ne {i j : Fin 4} (hij : i ≠ j) :
    ⨍ x : S3, (x : E4) i * (x : E4) j ∂(volume : Measure E4).toSphere = 0 := by
  have h := sphere_average_comp (flipCoord i) (fun x : S3 => (x : E4) i * (x : E4) j)
  have hflip : (fun x : S3 => ((sphereHomeo (flipCoord i) x : S3) : E4) i *
      ((sphereHomeo (flipCoord i) x : S3) : E4) j) =
      fun x : S3 => -((x : E4) i * (x : E4) j) := by
    ext x
    simp [sphereHomeo, flipCoord, hij.symm]
  rw [hflip, average_neg] at h
  linarith

private lemma sphere_avg_sq_eq (i : Fin 4) :
    ⨍ x : S3, ((x : E4) i) ^ 2 ∂(volume : Measure E4).toSphere =
      ⨍ x : S3, ((x : E4) 0) ^ 2 ∂(volume : Measure E4).toSphere := by
  have h := sphere_average_comp (permCoord (Equiv.swap 0 i)) (fun x : S3 => ((x : E4) i) ^ 2)
  rw [← h]
  congr 1
  ext x
  simp [sphereHomeo, permCoord, LinearIsometryEquiv.piLpCongrLeft_apply]

private lemma sphere_sum_sq (x : E4) (hx : ‖x‖ = 1) : ∑ i : Fin 4, (x i) ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq x
  rw [hx, one_pow] at h
  exact h.symm

private lemma sphere_avg_sq (i : Fin 4) :
    ⨍ x : S3, ((x : E4) i) ^ 2 ∂(volume : Measure E4).toSphere = 1 / 4 := by
  rw [sphere_avg_sq_eq i]
  have h1 : ⨍ x : S3, (∑ j : Fin 4, ((x : E4) j) ^ 2) ∂(volume : Measure E4).toSphere = 1 := by
    have hcongr : (fun x : S3 => ∑ j : Fin 4, ((x : E4) j) ^ 2) = fun _ : S3 => (1 : ℝ) := by
      ext x
      exact sphere_sum_sq x.1 (mem_sphere_zero_iff_norm.mp x.2)
    rw [hcongr]
    exact sphere_avg_const 1
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin 4)),
      Integrable (fun x : S3 => ((x : E4) j) ^ 2) (volume : Measure E4).toSphere :=
    fun j _ => cont_integrable_sphere ((cont_coord j).pow 2)
  have hsum : ⨍ x : S3, (∑ j : Fin 4, ((x : E4) j) ^ 2) ∂(volume : Measure E4).toSphere =
      ∑ j : Fin 4, ⨍ x : S3, ((x : E4) j) ^ 2 ∂(volume : Measure E4).toSphere := by
    rw [average_eq, integral_finsetSum Finset.univ hint, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [average_eq, smul_eq_mul]
  rw [hsum] at h1
  have hall : ∑ j : Fin 4, ⨍ x : S3, ((x : E4) j) ^ 2 ∂(volume : Measure E4).toSphere =
      4 * ⨍ x : S3, ((x : E4) 0) ^ 2 ∂(volume : Measure E4).toSphere := by
    rw [Fin.sum_univ_four, sphere_avg_sq_eq 1, sphere_avg_sq_eq 2, sphere_avg_sq_eq 3]
    ring
  linarith

private lemma monomial_deg_one_cases {m : Fin 4 →₀ ℕ} (hm : m 0 + m 1 + m 2 + m 3 ≤ 1) :
    (m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 0 ∧ m 3 = 0) ∨
    (∃ i : Fin 4, ∀ x : E4, ∏ j : Fin 4, x j ^ m j = x i) := by
  have h0 : m 0 = 0 ∨ m 0 = 1 := by omega
  rcases h0 with h0 | h0
  · have h1 : m 1 = 0 ∨ m 1 = 1 := by omega
    rcases h1 with h1 | h1
    · have h2 : m 2 = 0 ∨ m 2 = 1 := by omega
      rcases h2 with h2 | h2
      · have h3 : m 3 = 0 ∨ m 3 = 1 := by omega
        rcases h3 with h3 | h3
        · exact Or.inl ⟨h0, h1, h2, h3⟩
        · exact Or.inr ⟨3, fun x => by simp [Fin.prod_univ_four, h0, h1, h2, h3]⟩
      · have h3 : m 3 = 0 := by omega
        exact Or.inr ⟨2, fun x => by simp [Fin.prod_univ_four, h0, h1, h2, h3]⟩
    · have h23 : m 2 = 0 ∧ m 3 = 0 := by omega
      exact Or.inr ⟨1, fun x => by simp [Fin.prod_univ_four, h0, h1, h23.1, h23.2]⟩
  · have h123 : m 1 = 0 ∧ m 2 = 0 ∧ m 3 = 0 := by omega
    exact Or.inr ⟨0, fun x => by simp [Fin.prod_univ_four, h0, h123.1, h123.2.1, h123.2.2]⟩

private lemma monomial_deg_two_cases {m : Fin 4 →₀ ℕ} (hm : m 0 + m 1 + m 2 + m 3 ≤ 2) :
    (m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 0 ∧ m 3 = 0) ∨
    (∃ i : Fin 4, ∀ x : E4, ∏ j : Fin 4, x j ^ m j = x i) ∨
    (∃ i : Fin 4, ∀ x : E4, ∏ j : Fin 4, x j ^ m j = (x i) ^ 2) ∨
    (∃ i j : Fin 4, i ≠ j ∧ ∀ x : E4, ∏ k : Fin 4, x k ^ m k = x i * x j) := by
  by_cases hm1 : m 0 + m 1 + m 2 + m 3 ≤ 1
  · rcases monomial_deg_one_cases hm1 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · have hsum2 : m 0 + m 1 + m 2 + m 3 = 2 := by omega
    have h0 : m 0 = 0 ∨ m 0 = 1 ∨ m 0 = 2 := by omega
    rcases h0 with h0 | h0 | h0
    · have h1 : m 1 = 0 ∨ m 1 = 1 ∨ m 1 = 2 := by omega
      rcases h1 with h1 | h1 | h1
      · have h2 : m 2 = 0 ∨ m 2 = 1 ∨ m 2 = 2 := by omega
        rcases h2 with h2 | h2 | h2
        · have h3 : m 3 = 2 := by omega
          exact Or.inr (Or.inr (Or.inl ⟨3, fun x => by simp [Fin.prod_univ_four, h0, h1, h2, h3]⟩))
        · have h3 : m 3 = 1 := by omega
          exact Or.inr (Or.inr (Or.inr ⟨2, 3, by decide, fun x => by simp [Fin.prod_univ_four, h0, h1, h2, h3]⟩))
        · have h3 : m 3 = 0 := by omega
          exact Or.inr (Or.inr (Or.inl ⟨2, fun x => by simp [Fin.prod_univ_four, h0, h1, h2, h3]⟩))
      · have h2 : m 2 = 0 ∨ m 2 = 1 := by omega
        rcases h2 with h2 | h2
        · have h3 : m 3 = 1 := by omega
          exact Or.inr (Or.inr (Or.inr ⟨1, 3, by decide, fun x => by simp [Fin.prod_univ_four, h0, h1, h2, h3]⟩))
        · have h3 : m 3 = 0 := by omega
          exact Or.inr (Or.inr (Or.inr ⟨1, 2, by decide, fun x => by simp [Fin.prod_univ_four, h0, h1, h2, h3]⟩))
      · have h23 : m 2 = 0 ∧ m 3 = 0 := by omega
        exact Or.inr (Or.inr (Or.inl ⟨1, fun x => by simp [Fin.prod_univ_four, h0, h1, h23.1, h23.2]⟩))
    · have h1 : m 1 = 0 ∨ m 1 = 1 := by omega
      rcases h1 with h1 | h1
      · have h2 : m 2 = 0 ∨ m 2 = 1 := by omega
        rcases h2 with h2 | h2
        · have h3 : m 3 = 1 := by omega
          exact Or.inr (Or.inr (Or.inr ⟨0, 3, by decide, fun x => by simp [Fin.prod_univ_four, h0, h1, h2, h3]⟩))
        · have h3 : m 3 = 0 := by omega
          exact Or.inr (Or.inr (Or.inr ⟨0, 2, by decide, fun x => by simp [Fin.prod_univ_four, h0, h1, h2, h3]⟩))
      · have h23 : m 2 = 0 ∧ m 3 = 0 := by omega
        exact Or.inr (Or.inr (Or.inr ⟨0, 1, by decide, fun x => by simp [Fin.prod_univ_four, h0, h1, h23.1, h23.2]⟩))
    · have h123 : m 1 = 0 ∧ m 2 = 0 ∧ m 3 = 0 := by omega
      exact Or.inr (Or.inr (Or.inl ⟨0, fun x => by simp [Fin.prod_univ_four, h0, h123.1, h123.2.1, h123.2.2]⟩))

private lemma ev_eq_sum (f : MvPolynomial (Fin 4) ℝ) (x : E4) :
    ev f x = ∑ m ∈ f.support, coeff m f * (∏ i : Fin 4, x i ^ m i) := by
  unfold ev
  conv_lhs => rw [as_sum f]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero (x i))]

private lemma mem_support_deg_le {f : MvPolynomial (Fin 4) ℝ} {t : ℕ} (hf : f.totalDegree ≤ t)
    {m : Fin 4 →₀ ℕ} (hm : m ∈ f.support) : m 0 + m 1 + m 2 + m 3 ≤ t := by
  have h1 : m.sum (fun _ e => e) ≤ f.totalDegree := by
    rw [totalDegree]
    exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ e => e) hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four] at h1
  exact h1.trans hf

private lemma sphere_avg_ev_eq_sum (f : MvPolynomial (Fin 4) ℝ) :
    ⨍ x : S3, ev f (x : E4) ∂(volume : Measure E4).toSphere =
      ∑ m ∈ f.support, coeff m f *
        (⨍ x : S3, (∏ i : Fin 4, (x : E4) i ^ m i) ∂(volume : Measure E4).toSphere) := by
  have hfun : (fun x : S3 => ev f (x : E4)) =
      fun x : S3 => ∑ m ∈ f.support, coeff m f * (∏ i : Fin 4, (x : E4) i ^ m i) := by
    ext x
    exact ev_eq_sum f x.1
  rw [hfun, average_eq]
  have hint : ∀ m ∈ f.support,
      Integrable (fun x : S3 => coeff m f * (∏ i : Fin 4, (x : E4) i ^ m i))
        (volume : Measure E4).toSphere := by
    intro m _
    apply cont_integrable_sphere
    exact continuous_const.mul (continuous_finsetProd Finset.univ fun i _ => (cont_coord i).pow (m i))
  rw [integral_finsetSum f.support hint, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_const_mul, average_eq, smul_eq_mul]
  ring

private lemma finset_avg_ev_eq_sum (X : Finset E4) (f : MvPolynomial (Fin 4) ℝ) :
    (∑ x ∈ X, ev f x) / (X.card : ℝ) =
      ∑ m ∈ f.support, coeff m f * ((∑ x ∈ X, ∏ i : Fin 4, x i ^ m i) / (X.card : ℝ)) := by
  have h1 : ∑ x ∈ X, ev f x = ∑ x ∈ X, ∑ m ∈ f.support, coeff m f * (∏ i : Fin 4, x i ^ m i) :=
    Finset.sum_congr rfl fun x _ => ev_eq_sum f x
  rw [h1, Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.mul_sum, mul_div_assoc]

private lemma mkVec_norm (a₀ a₁ a₂ a₃ : ℝ)
    (h : a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 = 1) :
    ‖(WithLp.toLp 2 ![a₀, a₁, a₂, a₃] : E4)‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin 4, ‖(WithLp.toLp 2 ![a₀, a₁, a₂, a₃] : E4) i‖ ^ 2 = 1 := by
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.norm_eq_abs, sq_abs]
    exact h
  rw [hsum, Real.sqrt_one]

private def mkVec (a₀ a₁ a₂ a₃ : ℝ) : E4 := WithLp.toLp 2 ![a₀, a₁, a₂, a₃]

@[simp] private lemma mkVec_0 (a₀ a₁ a₂ a₃ : ℝ) : mkVec a₀ a₁ a₂ a₃ 0 = a₀ := rfl
@[simp] private lemma mkVec_1 (a₀ a₁ a₂ a₃ : ℝ) : mkVec a₀ a₁ a₂ a₃ 1 = a₁ := rfl
@[simp] private lemma mkVec_2 (a₀ a₁ a₂ a₃ : ℝ) : mkVec a₀ a₁ a₂ a₃ 2 = a₂ := rfl
@[simp] private lemma mkVec_3 (a₀ a₁ a₂ a₃ : ℝ) : mkVec a₀ a₁ a₂ a₃ 3 = a₃ := rfl

private lemma isDesign_zero {X : Finset E4} (hnorm : ∀ x ∈ X, ‖x‖ = 1) (hcard : X.Nonempty) :
    IsSphericalDesign 0 X := by
  refine ⟨hnorm, fun f hf => ?_⟩
  rw [finset_avg_ev_eq_sum, sphere_avg_ev_eq_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  congr 1
  have hdeg := mem_support_deg_le hf hm
  have hm0 : m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 0 ∧ m 3 = 0 := by omega
  have hprod : ∀ x : E4, ∏ i : Fin 4, x i ^ m i = 1 := fun x => by
    simp [Fin.prod_univ_four, hm0.1, hm0.2.1, hm0.2.2.1, hm0.2.2.2]
  simp only [hprod, sphere_avg_const, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact div_self (Nat.cast_ne_zero.mpr hcard.card_pos.ne')

private lemma isDesign_one {X : Finset E4} (hnorm : ∀ x ∈ X, ‖x‖ = 1) (hcard : X.Nonempty)
    (h1 : ∀ i : Fin 4, ∑ x ∈ X, x i = 0) :
    IsSphericalDesign 1 X := by
  refine ⟨hnorm, fun f hf => ?_⟩
  rw [finset_avg_ev_eq_sum, sphere_avg_ev_eq_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  congr 1
  rcases monomial_deg_one_cases (mem_support_deg_le hf hm) with hm0 | ⟨i, hi⟩
  · have hprod : ∀ x : E4, ∏ i : Fin 4, x i ^ m i = 1 := fun x => by
      simp [Fin.prod_univ_four, hm0.1, hm0.2.1, hm0.2.2.1, hm0.2.2.2]
    simp only [hprod, sphere_avg_const, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact div_self (Nat.cast_ne_zero.mpr hcard.card_pos.ne')
  · simp only [hi, h1 i, zero_div, sphere_avg_coord]

private lemma isDesign_two {X : Finset E4} (hnorm : ∀ x ∈ X, ‖x‖ = 1) (hcard : X.Nonempty)
    (h1 : ∀ i : Fin 4, ∑ x ∈ X, x i = 0)
    (hsq : ∀ i : Fin 4, (∑ x ∈ X, (x i) ^ 2) / (X.card : ℝ) = 1 / 4)
    (hmul : ∀ i j : Fin 4, i ≠ j → ∑ x ∈ X, x i * x j = 0) :
    IsSphericalDesign 2 X := by
  refine ⟨hnorm, fun f hf => ?_⟩
  rw [finset_avg_ev_eq_sum, sphere_avg_ev_eq_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  congr 1
  rcases monomial_deg_two_cases (mem_support_deg_le hf hm) with hm0 | ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, j, hij, hij_eq⟩
  · have hprod : ∀ x : E4, ∏ i : Fin 4, x i ^ m i = 1 := fun x => by
      simp [Fin.prod_univ_four, hm0.1, hm0.2.1, hm0.2.2.1, hm0.2.2.2]
    simp only [hprod, sphere_avg_const, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact div_self (Nat.cast_ne_zero.mpr hcard.card_pos.ne')
  · simp only [hi, h1 i, zero_div, sphere_avg_coord]
  · simp only [hi, hsq i, sphere_avg_sq]
  · simp only [hij_eq, hmul i j hij, zero_div, sphere_avg_mul_ne hij]

private lemma design_card_pos {t : ℕ} {X : Finset E4} (hX : IsSphericalDesign t X) :
    1 ≤ X.card := by
  by_contra h
  have hemp : X = ∅ := Finset.card_eq_zero.mp (by omega)
  have h1 := hX.2 1 (by simp)
  subst hemp
  simp [ev, sphere_avg_const] at h1

private lemma design_sum_coord_zero {t : ℕ} (ht : 1 ≤ t) {X : Finset E4}
    (hX : IsSphericalDesign t X) (i : Fin 4) :
    ∑ x ∈ X, x i = 0 := by
  have hpos : (X.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := design_card_pos hX; omega)
  have hf : (MvPolynomial.X i : MvPolynomial (Fin 4) ℝ).totalDegree ≤ t := by
    rw [totalDegree_X]
    exact ht
  have heq := hX.2 (MvPolynomial.X i) hf
  have hev : ∀ x : E4, ev (MvPolynomial.X i) x = x i := fun x => by simp [ev]
  simp only [hev, sphere_avg_coord] at heq
  exact (div_eq_zero_iff.mp heq).resolve_right hpos

private lemma design_one_card_ge_two {X : Finset E4} (hX : IsSphericalDesign 1 X) :
    2 ≤ X.card := by
  have hge1 := design_card_pos hX
  by_contra hlt
  have hcard1 : X.card = 1 := by omega
  rcases Finset.card_eq_one.mp hcard1 with ⟨p, rfl⟩
  have hp_zero : ∀ i : Fin 4, p i = 0 := by
    intro i
    simpa using design_sum_coord_zero (le_refl 1) hX i
  have hp_norm := sphere_sum_sq p (hX.1 p (Finset.mem_singleton_self p))
  simp [hp_zero] at hp_norm

private lemma design_two_card_ge_five {X : Finset E4} (hX : IsSphericalDesign 2 X) :
    5 ≤ X.card := by
  have hge1 := design_card_pos hX
  by_contra hlt
  have hle4 : X.card ≤ 4 := by omega
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
  set S := X.erase x₀
  have hScard : S.card ≤ 3 := by
    rw [Finset.card_erase_of_mem hx₀]
    omega
  let T : (Fin 4 → ℝ) →ₗ[ℝ] (↥S → ℝ) :=
    { toFun := fun w y => ∑ i : Fin 4, w i * (y : E4) i
      map_add' := fun w₁ w₂ => by ext y; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c w => by ext y; simp [mul_assoc, Finset.mul_sum] }
  have hdimV : Module.finrank ℝ (Fin 4 → ℝ) = 4 := by simp
  have hdimW : Module.finrank ℝ (↥S → ℝ) = S.card := by simp
  have hrange : Module.finrank ℝ (LinearMap.range T) ≤ Module.finrank ℝ (↥S → ℝ) :=
    Submodule.finrank_le _
  have hrk := LinearMap.finrank_range_add_finrank_ker T
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker T) := by omega
  have hker_ne : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hw_S : ∀ y ∈ S, ∑ i : Fin 4, w i * y i = 0 := by
    intro y hy
    exact congr_fun (LinearMap.mem_ker.mp hw_ker) ⟨y, hy⟩
  have hw_X : ∀ x ∈ X, ∑ i : Fin 4, w i * x i = 0 := by
    intro x hx
    by_cases hxx₀ : x = x₀
    · subst hxx₀
      have hsumX : ∀ i : Fin 4, x i + ∑ y ∈ S, y i = 0 := by
        intro i
        rw [Finset.add_sum_erase X (fun z => z i) hx]
        exact design_sum_coord_zero (by decide) hX i
      have hx_eq : ∀ i : Fin 4, x i = -∑ y ∈ S, y i := fun i => eq_neg_of_add_eq_zero_left (hsumX i)
      calc
        ∑ i : Fin 4, w i * x i = ∑ i : Fin 4, -(w i * ∑ y ∈ S, y i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hx_eq i, mul_neg]
        _ = -∑ i : Fin 4, ∑ y ∈ S, w i * y i := by
          rw [Finset.sum_neg_distrib]
          congr 1
          exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        _ = -∑ y ∈ S, ∑ i : Fin 4, w i * y i := by rw [Finset.sum_comm]
        _ = 0 := by rw [Finset.sum_eq_zero hw_S, neg_zero]
    · exact hw_S x (Finset.mem_erase.mpr ⟨hxx₀, hx⟩)
  let Lpoly : MvPolynomial (Fin 4) ℝ := ∑ i : Fin 4, C (w i) * MvPolynomial.X i
  let P : MvPolynomial (Fin 4) ℝ := Lpoly * Lpoly
  have hLdeg : Lpoly.totalDegree ≤ 1 := by
    refine (totalDegree_finsetSum Finset.univ _).trans ?_
    rw [Finset.sup_le_iff]
    intro i _
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  have hPdeg : P.totalDegree ≤ 2 :=
    (totalDegree_mul Lpoly Lpoly).trans (add_le_add hLdeg hLdeg)
  have hevP : ∀ x : E4, ev P x = (∑ i : Fin 4, w i * x i) ^ 2 := by
    intro x
    simp [ev, P, Lpoly, map_sum, sq]
  have hP_eq := hX.2 P hPdeg
  have hlhs : (∑ x ∈ X, ev P x) / (X.card : ℝ) = 0 := by
    have h0 : ∑ x ∈ X, ev P x = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [hevP x, hw_X x hx, zero_pow (by decide)]
    rw [h0, zero_div]
  have hrhs : ⨍ x : S3, ev P (x : E4) ∂(volume : Measure E4).toSphere =
      (1 / 4) * ∑ i : Fin 4, (w i) ^ 2 := by
    have hexp : (fun x : S3 => ev P (x : E4)) =
        fun x : S3 => ∑ i : Fin 4, ∑ j : Fin 4, (w i * w j) * ((x : E4) i * (x : E4) j) := by
      ext x
      rw [hevP x.1, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hexp, average_eq]
    have hint1 : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
        Integrable (fun x : S3 => ∑ j : Fin 4, (w i * w j) * ((x : E4) i * (x : E4) j))
          (volume : Measure E4).toSphere := by
      intro i _
      apply cont_integrable_sphere
      exact continuous_finsetSum Finset.univ fun j _ => continuous_const.mul ((cont_coord i).mul (cont_coord j))
    rw [integral_finsetSum Finset.univ hint1, smul_eq_mul, Finset.mul_sum]
    have hrow : ∀ i : Fin 4,
        ((volume : Measure E4).toSphere.real Set.univ)⁻¹ *
            ∫ x : S3, (∑ j : Fin 4, (w i * w j) * ((x : E4) i * (x : E4) j)) ∂(volume : Measure E4).toSphere =
          (1 / 4) * (w i) ^ 2 := by
      intro i
      have hint2 : ∀ j ∈ (Finset.univ : Finset (Fin 4)),
          Integrable (fun x : S3 => (w i * w j) * ((x : E4) i * (x : E4) j))
            (volume : Measure E4).toSphere := by
        intro j _
        exact cont_integrable_sphere (continuous_const.mul ((cont_coord i).mul (cont_coord j)))
      rw [integral_finsetSum Finset.univ hint2, Finset.mul_sum]
      have hterm : ∀ j : Fin 4,
          ((volume : Measure E4).toSphere.real Set.univ)⁻¹ *
              ∫ x : S3, (w i * w j) * ((x : E4) i * (x : E4) j) ∂(volume : Measure E4).toSphere =
            if j = i then (1 / 4) * (w i) ^ 2 else 0 := by
        intro j
        rw [integral_const_mul, ← mul_assoc, mul_comm ((volume : Measure E4).toSphere.real Set.univ)⁻¹, mul_assoc]
        have havg : ((volume : Measure E4).toSphere.real Set.univ)⁻¹ *
            ∫ x : S3, (x : E4) i * (x : E4) j ∂(volume : Measure E4).toSphere =
            ⨍ x : S3, (x : E4) i * (x : E4) j ∂(volume : Measure E4).toSphere := by
          rw [average_eq, smul_eq_mul]
        rw [havg]
        by_cases hij : j = i
        · subst hij
          have hsq_eq : (fun x : S3 => (x : E4) j * (x : E4) j) = fun x : S3 => ((x : E4) j) ^ 2 := by
            ext x
            ring
          rw [if_pos rfl, hsq_eq, sphere_avg_sq]
          ring
        · rw [if_neg hij, sphere_avg_mul_ne (Ne.symm hij), mul_zero]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [hrow, ← Finset.mul_sum]
  rw [hlhs, hrhs] at hP_eq
  have hw_ex : ∃ i₀ : Fin 4, w i₀ ≠ 0 := Function.ne_iff.mp hw_ne
  obtain ⟨i₀, hi₀⟩ := hw_ex
  have hpos_i₀ : 0 < (w i₀) ^ 2 := sq_pos_of_ne_zero hi₀
  have hle_sum : (w i₀) ^ 2 ≤ ∑ i : Fin 4, (w i) ^ 2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg (w i)) (Finset.mem_univ i₀)
  linarith

private lemma a_zero_eq : a 0 = 1 := by
  unfold a
  let X₀ : Finset E4 := {mkVec 1 0 0 0}
  have hX₀ : X₀.card = 1 ∧ IsSphericalDesign 0 X₀ := by
    refine ⟨Finset.card_singleton _, isDesign_zero ?_ (Finset.singleton_nonempty _)⟩
    intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact mkVec_norm 1 0 0 0 (by norm_num)
  refine le_antisymm (Nat.sInf_le ⟨X₀, hX₀⟩) ?_
  obtain ⟨X, hcard, hdes⟩ := Nat.sInf_mem (⟨1, X₀, hX₀⟩ : {m : ℕ | ∃ X : Finset E4, X.card = m ∧ IsSphericalDesign 0 X}.Nonempty)
  rw [← hcard]
  exact design_card_pos hdes

private lemma a_one_eq : a 1 = 2 := by
  unfold a
  let u₀ := mkVec 1 0 0 0
  let u₁ := mkVec (-1) 0 0 0
  have hne : u₀ ≠ u₁ := by
    intro h
    have h0 := congr_arg (fun v : E4 => v 0) h
    norm_num [u₀, u₁] at h0
  let X₁ : Finset E4 := {u₀, u₁}
  have hX₁ : X₁.card = 2 ∧ IsSphericalDesign 1 X₁ := by
    refine ⟨Finset.card_pair hne, isDesign_one ?_ ⟨u₀, by simp [X₁]⟩ ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact mkVec_norm 1 0 0 0 (by norm_num)
      · rw [Finset.mem_singleton.mp hx1]
        exact mkVec_norm (-1) 0 0 0 (by norm_num)
    · intro i
      rw [Finset.sum_pair hne]
      fin_cases i <;> simp [u₀, u₁]
  refine le_antisymm (Nat.sInf_le ⟨X₁, hX₁⟩) ?_
  obtain ⟨X, hcard, hdes⟩ := Nat.sInf_mem (⟨2, X₁, hX₁⟩ : {m : ℕ | ∃ X : Finset E4, X.card = m ∧ IsSphericalDesign 1 X}.Nonempty)
  rw [← hcard]
  exact design_one_card_ge_two hdes

private lemma a_two_eq : a 2 = 5 := by
  unfold a
  let s : ℝ := Real.sqrt 5 / 4
  let q : ℝ := -1 / 4
  have hs_pos : 0 < s := by
    dsimp [s]
    positivity
  have hs2 : s ^ 2 = 5 / 16 := by
    dsimp [s]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  let v₀ := mkVec s s s q
  let v₁ := mkVec s (-s) (-s) q
  let v₂ := mkVec (-s) s (-s) q
  let v₃ := mkVec (-s) (-s) s q
  let v₄ := mkVec 0 0 0 1
  have hv01 : v₀ ≠ v₁ := fun h => by have := congr_arg (fun v : E4 => v 1) h; simp [v₀, v₁] at this; linarith
  have hv02 : v₀ ≠ v₂ := fun h => by have := congr_arg (fun v : E4 => v 0) h; simp [v₀, v₂] at this; linarith
  have hv03 : v₀ ≠ v₃ := fun h => by have := congr_arg (fun v : E4 => v 0) h; simp [v₀, v₃] at this; linarith
  have hv04 : v₀ ≠ v₄ := fun h => by have := congr_arg (fun v : E4 => v 3) h; norm_num [v₀, v₄, q] at this
  have hv12 : v₁ ≠ v₂ := fun h => by have := congr_arg (fun v : E4 => v 0) h; simp [v₁, v₂] at this; linarith
  have hv13 : v₁ ≠ v₃ := fun h => by have := congr_arg (fun v : E4 => v 0) h; simp [v₁, v₃] at this; linarith
  have hv14 : v₁ ≠ v₄ := fun h => by have := congr_arg (fun v : E4 => v 3) h; norm_num [v₁, v₄, q] at this
  have hv23 : v₂ ≠ v₃ := fun h => by have := congr_arg (fun v : E4 => v 1) h; simp [v₂, v₃] at this; linarith
  have hv24 : v₂ ≠ v₄ := fun h => by have := congr_arg (fun v : E4 => v 3) h; norm_num [v₂, v₄, q] at this
  have hv34 : v₃ ≠ v₄ := fun h => by have := congr_arg (fun v : E4 => v 3) h; norm_num [v₃, v₄, q] at this
  let X₂ : Finset E4 := {v₀, v₁, v₂, v₃, v₄}
  have hm0 : v₀ ∉ ({v₁, v₂, v₃, v₄} : Finset E4) := by simp [hv01, hv02, hv03, hv04]
  have hm1 : v₁ ∉ ({v₂, v₃, v₄} : Finset E4) := by simp [hv12, hv13, hv14]
  have hm2 : v₂ ∉ ({v₃, v₄} : Finset E4) := by simp [hv23, hv24]
  have hm3 : v₃ ∉ ({v₄} : Finset E4) := by simp [hv34]
  have hcard5 : X₂.card = 5 := by
    simp [X₂, hm0, hm1, hm2, hm3]
  have hsum5 : ∀ g : E4 → ℝ, ∑ x ∈ X₂, g x = g v₀ + g v₁ + g v₂ + g v₃ + g v₄ := by
    intro g
    simp only [X₂, Finset.sum_insert hm0, Finset.sum_insert hm1, Finset.sum_insert hm2,
      Finset.sum_insert hm3, Finset.sum_singleton]
    ring
  have hX₂ : X₂.card = 5 ∧ IsSphericalDesign 2 X₂ := by
    refine ⟨hcard5, isDesign_two ?_ ⟨v₀, by simp [X₂]⟩ ?_ ?_ ?_⟩
    · intro x hx
      simp only [X₂, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact mkVec_norm s s s q (by dsimp [q]; linear_combination 3 * hs2)
      · exact mkVec_norm s (-s) (-s) q (by dsimp [q]; linear_combination 3 * hs2)
      · exact mkVec_norm (-s) s (-s) q (by dsimp [q]; linear_combination 3 * hs2)
      · exact mkVec_norm (-s) (-s) s q (by dsimp [q]; linear_combination 3 * hs2)
      · exact mkVec_norm 0 0 0 1 (by norm_num)
    · intro i
      rw [hsum5]
      fin_cases i
      · simp [v₀, v₁, v₂, v₃, v₄]
      · simp [v₀, v₁, v₂, v₃, v₄]
      · simp [v₀, v₁, v₂, v₃, v₄]
      · norm_num [v₀, v₁, v₂, v₃, v₄, mkVec, q]
    · intro i
      rw [hsum5, hcard5]
      fin_cases i <;> simp [v₀, v₁, v₂, v₃, v₄, q]
      · linear_combination (4 / 5) * hs2
      · linear_combination (4 / 5) * hs2
      · linear_combination (4 / 5) * hs2
      · norm_num
    · intro i j hij
      rw [hsum5]
      fin_cases i <;> fin_cases j <;>
        first | contradiction | simp [v₀, v₁, v₂, v₃, v₄, q]
  refine le_antisymm (Nat.sInf_le ⟨X₂, hX₂⟩) ?_
  obtain ⟨X, hcard, hdes⟩ := Nat.sInf_mem (⟨5, X₂, hX₂⟩ : {m : ℕ | ∃ X : Finset E4, X.card = m ∧ IsSphericalDesign 2 X}.Nonempty)
  rw [← hcard]
  exact design_two_card_ge_five hdes

end SphericalDesignProof

theorem OMA.solution : OMA.R_oeis_a076870_R1.H1 :=
  ⟨a_zero_eq, a_one_eq, a_two_eq⟩
