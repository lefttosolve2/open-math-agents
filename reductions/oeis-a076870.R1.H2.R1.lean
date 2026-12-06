import OMAReductions.R_oeis_a076870_R1

/-!
# Reduction oeis-a076870.R1.H2.R1 of step oeis-a076870.R1.H2

The step asks for `a 3 = 8 ∧ a 4 = 20 ∧ a 5 = 24`. This reduction proves the first value outright and
leaves the two conjectural ones as hypotheses.

`a 3 = 8`: the smallest spherical 3-design in four dimensions has 8 points.
* Upper bound: the cross polytope `±e_i` is a 3-design. A monomial with an odd exponent averages to 0
  over the eight points and over the sphere (flip that coordinate; `volume.toSphere` is invariant under
  linear isometries). Of degree at most 3 the remaining monomials are `1` and `x_i ^ 2`, with averages
  `1` and `1/4` on both sides.
* Lower bound (Delsarte, Goethals and Seidel for t = 3): for `x` in a 3-design `X` with `N` points, the
  design identity for `y ↦ (1 + ⟪x, y⟫) ⟪x, y⟫ ^ 2` (degree 3, sphere average 1/4) gives row sums `N / 4`.
  Every term is nonnegative as `⟪x, y⟫ ≥ -1`, and the diagonal term is 2, so `N ^ 2 / 4 ≥ 2 N`, i.e.
  `N ≥ 8`. The empty set is not a design.
-/

namespace OMA.R_oeis_a076870_R1_H2_R1

open MeasureTheory
open scoped Pointwise
open OMA.S_oeis_a076870

/-- The minimal spherical 4-design in four dimensions has 20 points. -/
def H1 : Prop := a 4 = 20

/-- The minimal spherical 5-design in four dimensions has 24 points. -/
def H2 : Prop := a 5 = 24

lemma mapsTo_S3 (L : (EuclideanSpace ℝ (Fin 4)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 4))) : Set.MapsTo L (Metric.sphere (0 : (EuclideanSpace ℝ (Fin 4))) 1) (Metric.sphere (0 : (EuclideanSpace ℝ (Fin 4))) 1) := by
  intro x hx
  rw [mem_sphere_zero_iff_norm] at hx ⊢
  rw [L.norm_map]; exact hx

lemma sphMap_val (L : (EuclideanSpace ℝ (Fin 4)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 4))) (x : S3) : ((Set.MapsTo.restrict (⇑L) _ _ (mapsTo_S3 L)) x : (EuclideanSpace ℝ (Fin 4))) = L x := rfl

lemma sphMap_cont (L : (EuclideanSpace ℝ (Fin 4)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 4))) : Continuous ((Set.MapsTo.restrict (⇑L) _ _ (mapsTo_S3 L))) :=
  Continuous.subtype_mk (L.continuous.comp continuous_subtype_val) _

lemma sphMap_emb (L : (EuclideanSpace ℝ (Fin 4)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 4))) : MeasurableEmbedding ((Set.MapsTo.restrict (⇑L) _ _ (mapsTo_S3 L))) := by
  let e : S3 ≃ₜ S3 :=
    { toFun := (Set.MapsTo.restrict (⇑L) _ _ (mapsTo_S3 L))
      invFun := (Set.MapsTo.restrict (⇑L.symm) _ _ (mapsTo_S3 L.symm))
      left_inv := fun x => Subtype.ext (by simp only [sphMap_val]; simp)
      right_inv := fun x => Subtype.ext (by simp only [sphMap_val]; simp)
      continuous_toFun := sphMap_cont L
      continuous_invFun := sphMap_cont L.symm }
  exact e.measurableEmbedding

lemma smul_set_eq (L : (EuclideanSpace ℝ (Fin 4)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 4))) (s : Set S3) :
    Set.Ioo (0:ℝ) 1 • (Subtype.val '' ((Set.MapsTo.restrict (⇑L) _ _ (mapsTo_S3 L)) ⁻¹' s)) = L ⁻¹' (Set.Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
  ext x
  simp only [Set.mem_smul, Set.mem_preimage, Set.mem_image]
  constructor
  · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨r, hr, _, ⟨(Set.MapsTo.restrict (⇑L) _ _ (mapsTo_S3 L)) y, hy, rfl⟩, by rw [sphMap_val, map_smul]⟩
  · rintro ⟨r, hr, _, ⟨z, hz, rfl⟩, h⟩
    refine ⟨r, hr, _, ⟨(Set.MapsTo.restrict (⇑L.symm) _ _ (mapsTo_S3 L.symm)) z, ?_, rfl⟩, ?_⟩
    · have : (Set.MapsTo.restrict (⇑L) _ _ (mapsTo_S3 L)) ((Set.MapsTo.restrict (⇑L.symm) _ _ (mapsTo_S3 L.symm)) z) = z := Subtype.ext (by simp only [sphMap_val]; simp)
      rw [this]; exact hz
    · rw [sphMap_val, ← map_smul, h]; simp

lemma sphMap_mp (L : (EuclideanSpace ℝ (Fin 4)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 4))) : MeasurePreserving ((Set.MapsTo.restrict (⇑L) _ _ (mapsTo_S3 L))) (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere := by
  have hm : Measurable ((Set.MapsTo.restrict (⇑L) _ _ (mapsTo_S3 L))) := (sphMap_cont L).measurable
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.toSphere_apply' _ (hm hs), Measure.toSphere_apply' _ hs,
    smul_set_eq]
  congr 1
  exact (L.measurePreserving).measure_preimage_emb L.toHomeomorph.measurableEmbedding _

lemma integral_sphMap (L : (EuclideanSpace ℝ (Fin 4)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 4))) (g : S3 → ℝ) :
    ∫ x, g ((Set.MapsTo.restrict (⇑L) _ _ (mapsTo_S3 L)) x) ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere = ∫ x, g x ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere :=
  (sphMap_mp L).integral_comp (sphMap_emb L) g

lemma flipL_apply (j i : Fin 4) (x : (EuclideanSpace ℝ (Fin 4))) : (LinearIsometryEquiv.piLpCongrRight 2 (fun m : Fin 4 => if m = j then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)) x i = if i = j then - x i else x i := by
  by_cases h : i = j <;> simp [h]

lemma swapL_apply (i j k : Fin 4) (x : (EuclideanSpace ℝ (Fin 4))) : (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)) x k = x (Equiv.swap i j k) := by
  simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]


lemma cont_coord (i : Fin 4) : Continuous (fun x : S3 => (x : (EuclideanSpace ℝ (Fin 4))) i) :=
  (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val

lemma integrable_of_cont {g : S3 → ℝ} (hg : Continuous g) : Integrable g (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

lemma M_pos : 0 < ((volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.real Set.univ) := by
  have h : (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere ≠ 0 := Measure.toSphere_ne_zero _
  have h2 : (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere Set.univ ≠ 0 := Measure.measure_univ_ne_zero.mpr h
  exact ENNReal.toReal_pos h2 (measure_ne_top _ _)

lemma int_const (c : ℝ) : ∫ _ : S3, c ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere = ((volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.real Set.univ) * c := by
  rw [integral_const, smul_eq_mul]

lemma int_neg_zero {g : S3 → ℝ} (L : (EuclideanSpace ℝ (Fin 4)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 4))) (h : ∀ x, g ((Set.MapsTo.restrict (⇑L) _ _ (mapsTo_S3 L)) x) = - g x) :
    ∫ x, g x ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere = 0 := by
  have h1 := integral_sphMap L g
  simp_rw [h, integral_neg] at h1
  linarith

lemma int_mul_ne (i j : Fin 4) (hij : i ≠ j) : ∫ x : S3, (x : (EuclideanSpace ℝ (Fin 4))) i * (x : (EuclideanSpace ℝ (Fin 4))) j ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere = 0 := by
  apply int_neg_zero ((LinearIsometryEquiv.piLpCongrRight 2 (fun m : Fin 4 => if m = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)))
  intro x
  rw [sphMap_val, flipL_apply, flipL_apply, if_pos rfl, if_neg (Ne.symm hij)]
  ring

lemma int_sq_swap (i j : Fin 4) : ∫ x : S3, ((x : (EuclideanSpace ℝ (Fin 4))) i) ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere = ∫ x : S3, ((x : (EuclideanSpace ℝ (Fin 4))) j) ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere := by
  rw [← integral_sphMap ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j))) (fun x : S3 => ((x : (EuclideanSpace ℝ (Fin 4))) j) ^ 2)]
  congr 1; ext x
  rw [sphMap_val, swapL_apply, Equiv.swap_apply_right]

lemma sum_sq_S3 (x : S3) : ∑ i, ((x : (EuclideanSpace ℝ (Fin 4))) i) ^ 2 = 1 := by
  have hx : ‖(x : (EuclideanSpace ℝ (Fin 4)))‖ = 1 := by simp
  have h2 := EuclideanSpace.norm_eq (x : (EuclideanSpace ℝ (Fin 4)))
  rw [hx] at h2
  have h3 : ∑ i, ‖(x : (EuclideanSpace ℝ (Fin 4))).ofLp i‖ ^ 2 = 1 := by
    have h4 := congrArg (· ^ 2) h2
    simp only [one_pow] at h4
    rw [h4, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
  simpa only [Real.norm_eq_abs, sq_abs] using h3

lemma int_sq (i : Fin 4) : ∫ x : S3, ((x : (EuclideanSpace ℝ (Fin 4))) i) ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere = ((volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.real Set.univ) / 4 := by
  have hsum : ∫ x : S3, ∑ k, ((x : (EuclideanSpace ℝ (Fin 4))) k) ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere = ((volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.real Set.univ) := by
    simp_rw [sum_sq_S3]; rw [int_const, mul_one]
  rw [integral_finsetSum Finset.univ (fun k _ =>
    (integrable_of_cont ((cont_coord k).pow 2) : Integrable (fun x : S3 => ((x : (EuclideanSpace ℝ (Fin 4))) k) ^ 2) (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere))] at hsum
  have : ∀ k, ∫ x : S3, ((x : (EuclideanSpace ℝ (Fin 4))) k) ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere = ∫ x : S3, ((x : (EuclideanSpace ℝ (Fin 4))) i) ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere :=
    fun k => int_sq_swap k i
  simp_rw [this] at hsum
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  push_cast at hsum
  linarith


/-- product form of a monomial -/
lemma ev_eq (f : MvPolynomial (Fin 4) ℝ) (x : (EuclideanSpace ℝ (Fin 4))) :
    ev f x = ∑ d ∈ f.support, MvPolynomial.coeff d f * ∏ i, (x i) ^ (d i) := by
  unfold ev
  rw [MvPolynomial.eval_eq']

lemma prod_flip (j : Fin 4) (d : Fin 4 →₀ ℕ) (x : (EuclideanSpace ℝ (Fin 4))) :
    ∏ i, (((LinearIsometryEquiv.piLpCongrRight 2 (fun m : Fin 4 => if m = j then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)) x) i) ^ (d i) = (-1) ^ (d j) * ∏ i, (x i) ^ (d i) := by
  have h : ∀ i, (((LinearIsometryEquiv.piLpCongrRight 2 (fun m : Fin 4 => if m = j then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)) x) i) ^ (d i) = (if i = j then (-1 : ℝ) ^ (d i) else 1) * (x i) ^ (d i) := by
    intro i
    rw [flipL_apply]
    by_cases hij : i = j
    · rw [if_pos hij, if_pos hij, neg_pow]
    · rw [if_neg hij, if_neg hij, one_mul]
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ j, if_pos (Finset.mem_univ _)]

lemma prod_flip_odd (j : Fin 4) (d : Fin 4 →₀ ℕ) (hj : Odd (d j)) (x : (EuclideanSpace ℝ (Fin 4))) :
    ∏ i, (((LinearIsometryEquiv.piLpCongrRight 2 (fun m : Fin 4 => if m = j then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)) x) i) ^ (d i) = - ∏ i, (x i) ^ (d i) := by
  rw [prod_flip, hj.neg_one_pow]; ring

lemma cont_mono (d : Fin 4 →₀ ℕ) : Continuous (fun x : S3 => ∏ i, ((x : (EuclideanSpace ℝ (Fin 4))) i) ^ (d i)) :=
  continuous_finsetProd _ (fun i _ => (cont_coord i).pow _)

lemma int_mono_odd (d : Fin 4 →₀ ℕ) (j : Fin 4) (hj : Odd (d j)) :
    ∫ x : S3, ∏ i, ((x : (EuclideanSpace ℝ (Fin 4))) i) ^ (d i) ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere = 0 := by
  apply int_neg_zero ((LinearIsometryEquiv.piLpCongrRight 2 (fun m : Fin 4 => if m = j then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)))
  intro x
  rw [sphMap_val, prod_flip_odd j d hj]

lemma classify (s : Fin 4 →₀ ℕ) (he : ∀ j, Even (s j)) (hs : ∑ j, s j ≤ 3) :
    s = 0 ∨ ∃ i, s = Finsupp.single i 2 := by
  rw [Fin.sum_univ_four] at hs
  have e : ∀ j, s j = 0 ∨ s j = 2 := by
    intro j
    have hj : s j ≤ 3 := by fin_cases j <;> simp <;> omega
    obtain ⟨r, hr⟩ := he j
    omega
  by_cases h : ∀ j, s j = 0
  · left; ext j; simp [h j]
  · right
    push Not at h
    obtain ⟨i, hi⟩ := h
    have hi2 : s i = 2 := by
      rcases e i with h | h
      · exact absurd h hi
      · exact h
    refine ⟨i, ?_⟩
    ext k
    rw [Finsupp.single_apply]
    by_cases hk : i = k
    · subst hk; rw [if_pos rfl, hi2]
    · rw [if_neg hk]
      have hik : s i + s k ≤ 3 := by
        fin_cases i <;> fin_cases k <;> simp_all <;> omega
      rcases e k with h | h <;> omega

lemma not_odd_iff_even' (n : ℕ) : ¬ Odd n ↔ Even n := Nat.not_odd_iff_even


lemma prod_zero (x : (EuclideanSpace ℝ (Fin 4))) : ∏ i, (x i) ^ ((0 : Fin 4 →₀ ℕ) i) = 1 := by simp

lemma prod_single2 (i : Fin 4) (x : (EuclideanSpace ℝ (Fin 4))) : ∏ k, (x k) ^ ((Finsupp.single i 2 : Fin 4 →₀ ℕ) k) = (x i) ^ 2 := by
  rw [Finset.prod_eq_single i]
  · simp
  · intro k _ hk; rw [Finsupp.single_apply, if_neg (Ne.symm hk), pow_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma single2_ne_zero (i : Fin 4) : (Finsupp.single i 2 : Fin 4 →₀ ℕ) ≠ 0 := by
  simp

lemma int_mono (d : Fin 4 →₀ ℕ) (hd : ∑ j, d j ≤ 3) :
    ∫ x : S3, ∏ i, ((x : (EuclideanSpace ℝ (Fin 4))) i) ^ (d i) ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere = ((volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.real Set.univ) * (if d = 0 then 1 else if ∃ i, d = Finsupp.single i 2 then 1 / 4 else 0) := by
  by_cases ho : ∃ j, Odd (d j)
  · obtain ⟨j, hj⟩ := ho
    rw [int_mono_odd d j hj]
    have h1 : d ≠ 0 := by
      intro h; rw [h] at hj; simp at hj
    have h2 : ¬ ∃ i, d = Finsupp.single i 2 := by
      rintro ⟨i, rfl⟩
      rw [Finsupp.single_apply] at hj
      split_ifs at hj <;> revert hj <;> decide
    simp [h1, h2]
  · push Not at ho
    rcases classify d (fun j => Nat.not_odd_iff_even.mp (ho j)) hd with h | ⟨i, h⟩
    · subst h; simp_rw [prod_zero]; rw [int_const]; simp
    · subst h
      simp_rw [prod_single2]
      rw [int_sq, if_neg (single2_ne_zero i), if_pos ⟨i, rfl⟩]
      ring


section Cross
variable (g : Fin 4 × Bool → (EuclideanSpace ℝ (Fin 4)))
  (hg : ∀ p k, g p k = if k = p.1 then (if p.2 then (1 : ℝ) else -1) else 0)
include hg

lemma g_inj : Function.Injective g := by
  intro p q h
  have h1 := congrArg (fun v : (EuclideanSpace ℝ (Fin 4)) => v p.1) h
  simp only [hg] at h1
  rw [if_pos trivial] at h1
  by_cases hq : p.1 = q.1
  · rw [if_pos hq] at h1
    refine Prod.ext hq ?_
    revert h1
    cases p.2 <;> cases q.2 <;> norm_num
  · rw [if_neg hq] at h1
    revert h1
    cases p.2 <;> norm_num

lemma g_norm (p : Fin 4 × Bool) : ‖g p‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have : ∑ i, ‖(g p).ofLp i‖ ^ 2 = 1 := by
    have h2 : ∀ i, ‖(g p).ofLp i‖ ^ 2 = if i = p.1 then 1 else 0 := by
      intro i
      have := hg p i
      change (g p).ofLp i = _ at this
      rw [this]
      split_ifs <;> simp
    simp_rw [h2]
    simp
  rw [this, Real.sqrt_one]

lemma flip_g (j : Fin 4) (p : Fin 4 × Bool) :
    (LinearIsometryEquiv.piLpCongrRight 2 (fun m : Fin 4 => if m = j then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)) (g p) = g (p.1, if p.1 = j then !p.2 else p.2) := by
  ext k
  change ((LinearIsometryEquiv.piLpCongrRight 2 (fun m : Fin 4 => if m = j then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)) (g p)) k = g _ k
  rw [flipL_apply, hg, hg]
  by_cases hk : k = j <;> by_cases hkp : k = p.1 <;> by_cases hpj : p.1 = j <;>
    cases hb : p.2 <;> simp_all

lemma sum_flip (j : Fin 4) (h : (EuclideanSpace ℝ (Fin 4)) → ℝ) :
    ∑ p, h ((LinearIsometryEquiv.piLpCongrRight 2 (fun m : Fin 4 => if m = j then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)) (g p)) = ∑ p, h (g p) := by
  simp_rw [flip_g g hg]
  let τ : Fin 4 × Bool → Fin 4 × Bool := fun p => (p.1, if p.1 = j then !p.2 else p.2)
  have hτ : Function.Involutive τ := by
    rintro ⟨a, b⟩
    by_cases h : a = j
    · simp [τ, h]
    · simp [τ, h]
  exact Fintype.sum_equiv (hτ.toPerm τ) _ _ (fun _ => rfl)

lemma T_odd (d : Fin 4 →₀ ℕ) (j : Fin 4) (hj : Odd (d j)) :
    ∑ p, ∏ i, ((g p) i) ^ (d i) = 0 := by
  have h1 := sum_flip g hg j (fun x => ∏ i, (x i) ^ (d i))
  simp only at h1
  simp_rw [prod_flip_odd j d hj, Finset.sum_neg_distrib] at h1
  linarith

lemma T_sq (i : Fin 4) : ∑ p, ((g p) i) ^ 2 = 2 := by
  have h2 : ∀ p : Fin 4 × Bool, ((g p) i) ^ 2 = if i = p.1 then 1 else 0 := by
    intro p
    rw [hg]
    split_ifs <;> simp
  simp_rw [h2]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ i, if_pos (Finset.mem_univ _)]
  norm_num

lemma T_mono (d : Fin 4 →₀ ℕ) (hd : ∑ j, d j ≤ 3) :
    ∑ p, ∏ i, ((g p) i) ^ (d i) =
      8 * (if d = 0 then 1 else if ∃ i, d = Finsupp.single i 2 then 1 / 4 else 0) := by
  by_cases ho : ∃ j, Odd (d j)
  · obtain ⟨j, hj⟩ := ho
    rw [T_odd g hg d j hj]
    have h1 : d ≠ 0 := by
      intro h; rw [h] at hj; simp at hj
    have h2 : ¬ ∃ i, d = Finsupp.single i 2 := by
      rintro ⟨i, rfl⟩
      rw [Finsupp.single_apply] at hj
      split_ifs at hj <;> revert hj <;> decide
    simp [h1, h2]
  · push Not at ho
    rcases classify d (fun j => Nat.not_odd_iff_even.mp (ho j)) hd with h | ⟨i, h⟩
    · subst h; simp_rw [prod_zero]; simp
    · subst h
      simp_rw [prod_single2]
      rw [T_sq g hg, if_neg (single2_ne_zero i), if_pos ⟨i, rfl⟩]
      norm_num

end Cross

lemma deg_bound {f : MvPolynomial (Fin 4) ℝ} {t : ℕ} (hf : f.totalDegree ≤ t)
    {d : Fin 4 →₀ ℕ} (hd : d ∈ f.support) : ∑ j, d j ≤ t := by
  have := MvPolynomial.le_totalDegree hd
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  omega

lemma int_ev (f : MvPolynomial (Fin 4) ℝ) :
    ∫ x : S3, ev f (x : (EuclideanSpace ℝ (Fin 4))) ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere =
      ∑ d ∈ f.support, MvPolynomial.coeff d f * ∫ x : S3, ∏ i, ((x : (EuclideanSpace ℝ (Fin 4))) i) ^ (d i) ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere := by
  simp_rw [ev_eq]
  rw [integral_finsetSum _ (fun d _ => (integrable_of_cont (continuous_const.mul (cont_mono d)) :
    Integrable (fun x : S3 => MvPolynomial.coeff d f * ∏ i, ((x : (EuclideanSpace ℝ (Fin 4))) i) ^ (d i)) (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere))]
  simp_rw [integral_const_mul]

lemma avg_ev_le3 (f : MvPolynomial (Fin 4) ℝ) (hf : f.totalDegree ≤ 3) :
    ⨍ x : S3, ev f (x : (EuclideanSpace ℝ (Fin 4))) ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere =
      ∑ d ∈ f.support, MvPolynomial.coeff d f *
        (if d = 0 then 1 else if ∃ i, d = Finsupp.single i 2 then 1 / 4 else 0) := by
  rw [average_eq, smul_eq_mul, int_ev, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [int_mono d (deg_bound hf hd)]
  have := M_pos
  field_simp

lemma cross_design (g : Fin 4 × Bool → (EuclideanSpace ℝ (Fin 4)))
    (hg : ∀ p k, g p k = if k = p.1 then (if p.2 then (1 : ℝ) else -1) else 0) :
    IsSphericalDesign 3 (Finset.univ.image g) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
    exact g_norm g hg p
  · intro f hf
    rw [avg_ev_le3 f hf, Finset.card_image_of_injective _ (g_inj g hg),
      Finset.sum_image (fun p _ q _ h => g_inj g hg h)]
    simp_rw [ev_eq]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro d hd
    rw [T_mono g hg d (deg_bound hf hd)]
    push_cast
    ring


lemma sum_sq_of_norm (x : (EuclideanSpace ℝ (Fin 4))) (hx : ‖x‖ = 1) : ∑ i, (x i) ^ 2 = 1 := by
  have h2 := EuclideanSpace.norm_eq x
  rw [hx] at h2
  have h3 : ∑ i, ‖x.ofLp i‖ ^ 2 = 1 := by
    have h4 := congrArg (· ^ 2) h2
    simp only [one_pow] at h4
    rw [h4, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
  simpa only [Real.norm_eq_abs, sq_abs] using h3

lemma inner_eq (x y : (EuclideanSpace ℝ (Fin 4))) : inner ℝ x y = ∑ i, x i * y i := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_comm]

lemma ip_ge (x y : (EuclideanSpace ℝ (Fin 4))) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : -1 ≤ ∑ i, x i * y i := by
  rw [← inner_eq]
  have := abs_real_inner_le_norm x y
  rw [hx, hy, one_mul] at this
  linarith [neg_abs_le (inner ℝ x y)]

lemma int_yy (i j : Fin 4) :
    ∫ y : S3, (y : (EuclideanSpace ℝ (Fin 4))) i * (y : (EuclideanSpace ℝ (Fin 4))) j ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere = if i = j then ((volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.real Set.univ) / 4 else 0 := by
  by_cases h : i = j
  · subst h; rw [if_pos rfl, ← int_sq i]; congr 1; ext y; ring
  · rw [if_neg h, int_mul_ne i j h]

lemma cont_ip (x : (EuclideanSpace ℝ (Fin 4))) : Continuous (fun y : S3 => ∑ i, x i * (y : (EuclideanSpace ℝ (Fin 4))) i) :=
  continuous_finsetSum _ (fun i _ => continuous_const.mul (cont_coord i))

lemma int_ip_sq (x : (EuclideanSpace ℝ (Fin 4))) (hx : ‖x‖ = 1) :
    ∫ y : S3, (∑ i, x i * (y : (EuclideanSpace ℝ (Fin 4))) i) ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere = ((volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.real Set.univ) / 4 := by
  have hexp : ∀ y : S3, (∑ i, x i * (y : (EuclideanSpace ℝ (Fin 4))) i) ^ 2 =
      ∑ i, ∑ j, (x i * x j) * ((y : (EuclideanSpace ℝ (Fin 4))) i * (y : (EuclideanSpace ℝ (Fin 4))) j) := by
    intro y
    rw [sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  simp_rw [hexp]
  rw [integral_finsetSum _ (fun i _ => (integrable_of_cont (continuous_finsetSum _ (fun j _ =>
      continuous_const.mul ((cont_coord i).mul (cont_coord j)))) : Integrable
      (fun y : S3 => ∑ j, (x i * x j) * ((y : (EuclideanSpace ℝ (Fin 4))) i * (y : (EuclideanSpace ℝ (Fin 4))) j)) (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere))]
  have h2 : ∀ i, ∫ y : S3, ∑ j, (x i * x j) * ((y : (EuclideanSpace ℝ (Fin 4))) i * (y : (EuclideanSpace ℝ (Fin 4))) j) ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere = (x i) ^ 2 * (((volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.real Set.univ) / 4) := by
    intro i
    rw [integral_finsetSum _ (fun j _ => (integrable_of_cont (continuous_const.mul
      ((cont_coord i).mul (cont_coord j))) : Integrable
      (fun y : S3 => (x i * x j) * ((y : (EuclideanSpace ℝ (Fin 4))) i * (y : (EuclideanSpace ℝ (Fin 4))) j)) (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere))]
    simp_rw [integral_const_mul, int_yy]
    simp [sq]
  simp_rw [h2]
  rw [← Finset.sum_mul, sum_sq_of_norm x hx, one_mul]

lemma int_ip_cube (x : (EuclideanSpace ℝ (Fin 4))) :
    ∫ y : S3, (∑ i, x i * (y : (EuclideanSpace ℝ (Fin 4))) i) ^ 3 ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere = 0 := by
  apply int_neg_zero (LinearIsometryEquiv.neg ℝ)
  intro y
  rw [sphMap_val]
  simp only [LinearIsometryEquiv.coe_neg, PiLp.neg_apply, mul_neg, Finset.sum_neg_distrib]
  ring

lemma int_F (x : (EuclideanSpace ℝ (Fin 4))) (hx : ‖x‖ = 1) :
    ∫ y : S3, (1 + ∑ i, x i * (y : (EuclideanSpace ℝ (Fin 4))) i) * (∑ i, x i * (y : (EuclideanSpace ℝ (Fin 4))) i) ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere = ((volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.real Set.univ) / 4 := by
  have hexp : ∀ y : S3, (1 + ∑ i, x i * (y : (EuclideanSpace ℝ (Fin 4))) i) * (∑ i, x i * (y : (EuclideanSpace ℝ (Fin 4))) i) ^ 2 =
      (∑ i, x i * (y : (EuclideanSpace ℝ (Fin 4))) i) ^ 2 + (∑ i, x i * (y : (EuclideanSpace ℝ (Fin 4))) i) ^ 3 := by
    intro y; ring
  simp_rw [hexp]
  rw [integral_add (integrable_of_cont ((cont_ip x).pow 2) :
      Integrable (fun y : S3 => (∑ i, x i * (y : (EuclideanSpace ℝ (Fin 4))) i) ^ 2) (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere)
    (integrable_of_cont ((cont_ip x).pow 3) :
      Integrable (fun y : S3 => (∑ i, x i * (y : (EuclideanSpace ℝ (Fin 4))) i) ^ 3) (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere),
    int_ip_sq x hx, int_ip_cube, add_zero]

lemma deg_L (x : (EuclideanSpace ℝ (Fin 4))) : (∑ i, MvPolynomial.C (x i) * MvPolynomial.X i : MvPolynomial (Fin 4) ℝ).totalDegree ≤ 1 := by
  apply (MvPolynomial.totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro i _
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]

lemma deg_F (x : (EuclideanSpace ℝ (Fin 4))) :
    ((1 + ∑ i, MvPolynomial.C (x i) * MvPolynomial.X i) *
      (∑ i, MvPolynomial.C (x i) * MvPolynomial.X i) ^ 2 : MvPolynomial (Fin 4) ℝ).totalDegree ≤ 3 := by
  apply (MvPolynomial.totalDegree_mul _ _).trans
  have h1 : (1 + ∑ i, MvPolynomial.C (x i) * MvPolynomial.X i : MvPolynomial (Fin 4) ℝ).totalDegree ≤ 1 := by
    apply (MvPolynomial.totalDegree_add _ _).trans
    rw [MvPolynomial.totalDegree_one]
    exact max_le (Nat.zero_le _) (deg_L x)
  have h2 := (MvPolynomial.totalDegree_pow (∑ i, MvPolynomial.C (x i) * MvPolynomial.X i : MvPolynomial (Fin 4) ℝ) 2).trans
    (Nat.mul_le_mul_left 2 (deg_L x))
  omega

lemma ev_F (x y : (EuclideanSpace ℝ (Fin 4))) :
    ev ((1 + ∑ i, MvPolynomial.C (x i) * MvPolynomial.X i) *
      (∑ i, MvPolynomial.C (x i) * MvPolynomial.X i) ^ 2) y =
      (1 + ∑ i, x i * y i) * (∑ i, x i * y i) ^ 2 := by
  simp [ev, map_sum]

lemma card_ne_zero_of_design (X : Finset (EuclideanSpace ℝ (Fin 4))) (t : ℕ) (h : IsSphericalDesign t X) : X.card ≠ 0 := by
  intro h0
  have h1 := h.2 1 (by rw [MvPolynomial.totalDegree_one]; exact Nat.zero_le _)
  rw [h0] at h1
  have hev : ∀ y : (EuclideanSpace ℝ (Fin 4)), ev 1 y = 1 := fun y => by simp [ev]
  simp_rw [hev] at h1
  rw [average_eq, int_const, smul_eq_mul] at h1
  have := M_pos
  field_simp at h1
  simp at h1

lemma lower (X : Finset (EuclideanSpace ℝ (Fin 4))) (h : IsSphericalDesign 3 X) : 8 ≤ X.card := by
  have hN := card_ne_zero_of_design X 3 h
  have hc : (X.card : ℝ) ≠ 0 := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < X.card := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hrow : ∀ x ∈ X, ∑ y ∈ X, (1 + ∑ i, x i * y i) * (∑ i, x i * y i) ^ 2 = (X.card : ℝ) / 4 := by
    intro x hx
    have h1 := h.2 _ (deg_F x)
    simp_rw [ev_F] at h1
    rw [average_eq, int_F x (h.1 x hx), smul_eq_mul] at h1
    have hM := M_pos
    have h2 : ((volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.real Set.univ)⁻¹ * (((volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.real Set.univ) / 4) = 1 / 4 := by
      change ((volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.real Set.univ)⁻¹ * (((volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.real Set.univ) / 4) = 1 / 4
      field_simp
    rw [h2, div_eq_iff hc] at h1
    linarith
  have hge : ∀ x ∈ X, 2 ≤ ∑ y ∈ X, (1 + ∑ i, x i * y i) * (∑ i, x i * y i) ^ 2 := by
    intro x hx
    have hxx : ∑ i, x i * x i = 1 := by simpa [sq] using sum_sq_of_norm x (h.1 x hx)
    have hle := Finset.single_le_sum (f := fun y => (1 + ∑ i, x i * y i) * (∑ i, x i * y i) ^ 2)
      (fun y hy => mul_nonneg (by linarith [ip_ge x y (h.1 x hx) (h.1 y hy)]) (sq_nonneg _)) hx
    simp only [hxx] at hle
    linarith
  have hsum := Finset.sum_le_sum hge
  rw [Finset.sum_congr rfl hrow] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  have h8 : (8 : ℝ) ≤ X.card := by nlinarith
  exact_mod_cast h8

theorem a_three : a 3 = 8 := by
  let g : Fin 4 × Bool → (EuclideanSpace ℝ (Fin 4)) := fun p =>
    WithLp.toLp 2 (fun k : Fin 4 => if k = p.1 then (if p.2 then (1 : ℝ) else -1) else 0)
  have hg : ∀ p k, g p k = if k = p.1 then (if p.2 then (1 : ℝ) else -1) else 0 := fun p k => rfl
  have hmem : 8 ∈ {m : ℕ | ∃ X : Finset (EuclideanSpace ℝ (Fin 4)), X.card = m ∧ IsSphericalDesign 3 X} := by
    refine ⟨Finset.univ.image g, ?_, cross_design g hg⟩
    rw [Finset.card_image_of_injective _ (g_inj g hg)]
    simp
  unfold a
  apply le_antisymm (Nat.sInf_le hmem)
  obtain ⟨X, hX, hd⟩ := Nat.sInf_mem ⟨8, hmem⟩
  rw [← hX]
  exact lower X hd


theorem main : H1 → H2 → OMA.R_oeis_a076870_R1.H2 := by
  intro h1 h2
  show a 3 = 8 ∧ a 4 = 20 ∧ a 5 = 24
  exact ⟨a_three, h1, h2⟩

end OMA.R_oeis_a076870_R1_H2_R1
