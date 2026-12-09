import OMAStatements.S_mo_326228

open OMA.S_mo_326228 InnerProductSpace

namespace OMA.P_mo_326228

variable {m : ℕ}

lemma f01 : (0 : Fin (m + 2)) ≠ 1 := by
  intro h
  have := congrArg Fin.val h
  simp at this

/-- The columns of `diag(1,t,1,…,1) + s E₁₀`. -/
noncomputable def vv (t s : ℝ) (j : Fin (m + 2)) : EuclideanSpace ℝ (Fin (m + 2)) :=
  if j = 0 then EuclideanSpace.single 0 1 + EuclideanSpace.single 1 s
  else if j = 1 then EuclideanSpace.single 1 t else EuclideanSpace.single j 1

/-- The diagonal matrix `diag(1,t,1,…,1)`. -/
noncomputable def DD (t : ℝ) : Fin (m + 2) → Fin (m + 2) → ℝ :=
  fun i j => if i = j then (if i = 1 then t else 1) else 0

/-- The matrix unit `E₁₀`. -/
noncomputable def EE : Fin (m + 2) → Fin (m + 2) → ℝ :=
  fun i j => if i = 1 then (if j = 0 then 1 else 0) else 0

/-- The tangent vector `E₁₀ - E₀₁`. -/
noncomputable def WW : Fin (m + 2) → Fin (m + 2) → ℝ :=
  fun i j => if j = 0 then (if i = 1 then 1 else 0) else if j = 1 then (if i = 0 then -1 else 0)
    else 0

lemma cols_eq (t s : ℝ) : cols (DD t + s • EE : Fin (m + 2) → Fin (m + 2) → ℝ) = vv t s := by
  funext j
  refine PiLp.ext fun i => ?_
  have h01 : (0 : Fin (m + 2)) ≠ 1 := f01
  simp only [cols, vv, DD, EE, PiLp.toLp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hj0 : j = 0
  · subst hj0
    by_cases hi0 : i = 0
    · subst hi0
      simp [h01]
    · by_cases hi1 : i = 1
      · subst hi1
        simp [h01.symm]
      · simp [hi0, hi1]
  · by_cases hj1 : j = 1
    · subst hj1
      by_cases hi1 : i = 1
      · subst hi1
        simp [h01.symm]
      · simp [hi1, h01.symm]
    · by_cases hij : i = j
      · subst hij
        simp [hj0, hj1]
      · simp [hj0, hj1, hij]

lemma Iio_one : Finset.Iio (1 : Fin (m + 2)) = {0} := by
  ext i
  simp only [Finset.mem_Iio, Finset.mem_singleton, Fin.lt_def, Fin.ext_iff,
    Fin.val_one, Fin.val_zero]
  omega

lemma gs0 (t s : ℝ) : gramSchmidt ℝ (vv (m := m) t s) 0 = vv t s 0 := by
  have : (0 : Fin (m + 2)) = ⊥ := rfl
  rw [this, gramSchmidt_bot]

lemma norm_two (a b : ℝ) :
    ‖EuclideanSpace.single (0 : Fin (m + 2)) a + EuclideanSpace.single 1 b‖ = √(a ^ 2 + b ^ 2) := by
  have h01 : (0 : Fin (m + 2)) ≠ 1 := f01
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq]
  congr 1
  simp only [inner_add_left, inner_add_right, EuclideanSpace.inner_single_left, PiLp.single_apply,
    conj_trivial, if_neg h01, if_neg h01.symm, if_true]
  ring

lemma vv0 (t s : ℝ) : vv (m := m) t s 0 = EuclideanSpace.single 0 1 + EuclideanSpace.single 1 s := by
  simp [vv]

lemma vv1 (t s : ℝ) : vv (m := m) t s 1 = EuclideanSpace.single 1 t := by
  have h01 : (0 : Fin (m + 2)) ≠ 1 := f01
  simp [vv, h01.symm]

lemma vvj (t s : ℝ) (j : Fin (m + 2)) (hj0 : j ≠ 0) (hj1 : j ≠ 1) :
    vv (m := m) t s j = EuclideanSpace.single j 1 := by
  simp [vv, hj0, hj1]

lemma gs1 (t s : ℝ) : gramSchmidt ℝ (vv (m := m) t s) 1 =
    (t / (1 + s ^ 2)) • (EuclideanSpace.single 0 (-s) + EuclideanSpace.single 1 1) := by
  have h01 : (0 : Fin (m + 2)) ≠ 1 := f01
  rw [gramSchmidt_def, Iio_one, Finset.sum_singleton, gs0, Submodule.starProjection_singleton,
    vv0, vv1, norm_two]
  have hpos : (0 : ℝ) < 1 + s ^ 2 := by positivity
  have hsq : (√(1 ^ 2 + s ^ 2)) ^ 2 = 1 + s ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    ring
  refine PiLp.ext fun i => ?_
  simp only [RCLike.ofReal_real_eq_id, id, hsq, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
    smul_eq_mul, inner_add_left, EuclideanSpace.inner_single_left, PiLp.single_apply,
    conj_trivial]
  by_cases hi0 : i = 0
  · subst hi0
    simp only [if_true, if_neg h01]
    field_simp
    ring
  · by_cases hi1 : i = 1
    · subst hi1
      simp only [if_true, if_neg h01, if_neg h01.symm]
      field_simp
      ring
    · simp only [if_neg hi0, if_neg hi1, if_neg h01, if_true]
      ring

lemma gsj (t s : ℝ) (j : Fin (m + 2)) (hj0 : j ≠ 0) (hj1 : j ≠ 1) :
    gramSchmidt ℝ (vv (m := m) t s) j = vv t s j := by
  have h01 : (0 : Fin (m + 2)) ≠ 1 := f01
  have key : ∀ k, k ≠ j → ⟪vv (m := m) t s k, vv t s j⟫_ℝ = 0 := by
    intro k hk
    rw [vvj t s j hj0 hj1, EuclideanSpace.inner_single_right]
    by_cases hk0 : k = 0
    · subst hk0
      simp [vv0, hj0, hj1]
    · by_cases hk1 : k = 1
      · subst hk1
        simp [vv1, hj1]
      · rw [vvj t s k hk0 hk1]
        simp [Ne.symm hk]
  rw [gramSchmidt_def]
  have hsum : ∑ i ∈ Finset.Iio j,
      (Submodule.span ℝ {gramSchmidt ℝ (vv t s) i}).starProjection (vv t s j) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Submodule.starProjection_singleton]
    have hmem : gramSchmidt ℝ (vv (m := m) t s) i ∈ Submodule.span ℝ (vv t s '' Set.Iic i) :=
      gramSchmidt_mem_span ℝ _ le_rfl
    have hz : ∀ x ∈ Submodule.span ℝ (vv (m := m) t s '' Set.Iic i), ⟪x, vv t s j⟫_ℝ = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨k, hk, rfl⟩ := hy
        exact key k (ne_of_lt (lt_of_le_of_lt hk (Finset.mem_Iio.mp hi)))
      | zero => simp
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul a x _ hx => rw [real_inner_smul_left, hx, mul_zero]
    rw [hz _ hmem, zero_div, zero_smul]
  rw [hsum, sub_zero]

lemma gsn0 (t s : ℝ) : gramSchmidtNormed ℝ (vv (m := m) t s) 0 =
    (√(1 + s ^ 2))⁻¹ • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 s) := by
  rw [gramSchmidtNormed, gs0, vv0, norm_two, RCLike.ofReal_real_eq_id, id, one_pow]

lemma gsn1 (t s : ℝ) (ht : 0 < t) : gramSchmidtNormed ℝ (vv (m := m) t s) 1 =
    (√(1 + s ^ 2))⁻¹ • (EuclideanSpace.single 0 (-s) + EuclideanSpace.single 1 1) := by
  rw [gramSchmidtNormed, gs1, norm_smul, norm_two, RCLike.ofReal_real_eq_id, id, smul_smul]
  congr 1
  have hpos : 0 < 1 + s ^ 2 := by positivity
  have hq : 0 < t / (1 + s ^ 2) := div_pos ht hpos
  rw [Real.norm_of_nonneg hq.le]
  have h2 : (-s) ^ 2 + 1 ^ 2 = 1 + s ^ 2 := by ring
  rw [h2]
  have hsq : 0 < √(1 + s ^ 2) := Real.sqrt_pos.mpr hpos
  field_simp

lemma gsnj (t s : ℝ) (j : Fin (m + 2)) (hj0 : j ≠ 0) (hj1 : j ≠ 1) :
    gramSchmidtNormed ℝ (vv (m := m) t s) j = EuclideanSpace.single j 1 := by
  rw [gramSchmidtNormed, gsj t s j hj0 hj1, vvj t s j hj0 hj1]
  simp

/-- The factor `(1 + s²)^(-1/2)`. -/
noncomputable def cc (s : ℝ) : ℝ := (√(1 + s ^ 2))⁻¹

/-- The explicit Gram–Schmidt image of `diag(1,t,1,…,1) + s E₁₀`. -/
noncomputable def PP (s : ℝ) : Fin (m + 2) → Fin (m + 2) → ℝ := fun i j =>
  if j = 0 then cc s * ((if i = 0 then 1 else 0) + (if i = 1 then 1 else 0) * s)
  else if j = 1 then cc s * ((if i = 1 then 1 else 0) + (if i = 0 then -1 else 0) * s)
  else if i = j then 1 else 0

lemma gs_line (t s : ℝ) (ht : 0 < t) :
    gs (DD t + s • EE : Fin (m + 2) → Fin (m + 2) → ℝ) = PP s := by
  have h01 : (0 : Fin (m + 2)) ≠ 1 := f01
  funext i j
  simp only [gs, cols_eq]
  by_cases hj0 : j = 0
  · subst hj0
    rw [gsn0]
    simp only [PP, if_true, cc, PiLp.smul_apply, PiLp.add_apply, PiLp.single_apply, smul_eq_mul]
    split_ifs <;> ring
  · by_cases hj1 : j = 1
    · subst hj1
      rw [gsn1 t s ht]
      simp only [PP, if_neg h01.symm, if_true, cc, PiLp.smul_apply, PiLp.add_apply,
        PiLp.single_apply, smul_eq_mul]
      split_ifs <;> ring
    · rw [gsnj t s j hj0 hj1]
      simp only [PP, if_neg hj0, if_neg hj1, PiLp.single_apply]

lemma cc_zero : cc 0 = 1 := by simp [cc]

lemma hasDerivAt_cc : HasDerivAt cc 0 0 := by
  have h1 : HasDerivAt (fun s : ℝ => 1 + s ^ 2) 0 0 := by
    have := ((hasDerivAt_id' (x := (0 : ℝ))).pow 2).const_add 1
    simpa using this
  have h2 := (h1.sqrt (by norm_num)).inv (by norm_num)
  have h3 : HasDerivAt (fun s : ℝ => (√(1 + s ^ 2))⁻¹) 0 0 := h2.congr_deriv (by simp)
  exact h3

lemma hd_aff (a b : ℝ) : HasDerivAt (fun s => cc s * (a + b * s)) b 0 := by
  have h := hasDerivAt_cc.mul ((hasDerivAt_id' (x := (0 : ℝ))).const_mul b |>.const_add a)
  exact h.congr_deriv (by simp [cc_zero])

lemma hasDerivAt_PP : HasDerivAt (PP (m := m)) WW 0 := by
  rw [hasDerivAt_pi]
  intro i
  rw [hasDerivAt_pi]
  intro j
  by_cases hj0 : j = 0
  · simp only [PP, WW, if_pos hj0]
    exact hd_aff _ _
  · by_cases hj1 : j = 1
    · simp only [PP, WW, if_neg hj0, if_pos hj1]
      exact hd_aff _ _
    · simp only [PP, WW, if_neg hj0, if_neg hj1]
      exact hasDerivAt_const _ _

/-- The identity matrix as a function. -/
noncomputable def I1 : Fin (m + 2) → Fin (m + 2) → ℝ := fun i j => if i = j then 1 else 0

lemma of_I1 : Matrix.of (I1 (m := m)) = 1 := by
  ext i j
  simp [I1, Matrix.one_apply]

lemma PP_zero : PP (m := m) 0 = I1 := by
  funext i j
  by_cases hj0 : j = 0
  · subst hj0
    simp [PP, I1, cc_zero]
  · by_cases hj1 : j = 1
    · subst hj1
      simp [PP, I1, cc_zero, hj0]
    · simp [PP, I1, hj0, hj1]

lemma gs_DD (t : ℝ) (ht : 0 < t) : gs (DD (m := m) t) = I1 := by
  have := gs_line (m := m) t 0 ht
  rw [zero_smul, add_zero] at this
  rw [this, PP_zero]

lemma fderiv_DD (t : ℝ) (ht : 0 < t) (hd : DifferentiableAt ℝ gs (DD (m := m) t)) :
    fderiv ℝ gs (DD (m := m) t) EE = WW := by
  have hline : HasDerivAt (fun s : ℝ => DD (m := m) t + s • EE) EE 0 := by
    simpa using ((hasDerivAt_id' (x := (0 : ℝ))).smul_const (EE (m := m))).const_add (DD t)
  have h1 := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have h2 : HasDerivAt (gs ∘ fun s : ℝ => DD (m := m) t + s • EE) WW 0 := by
    have : (gs ∘ fun s : ℝ => DD (m := m) t + s • EE) = PP := by
      funext s
      exact gs_line t s ht
    rw [this]
    exact hasDerivAt_PP
  exact h1.unique h2

/-- The inverse diagonal. -/
noncomputable def dinv (t : ℝ) : Fin (m + 2) → ℝ := fun i => if i = 1 then t⁻¹ else 1

lemma of_DD (t : ℝ) :
    Matrix.of (DD (m := m) t) = Matrix.diagonal (fun i => if i = 1 then t else 1) := by
  ext i j
  simp [DD, Matrix.diagonal_apply]

lemma left_inv_DD (t : ℝ) (ht : t ≠ 0) :
    Matrix.diagonal (dinv t) * Matrix.of (DD (m := m) t) = 1 := by
  rw [of_DD, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  simp only [dinv]
  split_ifs <;> simp [ht]

lemma gl_DD (t : ℝ) (ht : t ≠ 0) (X Y : Fin (m + 2) → Fin (m + 2) → ℝ) :
    gl (DD t) X Y = ∑ i, ∑ j, (dinv t i * X i j) * (dinv t i * Y i j) := by
  simp only [gl, Matrix.inv_eq_left_inv (left_inv_DD t ht), Matrix.diagonal_mul, Matrix.of_apply]

/-- The left-invariant metric at `DD t`, as an inner product after a linear map. -/
noncomputable def Phi (t : ℝ) :
    (Fin (m + 2) → Fin (m + 2) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 2) × Fin (m + 2)) where
  toFun X := WithLp.toLp 2 (fun p => dinv t p.1 * X p.1 p.2)
  map_add' X Y := by
    refine PiLp.ext fun p => ?_
    simp [mul_add]
  map_smul' c X := by
    refine PiLp.ext fun p => ?_
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, PiLp.smul_apply]
    ring

lemma inner_Phi (t : ℝ) (X Y : Fin (m + 2) → Fin (m + 2) → ℝ) :
    ⟪Phi t X, Phi t Y⟫_ℝ = ∑ i, ∑ j, (dinv t i * X i j) * (dinv t i * Y i j) := by
  simp only [Phi, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [mul_comm]

lemma coisom {V F Z : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [AddCommGroup Z] [Module ℝ Z]
    (Φ : V →ₗ[ℝ] F) (L : V →ₗ[ℝ] Z) (B : V → V → ℝ) (hB : ∀ X Y, B X Y = ⟪Φ X, Φ Y⟫_ℝ)
    (Q : Z → ℝ) (hiso : ∀ X, (∀ Y, L Y = 0 → B X Y = 0) → Q (L X) = B X X) (X : V) :
    Q (L X) ≤ B X X := by
  set K : Submodule ℝ F := (LinearMap.ker L).map Φ
  have : CompleteSpace K := FiniteDimensional.complete ℝ K
  set p := K.starProjection (Φ X) with hpdef
  have hp : p ∈ K := K.starProjection_apply_mem _
  obtain ⟨y, hy, hyp⟩ := Submodule.mem_map.mp hp
  have hLy : L y = 0 := LinearMap.mem_ker.mp hy
  have horth : ∀ w ∈ K, ⟪Φ X - p, w⟫_ℝ = 0 := fun w hw =>
    Submodule.starProjection_inner_eq_zero (K := K) _ _ hw
  have hXh : ∀ Y, L Y = 0 → B (X - y) Y = 0 := by
    intro Y hY
    rw [hB, map_sub, hyp]
    exact horth _ (Submodule.mem_map_of_mem (LinearMap.mem_ker.mpr hY))
  have h1 := hiso (X - y) hXh
  rw [map_sub, hLy, sub_zero] at h1
  rw [h1, hB, hB, map_sub, hyp]
  have hpp : ⟪Φ X - p, p⟫_ℝ = 0 := horth p hp
  have hsplit : Φ X = (Φ X - p) + p := by abel
  have hexp : ⟪Φ X, Φ X⟫_ℝ = ⟪Φ X - p, Φ X - p⟫_ℝ + ⟪p, p⟫_ℝ := by
    conv_lhs => rw [hsplit]
    rw [inner_add_left, inner_add_right, inner_add_right, hpp, real_inner_comm (Φ X - p) p, hpp]
    ring
  rw [hexp]
  have := real_inner_self_nonneg (x := p)
  linarith

lemma gl_EE (t : ℝ) (ht : t ≠ 0) : gl (DD (m := m) t) EE EE = (t⁻¹) ^ 2 := by
  rw [gl_DD t ht]
  simp [EE, dinv]
  ring

lemma det_DD (t : ℝ) (ht : t ≠ 0) : (Matrix.of (DD (m := m) t)).det ≠ 0 :=
  (Matrix.isUnit_det_of_left_inverse (left_inv_DD t ht)).ne_zero

lemma WW_skew : (Matrix.of (I1 (m := m))).transpose * Matrix.of WW +
    (Matrix.of WW).transpose * Matrix.of I1 = 0 := by
  have h01 : (0 : Fin (m + 2)) ≠ 1 := f01
  rw [of_I1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  ext i j
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply, WW, Matrix.zero_apply]
  by_cases hj0 : j = 0 <;> by_cases hj1 : j = 1 <;> by_cases hi0 : i = 0 <;>
    by_cases hi1 : i = 1 <;> simp_all

lemma WW_ne : (WW : Fin (m + 2) → Fin (m + 2) → ℝ) ≠ 0 := by
  intro h
  have := congrFun (congrFun h 1) 0
  simp [WW] at this

theorem part2
    (h : (Fin (m + 2) → Fin (m + 2) → ℝ) → (Fin (m + 2) → Fin (m + 2) → ℝ) →
      (Fin (m + 2) → Fin (m + 2) → ℝ) → ℝ)
    (hpos : ∀ Q V : Fin (m + 2) → Fin (m + 2) → ℝ, (Matrix.of Q).transpose * Matrix.of Q = 1 →
        (Matrix.of Q).transpose * Matrix.of V + (Matrix.of V).transpose * Matrix.of Q = 0 →
        V ≠ 0 → 0 < h Q V V) :
    ¬ IsoOnHorizontal h := by
  intro H
  have ha : 0 < h I1 WW WW := by
    apply hpos
    · rw [of_I1, Matrix.transpose_one, Matrix.one_mul]
    · exact WW_skew
    · exact WW_ne
  have key : ∀ t : ℝ, 0 < t → h I1 WW WW ≤ (t⁻¹) ^ 2 := by
    intro t ht
    obtain ⟨hd, hiso⟩ := H (DD t) (det_DD t ht.ne')
    have hco := coisom (Phi t) (fderiv ℝ gs (DD t)).toLinearMap (gl (DD t))
      (fun X Y => by rw [gl_DD t ht.ne', inner_Phi]) (fun Z => h (gs (DD t)) Z Z)
      (fun X hX => hiso X hX) EE
    simp only [ContinuousLinearMap.coe_coe] at hco
    rw [fderiv_DD t ht hd, gs_DD t ht, gl_EE t ht.ne'] at hco
    exact hco
  set a := h I1 WW WW
  have this := key (1 + a⁻¹) (by positivity)
  have hu : (1 + a⁻¹)⁻¹ = a / (a + 1) := by
    field_simp
  rw [hu, div_pow, le_div_iff₀ (by positivity)] at this
  nlinarith

theorem part1_pos (Q V : Fin (m + 2) → Fin (m + 2) → ℝ)
    (hQ : (Matrix.of Q).transpose * Matrix.of Q = 1) (hV : V ≠ 0) : 0 < gl Q V V := by
  have hdet : IsUnit (Matrix.of Q).det := Matrix.isUnit_det_of_left_inverse hQ
  unfold gl
  set M := (Matrix.of Q)⁻¹ * Matrix.of V with hMdef
  have hM : ∃ i j, M i j ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hV
    have hM0 : M = 0 := Matrix.ext hc
    have hV' : Matrix.of V = Matrix.of Q * M := by
      rw [hMdef, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
    rw [hM0, Matrix.mul_zero] at hV'
    funext i j
    have := congrFun (congrFun hV' i) j
    simpa using this
  obtain ⟨i, j, hij⟩ := hM
  apply Finset.sum_pos'
  · intro k _
    exact Finset.sum_nonneg fun l _ => mul_self_nonneg _
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    apply Finset.sum_pos'
    · intro l _
      exact mul_self_nonneg _
    · exact ⟨j, Finset.mem_univ _, mul_self_pos.mpr hij⟩

end OMA.P_mo_326228

theorem OMA.solution : type_of% @OMA.S_mo_326228.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  refine ⟨?_, fun h hpos => OMA.P_mo_326228.part2 h hpos⟩
  apply OMA.P_mo_326228.part2
  intro Q V hQ _ hV
  exact OMA.P_mo_326228.part1_pos Q V hQ hV
