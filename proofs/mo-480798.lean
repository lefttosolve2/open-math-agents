import OMAStatements.S_mo_480798

open OMA.S_mo_480798
open scoped BigOperators

private theorem delta_symm' {n : ℕ} (i j : Fin n) : delta i j = delta j i := by
  by_cases h : i = j
  · subst j
    rfl
  · simp [delta, h, Ne.symm h]

private theorem directional_scale' {n : ℕ} (e : Coord n → Mat n) (sigma : Coord n → ℝ)
    (p : Coord n) (hs : DifferentiableAt ℝ sigma p)
    (he : ∀ i j, DifferentiableAt ℝ (fun q => e q i j) p) (i j l : Fin n) :
    directional (fun q => scaleCoframe sigma e q i j) p l =
      sigma p * directional (fun q => e q i j) p l +
        directional sigma p l * e p i j := by
  change fderiv ℝ (fun q => sigma q * e q i j) p (axis l) = _
  rw [fderiv_fun_mul hs (he i j)]
  simp [directional, smul_eq_mul, mul_comm]

private theorem coefficient_scale' {n : ℕ} (e : Coord n → Mat n) (sigma : Coord n → ℝ)
    (p : Coord n) (he₀ : ∀ i j, e p i j = delta i j)
    (he : ∀ i j, DifferentiableAt ℝ (fun q => e q i j) p)
    (hs : DifferentiableAt ℝ sigma p) (hpos : 0 < sigma p) (i j l : Fin n) :
    coefficient (scaleCoframe sigma e) p (sigma p) i j l =
      coefficient e p 1 i j l + delta i l * logGradient sigma p j -
        logGradient sigma p i * delta j l := by
  unfold coefficient exterior logGradient
  simp only [directional_scale' e sigma p hs he, he₀, mul_one]
  rw [delta_symm' j i, delta_symm' l i, delta_symm' l j]
  field_simp [ne_of_gt hpos]
  ring

private theorem connection_scale' {n : ℕ} (e : Coord n → Mat n) (sigma : Coord n → ℝ)
    (p : Coord n) (he₀ : ∀ i j, e p i j = delta i j)
    (he : ∀ i j, DifferentiableAt ℝ (fun q => e q i j) p)
    (hs : DifferentiableAt ℝ sigma p) (hpos : 0 < sigma p) (x : Coord n) :
    connectionAlong (scaleCoframe sigma e) p (sigma p) x =
      connectionAlong e p 1 x + correction x (logGradient sigma p) := by
  ext i j
  simp only [connectionAlong, Matrix.add_apply, coefficient_scale' e sigma p he₀ he hs hpos,
    sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, correction]
  have h₁ : (∑ l : Fin n, delta i l * logGradient sigma p j * x l) =
      x i * logGradient sigma p j := by
    simp only [delta, ite_mul, zero_mul, one_mul]
    simp [mul_comm]
  have h₂ : (∑ l : Fin n, logGradient sigma p i * delta j l * x l) =
      logGradient sigma p i * x j := by
    simp only [delta, mul_ite, mul_zero, mul_one, ite_mul, zero_mul]
    simp
  rw [h₁, h₂]
  ring

private theorem form_scale' {n : ℕ} (e : Coord n → Mat n) (sigma : Coord n → ℝ)
    (p : Coord n) (he₀ : ∀ i j, e p i j = delta i j)
    (he : ∀ i j, DifferentiableAt ℝ (fun q => e q i j) p)
    (hs : DifferentiableAt ℝ sigma p) (hpos : 0 < sigma p)
    (r : Mat n) (v : FrameTangent n) :
    connectionForm (scaleCoframe sigma e) p (sigma p) r v =
      connectionForm e p 1 r v + rotated r (correction v.base (logGradient sigma p)) := by
  unfold connectionForm rotated
  rw [connection_scale' e sigma p he₀ he hs hpos]
  simp only [mul_add, add_mul]
  abel

private theorem base_scale' {n : ℕ} (e : Coord n → Mat n) (sigma : Coord n → ℝ)
    (p x y : Coord n) :
    baseMetric (scaleCoframe sigma e p) x y = sigma p ^ 2 * baseMetric (e p) x y := by
  have sum_scale (i : Fin n) (v : Coord n) :
      (∑ j, scaleCoframe sigma e p i j * v j) =
        sigma p * (∑ j, e p i j * v j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [scaleCoframe, mul_assoc]
  simp only [baseMetric, sum_scale]
  conv_rhs => rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem connection_zero' {n : ℕ} (e : Coord n → Mat n) (p : Coord n) (s : ℝ) :
    connectionAlong e p s 0 = 0 := by
  ext i j
  simp [connectionAlong]

private theorem exterior_flip {n : ℕ} (e : Coord n → Mat n) (p : Coord n) (i j l : Fin n) :
    exterior e p i j l = -exterior e p i l j := by
  unfold exterior
  ring

private theorem cartan_unique {n : ℕ} (e : Coord n → Mat n) (p : Coord n) (s : ℝ)
    (hs : s ≠ 0) (c : Fin n → Fin n → Fin n → ℝ) :
    Cartan e p s c ↔ c = coefficient e p s := by
  constructor
  · rintro ⟨skew, torsion⟩
    funext i j l
    have first := torsion i j l
    have second := torsion j l i
    have third := torsion l i j
    rw [skew j i l] at second
    rw [skew l i j, skew l j i] at third
    unfold coefficient
    field_simp [hs]
    linear_combination -first - second + third
  · rintro rfl
    constructor
    · intro i j l
      unfold coefficient
      rw [exterior_flip e p j i l, exterior_flip e p i l j, exterior_flip e p l j i]
      ring
    · intro i j l
      unfold coefficient
      rw [exterior_flip e p i l j, exterior_flip e p l j i, exterior_flip e p j i l]
      field_simp [hs]
      ring

private theorem coframe_scalar {n : ℕ} (e : Mat n) (s : ℝ)
    (he : ∀ i j, e i j = s * delta i j) : e = s • (1 : Mat n) := by
  ext i j
  rw [he i j]
  simp [delta, Matrix.one_apply]

private theorem metric_derivative {n : ℕ} (e : Coord n → Mat n) (p : Coord n) (s : ℝ)
    (he₀ : ∀ i j, e p i j = s * delta i j)
    (he : ∀ i j, DifferentiableAt ℝ (fun q => e q i j) p) (i j l : Fin n) :
    directional (fun q => metricEntry e q i j) p l =
      s * (directional (fun q => e q i j) p l + directional (fun q => e q j i) p l) := by
  change fderiv ℝ (fun q => ∑ a, e q a i * e q a j) p (axis l) = _
  rw [fderiv_fun_sum (u := Finset.univ) (A := fun a q => e q a i * e q a j)
    (fun a _ => (he a i).mul (he a j))]
  simp only [fderiv_fun_mul (he _ _) (he _ _), ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, smul_eq_mul]
  rw [Finset.sum_add_distrib]
  simp only [he₀, delta, mul_ite, mul_zero, mul_one, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  unfold directional
  ring

private theorem cartan_koszul {n : ℕ} (e : Coord n → Mat n) (p x : Coord n) (s : ℝ)
    (he₀ : ∀ i j, e p i j = s * delta i j)
    (he : ∀ i j, DifferentiableAt ℝ (fun q => e q i j) p) (hs : s ≠ 0) :
    christoffelAlong e p s x = connectionAlong e p s x + s⁻¹ • derivativeAlong e p x := by
  have term (i j l : Fin n) : christoffel e p s i j l =
      coefficient e p s i j l + s⁻¹ * directional (fun q => e q i j) p l := by
    unfold christoffel coefficient exterior
    simp only [metric_derivative e p s he₀ he]
    field_simp [hs]
    ring
  ext i j
  simp only [christoffelAlong, connectionAlong, derivativeAlong, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, term, add_mul, Finset.sum_add_distrib,
    mul_assoc, Finset.mul_sum]

private theorem geometric_form_eq {n : ℕ} (e : Coord n → Mat n) (p x : Coord n) (s : ℝ)
    (he₀ : ∀ i j, e p i j = s * delta i j)
    (he : ∀ i j, DifferentiableAt ℝ (fun q => e q i j) p) (hs : s ≠ 0)
    (r : Mat n) (u d : Mat n) (hr : e p * u = r) (v : FrameTangent n)
    (hx : v.base = x) (ha : v.angular = r.transpose * rotationVelocity e p x u d) :
    geometricForm e p s u d x = connectionForm e p s r v := by
  unfold geometricForm connectionForm rotationVelocity rotated at *
  rw [hr, hx, ha, cartan_koszul e p x s he₀ he hs]
  rw [coframe_scalar (e p) s he₀] at hr ⊢
  simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_add, add_mul, smul_smul] at hr ⊢
  rw [← hr]
  simp only [Matrix.mul_smul, mul_assoc]
  simp only [inv_mul_cancel₀ hs, one_smul]
  abel

private theorem tangent_skew {n : ℕ} (r d : Mat n) :
    (r.transpose * d).transpose = -(r.transpose * d) ↔
      d.transpose * r + r.transpose * d = 0 := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, eq_neg_iff_add_eq_zero]

private theorem metric_symm {n : ℕ} (e : Coord n → Mat n) (i j : Fin n) :
    (fun q => metricEntry e q i j) = fun q => metricEntry e q j i := by
  funext q
  simp only [metricEntry, mul_comm]

private theorem christoffel_properties {n : ℕ} (e : Coord n → Mat n) (p : Coord n)
    (s : ℝ) (hs : s ≠ 0) (i j l : Fin n) :
    christoffel e p s i j l = christoffel e p s i l j ∧
      directional (fun q => metricEntry e q i j) p l =
        s ^ 2 * (christoffel e p s i j l + christoffel e p s j i l) := by
  unfold christoffel
  constructor
  · rw [metric_symm e l j]
    ring
  · rw [metric_symm e j i, metric_symm e j l]
    field_simp [hs]
    ring

private theorem sum_directional {n : ℕ} (f : Coord n → ℝ) (p x : Coord n) :
    fderiv ℝ f p x = sigmaDerivative f p x := by
  have basis_sum : (∑ l : Fin n, x l • axis l) = x := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, axis, delta, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  calc
    fderiv ℝ f p x = fderiv ℝ f p (∑ l, x l • axis l) := congrArg _ basis_sum.symm
    _ = sigmaDerivative f p x := by simp [sigmaDerivative, directional, map_sum, mul_comm]

private theorem bridge : GeometryBridge := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => tangent_skew⟩
  · intro n e p a h i j
    simp [rebase, h, Matrix.one_apply, delta]
  · exact fun n e p s hs c => cartan_unique e p s hs c
  · exact fun n e p s hs => christoffel_properties e p s hs
  · intro n a
    let c : OrthonormalFrames (a : Mat n) ≃ Matrix.specialOrthogonalGroup (Fin n) ℝ :=
      { toFun := fun u => ⟨(a : Mat n) * (u : Mat n), u.property⟩
        invFun := fun r => ⟨(↑(a⁻¹) : Mat n) * (r : Mat n), by
          simp [← mul_assoc, r.property]⟩
        left_inv := fun u => Subtype.ext (by simp [← mul_assoc])
        right_inv := fun r => Subtype.ext (by simp [← mul_assoc]) }
    exact ⟨c, fun _ => rfl, fun _ => rfl⟩
  · exact fun _ => sum_directional
  · intro n e p x s h₀ hd hs r u d hr v hx ha
    exact geometric_form_eq e p x s h₀ hd hs r u d hr v hx ha
  · intro n e p s h₀ hs r v
    let u : Mat n := s⁻¹ • (r : Mat n)
    let d := s⁻¹ • ((r : Mat n) * v.angular - derivativeAlong e p v.base * u)
    have scalar_mul (z : Mat n) : e p * z = s • z := by
      rw [coframe_scalar (e p) s h₀, Matrix.smul_mul, one_mul]
    refine ⟨(u, d), ⟨?_, ?_⟩, ?_⟩
    · simp [scalar_mul, u, smul_smul, mul_inv_cancel₀ hs]
    · change rotationVelocity e p v.base u d = _
      simp [rotationVelocity, scalar_mul, d, smul_smul, mul_inv_cancel₀ hs]
    · rintro ⟨u', d'⟩ ⟨hu', hd'⟩
      have solve (z b : Mat n) (hz : e p * z = b) : z = s⁻¹ • b := by
        rw [scalar_mul] at hz
        rw [← hz, smul_smul, inv_mul_cancel₀ hs, one_smul]
      have hu : u' = u := solve u' r hu'
      have hd : e p * d' = (r : Mat n) * v.angular - derivativeAlong e p v.base * u := by
        change derivativeAlong e p v.base * u' + e p * d' = _ at hd'
        rw [hu] at hd'
        rw [← hd']
        abel
      exact Prod.ext hu (solve d' _ hd)

private theorem chart_change : ChartChange := by
  intro n e sigma p he₀ he hs hpos r k v w
  dsimp only
  refine ⟨form_scale' e sigma p he₀ he hs hpos r v, ?_, ?_⟩
  · unfold frameMetric
    rw [base_scale', form_scale' e sigma p he₀ he hs hpos r v,
      form_scale' e sigma p he₀ he hs hpos r w]
    simp only [map_add, LinearMap.add_apply]
    ring
  · intro hv hw
    simp [frameMetric, baseMetric, connectionForm, rotated, hv, hw, connection_zero']

private theorem coframe_scale_value {n : ℕ} (e : Coord n → Mat n)
    (sigma : Coord n → ℝ) (p : Coord n) : scaleCoframe sigma e p = sigma p • e p := by
  ext i j
  rfl

private theorem coframe_derivative_scale {n : ℕ} (e : Coord n → Mat n)
    (sigma : Coord n → ℝ) (p x : Coord n)
    (he : ∀ i j, DifferentiableAt ℝ (fun q => e q i j) p)
    (hs : DifferentiableAt ℝ sigma p) :
    derivativeAlong (scaleCoframe sigma e) p x =
      sigma p • derivativeAlong e p x + sigmaDerivative sigma p x • e p := by
  ext i j
  simp only [derivativeAlong, directional_scale' e sigma p hs he, add_mul,
    Finset.sum_add_distrib, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul, sigmaDerivative]
  congr 1
  · apply Finset.sum_congr rfl
    intro l _
    ring
  · apply Finset.sum_congr rfl
    intro l _
    ring

private theorem rotation_scale {n : ℕ} (e : Coord n → Mat n) (sigma : Coord n → ℝ)
    (p : Coord n) (u : Mat n) (hs : sigma p ≠ 0) :
    scaleCoframe sigma e p * ((sigma p)⁻¹ • u) = e p * u := by
  simp only [coframe_scale_value, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, inv_mul_cancel₀ hs, one_smul]

private theorem rotation_velocity_scale {n : ℕ} (e : Coord n → Mat n) (sigma : Coord n → ℝ)
    (p x : Coord n) (u d : Mat n)
    (he : ∀ i j, DifferentiableAt ℝ (fun q => e q i j) p)
    (hs : DifferentiableAt ℝ sigma p) (hₛ : sigma p ≠ 0) :
    rotationVelocity (scaleCoframe sigma e) p x ((sigma p)⁻¹ • u)
        (scaledVelocity sigma p x u d) = rotationVelocity e p x u d := by
  have cancel : (sigmaDerivative sigma p x / sigma p ^ 2) * sigma p =
      (sigma p)⁻¹ * sigmaDerivative sigma p x := by
    field_simp [hₛ]
  unfold rotationVelocity scaledVelocity
  rw [coframe_derivative_scale e sigma p x he hs, coframe_scale_value]
  simp only [add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_sub,
    smul_smul, inv_mul_cancel₀ hₛ, one_smul, cancel]
  abel

private theorem physical_change : PhysicalChange := by
  intro n e sigma p he₀ he hs hpos r k u d d' x y
  dsimp only
  intro hr h₁ h₂
  let v : FrameTangent n := ⟨x, (r : Mat n).transpose * rotationVelocity e p x u d,
    (tangent_skew _ _).mpr h₁⟩
  let w : FrameTangent n := ⟨y, (r : Mat n).transpose * rotationVelocity e p y u d',
    (tangent_skew _ _).mpr h₂⟩
  have old_diag : ∀ i j, e p i j = 1 * delta i j := by
    simpa only [one_mul] using he₀
  have new_diag : ∀ i j, scaleCoframe sigma e p i j = sigma p * delta i j := by
    simp [scaleCoframe, he₀]
  have new_diff (i j : Fin n) : DifferentiableAt ℝ (fun q => scaleCoframe sigma e q i j) p :=
    hs.mul (he i j)
  have hz := ne_of_gt hpos
  have hr' := (rotation_scale e sigma p u hz).trans hr
  have hv' := rotation_velocity_scale e sigma p x u d he hs hz
  have hw' := rotation_velocity_scale e sigma p y u d' he hs hz
  have old_v := geometric_form_eq e p x 1 old_diag he one_ne_zero r u d hr v rfl rfl
  have old_w := geometric_form_eq e p y 1 old_diag he one_ne_zero r u d' hr w rfl rfl
  have new_v := geometric_form_eq (scaleCoframe sigma e) p x (sigma p) new_diag new_diff hz
    r _ _ hr' v rfl (by rw [hv'])
  have new_w := geometric_form_eq (scaleCoframe sigma e) p y (sigma p) new_diag new_diff hz
    r _ _ hr' w rfl (by rw [hw'])
  obtain ⟨hc, hm, hvert⟩ := chart_change n e sigma p he₀ he hs hpos r k v w
  refine ⟨hr', hv', ?_, ?_, ?_⟩
  · rw [new_v, old_v]
    exact hc
  · unfold geometricMetric
    rw [new_v, new_w, old_v, old_w]
    exact hm
  · intro hx hy
    unfold geometricMetric
    rw [new_v, new_w]
    exact hvert hx hy

theorem OMA.solution : type_of% @OMA.S_mo_480798.main :=
  ⟨bridge, chart_change, physical_change⟩
