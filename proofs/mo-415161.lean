import OMAStatements.S_mo_415161

namespace Mo415161

open scoped BigOperators ENNReal NNReal ComplexInnerProductSpace
open MeasureTheory Filter Topology OMA.S_mo_415161

/-! ### Section 1: `SO(3)` geometry and surface measure `μH[2]` on `S²` -/

noncomputable abbrev sphereMu : Measure Sphere2 := Measure.hausdorffMeasure 2

lemma so3_transpose_mul (R : SO3) : R.1.transpose * R.1 = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp R.2.1

lemma so3_mul_transpose (R : SO3) : R.1 * R.1.transpose = 1 :=
  Matrix.mem_unitaryGroup_iff.mp R.2.1

lemma so3Act_one (x : R3) : so3Act 1 x = x := by
  ext i; simp [so3Act]

lemma so3Act_mul (R S : SO3) (x : R3) : so3Act (R * S) x = so3Act R (so3Act S x) := by
  ext i
  simp [so3Act, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Submonoid.coe_mul, Matrix.mulVec_mulVec]

lemma so3Act_add (R : SO3) (x y : R3) : so3Act R (x + y) = so3Act R x + so3Act R y :=
  map_add (Matrix.toEuclideanLin R.1) x y

lemma so3Act_sub (R : SO3) (x y : R3) : so3Act R (x - y) = so3Act R x - so3Act R y :=
  map_sub (Matrix.toEuclideanLin R.1) x y

lemma so3Act_inner (R : SO3) (x y : R3) : inner ℝ (so3Act R x) (so3Act R y) = inner ℝ x y := by
  have h : dotProduct (R.1.mulVec x.ofLp) (R.1.mulVec y.ofLp) =
      dotProduct x.ofLp y.ofLp := by
    have h1 : dotProduct (R.1.mulVec x.ofLp) (R.1.mulVec y.ofLp) =
        dotProduct (R.1.transpose.mulVec (R.1.mulVec x.ofLp)) y.ofLp := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Fin.sum_univ_three]
      ring
    rw [h1, Matrix.mulVec_mulVec, so3_transpose_mul, Matrix.one_mulVec]
  simpa [EuclideanSpace.inner_eq_star_dotProduct, so3Act, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
    dotProduct_comm] using h

lemma so3Act_norm (R : SO3) (x : R3) : ‖so3Act R x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, so3Act_inner]

lemma so3Act_mem_sphere (R : SO3) (ω : Sphere2) : so3Act R ω.1 ∈ Metric.sphere (0 : R3) 1 := by
  have hω : ‖ω.1‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
  simp [so3Act_norm, hω]

noncomputable def so3IsoSphere (R : SO3) : Sphere2 ≃ᵢ Sphere2 where
  toEquiv :=
    { toFun := fun ω => ⟨so3Act R ω.1, so3Act_mem_sphere R ω⟩
      invFun := fun ω => ⟨so3Act R⁻¹ ω.1, so3Act_mem_sphere R⁻¹ ω⟩
      left_inv := fun ω => Subtype.ext (by dsimp only; rw [← so3Act_mul, inv_mul_cancel, so3Act_one])
      right_inv := fun ω => Subtype.ext (by dsimp only; rw [← so3Act_mul, mul_inv_cancel, so3Act_one]) }
  isometry_toFun := Isometry.of_dist_eq fun ω₁ ω₂ => by
    change ‖so3Act R ω₁.1 - so3Act R ω₂.1‖ = ‖ω₁.1 - ω₂.1‖
    rw [← so3Act_sub, so3Act_norm]

lemma so3IsoSphere_symm (R : SO3) : (so3IsoSphere R).symm = so3IsoSphere R⁻¹ := rfl

lemma so3_measurePreserving (R : SO3) : MeasurePreserving (so3IsoSphere R) sphereMu sphereMu :=
  (so3IsoSphere R).measurePreserving_hausdorffMeasure 2

lemma continuous_so3Act : Continuous (fun p : SO3 × R3 => so3Act p.1 p.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨R₀, x₀⟩
  have : (fun p : SO3 × R3 => so3Act p.1 p.2) =
      fun p => WithLp.toLp 2 (fun i : Fin 3 => ∑ j : Fin 3, p.1.1 i j * p.2.ofLp j) := by
    funext p; ext i
    simp [so3Act, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  rw [this]
  refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    continuous_finsetSum _ fun j _ => ?_)).continuousAt
  exact (((continuous_apply j).comp ((continuous_apply i).comp
    ((continuous_subtype_val : Continuous (Subtype.val : SO3 → Matrix (Fin 3) (Fin 3) ℝ)).comp continuous_fst))).mul
    ((continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)))

lemma r3_norm_sq (x : R3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs, add_assoc]

lemma sphere_sum_sq (ω : Sphere2) : ω.1 0 ^ 2 + ω.1 1 ^ 2 + ω.1 2 ^ 2 = 1 := by
  have h : ‖ω.1‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
  linarith [r3_norm_sq ω.1, show ‖ω.1‖ ^ 2 = 1 by rw [h]; norm_num]

noncomputable def mkSphere (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) : Sphere2 :=
  ⟨WithLp.toLp 2 ![x, y, z], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 ![x, y, z] : R3)‖ ^ 2 = 1 := by
      rw [r3_norm_sq]; simpa using h
    nlinarith [norm_nonneg (WithLp.toLp 2 ![x, y, z] : R3)]⟩

noncomputable def northPole : Sphere2 := mkSphere 0 0 1 (by norm_num)

/-- Construct an element of `SO(3)` sending `northPole = (0, 0, 1)` to any given `ω ∈ S²`. -/
lemma so3_transitive (ω : Sphere2) : ∃ R : SO3, so3IsoSphere R northPole = ω := by
  have hsum := sphere_sum_sq ω
  set u0 := ω.1 0; set u1 := ω.1 1; set u2 := ω.1 2
  have hex : ∃ v0 v1 v2 : ℝ, v0 ^ 2 + v1 ^ 2 + v2 ^ 2 = 1 ∧ v0 * u0 + v1 * u1 + v2 * u2 = 0 := by
    by_cases h01 : u0 ^ 2 + u1 ^ 2 = 0
    · have hu0 : u0 = 0 := by nlinarith [sq_nonneg u0, sq_nonneg u1]
      have hu1 : u1 = 0 := by nlinarith [sq_nonneg u0, sq_nonneg u1]
      exact ⟨1, 0, 0, by norm_num, by simp [hu0]⟩
    · have hpos : 0 < u0 ^ 2 + u1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h01)
      let r := Real.sqrt (u0 ^ 2 + u1 ^ 2)
      have hr : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hrsq : r ^ 2 = u0 ^ 2 + u1 ^ 2 := Real.sq_sqrt hpos.le
      refine ⟨-u1 / r, u0 / r, 0, ?_, by field_simp [hr]; ring⟩
      field_simp [hr]; linarith
  obtain ⟨v0, v1, v2, hv, hvu⟩ := hex
  let w0 := u1 * v2 - u2 * v1
  let w1 := u2 * v0 - u0 * v2
  let w2 := u0 * v1 - u1 * v0
  let M : Matrix (Fin 3) (Fin 3) ℝ := ![![v0, w0, u0], ![v1, w1, u1], ![v2, w2, u2]]
  have horth : M.transpose * M = 1 := by
    have hww : w0 ^ 2 + w1 ^ 2 + w2 ^ 2 = 1 := by
      dsimp only [w0, w1, w2]
      linear_combination (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) * hv + hsum -
        (v0 * u0 + v1 * u1 + v2 * u2) * hvu
    have hmul : ∀ i j : Fin 3, (M.transpose * M) i j =
        M 0 i * M 0 j + M 1 i * M 1 j + M 2 i * M 2 j := fun i j => by
      rw [Matrix.mul_apply, Fin.sum_univ_three]; rfl
    ext i j; rw [hmul, Matrix.one_apply]
    have hM0 : M 0 = ![v0, w0, u0] := rfl
    have hM1 : M 1 = ![v1, w1, u1] := rfl
    have hM2 : M 2 = ![v2, w2, u2] := rfl
    have hv2' : ∀ a b c : ℝ, (![a, b, c] : Fin 3 → ℝ) 2 = c := fun _ _ _ => rfl
    simp only [hM0, hM1, hM2]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, hv2', ↓reduceIte, Fin.reduceEq] <;>
      first
      | linear_combination hv
      | linear_combination hsum
      | linear_combination hww
      | linear_combination hvu
      | (try dsimp only [w0, w1, w2]; ring)
  have hdet : M.det = 1 := by
    rw [Matrix.det_fin_three]
    dsimp only [M, w0, w1, w2]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) * hv + hsum -
      (v0 * u0 + v1 * u1 + v2 * u2) * hvu
  have hSO : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    ⟨Matrix.mem_unitaryGroup_iff'.mpr horth, hdet⟩
  refine ⟨⟨M, hSO⟩, Subtype.ext ?_⟩
  ext i
  change (M.mulVec northPole.1.ofLp) i = ω.1.ofLp i
  fin_cases i <;>
    simp [northPole, mkSphere, M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, u0, u1, u2]

instance instIsTopologicalGroupSO3 : IsTopologicalGroup SO3 where
  continuous_mul := Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)) _
  continuous_inv := Continuous.subtype_mk
    (continuous_subtype_val.matrix_transpose) fun R => by
      have : ((R⁻¹ : SO3).1) = R.1.transpose := by
        have hr : R.1 * (R⁻¹ : SO3).1 = 1 := by change ((R * R⁻¹ : SO3)).1 = 1; simp
        exact (left_inv_eq_right_inv (so3_transpose_mul R) hr).symm
      rw [← this]; exact (R⁻¹).2

lemma so3_inv_coe (R : SO3) : (R⁻¹ : SO3).1 = R.1.transpose := by
  have hr : R.1 * (R⁻¹ : SO3).1 = 1 := by change ((R * R⁻¹ : SO3)).1 = 1; simp
  exact (left_inv_eq_right_inv (so3_transpose_mul R) hr).symm

local instance instMeasurableSpaceSO3 : MeasurableSpace SO3 := borel SO3
local instance instBorelSpaceSO3 : BorelSpace SO3 := ⟨rfl⟩

instance instCompactSpaceSO3 : CompactSpace SO3 := by
  rw [← isCompact_univ_iff]
  have hemb : Topology.IsInducing (Subtype.val : SO3 → Matrix (Fin 3) (Fin 3) ℝ) :=
    Topology.IsInducing.subtypeVal
  rw [hemb.isCompact_iff, Set.image_univ, Subtype.range_coe]
  have hclosed : IsClosed ((Matrix.specialOrthogonalGroup (Fin 3) ℝ :
      Submonoid (Matrix (Fin 3) (Fin 3) ℝ)) : Set (Matrix (Fin 3) (Fin 3) ℝ)) := by
    have h1 : IsClosed {M : Matrix (Fin 3) (Fin 3) ℝ | star M * M = 1} :=
      isClosed_eq (continuous_id.matrix_transpose.mul continuous_id) continuous_const
    have h2 : IsClosed {M : Matrix (Fin 3) (Fin 3) ℝ | M.det = 1} :=
      isClosed_eq continuous_id.matrix_det continuous_const
    have heq : ((Matrix.specialOrthogonalGroup (Fin 3) ℝ :
        Submonoid (Matrix (Fin 3) (Fin 3) ℝ)) : Set (Matrix (Fin 3) (Fin 3) ℝ)) =
        {M | star M * M = 1} ∩ {M | M.det = 1} := by
      ext M; exact ⟨fun h => ⟨Matrix.mem_unitaryGroup_iff'.mp h.1, h.2⟩,
        fun h => ⟨Matrix.mem_unitaryGroup_iff'.mpr h.1, h.2⟩⟩
    rw [heq]; exact h1.inter h2
  have hbox : IsCompact
      (Set.pi Set.univ fun _ : Fin 3 => Set.pi Set.univ fun _ : Fin 3 => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset hclosed fun M hM i _ j _ => ?_
  let M' : Matrix (Fin 3) (Fin 3) ℝ := M
  have hM' : M' ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := hM
  have hcol : (M'.transpose * M') j j = 1 := by
    have h0 := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff'.mp hM'.1) j) j
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.one_apply, ↓reduceIte] using h0
  rw [Matrix.mul_apply, Fin.sum_univ_three] at hcol
  have hsumj : M 0 j ^ 2 + M 1 j ^ 2 + M 2 j ^ 2 = 1 := by
    have hcol' : M 0 j * M 0 j + M 1 j * M 1 j + M 2 j * M 2 j = 1 := hcol
    linear_combination hcol'
  have hsq : M i j ^ 2 ≤ 1 := by
    have h0 := sq_nonneg (M 0 j); have h1 := sq_nonneg (M 1 j); have h2 := sq_nonneg (M 2 j)
    rcases i with ⟨iv, hiv⟩; interval_cases iv
    · change M 0 j ^ 2 ≤ 1; linarith
    · change M 1 j ^ 2 ≤ 1; linarith
    · change M 2 j ^ 2 ≤ 1; linarith
  exact ⟨by nlinarith [sq_nonneg (M i j + 1)], by nlinarith [sq_nonneg (M i j - 1)]⟩

/-- Upper polar cap parametrization `(x, y) ↦ (x, y, √(1 - x² - y²))` for `x² + y² ≤ 3/4`. -/
noncomputable def capChart (p : ℝ × ℝ) : Sphere2 :=
  if h : p.1 ^ 2 + p.2 ^ 2 ≤ 3 / 4 then
    mkSphere p.1 p.2 (Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2))
      (by rw [Real.sq_sqrt (by linarith)]; ring)
  else northPole

instance instIsFiniteMeasureSphereMu : IsFiniteMeasure sphereMu := by
  constructor
  have hlip : LipschitzOnWith 3 capChart {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 3 / 4} := by
    intro p hp q hq
    have hp' : p.1 ^ 2 + p.2 ^ 2 ≤ 3 / 4 := hp
    have hq' : q.1 ^ 2 + q.2 ^ 2 ≤ 3 / 4 := hq
    let zp := Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2)
    let zq := Real.sqrt (1 - q.1 ^ 2 - q.2 ^ 2)
    have hzp : (1 : ℝ) / 2 ≤ zp := by
      rw [show (1 : ℝ) / 2 = Real.sqrt (1 / 4) by norm_num]
      exact Real.sqrt_le_sqrt (by linarith)
    have hzq : (1 : ℝ) / 2 ≤ zq := by
      rw [show (1 : ℝ) / 2 = Real.sqrt (1 / 4) by norm_num]
      exact Real.sqrt_le_sqrt (by linarith)
    have hdiff : (zp - zq) * (zp + zq) = (q.1 - p.1) * (q.1 + p.1) + (q.2 - p.2) * (q.2 + p.2) := by
      have h1 : zp ^ 2 = 1 - p.1 ^ 2 - p.2 ^ 2 := Real.sq_sqrt (by linarith)
      have h2 : zq ^ 2 = 1 - q.1 ^ 2 - q.2 ^ 2 := Real.sq_sqrt (by linarith)
      linarith [show (zp - zq) * (zp + zq) = zp ^ 2 - zq ^ 2 by ring]
    have hcs : ((q.1 - p.1) * (q.1 + p.1) + (q.2 - p.2) * (q.2 + p.2)) ^ 2 ≤
        ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) * ((p.1 + q.1) ^ 2 + (p.2 + q.2) ^ 2) := by
      nlinarith [sq_nonneg ((q.1 - p.1) * (q.2 + p.2) - (q.2 - p.2) * (q.1 + p.1))]
    have hsum_le : (p.1 + q.1) ^ 2 + (p.2 + q.2) ^ 2 ≤ 3 := by
      nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2), hp', hq']
    have hz_sq : (zp - zq) ^ 2 ≤ 3 * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by
      have h1 : 1 ≤ (zp + zq) ^ 2 := by nlinarith
      have h2 : (zp - zq) ^ 2 ≤ ((q.1 - p.1) * (q.1 + p.1) + (q.2 - p.2) * (q.2 + p.2)) ^ 2 := by
        rw [← hdiff]
        calc (zp - zq) ^ 2 = (zp - zq) ^ 2 * 1 := (mul_one _).symm
          _ ≤ (zp - zq) ^ 2 * (zp + zq) ^ 2 := by gcongr
          _ = ((zp - zq) * (zp + zq)) ^ 2 := by ring
      calc (zp - zq) ^ 2
          ≤ ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) * ((p.1 + q.1) ^ 2 + (p.2 + q.2) ^ 2) :=
            h2.trans hcs
        _ ≤ ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) * 3 := by gcongr
        _ = 3 * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := mul_comm _ _
    have hsp_sq : dist (capChart p) (capChart q) ^ 2 =
        (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 + (zp - zq) ^ 2 := by
      change ‖(capChart p).1 - (capChart q).1‖ ^ 2 = _
      rw [r3_norm_sq]
      simp [capChart, dif_pos hp', dif_pos hq', mkSphere, zp, zq]
    have h1 : |p.1 - q.1| ≤ dist p q := by
      rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
    have h2 : |p.2 - q.2| ≤ dist p q := by
      rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
    have hd0 : 0 ≤ dist p q := dist_nonneg
    have hsq_le : dist (capChart p) (capChart q) ^ 2 ≤ (3 * dist p q) ^ 2 := by
      have h1s : (p.1 - q.1) ^ 2 ≤ dist p q ^ 2 := by
        nlinarith [abs_nonneg (p.1 - q.1), sq_abs (p.1 - q.1), h1, hd0]
      have h2s : (p.2 - q.2) ^ 2 ≤ dist p q ^ 2 := by
        nlinarith [abs_nonneg (p.2 - q.2), sq_abs (p.2 - q.2), h2, hd0]
      linarith [hz_sq, hsp_sq, sq_nonneg (dist p q)]
    have hle : dist (capChart p) (capChart q) ≤ 3 * dist p q := by
      nlinarith [dist_nonneg (x := capChart p) (y := capChart q)]
    rw [edist_dist, edist_dist, show (3 : ℝ≥0) = Real.toNNReal 3 by norm_num,
      ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal hle
  let D : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 ≤ 3 / 4}
  let topCap : Set Sphere2 := {ω | (1 : ℝ) / 2 ≤ ω.1 2}
  have hsurj : topCap ⊆ capChart '' D := fun ω hω => by
    have hs := sphere_sum_sq ω
    have hD : ω.1 0 ^ 2 + ω.1 1 ^ 2 ≤ 3 / 4 := by
      have : (1 : ℝ) / 4 ≤ ω.1 2 ^ 2 := by nlinarith [show (1 : ℝ) / 2 ≤ ω.1 2 from hω]
      linarith
    refine ⟨(ω.1 0, ω.1 1), hD, Subtype.ext ?_⟩
    have hz : Real.sqrt (1 - ω.1 0 ^ 2 - ω.1 1 ^ 2) = ω.1 2 := by
      rw [show 1 - ω.1 0 ^ 2 - ω.1 1 ^ 2 = ω.1 2 ^ 2 by linarith]
      exact Real.sqrt_sq (by linarith [show (1 : ℝ) / 2 ≤ ω.1 2 from hω])
    ext i; fin_cases i <;> simp [capChart, dif_pos hD, mkSphere, hz]
  have htop_lt : sphereMu topCap < ⊤ := by
    have hD_lt : (Measure.hausdorffMeasure 2 : Measure (ℝ × ℝ)) D < ⊤ := by
      rw [hausdorffMeasure_prod_real]
      have hsub : D ⊆ Metric.closedBall (0 : ℝ × ℝ) 1 := fun p hp => by
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
        simp only [Real.norm_eq_abs, max_le_iff]
        have hp' : p.1 ^ 2 + p.2 ^ 2 ≤ 3 / 4 := hp
        exact ⟨abs_le.mpr ⟨by nlinarith [sq_nonneg p.2], by nlinarith [sq_nonneg p.2]⟩,
          abs_le.mpr ⟨by nlinarith [sq_nonneg p.1], by nlinarith [sq_nonneg p.1]⟩⟩
      exact lt_of_le_of_lt (measure_mono hsub) (isCompact_closedBall _ _).measure_lt_top
    calc sphereMu topCap ≤ sphereMu (capChart '' D) := measure_mono hsurj
      _ ≤ ((3 : ℝ≥0) : ℝ≥0∞) ^ (2 : ℝ) * (Measure.hausdorffMeasure 2 : Measure (ℝ × ℝ)) D :=
          hlip.hausdorffMeasure_image_le (by norm_num)
      _ < ⊤ := ENNReal.mul_lt_top (by finiteness) hD_lt
  -- Cover S² by 6 isometric images of `topCap` under `SO(3)`
  have mkSO3 : ∀ (A : Matrix (Fin 3) (Fin 3) ℝ),
      (∀ i j : Fin 3, A 0 i * A 0 j + A 1 i * A 1 j + A 2 i * A 2 j = if i = j then 1 else 0) →
      A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 - A 0 1 * A 1 0 * A 2 2 +
        A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0 = 1 →
      A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := fun A ho hd =>
    ⟨Matrix.mem_unitaryGroup_iff'.mpr (by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]; exact ho i j),
     show A.det = 1 by rw [Matrix.det_fin_three]; linarith⟩
  let mats : Fin 6 → SO3 := ![
    ⟨1, (Matrix.specialOrthogonalGroup (Fin 3) ℝ).one_mem⟩,
    ⟨![![1, 0, 0], ![0, -1, 0], ![0, 0, -1]], by
      refine mkSO3 _ (fun i j => by fin_cases i <;> fin_cases j <;> simp)
        (by simp)⟩,
    ⟨![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]], by
      refine mkSO3 _ (fun i j => by fin_cases i <;> fin_cases j <;> simp)
        (by simp)⟩,
    ⟨![![0, 0, -1], ![-1, 0, 0], ![0, 1, 0]], by
      refine mkSO3 _ (fun i j => by fin_cases i <;> fin_cases j <;> simp)
        (by simp)⟩,
    ⟨![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]], by
      refine mkSO3 _ (fun i j => by fin_cases i <;> fin_cases j <;> simp)
        (by simp)⟩,
    ⟨![![0, -1, 0], ![0, 0, -1], ![1, 0, 0]], by
      refine mkSO3 _ (fun i j => by fin_cases i <;> fin_cases j <;> simp)
        (by simp)⟩]
  have hcov : (Set.univ : Set Sphere2) ⊆ ⋃ k : Fin 6, so3IsoSphere (mats k) '' topCap := by
    intro ω _
    have hs := sphere_sum_sq ω
    simp only [Set.mem_iUnion]
    have hcase : (1 : ℝ) / 2 ≤ ω.1 2 ∨ ω.1 2 ≤ -((1 : ℝ) / 2) ∨
        (1 : ℝ) / 2 ≤ ω.1 0 ∨ ω.1 0 ≤ -((1 : ℝ) / 2) ∨
        (1 : ℝ) / 2 ≤ ω.1 1 ∨ ω.1 1 ≤ -((1 : ℝ) / 2) := by
      by_contra hc; push Not at hc
      rcases hc with ⟨h1, h2, h3, h4, h5, h6⟩
      nlinarith [sq_nonneg (ω.1 0), sq_nonneg (ω.1 1), sq_nonneg (ω.1 2)]
    have hmem : ∀ k : Fin 6, (1 : ℝ) / 2 ≤ ((so3IsoSphere (mats k)).symm ω).1 2 →
        ω ∈ so3IsoSphere (mats k) '' topCap := fun k hk =>
      ⟨(so3IsoSphere (mats k)).symm ω, hk, (so3IsoSphere (mats k)).apply_symm_apply ω⟩
    have hcoord : ∀ (k : Fin 6), ((so3IsoSphere (mats k)).symm ω).1 2 =
        (mats k).1 0 2 * ω.1 0 + (mats k).1 1 2 * ω.1 1 + (mats k).1 2 2 * ω.1 2 := fun k => by
      have hinv : ((mats k)⁻¹ : SO3).1 = (mats k).1.transpose := by
        have hr : (mats k).1 * ((mats k)⁻¹ : SO3).1 = 1 := by
          change ((mats k * (mats k)⁻¹ : SO3)).1 = 1; simp
        exact (left_inv_eq_right_inv (so3_transpose_mul (mats k)) hr).symm
      change (((mats k)⁻¹ : SO3).1.mulVec ω.1.ofLp) 2 = _
      simp only [hinv, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three,
        Fin.isValue]
    rcases hcase with h | h | h | h | h | h
    · exact ⟨0, hmem 0 (by rw [hcoord 0]; simp [mats]; linarith)⟩
    · exact ⟨1, hmem 1 (by rw [hcoord 1]; simp [mats]; linarith)⟩
    · exact ⟨2, hmem 2 (by rw [hcoord 2]; simp [mats]; linarith)⟩
    · exact ⟨3, hmem 3 (by rw [hcoord 3]; simp [mats]; linarith)⟩
    · exact ⟨4, hmem 4 (by rw [hcoord 4]; simp [mats]; linarith)⟩
    · exact ⟨5, hmem 5 (by rw [hcoord 5]; simp [mats]; linarith)⟩
  calc sphereMu Set.univ
      ≤ ∑ k : Fin 6, sphereMu (so3IsoSphere (mats k) '' topCap) :=
        (measure_mono hcov).trans (measure_iUnion_fintype_le _ _)
    _ = ∑ _ : Fin 6, sphereMu topCap :=
        Finset.sum_congr rfl fun k _ => (so3IsoSphere (mats k)).hausdorffMeasure_image 2 topCap
    _ < ⊤ := ENNReal.sum_lt_top.mpr fun _ _ => htop_lt

lemma isOpenPosMeasure_sphereMu : sphereMu.IsOpenPosMeasure := by
  refine ⟨fun U hU hne => ?_⟩
  obtain ⟨ω₀, hω₀⟩ := hne
  obtain ⟨R, hR⟩ := so3_transitive ω₀
  let V : Set Sphere2 := so3IsoSphere R ⁻¹' U
  have hV_open : IsOpen V := hU.preimage (so3IsoSphere R).continuous
  have hnp : northPole ∈ V := by change so3IsoSphere R northPole ∈ U; rw [hR]; exact hω₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open northPole hnp
  let r : ℝ := min (1 / 2) (ε / 4)
  have hr : 0 < r := lt_min (by norm_num) (by linarith)
  have hsub : capChart '' Metric.ball (0 : ℝ × ℝ) r ⊆ V := by
    rintro _ ⟨p, hp, rfl⟩
    apply hball
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def] at hp
    simp only [Real.norm_eq_abs, max_lt_iff] at hp
    have hpr : p.1 ^ 2 + p.2 ^ 2 ≤ 3 / 4 := by
      have hr1 : r ≤ 1 / 2 := min_le_left _ _
      have h1 : p.1 ^ 2 ≤ (1 / 2) ^ 2 := by
        rw [← sq_abs p.1]; nlinarith [abs_nonneg p.1, hp.1, hr1]
      have h2 : p.2 ^ 2 ≤ (1 / 2) ^ 2 := by
        rw [← sq_abs p.2]; nlinarith [abs_nonneg p.2, hp.2, hr1]
      linarith
    have h0 : (0 : ℝ) ^ 2 + 0 ^ 2 ≤ 3 / 4 := by norm_num
    have hzp : Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2) ≤ 1 :=
      Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])
    have hzp_lo : 1 - (p.1 ^ 2 + p.2 ^ 2) ≤ Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2) := by
      have h01 : 0 ≤ 1 - p.1 ^ 2 - p.2 ^ 2 := by linarith
      have h11 : 1 - p.1 ^ 2 - p.2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      nlinarith [Real.sq_sqrt h01, Real.sqrt_nonneg (1 - p.1 ^ 2 - p.2 ^ 2)]
    have hsq : dist (capChart p) northPole ^ 2 < ε ^ 2 := by
      change ‖(capChart p).1 - northPole.1‖ ^ 2 < ε ^ 2
      rw [r3_norm_sq]
      simp only [capChart, dif_pos hpr, mkSphere, northPole, PiLp.sub_apply,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero]
      have hre : r ≤ ε / 4 := min_le_right _ _
      have hp1 : p.1 ^ 2 < r ^ 2 := by rw [← sq_abs p.1]; nlinarith [abs_nonneg p.1, hp.1]
      have hp2 : p.2 ^ 2 < r ^ 2 := by rw [← sq_abs p.2]; nlinarith [abs_nonneg p.2, hp.2]
      have hzr : (Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2) - 1) ^ 2 ≤ (2 * r ^ 2) ^ 2 := by
        nlinarith
      have hr1 : r ≤ 1 / 2 := min_le_left _ _
      nlinarith
    rw [Metric.mem_ball]
    nlinarith [dist_nonneg (x := capChart p) (y := northPole)]
  let proj : Sphere2 → ℝ × ℝ := fun ω => (ω.1 0, ω.1 1)
  have hproj_lip : LipschitzWith 1 proj := LipschitzWith.of_dist_le_mul fun ω₁ ω₂ => by
    rw [NNReal.coe_one, one_mul, Prod.dist_eq, max_le_iff]
    have hsq : (ω₁.1 0 - ω₂.1 0) ^ 2 + (ω₁.1 1 - ω₂.1 1) ^ 2 ≤ dist ω₁ ω₂ ^ 2 := by
      have : dist ω₁ ω₂ ^ 2 =
          (ω₁.1 0 - ω₂.1 0) ^ 2 + (ω₁.1 1 - ω₂.1 1) ^ 2 + (ω₁.1 2 - ω₂.1 2) ^ 2 := by
        change ‖ω₁.1 - ω₂.1‖ ^ 2 = _; rw [r3_norm_sq]; simp [add_assoc]
      nlinarith [sq_nonneg (ω₁.1 2 - ω₂.1 2)]
    refine ⟨?_, ?_⟩ <;> simp only [Real.dist_eq]
    · have : |ω₁.1 0 - ω₂.1 0| ^ 2 ≤ dist ω₁ ω₂ ^ 2 := by
        rw [sq_abs]; nlinarith [sq_nonneg (ω₁.1 1 - ω₂.1 1)]
      nlinarith [dist_nonneg (x := ω₁) (y := ω₂), abs_nonneg (ω₁.1 0 - ω₂.1 0)]
    · have : |ω₁.1 1 - ω₂.1 1| ^ 2 ≤ dist ω₁ ω₂ ^ 2 := by
        rw [sq_abs]; nlinarith [sq_nonneg (ω₁.1 0 - ω₂.1 0)]
      nlinarith [dist_nonneg (x := ω₁) (y := ω₂), abs_nonneg (ω₁.1 1 - ω₂.1 1)]
  have hball_sub : Metric.ball (0 : ℝ × ℝ) r ⊆ proj '' V := fun p hp => by
    refine ⟨capChart p, hsub ⟨p, hp, rfl⟩, ?_⟩
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def] at hp
    simp only [Real.norm_eq_abs, max_lt_iff] at hp
    have hr1 : r ≤ 1 / 2 := min_le_left _ _
    have hpr : p.1 ^ 2 + p.2 ^ 2 ≤ 3 / 4 := by
      have h1 : p.1 ^ 2 ≤ (1 / 2) ^ 2 := by rw [← sq_abs p.1]; nlinarith [abs_nonneg p.1]
      have h2 : p.2 ^ 2 ≤ (1 / 2) ^ 2 := by rw [← sq_abs p.2]; nlinarith [abs_nonneg p.2]
      linarith
    simp [proj, capChart, dif_pos hpr, mkSphere]
  have hpos : 0 < (Measure.hausdorffMeasure 2 : Measure (ℝ × ℝ)) (Metric.ball 0 r) := by
    rw [hausdorffMeasure_prod_real]
    exact Metric.measure_ball_pos volume 0 hr
  have hle : (Measure.hausdorffMeasure 2 : Measure (ℝ × ℝ)) (Metric.ball 0 r) ≤ sphereMu U := by
    calc (Measure.hausdorffMeasure 2 : Measure (ℝ × ℝ)) (Metric.ball 0 r)
        ≤ (Measure.hausdorffMeasure 2 : Measure (ℝ × ℝ)) (proj '' V) := measure_mono hball_sub
      _ ≤ ((1 : ℝ≥0) : ℝ≥0∞) ^ (2 : ℝ) * sphereMu V :=
          hproj_lip.hausdorffMeasure_image_le (by norm_num) V
      _ = sphereMu V := by simp
      _ = sphereMu U := (so3IsoSphere R).hausdorffMeasure_preimage 2 U
  exact (lt_of_lt_of_le hpos hle).ne'

lemma sphereMu_univ_pos : 0 < sphereMu Set.univ := by
  have := isOpenPosMeasure_sphereMu
  exact isOpen_univ.measure_pos sphereMu ⟨northPole, trivial⟩

lemma sphereMu_univ_ne_top : sphereMu Set.univ ≠ ⊤ := measure_ne_top sphereMu Set.univ

lemma eq_of_ae_eq_continuous {f g : C(Sphere2, ℂ)} (h : f =ᵐ[sphereMu] g) : f = g := by
  have := isOpenPosMeasure_sphereMu
  ext ω
  by_contra hne
  let U : Set Sphere2 := {x | f x ≠ g x}
  have hUo : IsOpen U := isOpen_ne_fun f.continuous g.continuous
  have hpos : 0 < sphereMu U := hUo.measure_pos sphereMu ⟨ω, hne⟩
  have hzero : sphereMu U = 0 := h
  exact hpos.ne' hzero

/-- Integrating `f (R⁻¹ ω)` over normalized Haar measure on `SO(3)` recovers the sphere integral. -/
lemma haar_orbit_lintegral (ν : Measure SO3) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    {f : Sphere2 → ℝ≥0∞} (hf : Measurable f) (ω₀ : Sphere2) :
    (∫⁻ R : SO3, f ((so3IsoSphere R).symm ω₀) ∂ν) * sphereMu Set.univ =
      ∫⁻ x : Sphere2, f x ∂sphereMu := by
  have hindep : ∀ ω : Sphere2,
      (∫⁻ R : SO3, f ((so3IsoSphere R).symm ω) ∂ν) =
      ∫⁻ R : SO3, f ((so3IsoSphere R).symm ω₀) ∂ν := fun ω => by
    obtain ⟨g₁, rfl⟩ := so3_transitive ω
    obtain ⟨g₀, rfl⟩ := so3_transitive ω₀
    let g : SO3 := g₁ * g₀⁻¹
    have hmap : ∀ R : SO3, (so3IsoSphere (g * R)).symm (so3IsoSphere g₁ northPole) =
        (so3IsoSphere R).symm (so3IsoSphere g₀ northPole) := fun R => by
      apply Subtype.ext
      change so3Act (g * R)⁻¹ (so3Act g₁ northPole.1) = so3Act R⁻¹ (so3Act g₀ northPole.1)
      rw [← so3Act_mul, ← so3Act_mul]
      have hgrp : (g * R)⁻¹ * g₁ = R⁻¹ * g₀ := by simp [g, mul_inv_rev, mul_assoc]
      rw [hgrp]
    have hmp : MeasurePreserving (fun R : SO3 => g * R) ν ν :=
      ⟨measurable_const_mul g, map_mul_left_eq_self ν g⟩
    have hm : Measurable (fun R : SO3 => f ((so3IsoSphere R).symm (so3IsoSphere g₁ northPole))) :=
      hf.comp (continuous_iff_continuousAt.mpr fun R => by
        have hc : Continuous (fun S : SO3 =>
            (⟨so3Act S⁻¹ (so3IsoSphere g₁ northPole).1,
              so3Act_mem_sphere S⁻¹ _⟩ : Sphere2)) :=
          Continuous.subtype_mk
            (continuous_so3Act.comp (continuous_inv.prodMk continuous_const)) _
        exact hc.continuousAt).measurable
    rw [← hmp.lintegral_comp hm]
    exact lintegral_congr fun R => congrArg f (hmap R)
  have hjoint : Measurable (fun p : SO3 × Sphere2 => f ((so3IsoSphere p.1).symm p.2)) := by
    refine hf.comp (Continuous.measurable ?_)
    exact Continuous.subtype_mk
      (continuous_so3Act.comp ((continuous_inv.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))) _
  calc (∫⁻ R : SO3, f ((so3IsoSphere R).symm ω₀) ∂ν) * sphereMu Set.univ
      = ∫⁻ ω : Sphere2, (∫⁻ R : SO3, f ((so3IsoSphere R).symm ω) ∂ν) ∂sphereMu := by
          simp_rw [hindep]; rw [lintegral_const]
    _ = ∫⁻ R : SO3, (∫⁻ ω : Sphere2, f ((so3IsoSphere R).symm ω) ∂sphereMu) ∂ν :=
          (lintegral_lintegral_swap hjoint.aemeasurable).symm
    _ = ∫⁻ _ : SO3, (∫⁻ x : Sphere2, f x ∂sphereMu) ∂ν :=
          lintegral_congr fun R =>
            (so3_measurePreserving R⁻¹).lintegral_comp hf
    _ = ∫⁻ x : Sphere2, f x ∂sphereMu := by simp

/-! ### Section 2: The Mackey unitary representation of `SE₃` on `L²(S²)` -/

noncomputable def toL2 (φ : C(Sphere2, ℂ)) : L2Sphere :=
  ContinuousMap.toLp 2 sphereMu ℂ φ

lemma toL2_coeFn (φ : C(Sphere2, ℂ)) : (toL2 φ : Sphere2 → ℂ) =ᵐ[sphereMu] φ :=
  ContinuousMap.coeFn_toLp sphereMu φ

lemma memLp_mul_cont (φ : C(Sphere2, ℂ)) (v : L2Sphere) :
    MemLp (fun ω => φ ω * (v : Sphere2 → ℂ) ω) 2 sphereMu :=
  MemLp.mono' ((Lp.memLp v).norm.const_mul ‖φ‖)
    (φ.continuous.aestronglyMeasurable.mul (Lp.memLp v).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm φ ω) (norm_nonneg _))

lemma mulCont_norm_le (φ : C(Sphere2, ℂ)) (v : L2Sphere) :
    ‖(memLp_mul_cont φ v).toLp (fun ω => φ ω * (v : Sphere2 → ℂ) ω)‖ ≤ ‖φ‖ * ‖v‖ := by
  rw [Lp.norm_toLp, Lp.norm_def]
  have hle : eLpNorm (fun ω => φ ω * (v : Sphere2 → ℂ) ω) 2 sphereMu ≤
      ENNReal.ofReal ‖φ‖ * eLpNorm (v : Sphere2 → ℂ) 2 sphereMu := by
    calc eLpNorm (fun ω => φ ω * (v : Sphere2 → ℂ) ω) 2 sphereMu
        ≤ eLpNorm (fun ω => ‖φ‖ * ‖(v : Sphere2 → ℂ) ω‖) 2 sphereMu :=
          eLpNorm_mono fun ω => by
            rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
            exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm φ ω) (norm_nonneg _)
      _ = ENNReal.ofReal ‖φ‖ * eLpNorm (v : Sphere2 → ℂ) 2 sphereMu := by
          change eLpNorm (‖φ‖ • (fun ω => ‖(v : Sphere2 → ℂ) ω‖)) 2 sphereMu = _
          rw [eLpNorm_const_smul (f := fun ω => ‖(v : Sphere2 → ℂ) ω‖) ‖φ‖,
            Real.enorm_eq_ofReal (norm_nonneg φ), eLpNorm_norm]
  have hfin : ENNReal.ofReal ‖φ‖ * eLpNorm (v : Sphere2 → ℂ) 2 sphereMu ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp v).eLpNorm_ne_top
  calc (eLpNorm (fun ω => φ ω * (v : Sphere2 → ℂ) ω) 2 sphereMu).toReal
      ≤ (ENNReal.ofReal ‖φ‖ * eLpNorm (v : Sphere2 → ℂ) 2 sphereMu).toReal :=
        ENNReal.toReal_mono hfin hle
    _ = ‖φ‖ * (eLpNorm (v : Sphere2 → ℂ) 2 sphereMu).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg φ)]

/-- Bounded multiplication operator `v ↦ φ · v` on `L²(S²)` for `φ ∈ C(S², ℂ)`. -/
noncomputable def mulCont (φ : C(Sphere2, ℂ)) : L2Sphere →L[ℂ] L2Sphere :=
  LinearMap.mkContinuous
    { toFun := fun v => (memLp_mul_cont φ v).toLp (fun ω => φ ω * (v : Sphere2 → ℂ) ω)
      map_add' := fun u w => by
        rw [Lp.ext_iff]
        filter_upwards [MemLp.coeFn_toLp (memLp_mul_cont φ (u + w)),
          Lp.coeFn_add ((memLp_mul_cont φ u).toLp _) ((memLp_mul_cont φ w).toLp _),
          MemLp.coeFn_toLp (memLp_mul_cont φ u), MemLp.coeFn_toLp (memLp_mul_cont φ w),
          Lp.coeFn_add u w] with ω h1 h2 h3 h4 h5
        change (memLp_mul_cont φ (u + w)).toLp _ ω = _; dsimp only [Pi.add_apply] at h2 h5; rw [h1, h2, h3, h4, h5, mul_add]
      map_smul' := fun c u => by
        rw [Lp.ext_iff]
        filter_upwards [MemLp.coeFn_toLp (memLp_mul_cont φ (c • u)),
          Lp.coeFn_smul c ((memLp_mul_cont φ u).toLp _),
          MemLp.coeFn_toLp (memLp_mul_cont φ u), Lp.coeFn_smul c u] with ω h1 h2 h3 h4
        change (memLp_mul_cont φ (c • u)).toLp _ ω = ((c • (memLp_mul_cont φ u).toLp _ : L2Sphere) : Sphere2 → ℂ) ω; dsimp only [Pi.smul_apply, smul_eq_mul] at h2 h4; rw [h1, h2, h3, h4]; ring }
    ‖φ‖ (mulCont_norm_le φ)

lemma mulCont_coeFn (φ : C(Sphere2, ℂ)) (v : L2Sphere) :
    (mulCont φ v : Sphere2 → ℂ) =ᵐ[sphereMu] fun ω => φ ω * (v : Sphere2 → ℂ) ω :=
  MemLp.coeFn_toLp (memLp_mul_cont φ v)

lemma opNorm_mulCont_le (φ : C(Sphere2, ℂ)) : ‖mulCont φ‖ ≤ ‖φ‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg φ) _

lemma mulCont_mul (φ ψ : C(Sphere2, ℂ)) (v : L2Sphere) :
    mulCont (φ * ψ) v = mulCont φ (mulCont ψ v) := by
  rw [Lp.ext_iff]
  filter_upwards [mulCont_coeFn (φ * ψ) v, mulCont_coeFn φ (mulCont ψ v),
    mulCont_coeFn ψ v] with ω h1 h2 h3
  rw [h1, h2, h3, ContinuousMap.mul_apply, mul_assoc]

lemma mulCont_sub (φ ψ : C(Sphere2, ℂ)) (v : L2Sphere) :
    mulCont φ v - mulCont ψ v = mulCont (φ - ψ) v := by
  rw [Lp.ext_iff]
  filter_upwards [Lp.coeFn_sub (mulCont φ v) (mulCont ψ v), mulCont_coeFn φ v,
    mulCont_coeFn ψ v, mulCont_coeFn (φ - ψ) v] with ω h1 h2 h3 h4
  dsimp only [Pi.sub_apply] at h1; rw [h1, h2, h3, h4, ContinuousMap.sub_apply, sub_mul]

lemma mulCont_one (v : L2Sphere) : mulCont 1 v = v := by
  rw [Lp.ext_iff]
  filter_upwards [mulCont_coeFn 1 v] with ω h1
  simp [h1]

lemma mulCont_toL2 (φ ψ : C(Sphere2, ℂ)) : mulCont φ (toL2 ψ) = toL2 (φ * ψ) := by
  rw [Lp.ext_iff]
  filter_upwards [mulCont_coeFn φ (toL2 ψ), toL2_coeFn ψ, toL2_coeFn (φ * ψ)] with ω h1 h2 h3
  simp [h1, h2, h3]

noncomputable def phaseFun (a : R3) : C(Sphere2, ℂ) :=
  ⟨fun ω => Complex.exp ((((inner ℝ a ω.1) : ℝ) : ℂ) * Complex.I),
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_subtype_val)).mul continuous_const)⟩

lemma phaseFun_norm (a : R3) (ω : Sphere2) : ‖phaseFun a ω‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma phaseFun_zero : phaseFun 0 = 1 := by ext ω; simp [phaseFun]

lemma phaseFun_add (a b : R3) : phaseFun (a + b) = phaseFun a * phaseFun b := by
  ext ω; simp [phaseFun, inner_add_left, add_mul, Complex.exp_add]

lemma phaseFun_neg (a : R3) : phaseFun (-a) = star (phaseFun a) := by
  ext ω
  change Complex.exp ((((inner ℝ (-a) ω.1) : ℝ) : ℂ) * Complex.I) =
    (starRingEnd ℂ) (Complex.exp ((((inner ℝ a ω.1) : ℝ) : ℂ) * Complex.I))
  rw [← Complex.exp_conj]
  simp [inner_neg_left]

noncomputable def phaseLIE (a : R3) : L2Sphere ≃ₗᵢ[ℂ] L2Sphere where
  toLinearEquiv :=
    { toLinearMap := (mulCont (phaseFun a)).toLinearMap
      invFun := mulCont (phaseFun (-a))
      left_inv := fun v => by change mulCont (phaseFun (-a)) (mulCont (phaseFun a) v) = v; rw [← mulCont_mul, ← phaseFun_add, neg_add_cancel, phaseFun_zero, mulCont_one]
      right_inv := fun v => by change mulCont (phaseFun a) (mulCont (phaseFun (-a)) v) = v; rw [← mulCont_mul, ← phaseFun_add, add_neg_cancel, phaseFun_zero, mulCont_one] }
  norm_map' v := by
    apply le_antisymm
    · have h1 : ‖phaseFun a‖ ≤ 1 :=
        (ContinuousMap.norm_le _ zero_le_one).mpr fun ω => (phaseFun_norm a ω).le
      exact (mulCont_norm_le (phaseFun a) v).trans (by simpa using mul_le_mul_of_nonneg_right h1 (norm_nonneg v))
    · have h1 : ‖phaseFun (-a)‖ ≤ 1 :=
        (ContinuousMap.norm_le _ zero_le_one).mpr fun ω => (phaseFun_norm (-a) ω).le
      calc ‖v‖ = ‖mulCont (phaseFun (-a)) (mulCont (phaseFun a) v)‖ := by
              rw [← mulCont_mul, ← phaseFun_add, neg_add_cancel, phaseFun_zero, mulCont_one]
        _ ≤ 1 * ‖mulCont (phaseFun a) v‖ :=
              (mulCont_norm_le _ _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
        _ = ‖mulCont (phaseFun a) v‖ := one_mul _

lemma memLp_rot (R : SO3) (v : L2Sphere) :
    MemLp (fun ω => (v : Sphere2 → ℂ) (so3IsoSphere R⁻¹ ω)) 2 sphereMu :=
  (Lp.memLp v).comp_measurePreserving (so3_measurePreserving R⁻¹)

noncomputable def rotRaw (R : SO3) (v : L2Sphere) : L2Sphere :=
  (memLp_rot R v).toLp (fun ω => (v : Sphere2 → ℂ) (so3IsoSphere R⁻¹ ω))

lemma rotRaw_coeFn (R : SO3) (v : L2Sphere) :
    (rotRaw R v : Sphere2 → ℂ) =ᵐ[sphereMu] fun ω => (v : Sphere2 → ℂ) (so3IsoSphere R⁻¹ ω) :=
  MemLp.coeFn_toLp (memLp_rot R v)

lemma rotRaw_norm (R : SO3) (v : L2Sphere) : ‖rotRaw R v‖ = ‖v‖ := by
  rw [rotRaw, Lp.norm_toLp, Lp.norm_def]
  exact congrArg ENNReal.toReal
    (eLpNorm_comp_measurePreserving (Lp.memLp v).aestronglyMeasurable (so3_measurePreserving R⁻¹))

lemma rotRaw_comp (R S : SO3) (v : L2Sphere) : rotRaw (R * S) v = rotRaw R (rotRaw S v) := by
  rw [Lp.ext_iff]
  filter_upwards [rotRaw_coeFn (R * S) v, rotRaw_coeFn R (rotRaw S v),
    (so3_measurePreserving R⁻¹).quasiMeasurePreserving.ae_eq_comp (rotRaw_coeFn S v)] with ω h1 h2 h3
  have heq : so3IsoSphere (R * S)⁻¹ ω = so3IsoSphere S⁻¹ (so3IsoSphere R⁻¹ ω) :=
    Subtype.ext (by simp [so3IsoSphere, mul_inv_rev, so3Act_mul])
  rw [h1, h2]; dsimp only [Function.comp_apply] at h3; rw [h3, heq]

lemma rotRaw_one (v : L2Sphere) : rotRaw 1 v = v := by
  rw [Lp.ext_iff]
  filter_upwards [rotRaw_coeFn 1 v] with ω h1
  have heq : so3IsoSphere (1 : SO3)⁻¹ ω = ω := Subtype.ext (by simp [so3IsoSphere, so3Act_one])
  rw [h1, heq]

/-- Unitary rotation operator `(rotLIE R v)(ω) = v(R⁻¹ ω)` on `L²(S²)`. -/
noncomputable def rotLIE (R : SO3) : L2Sphere ≃ₗᵢ[ℂ] L2Sphere where
  toLinearEquiv :=
    { toLinearMap :=
        { toFun := rotRaw R
          map_add' := fun u w => by
            rw [Lp.ext_iff]
            filter_upwards [rotRaw_coeFn R (u + w), Lp.coeFn_add (rotRaw R u) (rotRaw R w),
              rotRaw_coeFn R u, rotRaw_coeFn R w,
              (so3_measurePreserving R⁻¹).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add u w)]
              with ω h1 h2 h3 h4 h5
            change (rotRaw R (u + w) : Sphere2 → ℂ) ω = ((rotRaw R u + rotRaw R w : L2Sphere) : Sphere2 → ℂ) ω; rw [h1, h2]; dsimp only [Pi.add_apply, Function.comp_apply] at h5 ⊢; rw [h5, h3, h4]
          map_smul' := fun c u => by
            rw [Lp.ext_iff]
            filter_upwards [rotRaw_coeFn R (c • u), Lp.coeFn_smul c (rotRaw R u),
              rotRaw_coeFn R u,
              (so3_measurePreserving R⁻¹).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c u)]
              with ω h1 h2 h3 h4
            change (rotRaw R (c • u) : Sphere2 → ℂ) ω = ((c • rotRaw R u : L2Sphere) : Sphere2 → ℂ) ω; rw [h1, h2]; dsimp only [Pi.smul_apply, Function.comp_apply] at h4 ⊢; rw [h4, h3] }
      invFun := rotRaw R⁻¹
      left_inv := fun v => by rw [← rotRaw_comp, inv_mul_cancel, rotRaw_one]
      right_inv := fun v => by rw [← rotRaw_comp, mul_inv_cancel, rotRaw_one] }
  norm_map' := rotRaw_norm R

lemma rotLIE_coeFn (R : SO3) (v : L2Sphere) :
    (rotLIE R v : Sphere2 → ℂ) =ᵐ[sphereMu] fun ω => (v : Sphere2 → ℂ) (so3IsoSphere R⁻¹ ω) :=
  rotRaw_coeFn R v

lemma rotLIE_toL2 (R : SO3) (φ : C(Sphere2, ℂ)) :
    rotLIE R (toL2 φ) = toL2 (φ.comp ⟨so3IsoSphere R⁻¹, (so3IsoSphere R⁻¹).continuous⟩) := by
  rw [Lp.ext_iff]
  filter_upwards [rotLIE_coeFn R (toL2 φ),
    (so3_measurePreserving R⁻¹).quasiMeasurePreserving.ae_eq_comp (toL2_coeFn φ),
    toL2_coeFn (φ.comp ⟨so3IsoSphere R⁻¹, (so3IsoSphere R⁻¹).continuous⟩)] with ω h1 h2 h3
  exact (h1.trans h2).trans h3.symm

lemma rotLIE_one (v : L2Sphere) : rotLIE 1 v = v := by
  rw [Lp.ext_iff]
  filter_upwards [rotLIE_coeFn 1 v] with ω h
  have : so3IsoSphere (1 : SO3)⁻¹ ω = ω := Subtype.ext (by simp [so3IsoSphere, so3Act_one])
  rw [h, this]

lemma rotLIE_mul (R S : SO3) (v : L2Sphere) : rotLIE (R * S) v = rotLIE R (rotLIE S v) := by
  rw [Lp.ext_iff]
  filter_upwards [rotLIE_coeFn (R * S) v, rotLIE_coeFn R (rotLIE S v),
    (so3_measurePreserving R⁻¹).quasiMeasurePreserving.ae_eq_comp (rotLIE_coeFn S v)] with ω h1 h2 h3
  have : so3IsoSphere (R * S)⁻¹ ω = so3IsoSphere S⁻¹ (so3IsoSphere R⁻¹ ω) :=
    Subtype.ext (by simp [so3IsoSphere, mul_inv_rev, so3Act_mul])
  rw [h1, h2]; dsimp only [Function.comp_apply] at h3; rw [h3, this]

lemma rotLIE_phase (R : SO3) (a : R3) (v : L2Sphere) :
    rotLIE R (phaseLIE a v) = phaseLIE (so3Act R a) (rotLIE R v) := by
  rw [Lp.ext_iff]
  filter_upwards [rotLIE_coeFn R (phaseLIE a v),
    (so3_measurePreserving R⁻¹).quasiMeasurePreserving.ae_eq_comp
      (mulCont_coeFn (phaseFun a) v),
    mulCont_coeFn (phaseFun (so3Act R a)) (rotLIE R v),
    rotLIE_coeFn R v] with ω h1 h2 h3 h4
  have hph : phaseFun a (so3IsoSphere R⁻¹ ω) = phaseFun (so3Act R a) ω := by
    have hin : inner ℝ a (so3Act R⁻¹ ω.1) = inner ℝ (so3Act R a) ω.1 := by
      rw [← so3Act_inner R a (so3Act R⁻¹ ω.1), ← so3Act_mul, mul_inv_cancel, so3Act_one]
    change Complex.exp (((inner ℝ a (so3Act R⁻¹ ω.1) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((inner ℝ (so3Act R a) ω.1 : ℝ) : ℂ) * Complex.I)
    rw [hin]
  calc (rotLIE R (phaseLIE a v) : Sphere2 → ℂ) ω
      = phaseFun a (so3IsoSphere R⁻¹ ω) * (v : Sphere2 → ℂ) (so3IsoSphere R⁻¹ ω) := h1.trans h2
    _ = phaseFun (so3Act R a) ω * (rotLIE R v : Sphere2 → ℂ) ω := by rw [hph, h4]
    _ = (phaseLIE (so3Act R a) (rotLIE R v) : Sphere2 → ℂ) ω := h3.symm

/-- The spin-0, unit-momentum Mackey unitary representation of `SE₃` on `L²(S²)`:
`(mackeyRep (a, R) f)(ω) = exp(i ⟪a, ω⟫) f(R⁻¹ ω)`. -/
noncomputable def mackeyRep (g : SE3) : L2Sphere ≃ₗᵢ[ℂ] L2Sphere :=
  (rotLIE g.2).trans (phaseLIE g.1)

lemma mackeyRep_apply (g : SE3) (v : L2Sphere) :
    mackeyRep g v = mulCont (phaseFun g.1) (rotLIE g.2 v) := rfl

lemma norm_toL2_le (φ : C(Sphere2, ℂ)) :
    ‖toL2 φ‖ ≤ (sphereMu Set.univ).toReal ^ ((1 : ℝ) / 2) * ‖φ‖ := by
  have := mulCont_norm_le φ (toL2 1)
  have h1 : (memLp_mul_cont φ (toL2 1)).toLp (fun ω => φ ω * (toL2 1 : Sphere2 → ℂ) ω) = toL2 φ := by
    simpa [mulCont] using mulCont_toL2 φ 1
  rw [h1] at this
  have hn1 : ‖toL2 1‖ = (sphereMu Set.univ).toReal ^ ((1 : ℝ) / 2) := by
    rw [Lp.norm_def, eLpNorm_congr_ae (toL2_coeFn 1)]
    change (eLpNorm (fun _ : Sphere2 => (1 : ℂ)) 2 sphereMu).toReal = _
    rw [eLpNorm_const (1 : ℂ) (by norm_num) (fun h => sphereMu_univ_pos.ne' (by simp [h]))]
    simp [ENNReal.toReal_rpow]
  rw [hn1, mul_comm] at this
  exact this

lemma mackeyRep_isUnitaryRep : IsUnitaryRep L2Sphere mackeyRep := by
  refine ⟨?_, ?_, ?_⟩
  · ext1 v
    simp [mackeyRep, se3One, rotLIE_one, phaseLIE, phaseFun_zero, mulCont_one]
  · intro g h v
    change phaseLIE (g.1 + so3Act g.2 h.1) (rotLIE (g.2 * h.2) v) =
      phaseLIE g.1 (rotLIE g.2 (phaseLIE h.1 (rotLIE h.2 v)))
    rw [rotLIE_phase, rotLIE_mul]
    change mulCont (phaseFun (g.1 + so3Act g.2 h.1)) _ =
      mulCont (phaseFun g.1) (mulCont (phaseFun (so3Act g.2 h.1)) _)
    rw [← mulCont_mul, phaseFun_add]
  · intro v
    rw [continuous_iff_continuousAt]; intro g₀
    change Tendsto (fun g : SE3 => mackeyRep g v) (𝓝 g₀) (𝓝 (mackeyRep g₀ v))
    rw [Metric.tendsto_nhds]; intro ε hε
    let C : ℝ := (sphereMu Set.univ).toReal ^ ((1 : ℝ) / 2) + 1
    have hC : 0 < C := by positivity
    -- Approximate `v` in `L²(S²)` within `ε / 3` by `toL2 φ` for some `φ ∈ C(S², ℂ)`
    have hdense : DenseRange (ContinuousMap.toLp (E := ℂ) 2 sphereMu ℂ) := ContinuousMap.toLp_denseRange ℂ sphereMu ℂ (by norm_num)
    rw [Metric.denseRange_iff] at hdense
    obtain ⟨φ, hφ⟩ := hdense v (ε / 3) (by linarith)
    -- `g ↦ mackeyRep g (toL2 φ) = toL2 (ψ g)` is continuous because `(g, ω) ↦ ψ g ω` is continuous
    -- on `SE3 × Sphere2` with `Sphere2` compact!
    let F : SE3 × Sphere2 → ℂ := fun p =>
      Complex.exp ((((inner ℝ p.1.1 p.2.1) : ℝ) : ℂ) * Complex.I) *
        φ (so3IsoSphere p.1.2⁻¹ p.2)
    have hF_cont : Continuous F := by
      refine (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        ((continuous_fst.comp continuous_fst).inner
          (continuous_subtype_val.comp continuous_snd))).mul continuous_const)).mul
        (φ.continuous.comp (Continuous.subtype_mk
          (continuous_so3Act.comp ((continuous_inv.comp (continuous_snd.comp continuous_fst)).prodMk
            (continuous_subtype_val.comp continuous_snd))) _))
    let Ψ : SE3 → C(Sphere2, ℂ) := ContinuousMap.curry ⟨F, hF_cont⟩
    have hΨ_cont : Continuous Ψ := (ContinuousMap.curry ⟨F, hF_cont⟩).continuous
    have hΨ_ev := Metric.tendsto_nhds.mp (hΨ_cont.tendsto g₀) (ε / (3 * C))
      (div_pos (by linarith) (by positivity))
    filter_upwards [hΨ_ev] with g hg
    have hto : ∀ x : SE3, mackeyRep x (toL2 φ) = toL2 (Ψ x) := fun x => by
      rw [mackeyRep_apply, rotLIE_toL2, mulCont_toL2]; congr 1
    have hmid : ‖mackeyRep g (toL2 φ) - mackeyRep g₀ (toL2 φ)‖ < ε / 3 := by
      rw [hto g, hto g₀, show toL2 (Ψ g) - toL2 (Ψ g₀) = toL2 (Ψ g - Ψ g₀) from
        (map_sub (ContinuousMap.toLp 2 sphereMu ℂ) _ _).symm]
      have h1 : ‖Ψ g - Ψ g₀‖ < ε / (3 * C) := by simpa [dist_eq_norm] using hg
      have h2 : (sphereMu Set.univ).toReal ^ ((1 : ℝ) / 2) ≤ C := by simp [C]
      calc ‖toL2 (Ψ g - Ψ g₀)‖
          ≤ (sphereMu Set.univ).toReal ^ ((1 : ℝ) / 2) * ‖Ψ g - Ψ g₀‖ := norm_toL2_le _
        _ ≤ C * ‖Ψ g - Ψ g₀‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ < C * (ε / (3 * C)) := mul_lt_mul_of_pos_left h1 hC
        _ = ε / 3 := by field_simp [hC.ne']
    have hφ' : ‖v - toL2 φ‖ < ε / 3 := by simpa only [dist_eq_norm, toL2] using hφ
    have hv1 : ‖mackeyRep g v - mackeyRep g (toL2 φ)‖ < ε / 3 := by
      rwa [← map_sub, LinearIsometryEquiv.norm_map]
    have hv2 : ‖mackeyRep g₀ (toL2 φ) - mackeyRep g₀ v‖ < ε / 3 := by
      rwa [← map_sub, LinearIsometryEquiv.norm_map, norm_sub_rev]
    rw [dist_eq_norm]
    calc ‖mackeyRep g v - mackeyRep g₀ v‖
        = ‖(mackeyRep g v - mackeyRep g (toL2 φ)) +
            (mackeyRep g (toL2 φ) - mackeyRep g₀ (toL2 φ)) +
            (mackeyRep g₀ (toL2 φ) - mackeyRep g₀ v)‖ := by congr 1; abel
      _ ≤ ‖mackeyRep g v - mackeyRep g (toL2 φ)‖ +
            ‖mackeyRep g (toL2 φ) - mackeyRep g₀ (toL2 φ)‖ +
            ‖mackeyRep g₀ (toL2 φ) - mackeyRep g₀ v‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring

lemma mackeyRep_injective : Function.Injective mackeyRep := by
  suffices hker : ∀ g : SE3, mackeyRep g = LinearIsometryEquiv.refl ℂ L2Sphere → g = se3One by
    intro g₁ g₂ h
    let g₁i : SE3 := (-so3Act g₁.2⁻¹ g₁.1, g₁.2⁻¹)
    have h3 : se3Mul g₁i g₁ = se3One :=
      Prod.ext (by simp [g₁i, se3Mul, se3One])
        (by simp [g₁i, se3Mul, se3One])
    have hunit := mackeyRep_isUnitaryRep
    have hrel : mackeyRep (se3Mul g₁i g₂) = LinearIsometryEquiv.refl ℂ L2Sphere := by
      ext1 v
      have h1 := hunit.2.1 g₁i g₂ v
      have h2 := hunit.2.1 g₁i g₁ v
      rw [h1, ← h, ← h2, h3, hunit.1]
    have he := hker (se3Mul g₁i g₂) hrel
    have ha : g₁.1 = g₂.1 ∧ g₁.2 = g₂.2 := by
      have hR : g₁.2⁻¹ * g₂.2 = 1 := congrArg Prod.snd he
      have hR' : g₁.2 = g₂.2 := inv_mul_eq_one.mp hR
      have hA : -so3Act g₁.2⁻¹ g₁.1 + so3Act g₁.2⁻¹ g₂.1 = 0 := congrArg Prod.fst he
      have hA' : so3Act g₁.2⁻¹ (g₂.1 - g₁.1) = 0 := by rw [so3Act_sub]; simpa [sub_eq_add_neg, add_comm] using hA
      have hA'' : g₂.1 - g₁.1 = 0 := by
        have := congrArg (so3Act g₁.2) hA'
        rw [← so3Act_mul, mul_inv_cancel, so3Act_one] at this; simpa [so3Act] using this
      exact ⟨(sub_eq_zero.mp hA'').symm, hR'⟩
    exact Prod.ext ha.1 ha.2
  rintro ⟨a, R⟩ h
  have ha : a = 0 := by
    have h1 := congrArg (fun E : L2Sphere ≃ₗᵢ[ℂ] L2Sphere => E (toL2 1)) h
    simp only [mackeyRep_apply, rotLIE_toL2] at h1
    have hc : (1 : C(Sphere2, ℂ)).comp ⟨so3IsoSphere R⁻¹, (so3IsoSphere R⁻¹).continuous⟩ = 1 := rfl
    rw [hc, mulCont_toL2, mul_one] at h1
    have hph : phaseFun a = 1 :=
      eq_of_ae_eq_continuous ((toL2_coeFn (phaseFun a)).symm.trans (h1 ▸ toL2_coeFn 1))
    by_contra hne
    have hna : 0 < ‖a‖ := norm_pos_iff.mpr hne
    -- Pick a continuous scaling or unit vector `ω = (1/‖a‖) • a` and a perpendicular unit vector:
    -- Since `S²` is path-connected or simply take `t ∈ [0, 1]`, `ω(t) = cos(t) u + sin(t) v ∈ S²`:
    -- `⟪a, ω(t)⟫ = ‖a‖ cos(t)` achieves `min(‖a‖, π)` ∈ (0, π], where `exp(i θ) ≠ 1`!
    let u : Sphere2 := ⟨(‖a‖⁻¹) • a, by simp [norm_smul, inv_mul_cancel₀ hna.ne']⟩
    obtain ⟨Q, hQ⟩ := so3_transitive u
    let v : R3 := so3Act Q (mkSphere 1 0 0 (by norm_num)).1
    have hvu : (inner ℝ u.1 v) = 0 := by
      have hu : u.1 = so3Act Q northPole.1 := congrArg Subtype.val hQ.symm
      rw [hu, so3Act_inner]
      simp [northPole, mkSphere, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_three]
    have hvn : ‖v‖ = 1 := by
      rw [so3Act_norm]; exact mem_sphere_zero_iff_norm.mp (mkSphere 1 0 0 (by norm_num)).2
    have hav : (inner ℝ a v) = 0 := by
      have : a = ‖a‖ • u.1 := by simp [u, smul_smul, mul_inv_cancel₀ hna.ne']
      rw [this, real_inner_smul_left, hvu, mul_zero]
    have hau : (inner ℝ a u.1) = ‖a‖ := by
      simp [u, inner_smul_right]
      field_simp [hna.ne']
    let c : ℝ := min 1 (Real.pi / (2 * ‖a‖))
    have hc0 : 0 < c := lt_min zero_lt_one (div_pos Real.pi_pos (by positivity))
    have hc1 : c ≤ 1 := min_le_left _ _
    let s : ℝ := Real.sqrt (1 - c ^ 2)
    let ω : Sphere2 := ⟨c • u.1 + s • v, by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖c • u.1 + s • v‖ ^ 2 = 1 := by
        have hun : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
        rw [norm_add_sq_real, norm_smul c u.1, norm_smul s v, hvn]
        change (‖c‖ * ‖u.1‖) ^ 2 + 2 * inner ℝ (c • u.1) (s • v) + (‖s‖ * 1) ^ 2 = 1
        rw [hun]
        simp only [real_inner_smul_left, real_inner_smul_right, hvu,
          Real.norm_eq_abs, mul_one, mul_zero, add_zero, sq_abs, s]
        rw [Real.sq_sqrt (by nlinarith [hc0, hc1])]; ring
      nlinarith [norm_nonneg (c • u.1 + s • v)]⟩
    have hθ : (inner ℝ a ω.1) = c * ‖a‖ := by
      simp [ω, inner_add_right, inner_smul_right, hau, hav]
    have hθ_pos : 0 < c * ‖a‖ := mul_pos hc0 hna
    have hθ_le : c * ‖a‖ ≤ Real.pi / 2 := by
      have : c ≤ Real.pi / (2 * ‖a‖) := min_le_right _ _
      calc c * ‖a‖ ≤ (Real.pi / (2 * ‖a‖)) * ‖a‖ := by gcongr
        _ = Real.pi / 2 := by field_simp [hna.ne']
    have hev : phaseFun a ω = 1 := congrArg (fun f : C(Sphere2, ℂ) => f ω) hph
    rw [phaseFun, ContinuousMap.coe_mk, hθ, Complex.exp_eq_one_iff] at hev
    obtain ⟨n, hn⟩ := hev
    have hre : c * ‖a‖ = (n : ℝ) * (2 * Real.pi) := by
      have := congrArg Complex.im hn
      simpa [mul_comm] using this
    rcases lt_trichotomy n 0 with hnneg | rfl | hnpos
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hnneg
      nlinarith [Real.pi_pos]
    · simp only [Int.cast_zero, zero_mul] at hre; linarith
    · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnpos
      nlinarith [Real.pi_pos]
  subst ha
  have hR : R = 1 := by
    have hcoord : ∀ i : Fin 3, so3Act R⁻¹ (EuclideanSpace.single i 1) = EuclideanSpace.single i 1 :=
      fun i => by
        let φ : C(Sphere2, ℂ) := ⟨fun ω => (ω.1 i : ℂ),
          Complex.continuous_ofReal.comp ((continuous_apply i).comp
            ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val))⟩
        have h1 := congrArg (fun E : L2Sphere ≃ₗᵢ[ℂ] L2Sphere => E (toL2 φ)) h
        simp only [mackeyRep_apply, phaseFun_zero, mulCont_one, rotLIE_toL2] at h1
        have hfeq : φ.comp ⟨so3IsoSphere R⁻¹, (so3IsoSphere R⁻¹).continuous⟩ = φ := eq_of_ae_eq_continuous ((toL2_coeFn _).symm.trans (by rw [h1]; exact toL2_coeFn φ))
        ext j
        let φj : C(Sphere2, ℂ) := ⟨fun ω => (ω.1 j : ℂ),
          Complex.continuous_ofReal.comp ((continuous_apply j).comp
            ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val))⟩
        have h1j := congrArg (fun E : L2Sphere ≃ₗᵢ[ℂ] L2Sphere => E (toL2 φj)) h
        simp only [mackeyRep_apply, phaseFun_zero, mulCont_one, rotLIE_toL2] at h1j
        have hfeqj : φj.comp ⟨so3IsoSphere R⁻¹, (so3IsoSphere R⁻¹).continuous⟩ = φj :=
          eq_of_ae_eq_continuous ((toL2_coeFn _).symm.trans (by rw [h1j]; exact toL2_coeFn φj))
        let ωi : Sphere2 := ⟨EuclideanSpace.single i 1, by simp⟩
        exact congrArg (fun f : C(Sphere2, ℂ) => (f ωi).re) hfeqj
    have hRi : R⁻¹ = 1 := by
      apply Subtype.ext; ext i j
      have h1 := congrArg (fun x : R3 => x i) (hcoord j)
      change ((R⁻¹ : SO3).1.mulVec (Pi.single j 1)) i = (Pi.single j (1 : ℝ) : Fin 3 → ℝ) i at h1
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using h1
    exact inv_eq_one.mp hRi
  subst hR; rfl

/-- If an integrable complex function `g` on `S²` integrates to `0` against every continuous
function `φ ∈ C(S², ℂ)`, then `g = 0` a.e. -/
lemma ae_eq_zero_of_forall_cont_integral_eq_zero {g : Sphere2 → ℂ} (hg : Integrable g sphereMu)
    (hzero : ∀ φ : C(Sphere2, ℂ), ∫ ω, φ ω * g ω ∂sphereMu = 0) :
    g =ᵐ[sphereMu] 0 := by
  -- Step 1: `∫ ω in C, g ω = 0` for every closed set `C ⊆ S²` by bounded continuous approximation.
  have hclosed : ∀ C : Set Sphere2, IsClosed C → ∫ ω in C, g ω ∂sphereMu = 0 := fun C hC => by
    rcases C.eq_empty_or_nonempty with rfl | hne
    · simp
    let φ : ℕ → C(Sphere2, ℂ) := fun n =>
      ⟨fun ω => ((max (0 : ℝ) (1 - ((n + 1 : ℕ) : ℝ) * Metric.infDist ω C) : ℝ) : ℂ),
        Complex.continuous_ofReal.comp (continuous_const.max
          (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt C))))⟩
    have hbdd : ∀ (n : ℕ) (ω : Sphere2), ‖φ n ω * g ω‖ ≤ ‖g ω‖ := fun n ω => by
      rw [norm_mul]
      have h0 : 0 ≤ max (0 : ℝ) (1 - ((n + 1 : ℕ) : ℝ) * Metric.infDist ω C) := le_max_left _ _
      have h1 : max (0 : ℝ) (1 - ((n + 1 : ℕ) : ℝ) * Metric.infDist ω C) ≤ 1 :=
        max_le zero_le_one (by nlinarith [Metric.infDist_nonneg (x := ω) (s := C)])
      have hn : ‖φ n ω‖ ≤ 1 := by
        simp only [φ, ContinuousMap.coe_mk, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
        exact h1
      exact (mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans (one_mul _).le
    have hlim : ∀ ω : Sphere2,
        Tendsto (fun n => φ n ω * g ω) atTop (𝓝 (C.indicator g ω)) := fun ω => by
      by_cases hω : ω ∈ C
      · have hd : Metric.infDist ω C = 0 := Metric.infDist_zero_of_mem hω
        have hval : ∀ n, φ n ω * g ω = g ω := fun n => by change (((max (0 : ℝ) (1 - ((n + 1 : ℕ) : ℝ) * Metric.infDist ω C) : ℝ) : ℂ)) * g ω = g ω; rw [hd, mul_zero, sub_zero, max_eq_right zero_le_one, Complex.ofReal_one, one_mul]
        simp_rw [hval, Set.indicator_of_mem hω]; exact tendsto_const_nhds
      · have hd : 0 < Metric.infDist ω C := (hC.notMem_iff_infDist_pos hne).mp hω
        rw [Set.indicator_of_notMem hω]
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist ω C)
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        have hgt : 1 ≤ ((n + 1 : ℕ) : ℝ) * Metric.infDist ω C := by
          have : 1 / Metric.infDist ω C < ((n + 1 : ℕ) : ℝ) :=
            hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
          exact ((div_lt_iff₀ hd).mp this).le
        have hm : max (0 : ℝ) (1 - ((n + 1 : ℕ) : ℝ) * Metric.infDist ω C) = 0 :=
          max_eq_left (by linarith)
        simp only [φ, ContinuousMap.coe_mk, hm, Complex.ofReal_zero, zero_mul]
    have htend : Tendsto (fun n => ∫ ω, φ n ω * g ω ∂sphereMu) atTop
        (𝓝 (∫ ω, C.indicator g ω ∂sphereMu)) :=
      tendsto_integral_of_dominated_convergence (fun ω => ‖g ω‖)
        (fun n => ((φ n).continuous.aestronglyMeasurable.mul hg.aestronglyMeasurable))
        hg.norm (fun n => Filter.Eventually.of_forall (hbdd n))
        (Filter.Eventually.of_forall hlim)
    simp only [hzero] at htend
    rw [← integral_indicator hC.measurableSet]
    exact tendsto_nhds_unique htend tendsto_const_nhds
  -- Step 2: By `generateFrom_isClosed` and `MeasurableSpace.induction_on_inter`, `∫_E g = 0` ∀ E.
  have hall : ∀ E : Set Sphere2, MeasurableSet E → ∫ ω in E, g ω ∂sphereMu = 0 := by
    have htot : ∫ ω, g ω ∂sphereMu = 0 := by simpa using hclosed Set.univ isClosed_univ
    have hopen : ∀ U : Set Sphere2, IsOpen U → ∫ ω in U, g ω ∂sphereMu = 0 := fun U hU => by
      have hadd := integral_add_compl hU.isClosed_compl.measurableSet hg
      rw [hclosed Uᶜ hU.isClosed_compl, zero_add, htot, compl_compl] at hadd
      exact hadd
    have hgen : (inferInstance : MeasurableSpace Sphere2) =
        MeasurableSpace.generateFrom {U : Set Sphere2 | IsOpen U} :=
      BorelSpace.measurable_eq
    intro E hE
    refine MeasurableSpace.induction_on_inter hgen isPiSystem_isOpen (by simp)
      (fun U hU => hopen U hU) ?_ ?_ E hE
    · intro A hA hA0
      have htot : ∫ ω, g ω ∂sphereMu = 0 := by simpa using hclosed Set.univ isClosed_univ
      have hadd := integral_add_compl hA hg
      rw [hA0, zero_add, htot] at hadd
      exact hadd
    · intro f hdisj hf hf0
      rw [integral_iUnion hf hdisj hg.integrableOn]
      simp [hf0]
  have hreal_zero : ∀ (u : Sphere2 → ℝ), Integrable u sphereMu →
      (∀ E, MeasurableSet E → ∫ ω in E, u ω ∂sphereMu = 0) → u =ᵐ[sphereMu] 0 :=
    fun u hu hu0 => by
      let um := hu.aestronglyMeasurable.mk u
      have hum_m : Measurable um := hu.aestronglyMeasurable.measurable_mk
      have hum_ae : u =ᵐ[sphereMu] um := hu.aestronglyMeasurable.ae_eq_mk
      let Ep : Set Sphere2 := {ω | 0 ≤ um ω}
      let En : Set Sphere2 := {ω | um ω ≤ 0}
      have hEp : MeasurableSet Ep := hum_m measurableSet_Ici
      have hEn : MeasurableSet En := hum_m measurableSet_Iic
      have hp0 : u =ᵐ[sphereMu.restrict Ep] 0 := by
        refine (integral_eq_zero_iff_of_nonneg_ae ?_ hu.integrableOn).mp (hu0 Ep hEp)
        exact (ae_restrict_iff' hEp).mpr (hum_ae.mono fun ω h1 h2 => by change 0 ≤ u ω; rw [h1]; exact h2)
      have hn0 : (-u) =ᵐ[sphereMu.restrict En] 0 := by
        refine (integral_eq_zero_iff_of_nonneg_ae ?_ hu.neg.integrableOn).mp
          (by simp [integral_neg, hu0 En hEn])
        exact (ae_restrict_iff' hEn).mpr (hum_ae.mono fun ω h1 h2 => by change 0 ≤ -u ω; rw [h1]; have : um ω ≤ 0 := h2; linarith)
      change ∀ᵐ ω ∂sphereMu.restrict Ep, u ω = 0 at hp0
      change ∀ᵐ ω ∂sphereMu.restrict En, -u ω = 0 at hn0
      rw [ae_restrict_iff' hEp] at hp0
      rw [ae_restrict_iff' hEn] at hn0
      filter_upwards [hp0, hn0] with ω h1 h2
      rcases le_total 0 (um ω) with h | h
      · exact h1 h
      · exact neg_eq_zero.mp (h2 h)
  have hre : (fun ω => (g ω).re) =ᵐ[sphereMu] 0 :=
    hreal_zero _ (Complex.reCLM.integrable_comp hg) fun E hE => by
      exact (Complex.reCLM.integral_comp_comm (hg.restrict (s := E))).trans (by rw [hall E hE]; rfl)
  have him : (fun ω => (g ω).im) =ᵐ[sphereMu] 0 :=
    hreal_zero _ (Complex.imCLM.integrable_comp hg) fun E hE => by
      exact (Complex.imCLM.integral_comp_comm (hg.restrict (s := E))).trans (by rw [hall E hE]; rfl)
  filter_upwards [hre, him] with ω hr hi
  exact Complex.ext hr hi

lemma mackeyRep_isIrreducible : IsIrreducibleUnitaryRep L2Sphere mackeyRep := by
  have hnt : Nontrivial L2Sphere := by
    refine ⟨toL2 0, toL2 1, fun h => ?_⟩
    have h01 := eq_of_ae_eq_continuous ((toL2_coeFn 0).symm.trans (h ▸ toL2_coeFn 1))
    have : (0 : ℂ) = 1 := congrArg (fun f : C(Sphere2, ℂ) => f northPole) h01
    exact zero_ne_one this
  refine ⟨hnt, mackeyRep_isUnitaryRep, fun W hW hinv => ?_⟩
  -- The `⋆`-subalgebra generated by `phaseFun a` (`a ∈ ℝ³`) is uniformly dense in `C(S², ℂ)`.
  let B : Subalgebra ℂ C(Sphere2, ℂ) := Algebra.adjoin ℂ (Set.range phaseFun)
  let A : StarSubalgebra ℂ C(Sphere2, ℂ) :=
    { B with
      star_mem' := fun {f} hf => by
        change star f ∈ B
        refine Algebra.adjoin_induction (fun _ hmem => ?_)
          (fun c => by
            have : star (algebraMap ℂ C(Sphere2, ℂ) c) = algebraMap ℂ C(Sphere2, ℂ) (star c) := by
              ext ω; simp
            rw [this]; exact B.algebraMap_mem (star c))
          (fun x y _ _ hx hy => by rw [star_add]; exact B.add_mem hx hy)
          (fun x y _ _ hx hy => by rw [star_mul]; exact B.mul_mem hy hx) hf
        rcases hmem with ⟨a, rfl⟩; rw [← phaseFun_neg]; exact Algebra.subset_adjoin ⟨-a, rfl⟩ }
  have hsep : A.SeparatesPoints := by
    intro ω₁ ω₂ hne
    have hdiff : ω₁.1 - ω₂.1 ≠ 0 := sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hne)
    let a : R3 := ((1 / 2 : ℝ)) • (ω₁.1 - ω₂.1)
    refine ⟨_, ⟨phaseFun a, Algebra.subset_adjoin ⟨a, rfl⟩, rfl⟩, fun heq => ?_⟩
    have hq : phaseFun a ω₁ * (phaseFun a ω₂)⁻¹ = 1 := by
      dsimp only at heq; rw [heq]; exact mul_inv_cancel₀ (by rw [← norm_ne_zero_iff, phaseFun_norm]; exact one_ne_zero)
    have hexp : Complex.exp ((((inner ℝ a (ω₁.1 - ω₂.1)) : ℝ) : ℂ) * Complex.I) = 1 := by
      have : phaseFun a ω₁ * (phaseFun a ω₂)⁻¹ =
          Complex.exp ((((inner ℝ a (ω₁.1 - ω₂.1)) : ℝ) : ℂ) * Complex.I) := by
        simp only [phaseFun, ContinuousMap.coe_mk, ← Complex.exp_neg, ← Complex.exp_add,
          inner_sub_right]
        congr 1; push_cast; ring
      rwa [← this]
    have hval : (inner ℝ a (ω₁.1 - ω₂.1)) = (1 / 2 : ℝ) * ‖ω₁.1 - ω₂.1‖ ^ 2 := by
      simp [a, real_inner_smul_left]
    have hpos : 0 < (inner ℝ a (ω₁.1 - ω₂.1)) := by
      rw [hval]; have := norm_pos_iff.mpr hdiff; positivity
    have hle : (inner ℝ a (ω₁.1 - ω₂.1)) ≤ 2 := by
      have h1 : ‖ω₁.1 - ω₂.1‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by
          rw [mem_sphere_zero_iff_norm.mp ω₁.2, mem_sphere_zero_iff_norm.mp ω₂.2]; norm_num)
      rw [hval]; nlinarith [norm_nonneg (ω₁.1 - ω₂.1)]
    rw [Complex.exp_eq_one_iff] at hexp
    obtain ⟨n, hn⟩ := hexp
    have him : (inner ℝ a (ω₁.1 - ω₂.1)) = (n : ℝ) * (2 * Real.pi) := by
      simpa [mul_comm] using congrArg Complex.im hn
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    rcases lt_trichotomy n 0 with hlt | rfl | hgt
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith
    · simp at him; linarith
    · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt
      nlinarith
  have hdenseA : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hmulA : ∀ φ ∈ (A : Set C(Sphere2, ℂ)), ∀ w ∈ W, mulCont φ w ∈ W := fun φ hφ => by
    refine Algebra.adjoin_induction (fun _ hmem w hw => ?_)
      (fun c w hw => ?_)
      (fun x y _ _ hx hy w hw => ?_)
      (fun x y _ _ hx hy w hw => by rw [mulCont_mul]; exact hx _ (hy w hw)) hφ
    · rcases hmem with ⟨a, rfl⟩
      have := hinv (a, 1) w hw
      simpa [mackeyRep_apply, rotLIE_one] using this
    · have : mulCont (algebraMap ℂ C(Sphere2, ℂ) c) w = c • w := by
        rw [Lp.ext_iff]
        filter_upwards [mulCont_coeFn (algebraMap ℂ C(Sphere2, ℂ) c) w,
          Lp.coeFn_smul c w] with ω h1 h2
        dsimp only [Pi.smul_apply, smul_eq_mul] at h2; rw [h1, h2]; rfl
      rw [this]; exact W.smul_mem c hw
    · have : mulCont (x + y) w = mulCont x w + mulCont y w := by
        rw [Lp.ext_iff]
        filter_upwards [mulCont_coeFn (x + y) w,
          Lp.coeFn_add (mulCont x w) (mulCont y w),
          mulCont_coeFn x w, mulCont_coeFn y w] with ω h1 h2 h3 h4
        dsimp only [Pi.add_apply] at h2; rw [h1, h2, h3, h4, ContinuousMap.add_apply, add_mul]
      rw [this]; exact W.add_mem (hx w hw) (hy w hw)
  have hmulC : ∀ (φ : C(Sphere2, ℂ)), ∀ w ∈ W, mulCont φ w ∈ W := fun φ w hw => by
    have hmem : φ ∈ closure (A : Set C(Sphere2, ℂ)) := by
      have : φ ∈ A.topologicalClosure := hdenseA ▸ trivial
      exact this
    rw [Metric.mem_closure_iff] at hmem
    choose ψ hψA hψd using fun n : ℕ =>
      hmem (1 / ((n + 1 : ℕ) : ℝ)) (one_div_pos.mpr (by exact_mod_cast Nat.succ_pos n))
    have hlim : Tendsto (fun n : ℕ => mulCont (ψ n) w) atTop (𝓝 (mulCont φ w)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (‖w‖ / ε)
      refine ⟨N, fun n hn => ?_⟩
      have hψ : ‖φ - ψ n‖ < 1 / ((n + 1 : ℕ) : ℝ) := by
        simpa only [dist_eq_norm] using hψd n
      rw [dist_eq_norm, norm_sub_rev, mulCont_sub]
      refine (mulCont_norm_le _ _).trans_lt ?_
      refine (mul_le_mul_of_nonneg_right hψ.le (norm_nonneg w)).trans_lt ?_
      have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      rw [one_div, inv_mul_lt_iff₀ hn1]
      have hlt : ‖w‖ / ε < ((n + 1 : ℕ) : ℝ) :=
        hN.trans_le (Nat.cast_le.mpr (Nat.le_succ_of_le hn))
      have hlt' : ‖w‖ < ((n + 1 : ℕ) : ℝ) * ε := (div_lt_iff₀ hε).mp hlt
      linarith
    exact hW.mem_of_tendsto hlim (Filter.Eventually.of_forall fun n => hmulA (ψ n) (hψA n) w hw)
  -- Suppose `W ≠ ⊥`; show `Wᗮ = ⊥`, hence `W = ⊤`.
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · refine Or.inr ?_
    obtain ⟨w₀, hw₀, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hrotW : ∀ R : SO3, rotLIE R w₀ ∈ W := fun R => by
      simpa [mackeyRep_apply, phaseFun_zero, mulCont_one] using hinv (0, R) w₀ hw₀
    have horth_zero : ∀ h ∈ Wᗮ, h = 0 := fun h hh => by
      have hae_prod : ∀ R : SO3,
          (fun ω => (‖(rotLIE R w₀ : Sphere2 → ℂ) ω‖₊ : ℝ≥0∞) *
            (‖(h : Sphere2 → ℂ) ω‖₊ : ℝ≥0∞)) =ᵐ[sphereMu] 0 := fun R => by
        let g : Sphere2 → ℂ := fun ω =>
          (starRingEnd ℂ) ((rotLIE R w₀ : Sphere2 → ℂ) ω) * (h : Sphere2 → ℂ) ω
        have hg : Integrable g sphereMu := by
          have := L2.integrable_inner (𝕜 := ℂ) (rotLIE R w₀) h
          simpa [g, mul_comm] using this
        have hint0 : ∀ φ : C(Sphere2, ℂ), ∫ ω, φ ω * g ω ∂sphereMu = 0 := fun φ => by
          have h0 : ⟪mulCont (star φ) (rotLIE R w₀), h⟫ = 0 :=
            (Submodule.mem_orthogonal W h).mp hh _ (hmulC (star φ) _ (hrotW R))
          rw [L2.inner_def] at h0
          rw [← h0]
          refine integral_congr_ae ?_
          filter_upwards [mulCont_coeFn (star φ) (rotLIE R w₀)] with ω hm
          simp only [g, RCLike.inner_apply, hm, ContinuousMap.star_apply, RCLike.star_def,
            map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
          ring
        filter_upwards [ae_eq_zero_of_forall_cont_integral_eq_zero hg hint0] with ω hω
        simp only [g, Pi.zero_apply, mul_eq_zero, map_eq_zero] at hω
        rcases hω with hw | hhv
        · simp [hw]
        · simp [hhv]
      -- Pick Borel measurable representatives `fw, fh` of `‖w₀ ·‖₊` and `‖h ·‖₊` and use Fubini
      let fw : Sphere2 → ℝ≥0∞ := (Lp.memLp w₀).aestronglyMeasurable.enorm.mk _
      have hfw_m : Measurable fw := (Lp.memLp w₀).aestronglyMeasurable.enorm.measurable_mk
      have hfw_ae : (fun ω => (‖(w₀ : Sphere2 → ℂ) ω‖₊ : ℝ≥0∞)) =ᵐ[sphereMu] fw :=
        (Lp.memLp w₀).aestronglyMeasurable.enorm.ae_eq_mk
      let fh : Sphere2 → ℝ≥0∞ := (Lp.memLp h).aestronglyMeasurable.enorm.mk _
      have hfh_m : Measurable fh := (Lp.memLp h).aestronglyMeasurable.enorm.measurable_mk
      have hfh_ae : (fun ω => (‖(h : Sphere2 → ℂ) ω‖₊ : ℝ≥0∞)) =ᵐ[sphereMu] fh :=
        (Lp.memLp h).aestronglyMeasurable.enorm.ae_eq_mk
      -- Normalized Haar probability measure on compact `SO(3)`
      let K0 : TopologicalSpace.PositiveCompacts SO3 :=
        ⟨⟨Set.univ, isCompact_univ⟩, by rw [interior_univ]; exact ⟨1, trivial⟩⟩
      let ν : Measure SO3 := Measure.haarMeasure K0
      have : IsProbabilityMeasure ν := ⟨Measure.haarMeasure_self⟩
      have hR0 : ∀ R : SO3,
          ∫⁻ ω : Sphere2, fw ((so3IsoSphere R).symm ω) * fh ω ∂sphereMu = 0 := fun R => by
        have hcomp : (fun ω => (‖(rotLIE R w₀ : Sphere2 → ℂ) ω‖₊ : ℝ≥0∞)) =ᵐ[sphereMu]
            fun ω => fw ((so3IsoSphere R).symm ω) := by
          filter_upwards [rotLIE_coeFn R w₀,
            (so3_measurePreserving R⁻¹).quasiMeasurePreserving.ae_eq_comp hfw_ae] with ω h1 h2
          exact (congrArg (fun z : ℂ => (‖z‖₊ : ℝ≥0∞)) h1).trans h2
        have hprod : (fun ω => fw ((so3IsoSphere R).symm ω) * fh ω) =ᵐ[sphereMu] 0 := by
          filter_upwards [hcomp, hfh_ae, hae_prod R] with ω hc hd hp
          exact (congr_arg₂ (· * ·) hc.symm hd.symm).trans hp
        simpa using lintegral_congr_ae hprod
      have hjoint : Measurable (fun p : SO3 × Sphere2 =>
          fw ((so3IsoSphere p.1).symm p.2) * fh p.2) :=
        (hfw_m.comp (Continuous.subtype_mk
          (continuous_so3Act.comp ((continuous_inv.comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd))) _).measurable).mul
          (hfh_m.comp measurable_snd)
      have hprod_zero :
          (∫⁻ x : Sphere2, fw x ∂sphereMu) * (∫⁻ ω : Sphere2, fh ω ∂sphereMu) = 0 := by
        calc (∫⁻ x : Sphere2, fw x ∂sphereMu) * (∫⁻ ω : Sphere2, fh ω ∂sphereMu)
            = ∫⁻ ω : Sphere2, (∫⁻ x : Sphere2, fw x ∂sphereMu) * fh ω ∂sphereMu :=
                (lintegral_const_mul _ hfh_m).symm
          _ = ∫⁻ ω : Sphere2,
                ((∫⁻ R : SO3, fw ((so3IsoSphere R).symm ω) ∂ν) * sphereMu Set.univ) * fh ω
                ∂sphereMu :=
                lintegral_congr fun ω => by rw [haar_orbit_lintegral ν hfw_m ω]
          _ = sphereMu Set.univ *
                ∫⁻ ω : Sphere2, (∫⁻ R : SO3, fw ((so3IsoSphere R).symm ω) * fh ω ∂ν) ∂sphereMu := by
                have hm1 : Measurable (fun ω : Sphere2 =>
                    ∫⁻ R : SO3, fw ((so3IsoSphere R).symm ω) * fh ω ∂ν) :=
                  (hjoint.comp measurable_swap).lintegral_prod_right'
                rw [← lintegral_const_mul _ hm1]
                refine lintegral_congr fun ω => ?_
                have hm2 : Measurable (fun R : SO3 => fw ((so3IsoSphere R).symm ω)) :=
                  hfw_m.comp (Continuous.subtype_mk
                    (continuous_so3Act.comp (continuous_inv.prodMk continuous_const)) _).measurable
                rw [lintegral_mul_const _ hm2]; ring
          _ = sphereMu Set.univ *
                ∫⁻ R : SO3, (∫⁻ ω : Sphere2, fw ((so3IsoSphere R).symm ω) * fh ω ∂sphereMu) ∂ν := by
                have hsw : AEMeasurable (Function.uncurry fun ω (R : SO3) =>
                    fw ((so3IsoSphere R).symm ω) * fh ω) (sphereMu.prod ν) :=
                  (hjoint.comp measurable_swap).aemeasurable
                rw [lintegral_lintegral_swap hsw]
          _ = 0 := by simp only [hR0, lintegral_zero, mul_zero]
      have hw_ne0 : ∫⁻ x : Sphere2, fw x ∂sphereMu ≠ 0 := by
        intro hz
        rw [← lintegral_congr_ae hfw_ae] at hz
        have hz' : ∫⁻ x : Sphere2, ‖(w₀ : Sphere2 → ℂ) x‖ₑ ∂sphereMu = 0 := hz
        rw [lintegral_eq_zero_iff' (Lp.memLp w₀).aestronglyMeasurable.enorm] at hz'
        rename' hz' => hz
        apply hw₀_ne
        rw [Lp.ext_iff]
        filter_upwards [hz, Lp.coeFn_zero ℂ 2 sphereMu] with x hx h0
        rw [h0, Pi.zero_apply]; exact enorm_eq_zero.mp hx
      have hh0 : ∫⁻ ω : Sphere2, fh ω ∂sphereMu = 0 :=
        (mul_eq_zero.mp hprod_zero).resolve_left hw_ne0
      rw [← lintegral_congr_ae hfh_ae] at hh0
      have htmp : ∫⁻ ω : Sphere2, ‖(h : Sphere2 → ℂ) ω‖ₑ ∂sphereMu = 0 := hh0
      rw [lintegral_eq_zero_iff' (Lp.memLp h).aestronglyMeasurable.enorm] at htmp
      clear hh0; rename' htmp => hh0
      rw [Lp.ext_iff]
      filter_upwards [hh0, Lp.coeFn_zero ℂ 2 sphereMu] with ω hω h0
      rw [h0, Pi.zero_apply]; exact enorm_eq_zero.mp hω
    have hWperp : Wᗮ = ⊥ :=
      (Submodule.eq_bot_iff Wᗮ).mpr horth_zero
    have : CompleteSpace W := hW.completeSpace_coe
    rw [← W.orthogonal_orthogonal, hWperp, Submodule.bot_orthogonal_eq_top]

/-! ### Section 3: Degree-filtered spherical polynomials and non-density in `𝓤(L²(S²))` -/

noncomputable def evalSphere (p : MvPolynomial (Fin 3) ℂ) : C(Sphere2, ℂ) :=
  ⟨fun ω => MvPolynomial.eval (fun i : Fin 3 => (ω.1 i : ℂ)) p, by
    have heq : (fun ω : Sphere2 => MvPolynomial.eval (fun i : Fin 3 => (ω.1 i : ℂ)) p) =
        fun ω => ∑ s ∈ p.support, p.coeff s * ∏ i : Fin 3, (ω.1 i : ℂ) ^ s i := by
      funext ω
      conv_lhs => rw [p.as_sum, map_sum]
      exact Finset.sum_congr rfl fun s _ => by
        simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype]
    rw [heq]
    refine continuous_finsetSum _ fun s _ => continuous_const.mul
      (continuous_finsetProd _ fun i _ => Continuous.pow ?_ _)
    exact Complex.continuous_ofReal.comp
      ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val))⟩

noncomputable def evalSphereLM : MvPolynomial (Fin 3) ℂ →ₗ[ℂ] L2Sphere where
  toFun p := toL2 (evalSphere p)
  map_add' p q := by
    have : evalSphere (p + q) = evalSphere p + evalSphere q := by ext ω; simp [evalSphere]
    rw [this]; exact map_add (ContinuousMap.toLp 2 sphereMu ℂ) _ _
  map_smul' c p := by
    have : evalSphere (c • p) = c • evalSphere p := by
      ext ω; simp [evalSphere, Algebra.smul_def]
    rw [this]; exact map_smul (ContinuousMap.toLp 2 sphereMu ℂ) _ _

/-- Subspace of `L²(S²)` spanned by restrictions of polynomials on `ℝ³` of total degree `≤ d`. -/
noncomputable def polySub (d : ℕ) : Submodule ℂ L2Sphere :=
  (MvPolynomial.restrictTotalDegree (Fin 3) ℂ d).map evalSphereLM

lemma mem_rtd {d : ℕ} {p : MvPolynomial (Fin 3) ℂ} :
    p ∈ MvPolynomial.restrictTotalDegree (Fin 3) ℂ d ↔ p.totalDegree ≤ d :=
  MvPolynomial.mem_restrictTotalDegree (Fin 3) d p

lemma polySub_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : polySub d₁ ≤ polySub d₂ :=
  Submodule.map_mono fun _ hp => mem_rtd.mpr (mem_rtd.mp hp |>.trans h)

instance instFiniteDimensionalPolySub (d : ℕ) : FiniteDimensional ℂ (polySub d) := by
  unfold polySub
  -- `restrictTotalDegree (Fin 3) ℂ d` is spanned by finitely many monomials `s` with `∑ s ≤ d`
  let S : Finset (Fin 3 →₀ ℕ) :=
    ((Finset.Iic d ×ˢ (Finset.Iic d ×ˢ Finset.Iic d)).image
      fun t : ℕ × ℕ × ℕ =>
        Finsupp.equivFunOnFinite.symm ![t.1, t.2.1, t.2.2])
  have hle : MvPolynomial.restrictTotalDegree (Fin 3) ℂ d ≤
      Submodule.span ℂ ((fun s => MvPolynomial.monomial s (1 : ℂ)) '' (S : Set (Fin 3 →₀ ℕ))) := by
    intro p hp
    rw [mem_rtd, MvPolynomial.totalDegree] at hp
    rw [p.as_sum]
    refine Submodule.sum_mem _ fun s hs => ?_
    have hsd : s.sum (fun _ e => e) ≤ d := Finset.le_sup hs |>.trans hp
    have hsum : s 0 + s 1 + s 2 ≤ d := by
      have : s.sum (fun _ e => e) = s 0 + s 1 + s 2 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => by rfl), Fin.sum_univ_three]
      linarith
    have hsS : s ∈ S := by
      refine Finset.mem_image.mpr ⟨(s 0, s 1, s 2), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_Iic]
        exact ⟨by omega, by omega, by omega⟩
      · ext i; fin_cases i <;> rfl
    have hmon : MvPolynomial.monomial s (p.coeff s) =
        p.coeff s • MvPolynomial.monomial s (1 : ℂ) := by simp [MvPolynomial.smul_monomial]
    rw [hmon]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hsS, rfl⟩)
  have hfd_span : FiniteDimensional ℂ
      (Submodule.span ℂ ((fun s => MvPolynomial.monomial s (1 : ℂ)) '' (S : Set (Fin 3 →₀ ℕ)))) :=
    FiniteDimensional.span_of_finite ℂ (S.finite_toSet.image _)
  have hfd_res : FiniteDimensional ℂ (MvPolynomial.restrictTotalDegree (Fin 3) ℂ d) :=
    Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  exact Module.Finite.range (evalSphereLM.comp (MvPolynomial.restrictTotalDegree (Fin 3) ℂ d).subtype) |>
    fun h => by
      have heq : (MvPolynomial.restrictTotalDegree (Fin 3) ℂ d).map evalSphereLM =
          LinearMap.range (evalSphereLM.comp (MvPolynomial.restrictTotalDegree (Fin 3) ℂ d).subtype) := by
        ext x; simp
      rwa [heq]

lemma rotLIE_mem_polySub (R : SO3) (d : ℕ) {v : L2Sphere} (hv : v ∈ polySub d) :
    rotLIE R v ∈ polySub d := by
  rcases hv with ⟨p, hp, rfl⟩
  have hp' : p.totalDegree ≤ _ := mem_rtd.mp hp; clear hp; rename' hp' => hp
  let lin : Fin 3 → MvPolynomial (Fin 3) ℂ := fun i =>
    ∑ j : Fin 3, MvPolynomial.C (((R⁻¹ : SO3).1 i j : ℝ) : ℂ) * MvPolynomial.X j
  have hlin_deg : ∀ i, (lin i).totalDegree ≤ 1 := fun i =>
    (MvPolynomial.totalDegree_finsetSum _ _).trans <| Finset.sup_le fun j _ =>
      (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  let q : MvPolynomial (Fin 3) ℂ := MvPolynomial.bind₁ lin p
  have hq_deg : q.totalDegree ≤ d := by
    rw [MvPolynomial.totalDegree] at hp
    have : ∀ (s : Fin 3 →₀ ℕ) (c : ℂ),
        (MvPolynomial.bind₁ lin (MvPolynomial.monomial s c)).totalDegree ≤
          s.sum (fun _ e => e) := fun s c => by
      rw [MvPolynomial.bind₁_monomial]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      calc ∑ i ∈ s.support, (lin i ^ s i).totalDegree
          ≤ ∑ i ∈ s.support, s i * (lin i).totalDegree :=
            Finset.sum_le_sum fun i _ => MvPolynomial.totalDegree_pow _ _
        _ ≤ ∑ i ∈ s.support, s i * 1 :=
            Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hlin_deg i)
        _ = s.sum (fun _ e => e) := by simp [Finsupp.sum]
    conv_lhs => rw [show q = ∑ s ∈ p.support, MvPolynomial.bind₁ lin (MvPolynomial.monomial s (p.coeff s))
      by simp [q, ← map_sum, ← p.as_sum]]
    exact (MvPolynomial.totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun s hs => (this s _).trans ((Finset.le_sup hs).trans hp))
  refine ⟨q, mem_rtd.mpr hq_deg, ?_⟩
  change toL2 (evalSphere q) = rotLIE R (toL2 (evalSphere p))
  rw [rotLIE_toL2]
  congr 1; ext ω
  have hev : ∀ (r : MvPolynomial (Fin 3) ℂ) (f : Fin 3 → ℂ),
      MvPolynomial.eval f r = MvPolynomial.aeval f r := fun _ _ => rfl
  simp only [q, evalSphere, ContinuousMap.coe_mk, ContinuousMap.comp_apply, hev,
    MvPolynomial.aeval_bind₁]
  congr 1; ext i
  rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  have hcoord : ((so3IsoSphere R⁻¹ ω).1.ofLp i : ℝ) = ((R⁻¹ : SO3).1.mulVec ω.1.ofLp) i := rfl
  rw [hcoord]
  simp [lin, Matrix.mulVec, dotProduct]

noncomputable def taylorPoly (a : R3) (K : ℕ) : MvPolynomial (Fin 3) ℂ :=
  let L : MvPolynomial (Fin 3) ℂ :=
    ∑ j : Fin 3, MvPolynomial.C ((a j : ℝ) * Complex.I) * MvPolynomial.X j
  ∑ k ∈ Finset.range (K + 1), MvPolynomial.C (((k.factorial : ℂ))⁻¹) * L ^ k

lemma taylorPoly_totalDegree (a : R3) (K : ℕ) : (taylorPoly a K).totalDegree ≤ K := by
  have hL : (∑ j : Fin 3, (MvPolynomial.C (((a j : ℝ) : ℂ) * Complex.I) * MvPolynomial.X j : MvPolynomial (Fin 3) ℂ)).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_finsetSum _ _).trans <| Finset.sup_le fun j _ =>
      (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans <| Finset.sup_le fun k hk => ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hk
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_pow _ _).trans ((Nat.mul_le_mul_left k hL).trans (by omega))

lemma mulCont_taylor_mem_polySub (a : R3) (K d : ℕ) {v : L2Sphere} (hv : v ∈ polySub d) :
    mulCont (evalSphere (taylorPoly a K)) v ∈ polySub (d + K) := by
  rcases hv with ⟨p, hp, rfl⟩
  have hp' : p.totalDegree ≤ _ := mem_rtd.mp hp; clear hp; rename' hp' => hp
  refine ⟨taylorPoly a K * p, mem_rtd.mpr ?_, ?_⟩
  · exact (MvPolynomial.totalDegree_mul _ _).trans
      ((Nat.add_le_add (taylorPoly_totalDegree a K) hp).trans (Nat.add_comm K d).le)
  · change toL2 (evalSphere (taylorPoly a K * p)) =
      mulCont (evalSphere (taylorPoly a K)) (toL2 (evalSphere p))
    rw [mulCont_toL2]; congr 1; ext ω; simp [evalSphere]

lemma tendsto_phase_sub_taylor (a : R3) :
    Tendsto (fun K : ℕ => ‖phaseFun a - evalSphere (taylorPoly a K)‖) atTop (𝓝 0) := by
  have hsum : Summable (fun k : ℕ => ‖a‖ ^ k / (k.factorial : ℝ)) :=
    Real.summable_pow_div_factorial ‖a‖
  have htail : Tendsto (fun K : ℕ => ∑' k : ℕ, ‖a‖ ^ (k + (K + 1)) / ((k + (K + 1)).factorial : ℝ))
      atTop (𝓝 0) := by
    have ht := hsum.hasSum.tendsto_sum_nat
    have heq : ∀ K : ℕ,
        (∑' k : ℕ, ‖a‖ ^ (k + (K + 1)) / ((k + (K + 1)).factorial : ℝ)) =
        (∑' k : ℕ, ‖a‖ ^ k / (k.factorial : ℝ)) -
          ∑ k ∈ Finset.range (K + 1), ‖a‖ ^ k / (k.factorial : ℝ) := fun K =>
      eq_sub_iff_add_eq'.mpr (Summable.sum_add_tsum_nat_add (K + 1) hsum)
    simp_rw [heq]
    rw [← sub_self (∑' k : ℕ, ‖a‖ ^ k / (k.factorial : ℝ))]; exact tendsto_const_nhds.sub (ht.comp (tendsto_add_atTop_nat 1))
  refine squeeze_zero (fun _ => norm_nonneg _) (fun K => ?_) htail
  refine (ContinuousMap.norm_le _
    (tsum_nonneg fun k => by positivity)).mpr fun ω => ?_
  let z : ℂ := (((inner ℝ a ω.1) : ℝ) : ℂ) * Complex.I
  have hz : ‖z‖ ≤ ‖a‖ := by
    simp only [z, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    calc |(inner ℝ a ω.1)| ≤ ‖a‖ * ‖ω.1‖ := abs_real_inner_le_norm a ω.1
      _ = ‖a‖ := by rw [mem_sphere_zero_iff_norm.mp ω.2, mul_one]
  have hev : evalSphere (taylorPoly a K) ω =
      ∑ k ∈ Finset.range (K + 1), z ^ k / (k.factorial : ℂ) := by
    have hz_eq : (∑ j : Fin 3, ((a j : ℝ) : ℂ) * Complex.I * (ω.1 j : ℂ)) = z := by
      have hin : inner ℝ a ω.1 = a 0 * ω.1 0 + a 1 * ω.1 1 + a 2 * ω.1 2 := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, add_assoc, mul_comm]
      simp only [z, hin, Fin.sum_univ_three]; push_cast; ring
    simp only [evalSphere, ContinuousMap.coe_mk, taylorPoly, map_sum, map_mul, map_pow,
      MvPolynomial.eval_C, MvPolynomial.eval_X, hz_eq, div_eq_inv_mul]
  have hexp : phaseFun a ω = ∑' k : ℕ, z ^ k / (k.factorial : ℂ) := by
    change Complex.exp z = _
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  have hsz : Summable (fun k : ℕ => z ^ k / (k.factorial : ℂ)) :=
    Summable.of_norm_bounded hsum fun k => by
      rw [norm_div, norm_pow, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz k) (Nat.cast_nonneg _)
  have hdiff : phaseFun a ω - evalSphere (taylorPoly a K) ω =
      ∑' k : ℕ, z ^ (k + (K + 1)) / ((k + (K + 1)).factorial : ℂ) := by
    rw [hexp, hev]
    exact (eq_sub_iff_add_eq'.mpr (Summable.sum_add_tsum_nat_add (K + 1) hsz)).symm
  change ‖phaseFun a ω - evalSphere (taylorPoly a K) ω‖ ≤ _
  rw [hdiff]
  have hsn : Summable (fun k : ℕ => ‖z ^ (k + (K + 1)) / ((k + (K + 1)).factorial : ℂ)‖) :=
    (hsz.comp_injective (add_left_injective (K + 1))).norm
  have hst : Summable (fun k : ℕ => ‖a‖ ^ (k + (K + 1)) / ((k + (K + 1)).factorial : ℝ)) :=
    hsum.comp_injective (add_left_injective (K + 1))
  refine (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum (fun k => ?_) hst)
  rw [norm_div, norm_pow, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz _) (Nat.cast_nonneg _)

/-- Strict inclusion `polySub d < polySub (d + 1)` via equatorial Fourier modes `e^{i (d+1) θ}`. -/
lemma not_polySub_succ_le (d : ℕ) : ¬ (polySub (d + 1) ≤ polySub d) := by
  intro hle
  let q : MvPolynomial (Fin 3) ℂ :=
    (MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1) ^ (d + 1)
  have hq_deg : q.totalDegree ≤ d + 1 := by
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    have h1 : (MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1 :
        MvPolynomial (Fin 3) ℂ).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp)
        ((MvPolynomial.totalDegree_mul _ _).trans (by simp)))
    exact (Nat.mul_le_mul_left (d + 1) h1).trans (by simp)
  have hq_mem : evalSphereLM q ∈ polySub d :=
    hle ⟨q, mem_rtd.mpr hq_deg, rfl⟩
  rcases hq_mem with ⟨p, hp, hpq⟩
  have hp' : p.totalDegree ≤ d := mem_rtd.mp hp; clear hp; rename' hp' => hp
  have hfeq : evalSphere p = evalSphere q :=
    eq_of_ae_eq_continuous ((toL2_coeFn _).symm.trans (by have hpq' : toL2 (evalSphere p) = toL2 (evalSphere q) := hpq; rw [hpq']; exact toL2_coeFn _))
  let eqPt : ℝ → Sphere2 := fun θ =>
    mkSphere (Real.cos θ) (Real.sin θ) 0 (by simp [Real.cos_sq_add_sin_sq])
  let eMode : ℤ → ℝ → ℂ := fun m θ => Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)
  have hmode_int : ∀ m : ℤ, m ≠ ((d + 1 : ℕ) : ℤ) →
      ∫ θ in (0 : ℝ)..(2 * Real.pi), eMode m θ * eMode (-((d + 1 : ℕ) : ℤ)) θ = 0 := by
    intro m hm
    let k : ℤ := m - ((d + 1 : ℕ) : ℤ)
    have hk : (k : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hm)) Complex.I_ne_zero
    have hprod : ∀ θ : ℝ, eMode m θ * eMode (-((d + 1 : ℕ) : ℤ)) θ =
        Complex.exp ((k : ℂ) * Complex.I * (θ : ℂ)) := fun θ => by
      simp only [eMode, k, ← Complex.exp_add]; congr 1; push_cast; ring
    simp_rw [hprod]
    rw [integral_exp_mul_complex hk]
    have hper : Complex.exp ((k : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨k, by push_cast; ring⟩
    rw [show (k : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) = (k : ℂ) * Complex.I * (2 * (Real.pi : ℂ)) by push_cast; ring] at hper; simp [hper]
  -- Every monomial of total degree `≤ d` integrates to `0` against `e^{-i(d+1)θ}` on `[0, 2π]`.
  let spanDeg : ℕ → Submodule ℂ (ℝ → ℂ) := fun r =>
    Submodule.span ℂ {f | ∃ m : ℤ, m.natAbs ≤ r ∧ f = eMode m}
  have hcos_sin : ∀ (r : ℕ) (f : ℝ → ℂ), f ∈ spanDeg r →
      (fun θ => (Real.cos θ : ℂ) * f θ) ∈ spanDeg (r + 1) ∧
      (fun θ => (Real.sin θ : ℂ) * f θ) ∈ spanDeg (r + 1) := fun r f hf => by
    refine ⟨?_, ?_⟩
    · refine Submodule.span_induction (p := fun g _ => (fun θ => (Real.cos θ : ℂ) * g θ) ∈ spanDeg (r + 1))
        (fun _ hmem => ?_)
        (by convert (spanDeg (r + 1)).zero_mem using 1; funext θ; simp)
        (fun u v _ _ hu hv => by convert (spanDeg (r + 1)).add_mem hu hv using 1; funext θ; simp [mul_add])
        (fun c u _ hu => by convert (spanDeg (r + 1)).smul_mem c hu using 1; funext θ; simp [mul_left_comm]) hf
      rcases hmem with ⟨m, hm, rfl⟩
      have heq : (fun θ : ℝ => (Real.cos θ : ℂ) * eMode m θ) =
          ((2 : ℂ)⁻¹) • eMode (m + 1) + ((2 : ℂ)⁻¹) • eMode (m - 1) := by
        funext θ
        rw [Complex.ofReal_cos, Complex.cos]
        simp only [eMode, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, add_mul]
        rw [mul_right_comm (Complex.exp _) (2 : ℂ)⁻¹, mul_right_comm (Complex.exp _) (2 : ℂ)⁻¹,
          ← Complex.exp_add, ← Complex.exp_add]
        have h1 : (θ : ℂ) * Complex.I + (m : ℂ) * (θ : ℂ) * Complex.I =
            ((m + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I := by push_cast; ring
        have h2 : -(θ : ℂ) * Complex.I + (m : ℂ) * (θ : ℂ) * Complex.I =
            ((m - 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I := by push_cast; ring
        rw [h1, h2]; ring
      rw [heq]
      exact (spanDeg (r + 1)).add_mem
        ((spanDeg (r + 1)).smul_mem _ (Submodule.subset_span ⟨m + 1, by omega, rfl⟩))
        ((spanDeg (r + 1)).smul_mem _ (Submodule.subset_span ⟨m - 1, by omega, rfl⟩))
    · refine Submodule.span_induction (p := fun g _ => (fun θ => (Real.sin θ : ℂ) * g θ) ∈ spanDeg (r + 1))
        (fun _ hmem => ?_)
        (by convert (spanDeg (r + 1)).zero_mem using 1; funext θ; simp)
        (fun u v _ _ hu hv => by convert (spanDeg (r + 1)).add_mem hu hv using 1; funext θ; simp [mul_add])
        (fun c u _ hu => by convert (spanDeg (r + 1)).smul_mem c hu using 1; funext θ; simp [mul_left_comm]) hf
      rcases hmem with ⟨m, hm, rfl⟩
      have heq : (fun θ : ℝ => (Real.sin θ : ℂ) * eMode m θ) =
          (-(2 : ℂ)⁻¹ * Complex.I) • eMode (m + 1) + ((2 : ℂ)⁻¹ * Complex.I) • eMode (m - 1) := by
        funext θ
        rw [Complex.ofReal_sin, Complex.sin]
        simp only [eMode, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, sub_mul]
        have hmul1 : Complex.exp (-(θ : ℂ) * Complex.I) * Complex.I * (2 : ℂ)⁻¹ *
              Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) =
            ((2 : ℂ)⁻¹ * Complex.I) *
              (Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) := by ring
        have hmul2 : Complex.exp ((θ : ℂ) * Complex.I) * Complex.I * (2 : ℂ)⁻¹ *
              Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) =
            ((2 : ℂ)⁻¹ * Complex.I) *
              (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) := by ring
        rw [hmul1, hmul2, ← Complex.exp_add, ← Complex.exp_add]
        have h1 : -(θ : ℂ) * Complex.I + (m : ℂ) * (θ : ℂ) * Complex.I =
            ((m - 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I := by push_cast; ring
        have h2 : (θ : ℂ) * Complex.I + (m : ℂ) * (θ : ℂ) * Complex.I =
            ((m + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I := by push_cast; ring
        rw [h1, h2]; ring
      rw [heq]
      exact (spanDeg (r + 1)).add_mem
        ((spanDeg (r + 1)).smul_mem _ (Submodule.subset_span ⟨m + 1, by omega, rfl⟩))
        ((spanDeg (r + 1)).smul_mem _ (Submodule.subset_span ⟨m - 1, by omega, rfl⟩))
  have hpow_cs : ∀ a b : ℕ,
      (fun θ : ℝ => (Real.cos θ : ℂ) ^ a * (Real.sin θ : ℂ) ^ b) ∈ spanDeg (a + b) := by
    intro a
    induction a with
    | zero =>
      intro b; simp only [pow_zero, one_mul, zero_add]
      induction b with
      | zero =>
        have : (fun θ : ℝ => (Real.sin θ : ℂ) ^ 0) = eMode 0 := by funext θ; simp [eMode]
        rw [this]; exact Submodule.subset_span ⟨0, by simp, rfl⟩
      | succ b ih =>
        simpa [pow_succ'] using (hcos_sin b _ ih).2
    | succ a ih =>
      intro b
      simpa [pow_succ', mul_assoc, Nat.succ_add] using (hcos_sin (a + b) _ (ih b)).1
  have hspan_mono : ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ → spanDeg r₁ ≤ spanDeg r₂ := fun h =>
    Submodule.span_mono fun _ ⟨m, hm, hf⟩ => ⟨m, hm.trans h, hf⟩
  have hp_mem : (fun θ : ℝ => evalSphere p (eqPt θ)) ∈ spanDeg d := by
    have : (fun θ : ℝ => evalSphere p (eqPt θ)) =
        ∑ s ∈ p.support, p.coeff s •
          (fun θ : ℝ => (Real.cos θ : ℂ) ^ s 0 * (Real.sin θ : ℂ) ^ s 1 * (0 : ℂ) ^ s 2) := by
      funext θ
      conv_lhs => rw [evalSphere, ContinuousMap.coe_mk, p.as_sum, map_sum]
      simp [eqPt, mkSphere, MvPolynomial.eval_monomial, Finsupp.prod_fintype, Fin.prod_univ_three,
        mul_assoc]
    rw [this]
    refine Submodule.sum_mem _ fun s hs => ?_
    by_cases hs2 : s 2 = 0
    · simp only [hs2, pow_zero, mul_one]
      have hsd : s 0 + s 1 ≤ d := by
        have h1 : s.sum (fun _ e => e) ≤ d := (Finset.le_sup hs).trans hp
        have h2 : s.sum (fun _ e => e) = s 0 + s 1 + s 2 := by
          rw [Finsupp.sum_fintype _ _ (fun _ => by rfl), Fin.sum_univ_three]
        omega
      exact (spanDeg d).smul_mem _ (hspan_mono hsd (hpow_cs (s 0) (s 1)))
    · convert (spanDeg d).zero_mem using 1; funext θ; simp [zero_pow hs2]
  have hint_zero : ∀ f ∈ spanDeg d, Continuous f ∧
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * eMode (-((d + 1 : ℕ) : ℤ)) θ = 0 := fun f hf => by
    refine Submodule.span_induction
      (p := fun g _ => Continuous g ∧ ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ * eMode (-((d + 1 : ℕ) : ℤ)) θ = 0)
      (fun _ hmem => ?_)
      ⟨continuous_const, by simp⟩
      (fun u v _ _ ⟨hcu, hu⟩ ⟨hcv, hv⟩ => ⟨hcu.add hcv, ?_⟩)
      (fun c u _ ⟨hcu, hu⟩ => ⟨continuous_const.mul hcu, ?_⟩) hf
    · rcases hmem with ⟨m, hm, rfl⟩
      exact ⟨by unfold eMode; fun_prop, hmode_int m (by omega)⟩
    · have hce : Continuous (eMode (-((d + 1 : ℕ) : ℤ))) := by unfold eMode; fun_prop
      simp only [Pi.add_apply, add_mul]
      exact (intervalIntegral.integral_add (f := fun θ => u θ * eMode (-((d + 1 : ℕ) : ℤ)) θ)
        (g := fun θ => v θ * eMode (-((d + 1 : ℕ) : ℤ)) θ)
        ((hcu.mul hce).intervalIntegrable _ _)
        ((hcv.mul hce).intervalIntegrable _ _)).trans (by rw [hu, hv, add_zero])
    · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
      rw [intervalIntegral.integral_const_mul, hu, mul_zero]
  have hp0 := (hint_zero _ hp_mem).2
  have hq_eq : ∀ θ : ℝ, evalSphere q (eqPt θ) * eMode (-((d + 1 : ℕ) : ℤ)) θ = 1 := fun θ => by
    have heul : (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      simpa [mul_comm] using (Complex.exp_mul_I (θ : ℂ)).symm
    simp only [q, eqPt, mkSphere, evalSphere, ContinuousMap.coe_mk, eMode, map_pow, map_add,
      map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, heul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    rw [← Complex.exp_zero]; congr 1; push_cast; ring
  have hq_int : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      evalSphere q (eqPt θ) * eMode (-((d + 1 : ℕ) : ℤ)) θ = (2 * Real.pi : ℂ) := by
    simp_rw [hq_eq]; simp
  rw [hfeq, hq_int] at hp0
  have : (2 * Real.pi : ℝ) = 0 := by exact_mod_cast hp0
  linarith [Real.pi_pos]

/-- Choose an orthonormal sequence `gapVec n ∈ polySub ((n+1)²) ∩ (polySub ((n+1)² - 1))ᗮ`. -/
lemma exists_gapVec (n : ℕ) :
    ∃ u : L2Sphere, ‖u‖ = 1 ∧ u ∈ polySub ((n + 1) ^ 2) ∧
      u ∈ (polySub ((n + 1) ^ 2 - 1))ᗮ := by
  let D : ℕ := (n + 1) ^ 2 - 1
  have hD : D + 1 = (n + 1) ^ 2 := by
    have : 1 ≤ (n + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
    omega
  have hnot : ¬ (polySub (D + 1) ≤ polySub D) := not_polySub_succ_le D
  obtain ⟨x, hx1, hx0⟩ : ∃ x ∈ polySub (D + 1), x ∉ polySub D := by
    by_contra h; push Not at h; exact hnot h
  have hclosed : IsClosed (polySub D : Set L2Sphere) := (polySub D).closed_of_finiteDimensional
  have : CompleteSpace (polySub D) := hclosed.completeSpace_coe
  let p : L2Sphere := (polySub D).starProjection x
  have hp_mem : p ∈ polySub D := (polySub D).starProjection_apply_mem x
  let w : L2Sphere := x - p
  have hw_ne : w ≠ 0 := fun h => hx0 (sub_eq_zero.mp h ▸ hp_mem)
  have hw_in : w ∈ polySub ((n + 1) ^ 2) :=
    hD ▸ (polySub (D + 1)).sub_mem hx1 (polySub_mono (Nat.le_succ D) hp_mem)
  have hw_orth : w ∈ (polySub ((n + 1) ^ 2 - 1))ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal x
  let u : L2Sphere := ((‖w‖ : ℂ)⁻¹) • w
  have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
  refine ⟨u, ?_, (polySub _).smul_mem _ hw_in, (polySub ((n + 1) ^ 2 - 1))ᗮ.smul_mem _ hw_orth⟩
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg w),
    inv_mul_cancel₀ hnw]

noncomputable def gapVec (n : ℕ) : L2Sphere := (exists_gapVec n).choose

lemma gapVec_norm (n : ℕ) : ‖gapVec n‖ = 1 := (exists_gapVec n).choose_spec.1
lemma gapVec_mem (n : ℕ) : gapVec n ∈ polySub ((n + 1) ^ 2) := (exists_gapVec n).choose_spec.2.1
lemma gapVec_orth (n : ℕ) : gapVec n ∈ (polySub ((n + 1) ^ 2 - 1))ᗮ :=
  (exists_gapVec n).choose_spec.2.2

lemma orthonormal_gapVec : Orthonormal ℂ gapVec := by
  refine ⟨gapVec_norm, fun {i j} hij => ?_⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : (i + 1) ^ 2 ≤ (j + 1) ^ 2 - 1 := by
      have : i + 1 ≤ j := hlt
      have hsq : (i + 1) ^ 2 + 1 ≤ (j + 1) ^ 2 := by nlinarith
      omega
    exact (Submodule.mem_orthogonal _ _).mp (gapVec_orth j) _ (polySub_mono hle (gapVec_mem i))
  · have hle : (j + 1) ^ 2 ≤ (i + 1) ^ 2 - 1 := by
      have : j + 1 ≤ i := hgt
      have hsq : (j + 1) ^ 2 + 1 ≤ (i + 1) ^ 2 := by nlinarith
      omega
    have h0 := (Submodule.mem_orthogonal _ _).mp (gapVec_orth i) _ (polySub_mono hle (gapVec_mem j))
    simpa using congrArg (starRingEnd ℂ) h0

/-- Pairwise swap involution on `ℕ`: `2m ↔ 2m + 1`. -/
def pairSwap (n : ℕ) : ℕ := if n % 2 = 0 then n + 1 else n - 1

lemma pairSwap_invol (n : ℕ) : pairSwap (pairSwap n) = n := by
  unfold pairSwap
  by_cases h : n % 2 = 0
  · have h1 : ¬ ((n + 1) % 2 = 0) := by omega
    simp [h, h1]
  · have h1 : (n - 1) % 2 = 0 := by omega
    simp [h, h1]; omega

lemma pairSwap_even (m : ℕ) : pairSwap (2 * m) = 2 * m + 1 := by
  unfold pairSwap; have : (2 * m) % 2 = 0 := by omega
  simp [this]

/-- Unitary involution on `L²(S²)` swapping `gapVec (2m) ↔ gapVec (2m + 1)` and fixing the
orthogonal complement of `span(gapVec)`. -/
noncomputable def gapIso : lp (fun _ : ℕ => ℂ) 2 →ₗᵢ[ℂ] L2Sphere :=
  orthonormal_gapVec.orthogonalFamily.linearIsometry

lemma gapIso_hasSum (c : lp (fun _ : ℕ => ℂ) 2) :
    HasSum (fun n : ℕ => c n • gapVec n) (gapIso c) := by
  have h := orthonormal_gapVec.orthogonalFamily.hasSum_linearIsometry c
  exact h

lemma gapIso_apply (c : lp (fun _ : ℕ => ℂ) 2) :
    gapIso c = ∑' n : ℕ, c n • gapVec n := (gapIso_hasSum c).tsum_eq.symm

lemma memℓp_gapCoeff (v : L2Sphere) : Memℓp (fun n : ℕ => ⟪gapVec n, v⟫) 2 :=
  memℓp_gen <| summable_of_sum_le (fun _ => by positivity) fun s => by
    simpa using (orthonormal_gapVec.sum_inner_products_le (s := s) v)

lemma memℓp_pairSwap {c : ℕ → ℂ} (hc : Memℓp c 2) : Memℓp (fun n => c (pairSwap n)) 2 := by
  let e : Equiv.Perm ℕ := ⟨pairSwap, pairSwap, pairSwap_invol, pairSwap_invol⟩
  have hs : Summable (fun n : ℕ => ‖c n‖ ^ (2 : ℝ≥0∞).toReal) := hc.summable (by norm_num)
  exact memℓp_gen ((e.summable_iff (f := fun n => ‖c n‖ ^ (2 : ℝ≥0∞).toReal)).mpr hs)

/-- Unitary involution on `L²(S²)` swapping `gapVec (2m) ↔ gapVec (2m + 1)` and fixing the
orthogonal complement of the closed span of `gapVec`. -/
noncomputable def gapCoeff (v : L2Sphere) : lp (fun _ : ℕ => ℂ) 2 := ⟨_, memℓp_gapCoeff v⟩

noncomputable def swapLp (c : lp (fun _ : ℕ => ℂ) 2) : lp (fun _ : ℕ => ℂ) 2 :=
  ⟨fun n => c (pairSwap n), memℓp_pairSwap c.2⟩

lemma swapLp_norm (c : lp (fun _ : ℕ => ℂ) 2) : ‖swapLp c‖ = ‖c‖ := by
  let e : Equiv.Perm ℕ := ⟨pairSwap, pairSwap, pairSwap_invol, pairSwap_invol⟩
  have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  refine (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hpos.ne').mp ?_
  rw [lp.norm_rpow_eq_tsum hpos, lp.norm_rpow_eq_tsum hpos]
  exact e.tsum_eq (fun n => ‖c n‖ ^ (2 : ℝ≥0∞).toReal)

noncomputable def swapFun (v : L2Sphere) : L2Sphere :=
  (v - gapIso (gapCoeff v)) + gapIso (swapLp (gapCoeff v))

lemma inner_gapVec_gapIso (c : lp (fun _ : ℕ => ℂ) 2) (k : ℕ) :
    ⟪gapVec k, gapIso c⟫ = c k := by
  have hhs := (gapIso_hasSum c).mapL (innerSL ℂ (gapVec k))
  have hterm : (fun n : ℕ => innerSL ℂ (gapVec k) (c n • gapVec n)) =
      fun n : ℕ => if n = k then c k else 0 := by
    funext n; simp only [innerSL_apply_apply, inner_smul_right]
    by_cases h : n = k
    · subst h; simp [inner_self_eq_norm_sq_to_K, gapVec_norm]
    · simp [h, orthonormal_gapVec.2 (Ne.symm h)]
  rw [hterm] at hhs
  exact hhs.unique (hasSum_ite_eq k (c k))

lemma swapFun_invol (v : L2Sphere) : swapFun (swapFun v) = v := by
  have hcf : gapCoeff (swapFun v) = swapLp (gapCoeff v) := by
    ext k
    change ⟪gapVec k, (v - gapIso (gapCoeff v)) + gapIso (swapLp (gapCoeff v))⟫ =
      ⟪gapVec (pairSwap k), v⟫
    rw [inner_add_right, inner_sub_right, inner_gapVec_gapIso, inner_gapVec_gapIso]
    change (⟪gapVec k, v⟫ - ⟪gapVec k, v⟫) + ⟪gapVec (pairSwap k), v⟫ = _
    rw [sub_self, zero_add]
  have hsi : swapLp (swapLp (gapCoeff v)) = gapCoeff v := by
    ext k; change (gapCoeff v) (pairSwap (pairSwap k)) = (gapCoeff v) k; rw [pairSwap_invol]
  calc swapFun (swapFun v)
      = (swapFun v - gapIso (gapCoeff (swapFun v))) + gapIso (swapLp (gapCoeff (swapFun v))) := rfl
    _ = (swapFun v - gapIso (swapLp (gapCoeff v))) + gapIso (gapCoeff v) := by rw [hcf, hsi]
    _ = v := by simp only [swapFun]; abel

lemma swapFun_norm (v : L2Sphere) : ‖swapFun v‖ = ‖v‖ := by
  let r : L2Sphere := v - gapIso (gapCoeff v)
  have horth : ∀ c : lp (fun _ : ℕ => ℂ) 2, ⟪r, gapIso c⟫ = 0 := fun c => by
    have hhs := (gapIso_hasSum c).mapL (innerSL ℂ r)
    have h0 : (fun n : ℕ => innerSL ℂ r (c n • gapVec n)) = 0 := by
      funext n
      have hrk : ⟪gapVec n, r⟫ = 0 := by
        change ⟪gapVec n, v - gapIso (gapCoeff v)⟫ = 0
        rw [inner_sub_right, inner_gapVec_gapIso]; exact sub_self _
      have : ⟪r, gapVec n⟫ = 0 := by simpa using congrArg (starRingEnd ℂ) hrk
      simp [this]
    rw [h0] at hhs
    exact hhs.unique hasSum_zero
  have hpy1 : ‖v‖ ^ 2 = ‖r‖ ^ 2 + ‖gapCoeff v‖ ^ 2 := by
    have hv : v = r + gapIso (gapCoeff v) := by simp [r]
    conv_lhs => rw [hv]
    rw [@norm_add_sq ℂ _ _ _ _, horth (gapCoeff v), gapIso.norm_map]; simp
  have hpy2 : ‖swapFun v‖ ^ 2 = ‖r‖ ^ 2 + ‖gapCoeff v‖ ^ 2 := by
    change ‖r + gapIso (swapLp (gapCoeff v))‖ ^ 2 = _
    rw [@norm_add_sq ℂ _ _ _ _, horth (swapLp (gapCoeff v)), gapIso.norm_map, swapLp_norm]; simp
  nlinarith [norm_nonneg (swapFun v), norm_nonneg v]

noncomputable def swapUnitary : L2Sphere ≃ₗᵢ[ℂ] L2Sphere where
  toFun := swapFun
  invFun := swapFun
  map_add' u w := by
    have hc : gapCoeff (u + w) = gapCoeff u + gapCoeff w := by ext k; exact inner_add_right _ _ _
    have hs : ∀ a b, swapLp (a + b) = swapLp a + swapLp b := fun _ _ => by ext k; rfl
    simp only [swapFun, hc, hs, map_add]; abel
  map_smul' a u := by
    have hc : gapCoeff (a • u) = a • gapCoeff u := by ext k; exact inner_smul_right _ _ _
    have hs : ∀ (r : ℂ) b, swapLp (r • b) = r • swapLp b := fun _ _ => by ext k; rfl
    simp only [swapFun, hc, hs, map_smul, RingHom.id_apply]; module
  left_inv := swapFun_invol
  right_inv := swapFun_invol
  norm_map' := swapFun_norm

lemma swapUnitary_apply (v : L2Sphere) :
    swapUnitary v = (v - gapIso (gapCoeff v)) + gapIso (swapLp (gapCoeff v)) := rfl

lemma inner_swapUnitary_even (m : ℕ) :
    ⟪gapVec (2 * m + 1), swapUnitary (gapVec (2 * m))⟫ = 1 := by
  have hon := orthonormal_gapVec
  have hsingle : ∀ k : ℕ, (fun n : ℕ => ⟪gapVec n, gapVec k⟫ • gapVec n) =
      fun n => if n = k then gapVec k else 0 := fun k => by
    funext n
    by_cases h : n = k
    · subst h; simp [inner_self_eq_norm_sq_to_K, gapVec_norm]
    · simp [h, hon.2 h]
  have hsingle_sw : (fun n : ℕ => ⟪gapVec (pairSwap n), gapVec (2 * m)⟫ • gapVec n) =
      fun n => if n = 2 * m + 1 then gapVec (2 * m + 1) else 0 := by
    funext n
    by_cases h : n = 2 * m + 1
    · subst h
      have hps : pairSwap (2 * m + 1) = 2 * m := by
        rw [← pairSwap_even m, pairSwap_invol]
      simp [hps, inner_self_eq_norm_sq_to_K, gapVec_norm]
    · have hne : pairSwap n ≠ 2 * m := fun he =>
        h (by rw [← pairSwap_invol n, he, pairSwap_even])
      simp [h, hon.2 hne]
  have hev : swapUnitary (gapVec (2 * m)) = gapVec (2 * m + 1) := by
    rw [swapUnitary_apply, gapIso_apply, gapIso_apply]
    have ht1 : (fun n : ℕ => (gapCoeff (gapVec (2 * m))) n • gapVec n) =
        fun n => if n = 2 * m then gapVec (2 * m) else 0 := hsingle (2 * m)
    have ht2 : (fun n : ℕ => (swapLp (gapCoeff (gapVec (2 * m)))) n • gapVec n) =
        fun n => if n = 2 * m + 1 then gapVec (2 * m + 1) else 0 := hsingle_sw
    rw [ht1, ht2, tsum_ite_eq, tsum_ite_eq, sub_self, zero_add]
  rw [hev, inner_self_eq_norm_sq_to_K, gapVec_norm]; simp

/-- Main disproof: the faithful strongly continuous irreducible Mackey representation `mackeyRep`
of `SE₃` on `L²(S²)` does not contain `swapUnitary` in the operator-norm closure of `span(π(SE₃))`. -/
theorem main_disproof : ¬ (type_of% @OMA.S_mo_415161.main) := by
  intro hmain
  have hcl := hmain mackeyRep mackeyRep_isIrreducible mackeyRep_injective
    ⟨swapUnitary, rfl⟩
  rw [Metric.mem_closure_iff] at hcl
  obtain ⟨T, hT, hdist⟩ := hcl (1 / 3) (by norm_num)
  rw [dist_eq_norm] at hdist
  -- Express `T ∈ repSpan L2Sphere mackeyRep` as a finite linear combination `∑ j ∈ F, c j • π(g j)`
  have hfin : ∃ (k : ℕ) (c : Fin k → ℂ) (g : Fin k → SE3),
      T = ∑ j : Fin k, c j • (mackeyRep (g j)).toLinearIsometry.toContinuousLinearMap := by
    refine Submodule.span_induction
      (fun _ hmem => by rcases hmem with ⟨g, rfl⟩; exact ⟨1, fun _ => 1, fun _ => g, by simp⟩)
      ⟨0, Fin.elim0, Fin.elim0, by simp⟩
      (fun x y _ _ ⟨k₁, c₁, g₁, hx⟩ ⟨k₂, c₂, g₂, hy⟩ =>
        ⟨k₁ + k₂, Fin.addCases c₁ c₂, Fin.addCases g₁ g₂, by
          rw [hx, hy, Fin.sum_univ_add]; simp [Fin.addCases_left, Fin.addCases_right]⟩)
      (fun a x _ ⟨k, c, g, hx⟩ =>
        ⟨k, fun j => a * c j, g, by
          rw [hx, Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ => (mul_smul _ _ _).symm⟩)
      hT
  obtain ⟨k, c, g, rfl⟩ := hfin
  have hsum_tend : Tendsto
      (fun K : ℕ => ∑ j : Fin k, ‖c j‖ * ‖phaseFun (g j).1 - evalSphere (taylorPoly (g j).1 K)‖)
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun j _ =>
      (tendsto_phase_sub_taylor (g j).1).const_mul ‖c j‖
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hsum_tend (1 / 3) (by norm_num))
  have herr : ∑ j : Fin k, ‖c j‖ * ‖phaseFun (g j).1 - evalSphere (taylorPoly (g j).1 K)‖ <
      1 / 3 := by
    have h0 := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun j _ => by positivity)] at h0
    exact h0
  -- Choose `m = K + 1`; then `(2m + 1)² + K ≤ (2m + 2)² - 1`, so every Taylor term is orthogonal
  let m : ℕ := K + 1
  have hdeg : (2 * m + 1) ^ 2 + K ≤ (2 * m + 1 + 1) ^ 2 - 1 := by
    have : (2 * m + 1) ^ 2 + K + 1 ≤ (2 * m + 1 + 1) ^ 2 := by dsimp [m]; nlinarith
    omega
  have hinner_T : ‖⟪gapVec (2 * m + 1), (∑ j : Fin k, c j • (mackeyRep (g j)).toLinearIsometry.toContinuousLinearMap) (gapVec (2 * m))⟫‖ < 1 / 3 := by
    simp only [sum_apply, smul_apply, inner_sum,
      inner_smul_right]
    refine (norm_sum_le _ _).trans_lt (lt_of_le_of_lt (Finset.sum_le_sum fun j _ => ?_) herr)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (c j))
    let w : L2Sphere := rotLIE (g j).2 (gapVec (2 * m))
    have hw_mem : w ∈ polySub ((2 * m + 1) ^ 2) := rotLIE_mem_polySub (g j).2 _ (gapVec_mem (2 * m))
    have htay_orth : ⟪gapVec (2 * m + 1), mulCont (evalSphere (taylorPoly (g j).1 K)) w⟫ = 0 := by
      have h0 := (Submodule.mem_orthogonal _ _).mp (gapVec_orth (2 * m + 1)) _
        (polySub_mono hdeg (mulCont_taylor_mem_polySub (g j).1 K _ hw_mem))
      simpa using congrArg (starRingEnd ℂ) h0
    have hsplit : ⟪gapVec (2 * m + 1), mackeyRep (g j) (gapVec (2 * m))⟫ =
        ⟪gapVec (2 * m + 1), mulCont (phaseFun (g j).1 - evalSphere (taylorPoly (g j).1 K)) w⟫ := by
      change ⟪gapVec (2 * m + 1), mulCont (phaseFun (g j).1) w⟫ = _
      rw [← mulCont_sub, inner_sub_right, htay_orth, sub_zero]
    change ‖⟪gapVec (2 * m + 1), mackeyRep (g j) (gapVec (2 * m))⟫‖ ≤ _
    rw [hsplit]
    have hwn : ‖w‖ = 1 := by simp [w, gapVec_norm]
    calc ‖⟪gapVec (2 * m + 1), mulCont (phaseFun (g j).1 - evalSphere (taylorPoly (g j).1 K)) w⟫‖
        ≤ ‖gapVec (2 * m + 1)‖ *
            ‖mulCont (phaseFun (g j).1 - evalSphere (taylorPoly (g j).1 K)) w‖ :=
          norm_inner_le_norm _ _
      _ ≤ 1 * (‖phaseFun (g j).1 - evalSphere (taylorPoly (g j).1 K)‖ * ‖w‖) := by
          rw [gapVec_norm]
          exact mul_le_mul_of_nonneg_left (mulCont_norm_le _ _) zero_le_one
      _ = ‖phaseFun (g j).1 - evalSphere (taylorPoly (g j).1 K)‖ := by rw [hwn]; ring
  -- Meanwhile `‖⟪u_{2m+1}, (swapU - T) u_{2m}⟫‖ ≤ ‖swapU - T‖ < 1/3`, contradicting `⟪u_{2m+1}, swapU u_{2m}⟫ = 1`!
  let U : L2Sphere →L[ℂ] L2Sphere := swapUnitary.toLinearIsometry.toContinuousLinearMap
  let S : L2Sphere →L[ℂ] L2Sphere :=
    ∑ j : Fin k, c j • (mackeyRep (g j)).toLinearIsometry.toContinuousLinearMap
  have hdiff_le : ‖⟪gapVec (2 * m + 1), (U - S) (gapVec (2 * m))⟫‖ < 1 / 3 := by
    calc ‖⟪gapVec (2 * m + 1), (U - S) (gapVec (2 * m))⟫‖
        ≤ ‖gapVec (2 * m + 1)‖ * ‖(U - S) (gapVec (2 * m))‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (‖U - S‖ * ‖gapVec (2 * m)‖) := by
          rw [gapVec_norm]
          exact mul_le_mul_of_nonneg_left ((U - S).le_opNorm _) zero_le_one
      _ = ‖U - S‖ := by rw [gapVec_norm]; ring
      _ < 1 / 3 := hdist
  have h1 : (1 : ℝ) = ‖⟪gapVec (2 * m + 1), U (gapVec (2 * m))⟫‖ := by
    change (1 : ℝ) = ‖⟪gapVec (2 * m + 1), swapUnitary (gapVec (2 * m))⟫‖
    rw [inner_swapUnitary_even, norm_one]
  have htri : (1 : ℝ) ≤ ‖⟪gapVec (2 * m + 1), (U - S) (gapVec (2 * m))⟫‖ +
      ‖⟪gapVec (2 * m + 1), S (gapVec (2 * m))⟫‖ := by
    have hdecomp : ⟪gapVec (2 * m + 1), U (gapVec (2 * m))⟫ =
        ⟪gapVec (2 * m + 1), (U - S) (gapVec (2 * m))⟫ +
        ⟪gapVec (2 * m + 1), S (gapVec (2 * m))⟫ := by
      rw [← inner_add_right, sub_apply, sub_add_cancel]
    calc (1 : ℝ) = ‖⟪gapVec (2 * m + 1), U (gapVec (2 * m))⟫‖ := h1
      _ = ‖⟪gapVec (2 * m + 1), (U - S) (gapVec (2 * m))⟫ +
            ⟪gapVec (2 * m + 1), S (gapVec (2 * m))⟫‖ := by rw [hdecomp]
      _ ≤ _ := norm_add_le _ _
  linarith

end Mo415161

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_415161.main) := Mo415161.main_disproof
