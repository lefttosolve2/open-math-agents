import OMAStatements.S_mo_339497

open MeasureTheory OMA.S_mo_339497
open scoped Matrix.Norms.Elementwise Kronecker

noncomputable local instance matrixContinuousENorm (I J : Type*) [Fintype I] [Fintype J] :
    ContinuousENorm (Matrix I J ℂ) :=
  @SeminormedAddGroup.toContinuousENorm (Matrix I J ℂ) inferInstance

section Averaging

variable {G I J : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
  (P : G →* Matrix I I ℂ) (Q : G →* Matrix J J ℂ)

omit [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] in
private theorem orbit_mul (g h : G) (X : Matrix I J ℂ) :
    orbit P Q (g * h) X = orbit P Q g (orbit P Q h X) := by
  simp [orbit, mul_inv_rev, Matrix.mul_assoc]

omit [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] in
private theorem orbit_integrable (hP : Continuous P) (hQ : Continuous Q) (X : Matrix I J ℂ) :
    Integrable (fun g => orbit P Q g X) μ :=
by
  have hc : Continuous (fun g => orbit P Q g X) :=
    (hP.matrix_mul continuous_const).matrix_mul (hQ.comp continuous_inv)
  exact Continuous.integrable_of_hasCompactSupport (μ := μ) hc (HasCompactSupport.of_compactSpace _)

private noncomputable def haarAverage (X : Matrix I J ℂ) : Matrix I J ℂ :=
  ∫ g, orbit P Q g X ∂μ

private noncomputable def averageLinear (hP : Continuous P) (hQ : Continuous Q) :
    Matrix I J ℂ →ₗ[ℂ] Matrix I J ℂ where
  toFun := haarAverage μ P Q
  map_add' X Y := by
    simp only [haarAverage, ← show ∀ g Z, orbitLinear P Q g Z = orbit P Q g Z from fun _ _ => rfl, map_add]
    exact integral_add (orbit_integrable μ P Q hP hQ X) (orbit_integrable μ P Q hP hQ Y)
  map_smul' a X := by
    simp only [haarAverage, ← show ∀ g Z, orbitLinear P Q g Z = orbit P Q g Z from fun _ _ => rfl,
      map_smul, RingHom.id_apply, integral_smul]

omit [μ.IsMulRightInvariant] in
private theorem average_fixed (hP : Continuous P) (hQ : Continuous Q) (X : Matrix I J ℂ) (g : G) :
    orbit P Q g (haarAverage μ P Q X) = haarAverage μ P Q X := by
  calc
    _ = ∫ h, orbit P Q g (orbit P Q h X) ∂μ :=
      ((orbitLinear P Q g).toContinuousLinearMap.integral_comp_comm
        (orbit_integrable μ P Q hP hQ X)).symm
    _ = ∫ h, orbit P Q (g * h) X ∂μ := by simp only [orbit_mul]
    _ = _ := integral_mul_left_eq_self (fun h => orbit P Q h X) g

omit [CompactSpace G] [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] in
private theorem average_invariant (X : Matrix I J ℂ) (g : G) :
    haarAverage μ P Q (orbit P Q g X) = haarAverage μ P Q X := by
  unfold haarAverage
  simp only [← orbit_mul]
  exact integral_mul_right_eq_self (fun h => orbit P Q h X) g

omit [μ.IsMulRightInvariant] in
private theorem average_solves (hP : Continuous P) (hQ : Continuous Q) (X : Matrix I J ℂ) :
    Solves P Q X (haarAverage μ P Q X) := by
  refine ⟨average_fixed μ P Q hP hQ X, ?_⟩
  intro L hL
  calc
    _ = ∫ g, L (orbit P Q g X) ∂μ :=
      (L.toContinuousLinearMap.integral_comp_comm (orbit_integrable μ P Q hP hQ X)).symm
    _ = ∫ _ : G, L X ∂μ := by simp only [hL]
    _ = _ := by simp [integral_const, Measure.real]

private def entry (i : I) (j : J) : Matrix I J ℂ →ₗ[ℂ] ℂ where
  toFun X := X i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [μ.IsMulLeftInvariant] in
private theorem eq_average (hP : Continuous P) (hQ : Continuous Q) {X Y : Matrix I J ℂ}
    (hY : Solves P Q X Y) : Y = haarAverage μ P Q X := by
  have ht : haarAverage μ P Q Y = Y := by
    simp [haarAverage, hY.1, integral_const, Measure.real]
  ext i j
  let L := (entry i j).comp (averageLinear μ P Q hP hQ)
  have hL : ∀ g Z, L (orbit P Q g Z) = L Z := by
    intro g Z
    change haarAverage μ P Q (orbit P Q g Z) i j = haarAverage μ P Q Z i j
    rw [average_invariant]
  have he := hY.2 L hL
  change haarAverage μ P Q Y i j = haarAverage μ P Q X i j at he
  simpa only [ht] using he

private theorem finite_span_test {K D V : Type*} [AddCommGroup D] [Module ℂ D]
    [AddCommGroup V] [Module ℂ V] {δ : K → D} {t : Finset D}
    (hsub : ↑t ⊆ Set.range δ) (hspan : Submodule.span ℂ (Set.range δ) = Submodule.span ℂ ↑t)
    (f : D →ₗ[ℂ] V) : (∀ g, f (δ g) = 0) ↔ (∀ a ∈ t, f a = 0) := by
  constructor
  · intro h a ha
    obtain ⟨g, rfl⟩ := hsub ha
    exact h g
  · intro h g
    have hle : Submodule.span ℂ (↑t : Set D) ≤ LinearMap.ker f :=
      Submodule.span_le.mpr (fun a ha => LinearMap.mem_ker.mpr (h a ha))
    exact LinearMap.mem_ker.mp (hle (hspan ▸ Submodule.subset_span (Set.mem_range_self g)))

omit [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] in
private theorem finite_tests : FiniteTests P Q := by
  let E := Matrix I J ℂ
  let δ : G → E →ₗ[ℂ] E := fun g => orbitLinear P Q g - LinearMap.id
  have hfg : (Submodule.span ℂ (Set.range δ)).FG :=
    Module.Finite.iff_fg.mp inferInstance
  obtain ⟨t, hsub, hspan⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset (Set.range δ)).mp hfg
  refine ⟨t, hsub, fun X Y => ?_⟩
  have fixed : (∀ g, orbit P Q g Y = Y) ↔ ∀ D ∈ t, D Y = 0 := by
    have h := finite_span_test hsub hspan (LinearMap.applyₗ (R := ℂ) (M := E) (M₂ := E) Y)
    change (∀ g, orbit P Q g Y - Y = 0) ↔ (∀ D ∈ t, D Y = 0) at h
    simpa only [sub_eq_zero] using h
  have dual (L : E →ₗ[ℂ] ℂ) :
      (∀ g Z, L (orbit P Q g Z) = L Z) ↔ ∀ D ∈ t, ∀ Z, L (D Z) = 0 := by
    have extZ (Z : E) : (∀ g, L (orbit P Q g Z) = L Z) ↔ ∀ D ∈ t, L (D Z) = 0 := by
      have h := finite_span_test hsub hspan
        (L.comp (LinearMap.applyₗ (R := ℂ) (M := E) (M₂ := E) Z))
      change (∀ g, L (orbit P Q g Z - Z) = 0) ↔ (∀ D ∈ t, L (D Z) = 0) at h
      simpa only [map_sub, sub_eq_zero] using h
    exact ⟨fun h D hD Z => (extZ Z).mp (fun g => h g Z) D hD,
      fun h g Z => (extZ Z).mpr (fun D hD => h D hD Z) g⟩
  change ((∀ g, orbit P Q g Y = Y) ∧
    ∀ L : E →ₗ[ℂ] ℂ, (∀ g Z, L (orbit P Q g Z) = L Z) → L Y = L X) ↔ _
  simp only [fixed, dual, E]

private theorem kernel_formula (hP : Continuous P) (hQ : Continuous Q) : KernelFormula μ P Q := by
  refine ⟨finite_tests P Q, fun X => ⟨haarAverage μ P Q X, average_solves μ P Q hP hQ X,
    fun _ h => eq_average μ P Q hP hQ h⟩, ?_⟩
  intro i j k l Y hY
  rw [eq_average μ P Q hP hQ hY]
  have hw (g : G) :
      orbit P Q g (Matrix.single j k 1) i l = P g i j * Q g⁻¹ k l := by
    classical
    simp [orbit, Matrix.mul_apply, Matrix.single_apply, ite_and, mul_ite, ite_mul]
  have he := (entry i l).toContinuousLinearMap.integral_comp_comm
    (orbit_integrable μ P Q hP hQ (Matrix.single j k 1))
  change (∫ g, orbit P Q g (Matrix.single j k 1) i l ∂μ) =
    haarAverage μ P Q (Matrix.single j k 1) i l at he
  simpa only [hw] using he

end Averaging

section Characters

variable {G M I J : Type*} [Group G] [Monoid M] [TopologicalSpace G] [CompactSpace G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
  (e : G →* M) (R : M →* Matrix I I ℂ) (S : M →* Matrix J J ℂ)

omit [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
private theorem continuous_tensor (hR : Continuous (R.comp e)) (hS : Continuous (S.comp e)) :
    Continuous ((tensor R S).comp e) := by
  change Continuous (fun g => R (e g) ⊗ₖ S (e g))
  exact continuous_pi fun i => continuous_pi fun j =>
    ((continuous_apply j.1).comp ((continuous_apply i.1).comp hR)).mul
      ((continuous_apply j.2).comp ((continuous_apply i.2).comp hS))

private def traceMul {K : Type*} [Fintype K] (A : Matrix K K ℂ) :
    Matrix K K ℂ →ₗ[ℂ] ℂ :=
  (Matrix.traceLinearMap K ℂ ℂ).comp
    ({ toFun := fun X => A * X
       map_add' := fun _ _ => Matrix.mul_add _ _ _
       map_smul' a X := Matrix.mul_smul A a X } : Matrix K K ℂ →ₗ[ℂ] Matrix K K ℂ)

private theorem answer (hR : Continuous (R.comp e)) (hS : Continuous (S.comp e)) :
    Answer μ e R S := by
  let P := (tensor R R).comp e
  let Q := (tensor S S).comp e
  let T := (tensor R S).comp e
  have hT : Continuous T := continuous_tensor e R S hR hS
  have hpq : KernelFormula μ P Q :=
    kernel_formula μ P Q (continuous_tensor e R R hR hR) (continuous_tensor e S S hS hS)
  refine ⟨hpq, kernel_formula μ T T hT hT, ?_, ?_⟩
  · intro i j k l m n r s Y hY
    calc
      _ = ∫ g, P g (i, m) (j, n) * Q g⁻¹ (k, r) (l, s) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with g
        change _ = (R (e g) i j * R (e g) m n) * (S (e g⁻¹) k l * S (e g⁻¹) r s)
        ring
      _ = _ := hpq.2.2 (i, m) (j, n) (k, r) (l, s) Y hY
  intro A B Y hY
  let C := R A ⊗ₖ S (A ^ 2)
  let D := R B ⊗ₖ S (B ^ 2)
  have hy : Y = haarAverage μ T T D := eq_average μ T T hT hT hY
  rw [hy]
  have step (g : G) :
      (R (A * e g * B * e g⁻¹)).trace * (S (A ^ 2 * e g * B ^ 2 * e g⁻¹)).trace =
      (C * orbit T T g D).trace := by
    rw [← Matrix.trace_kronecker]
    simp only [C, D, T, orbit, MonoidHom.comp_apply, tensor, MonoidHom.coe_mk,
      OneHom.coe_mk, map_mul, Matrix.mul_kronecker_mul, Matrix.mul_assoc]
  simp_rw [step]
  exact (traceMul C).toContinuousLinearMap.integral_comp_comm
    (orbit_integrable μ T T hT hT D)

end Characters

private theorem compactUnitary (N : ℕ) : CompactSpace (U N) := by
  classical
  have hclosed : IsClosed (↑(unitary (Matrix (Fin N) (Fin N) ℂ)) : Set (Matrix (Fin N) (Fin N) ℂ)) := by
    change IsClosed {A : Matrix (Fin N) (Fin N) ℂ | A ∈ unitary _}
    simp only [Unitary.mem_iff, Set.ofPred_and]
    exact (isClosed_eq (continuous_star.matrix_mul continuous_id) continuous_const).inter
      (isClosed_eq (continuous_id.matrix_mul continuous_star) continuous_const)
  have hcompact := isCompact_univ_pi (fun _ : Fin N =>
    isCompact_univ_pi (fun _ : Fin N => isCompact_closedBall (0 : ℂ) 1))
  refine isCompact_iff_compactSpace.mp (hcompact.of_isClosed_subset hclosed ?_)
  intro A hA
  let M : Matrix (Fin N) (Fin N) ℂ := A
  have hmem : M ∈ unitary (Matrix (Fin N) (Fin N) ℂ) := hA
  have hAA := (Unitary.mem_iff.mp hmem).2
  intro i _ j _
  rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
  have hs : ∑ k, (A i k) * star (A i k) = 1 := by
    calc
      _ = (M * star M) i i := by
        rw [Matrix.mul_apply, Matrix.star_eq_conjTranspose]
        rfl
      _ = 1 := by rw [hAA, Matrix.one_apply_eq]
  have hr : ∑ k, Complex.normSq (A i k) = 1 := by
    have hh := congrArg Complex.re hs
    simpa [Complex.star_def, Complex.mul_conj] using hh
  have hk : Complex.normSq (A i j) ≤ 1 :=
    hr ▸ Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (A i k)) (Finset.mem_univ j)
  rw [Complex.normSq_eq_norm_sq] at hk
  nlinarith [norm_nonneg (A i j)]

theorem OMA.solution : type_of% @OMA.S_mo_339497.main := by
  intro N d e μ _ _
  let : CompactSpace (U N) := compactUnitary N
  let : BorelSpace (U N) := ⟨rfl⟩
  let : μ.IsMulRightInvariant := by
    constructor
    intro g
    let : IsProbabilityMeasure (Measure.map (· * g) μ) :=
      ⟨by simp [Measure.map_apply (measurable_mul_const g) MeasurableSet.univ]⟩
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ μ
  exact ⟨fun R S => answer μ _ R S, fun R S => answer μ _ R S, fun _ => rfl⟩
