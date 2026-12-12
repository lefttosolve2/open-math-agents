import OMAStatements.S_mo_339497
import Mathlib

open OMA.S_mo_339497 MeasureTheory
open scoped Matrix.Norms.Elementwise Kronecker

namespace OMA.P_mo_339497

universe u v

variable {G M : Type*} {I : Type u} {J : Type v} [Group G] [Monoid M]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem finiteTests (P : G →* Matrix I I ℂ) (Q : G →* Matrix J J ℂ) :
    FiniteTests P Q := by
  classical
  let D (g : G) := orbitLinear P Q g - LinearMap.id
  obtain ⟨t, ht, _, hs, _⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℂ (Set.range D)
  have test (K : Submodule ℂ (Matrix I J ℂ →ₗ[ℂ] Matrix I J ℂ)) :
      (∀ g, D g ∈ K) ↔ ∀ A ∈ t, A ∈ K := by
    constructor
    · intro h A hA
      obtain ⟨g, rfl⟩ := ht hA
      exact h g
    · intro h g
      have hk : Submodule.span ℂ (↑t : Set (Matrix I J ℂ →ₗ[ℂ] Matrix I J ℂ)) ≤
          K := Submodule.span_le.mpr h
      rw [hs] at hk
      exact hk (Submodule.subset_span (Set.mem_range_self g))
  refine ⟨t, ht, fun X Y => ?_⟩
  have hY := test (LinearMap.ker (LinearMap.applyₗ (R := ℂ) Y :
    (Matrix I J ℂ →ₗ[ℂ] Matrix I J ℂ) →ₗ[ℂ] Matrix I J ℂ))
  change (∀ g, orbit P Q g Y - Y = 0) ↔ _ at hY
  simp only [sub_eq_zero] at hY
  have hL (L : Matrix I J ℂ →ₗ[ℂ] ℂ) :
      (∀ g Z, L (orbit P Q g Z) = L Z) ↔ ∀ A ∈ t, ∀ Z, L (A Z) = 0 := by
    have h (Z : Matrix I J ℂ) : (∀ g, L (orbit P Q g Z) = L Z) ↔
        ∀ A ∈ t, L (A Z) = 0 := by
      have ht' := test (LinearMap.ker (L.comp (LinearMap.applyₗ (R := ℂ) Z)))
      change (∀ g, L (orbit P Q g Z - Z) = 0) ↔ (∀ A ∈ t, L (A Z) = 0) at ht'
      simpa only [map_sub, sub_eq_zero] using ht'
    exact ⟨fun H A hA Z => (h Z).mp (fun g => H g Z) A hA,
      fun H g Z => (h Z).mpr (fun A hA => H A hA Z) g⟩
  exact and_congr hY (forall_congr' fun L => imp_congr (hL L) Iff.rfl)

section Average

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  (P : G →* Matrix I I ℂ) (Q : G →* Matrix J J ℂ)

theorem orbit_mul (a b : G) (X : Matrix I J ℂ) :
    orbit P Q (a * b) X = orbit P Q a (orbit P Q b X) := by
  simp only [orbit, map_mul, mul_inv_rev, Matrix.mul_assoc]

theorem orbit_integrable (hP : Continuous P) (hQ : Continuous Q) (X : Matrix I J ℂ) :
    Integrable (ε := I → J → ℂ) (fun g => orbit P Q g X) μ :=
  ((hP.matrix_mul continuous_const).matrix_mul (hQ.comp continuous_inv)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem average (hP : Continuous P) (hQ : Continuous Q) (X : Matrix I J ℂ) :
    Solves P Q X (∫ g, orbit P Q g X ∂μ) ∧
      ∀ Y, Solves P Q X Y → Y = ∫ g, orbit P Q g X ∂μ := by
  have hi := orbit_integrable μ P Q hP hQ
  have hs : Solves P Q X (∫ g, orbit P Q g X ∂μ) := by
    constructor
    · intro a
      calc
        _ = ∫ g, orbit P Q a (orbit P Q g X) ∂μ :=
          ((orbitLinear P Q a).toContinuousLinearMap.integral_comp_comm (hi X)).symm
        _ = _ := by simp only [← orbit_mul]; exact integral_mul_left_eq_self (μ := μ) (fun g => orbit P Q g X) a
    · intro L hL
      calc
        _ = ∫ g, L (orbit P Q g X) ∂μ :=
          (L.toContinuousLinearMap.integral_comp_comm (hi X)).symm
        _ = _ := by simp [hL]
  refine ⟨hs, fun Y hY => ?_⟩
  ext i j
  let E := Matrix.entryLinearMap ℂ ℂ i j
  have hj (Z : Matrix I J ℂ) : Integrable (fun g : G => E (orbit P Q g⁻¹ Z)) μ :=
    (E.toContinuousLinearMap.continuous.comp
      (((hP.matrix_mul continuous_const).matrix_mul (hQ.comp continuous_inv)).comp
        continuous_inv)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let L : Matrix I J ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun Z => ∫ g, E (orbit P Q g⁻¹ Z) ∂μ
      map_add' := fun A B => by
        change (∫ g, E (orbitLinear P Q g⁻¹ (A + B)) ∂μ) = _
        simp only [map_add]
        exact integral_add (hj A) (hj B)
      map_smul' := fun c A => by
        change (∫ g, E (orbitLinear P Q g⁻¹ (c • A)) ∂μ) = _
        simp only [map_smul, RingHom.id_apply]
        exact integral_smul c _ }
  have hL (a : G) (Z : Matrix I J ℂ) : L (orbit P Q a Z) = L Z := by
    change (∫ g, E (orbit P Q g⁻¹ (orbit P Q a Z)) ∂μ) = _
    simp only [← orbit_mul]
    simp_rw [show ∀ g : G, g⁻¹ * a = (a⁻¹ * g)⁻¹ from fun g => by
      rw [mul_inv_rev, inv_inv]]
    exact integral_mul_left_eq_self (μ := μ) (fun g => E (orbit P Q g⁻¹ Z)) a⁻¹
  have fix (Z : Matrix I J ℂ) (hZ : ∀ g, orbit P Q g Z = Z) : L Z = Z i j := by
    change (∫ g, E (orbit P Q g⁻¹ Z) ∂μ) = _
    simp [hZ, E]
  rw [← fix Y hY.1, ← fix _ hs.1, hY.2 L hL, hs.2 L hL]

theorem kernel (hP : Continuous P) (hQ : Continuous Q) : KernelFormula μ P Q := by
  refine ⟨finiteTests P Q, fun X => ⟨_, (average μ P Q hP hQ X).1,
    (average μ P Q hP hQ X).2⟩, ?_⟩
  intro i j k l Y hY
  rw [(average μ P Q hP hQ _).2 Y hY]
  let E := (Matrix.entryLinearMap ℂ ℂ i l).toContinuousLinearMap
  refine Eq.trans ?_ (E.integral_comp_comm (orbit_integrable μ P Q hP hQ (Matrix.single j k 1)))
  apply integral_congr_ae
  filter_upwards [] with g
  change _ = (P g * Matrix.single j k (1 : ℂ) * Q g⁻¹) i l
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [Matrix.mul_single_apply_of_ne, hb]
  · simp

theorem answer (e : G →* M) (R : M →* Matrix I I ℂ) (S : M →* Matrix J J ℂ)
    (hR : Continuous (R.comp e)) (hS : Continuous (S.comp e)) : Answer μ e R S := by
  have cr : Continuous ((tensor R R).comp e) :=
    continuous_matrix fun i j => (hR.matrix_elem i.1 j.1).mul (hR.matrix_elem i.2 j.2)
  have ct : Continuous ((tensor R S).comp e) :=
    continuous_matrix fun i j => (hR.matrix_elem i.1 j.1).mul (hS.matrix_elem i.2 j.2)
  have cs : Continuous ((tensor S S).comp e) :=
    continuous_matrix fun i j => (hS.matrix_elem i.1 j.1).mul (hS.matrix_elem i.2 j.2)
  refine ⟨kernel μ _ _ cr cs, kernel μ _ _ ct ct, ?_, ?_⟩
  · intro i j k l m n r s Y hY
    have h := (kernel μ _ _ cr cs).2.2 (i,m) (j,n) (k,r) (l,s) Y hY
    exact (integral_congr_ae (Filter.Eventually.of_forall fun g => by
      change _ = (R (e g) i j * R (e g) m n) * (S (e g⁻¹) k l * S (e g⁻¹) r s)
      ring)).trans h
  · intro A B Y hY
    let T := (tensor R S).comp e
    let X := R B ⊗ₖ S (B ^ 2)
    let L := (Matrix.traceLinearMap (I × J) ℂ ℂ).comp
      (LinearMap.mulLeft ℂ (R A ⊗ₖ S (A ^ 2)))
    rw [(average μ T T ct ct X).2 Y hY]
    refine Eq.trans ?_ (L.toContinuousLinearMap.integral_comp_comm
      (orbit_integrable μ T T ct ct X))
    apply integral_congr_ae
    filter_upwards [] with g
    change _ = Matrix.trace ((R A ⊗ₖ S (A ^ 2)) * (T g * X * T g⁻¹))
    simp only [T, X, MonoidHom.comp_apply, tensor, MonoidHom.coe_mk, OneHom.coe_mk]
    simp only [Matrix.trace_kronecker, ← Matrix.mul_kronecker_mul, map_mul, Matrix.mul_assoc]

end Average

theorem compactUnitary (N : ℕ) : CompactSpace (U N) := by
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_closedBall (0 : Matrix (Fin N) (Fin N) ℂ) 1).of_isClosed_subset
    (isClosed_unitary (R := Matrix (Fin N) (Fin N) ℂ)) ?_
  intro A hA
  simpa [Metric.mem_closedBall, dist_zero_right] using
    entrywise_sup_norm_bound_of_unitary hA

end OMA.P_mo_339497

theorem OMA.solution : type_of% @OMA.S_mo_339497.main := by
  intro N d e μ _ _
  letI : BorelSpace (U N) := ⟨rfl⟩
  letI := OMA.P_mo_339497.compactUnitary N
  exact ⟨fun R S => OMA.P_mo_339497.answer μ _ R S,
    fun R S => OMA.P_mo_339497.answer μ _ R S, fun g => rfl⟩
