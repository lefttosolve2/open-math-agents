import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Periodic 3D Navier-Stokes H² Elliptic Regularity (Bochner / Calderon-Zygmund) & Galilean Reduction

We reduce `OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_R1.H2`
(uniform second-order `H²` seminorm bound `∫_{[0,1]³} ‖iteratedFDeriv ℝ 2 (v · t) x‖² ≤ E₂`)
to nonzero mean-zero initial data and two modular regularity estimates:
1. `H1`: Uniform `H¹` enstrophy bound (`∫_{[0,1]³} ‖fderiv ℝ (v · t) x‖² ≤ E₁`) for nonzero
   mean-zero smooth 1-periodic data.
2. `H2`: Conditional `H¹ → Δ L²` persistence — given a uniform `H¹` enstrophy bound on `[0, T)`,
   prove a uniform `L²` Laplacian bound `∫_{[0,1]³} ‖Δ (v · t) x‖² ≤ E₂`.

What this file proves unconditionally from scratch in Mathlib (zero `sorry`, standard axioms only):
1. **Exact 3D Periodic Bochner / Calderon-Zygmund Elliptic Regularity Identity on `𝕋³`**:
   Using 1-periodic integration by parts on `[0, 1]³` and Schwarz symmetry of mixed second/third
   derivatives, every `C³` 1-periodic vector field `w : ℝ³ → ℝ³` satisfies the exact identity
   `∑ i : Fin 3, ∑ j : Fin 3, ∫_{[0,1]³} ‖∂_i ∂_j w x‖² = ∫_{[0,1]³} ‖Δ w x‖²`.
2. **Pointwise Operator-Norm vs. Frobenius-Norm Bound for `iteratedFDeriv ℝ 2`**:
   For every `C²` vector field `w : ℝ³ → ℝ³`, Cauchy-Schwarz on `Fin 3 × Fin 3` yields
   `‖iteratedFDeriv ℝ 2 w x‖² ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖∂_i ∂_j w x‖²`, giving the
   unconditional 3D periodic `H²` elliptic regularity bound
   `∫_{[0,1]³} ‖iteratedFDeriv ℝ 2 w x‖² ≤ ∫_{[0,1]³} ‖Δ w x‖²`.
3. **Periodic Integral Translation Invariance & Galilean Mean-Velocity Reduction**:
   Every continuous 1-periodic `f : ℝ³ → ℝ` satisfies `∫_{[0,1]³} f (x + a) = ∫_{[0,1]³} f x`.
   Subtracting the spatial mean `c = ∫_{[0,1]³} u₀` eliminates constant initial data via smooth
   uniqueness (`v = c`, `D² v = 0`) and lifts the `L²` Laplacian bound back via Galilean boost.
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_R1_H2_R1

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry Filter Topology
open scoped Laplacian

/-- Uniform `H¹` enstrophy bound on `[0, 1]³` for nonzero mean-zero smooth 1-periodic data. -/
def H1 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ →
    (∫ x in {z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1}, u₀ x) = 0 →
    (∃ x : ℝ³, u₀ x ≠ 0) →
    ∀ T > (0 : ℝ), ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧
        (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧
        ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) →
      ∃ E₁ : ℝ, 0 ≤ E₁ ∧ ∀ t ∈ Ico 0 T,
        (∫ x in {z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1}, ‖fderiv ℝ (v · t) x‖ ^ 2) ≤ E₁

/-- Conditional `H¹ → Δ L²` persistence on `[0, 1]³` for nonzero mean-zero smooth 1-periodic data:
any solution with uniformly bounded `H¹` enstrophy has uniformly bounded `L²` Laplacian. -/
def H2 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ →
    (∫ x in {z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1}, u₀ x) = 0 →
    (∃ x : ℝ³, u₀ x ≠ 0) →
    ∀ T > (0 : ℝ), ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧
        (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧
        ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) →
      (∃ E₁ : ℝ, 0 ≤ E₁ ∧ ∀ t ∈ Ico 0 T,
        (∫ x in {z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1}, ‖fderiv ℝ (v · t) x‖ ^ 2) ≤ E₁) →
      ∃ E₂ : ℝ, 0 ≤ E₂ ∧ ∀ t ∈ Ico 0 T,
        (∫ x in {z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1}, ‖Δ (v · t) x‖ ^ 2) ≤ E₂

section Helpers

private abbrev unitCube : Set ℝ³ := {z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1}

private noncomputable abbrev eVec (i : Fin 3) : ℝ³ := EuclideanSpace.single i (1 : ℝ)

private abbrev SolOn (u₀ : ℝ³ → ℝ³) (T : ℝ) (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ) : Prop :=
  (∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      Δ (v · t) x - gradient (p · t) x) ∧
    (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧
    (∀ x, v x 0 = u₀ x) ∧
    ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧
    ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
    (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧
    (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))

/- ## Part 1: Unit Cube Geometry & 1-Periodic Integration by Parts -/

private lemma exists_unitCube_rep {α : Type*} {f : ℝ³ → α} (hf : IsOnePeriodic f) (x : ℝ³) :
    ∃ y ∈ unitCube, f x = f y := by
  have hshift_nat : ∀ (i : Fin 3) (n : ℕ) (z : ℝ³),
      f (z + (n : ℝ) • eVec i) = f z := by
    intro i n
    induction n with
    | zero => intro z; simp
    | succ n ih =>
      intro z
      have h1 : z + ((n + 1 : ℕ) : ℝ) • eVec i =
          (z + (n : ℝ) • eVec i) + eVec i := by
        push_cast; rw [add_smul, one_smul, add_assoc]
      rw [h1, hf _ i, ih]
  have hshift_int : ∀ (i : Fin 3) (k : ℤ) (z : ℝ³),
      f (z + (k : ℝ) • eVec i) = f z := by
    intro i k z
    cases k with
    | ofNat n => simpa using hshift_nat i n z
    | negSucc n =>
      have h1 := hshift_nat i (n + 1) (z + (Int.negSucc n : ℝ) • eVec i)
      have h2 : z + (Int.negSucc n : ℝ) • eVec i + ((n + 1 : ℕ) : ℝ) • eVec i = z := by
        rw [add_assoc, ← add_smul]
        have hzero : (Int.negSucc n : ℝ) + ((n + 1 : ℕ) : ℝ) = 0 := by
          simp [Int.cast_negSucc]
        rw [hzero, zero_smul, add_zero]
      rw [h2] at h1
      exact h1.symm
  let k0 : ℤ := ⌊x 0⌋
  let k1 : ℤ := ⌊x 1⌋
  let k2 : ℤ := ⌊x 2⌋
  let y : ℝ³ := x + (-k0 : ℝ) • eVec 0 + (-k1 : ℝ) • eVec 1 + (-k2 : ℝ) • eVec 2
  have hy_mem : y ∈ unitCube := by
    intro i
    fin_cases i
    · have : y 0 = x 0 - (k0 : ℝ) := by
        simp [y, eVec, EuclideanSpace.single, PiLp.single_apply]; ring
      change y 0 ∈ Icc 0 1; rw [this]
      exact ⟨sub_nonneg.mpr (Int.floor_le (x 0)), by linarith [Int.lt_floor_add_one (x 0)]⟩
    · have : y 1 = x 1 - (k1 : ℝ) := by
        simp [y, eVec, EuclideanSpace.single, PiLp.single_apply]; ring
      change y 1 ∈ Icc 0 1; rw [this]
      exact ⟨sub_nonneg.mpr (Int.floor_le (x 1)), by linarith [Int.lt_floor_add_one (x 1)]⟩
    · have : y 2 = x 2 - (k2 : ℝ) := by
        simp [y, eVec, EuclideanSpace.single, PiLp.single_apply]; ring
      change y 2 ∈ Icc 0 1; rw [this]
      exact ⟨sub_nonneg.mpr (Int.floor_le (x 2)), by linarith [Int.lt_floor_add_one (x 2)]⟩
  refine ⟨y, hy_mem, ?_⟩
  have h1 : f y = f (x + (-k0 : ℝ) • eVec 0 + (-k1 : ℝ) • eVec 1) := by
    simpa [y] using hshift_int 2 (-k2) (x + (-k0 : ℝ) • eVec 0 + (-k1 : ℝ) • eVec 1)
  have h2 : f (x + (-k0 : ℝ) • eVec 0 + (-k1 : ℝ) • eVec 1) = f (x + (-k0 : ℝ) • eVec 0) := by
    simpa using hshift_int 1 (-k1) (x + (-k0 : ℝ) • eVec 0)
  have h3 : f (x + (-k0 : ℝ) • eVec 0) = f x := by
    simpa using hshift_int 0 (-k0) x
  exact (h1.trans (h2.trans h3)).symm

private def cubeEquivCoord (i : Fin 3) : ℝ³ ≃ᵐ (Fin 2 → ℝ) × ℝ :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i)).trans
    MeasurableEquiv.prodComm

private lemma volume_preserving_cubeEquivCoord (i : Fin 3) :
    MeasurePreserving (cubeEquivCoord i) volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
    (PiLp.volume_preserving_toLp (Fin 3)).symm (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i) volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  have h3 : MeasurePreserving (MeasurableEquiv.prodComm (α := ℝ) (β := Fin 2 → ℝ)) volume volume :=
    MeasureTheory.Measure.measurePreserving_swap
  exact h3.comp (h2.comp h1)

private abbrev unitSquare : Set (Fin 2 → ℝ) := {y : Fin 2 → ℝ | ∀ j : Fin 2, y j ∈ Icc (0 : ℝ) 1}

private lemma cubeEquivCoord_symm_apply (i : Fin 3) (p : (Fin 2 → ℝ) × ℝ) :
    (cubeEquivCoord i).symm p = WithLp.toLp 2 (i.insertNth (α := fun _ => ℝ) p.2 p.1) := rfl

private lemma cubeEquivCoord_preimage (i : Fin 3) :
    (cubeEquivCoord i) ⁻¹' (unitSquare ×ˢ Icc (0 : ℝ) 1) = unitCube := by
  ext z
  change (∀ j : Fin 2, z (i.succAbove j) ∈ Icc (0 : ℝ) 1) ∧ z i ∈ Icc (0 : ℝ) 1 ↔
    ∀ k : Fin 3, z k ∈ Icc (0 : ℝ) 1
  constructor
  · rintro ⟨hj, hi⟩ k
    by_cases hk : k = i
    · subst hk; exact hi
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
      exact hj j
  · intro hz
    exact ⟨fun j => hz (i.succAbove j), hz i⟩

private lemma isCompact_unitSquare : IsCompact unitSquare := by
  have heq : unitSquare = Set.univ.pi (fun _ : Fin 2 => Icc (0 : ℝ) 1) := by
    ext y; simp only [unitSquare, mem_setOf_eq, mem_univ_pi, mem_Icc]
  rw [heq]
  exact isCompact_univ_pi (fun _ => isCompact_Icc)

private lemma measurableSet_unitSquare : MeasurableSet unitSquare :=
  isCompact_unitSquare.isClosed.measurableSet

private lemma isCompact_unitCube : IsCompact unitCube := by
  let hhomeo := PiLp.homeomorph (p := 2) (fun _ : Fin 3 => ℝ)
  have heq : unitCube = hhomeo ⁻¹' (Set.univ.pi (fun _ : Fin 3 => Icc (0 : ℝ) 1)) := by
    ext z; simp only [unitCube, mem_setOf_eq, mem_preimage, mem_univ_pi, mem_Icc]; rfl
  rw [heq]
  have hcomp : IsCompact (Set.univ.pi (fun _ : Fin 3 => Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  exact hhomeo.isCompact_preimage.mpr hcomp

private lemma measurableSet_unitCube : MeasurableSet unitCube :=
  isCompact_unitCube.isClosed.measurableSet

private lemma volume_box (a b : Fin 3 → ℝ) (hab : ∀ i, a i ≤ b i) :
    volume {z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (a i) (b i)} =
      ∏ i : Fin 3, ENNReal.ofReal (b i - a i) := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
    (PiLp.volume_preserving_toLp (Fin 3)).symm (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
  have hpre : (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
      (Set.univ.pi (fun i : Fin 3 => Icc (a i) (b i))) =
      {z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (a i) (b i)} := by
    ext z; simp only [mem_preimage, mem_univ_pi, mem_Icc, mem_setOf_eq]; rfl
  rw [← hpre, h1.measure_preimage (MeasurableSet.univ_pi (fun _ => measurableSet_Icc)).nullMeasurableSet]
  rw [show (volume : Measure (Fin 3 → ℝ)) = Measure.pi (fun _ => volume) from rfl, Measure.pi_pi]
  simp only [Real.volume_Icc]

private lemma volume_unitCube : volume unitCube = 1 := by
  have h := volume_box (fun _ => (0 : ℝ)) (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
  simpa [unitCube] using h

private lemma volume_real_unitCube : volume.real unitCube = 1 := by
  simp [Measure.real, volume_unitCube]

private lemma insertNth_succ_eq_add_single (i : Fin 3) (s : ℝ) (y : Fin 2 → ℝ) :
    WithLp.toLp 2 (i.insertNth s y) =
      WithLp.toLp 2 (i.insertNth (0 : ℝ) y) + s • eVec i := by
  ext k
  by_cases hk : k = i
  · subst hk
    simp [eVec, EuclideanSpace.single, PiLp.single_apply, Fin.insertNth_apply_same]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    simp [eVec, EuclideanSpace.single, PiLp.single_apply, Fin.insertNth_apply_succAbove,
      (Fin.succAbove_ne i j)]

private lemma continuous_insertNth_toLp (i : Fin 3) :
    Continuous (fun p : (Fin 2 → ℝ) × ℝ => WithLp.toLp 2 (i.insertNth (α := fun _ => ℝ) p.2 p.1)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro k
  by_cases hk : k = i
  · subst hk
    have h : (fun p : (Fin 2 → ℝ) × ℝ => k.insertNth (α := fun _ => ℝ) p.2 p.1 k) = fun p => p.2 :=
      funext fun p => Fin.insertNth_apply_same _ _ _
    rw [h]; exact continuous_snd
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    have h : (fun p : (Fin 2 → ℝ) × ℝ => i.insertNth (α := fun _ => ℝ) p.2 p.1 (i.succAbove j)) =
        fun p => p.1 j := funext fun p => Fin.insertNth_apply_succAbove _ _ _ _
    rw [h]; exact (continuous_apply j).comp continuous_fst

private lemma setIntegral_unitCube_eq_coord (i : Fin 3) {G : ℝ³ → ℝ} (hG : Continuous G) :
    ∫ x in unitCube, G x =
      ∫ y in unitSquare, ∫ s in (0 : ℝ)..1, G (WithLp.toLp 2 (i.insertNth (α := fun _ => ℝ) s y)) := by
  let S : Set ((Fin 2 → ℝ) × ℝ) := unitSquare ×ˢ Icc (0 : ℝ) 1
  have hmp := (volume_preserving_cubeEquivCoord i).symm (cubeEquivCoord i)
  have hpre : (cubeEquivCoord i).symm ⁻¹' unitCube = S := by
    ext ⟨y, s⟩
    have h1 := cubeEquivCoord_preimage i
    change (cubeEquivCoord i).symm (y, s) ∈ unitCube ↔ (y, s) ∈ S
    rw [← h1, mem_preimage, MeasurableEquiv.apply_symm_apply]
  have h1 : ∫ x in unitCube, G x = ∫ p in S, G (WithLp.toLp 2 (i.insertNth (α := fun _ => ℝ) p.2 p.1)) := by
    have h := hmp.setIntegral_preimage_emb (cubeEquivCoord i).symm.measurableEmbedding G unitCube
    rw [hpre] at h
    rw [← h]
    exact setIntegral_congr_fun (measurableSet_unitSquare.prod measurableSet_Icc)
      (fun p _ => by rw [cubeEquivCoord_symm_apply])
  rw [h1]
  have hGcomp : Continuous (fun p : (Fin 2 → ℝ) × ℝ => G (WithLp.toLp 2 (i.insertNth (α := fun _ => ℝ) p.2 p.1))) :=
    hG.comp (continuous_insertNth_toLp i)
  have hint_S : IntegrableOn (fun p : (Fin 2 → ℝ) × ℝ => G (WithLp.toLp 2 (i.insertNth (α := fun _ => ℝ) p.2 p.1))) S volume :=
    hGcomp.continuousOn.integrableOn_compact (isCompact_unitSquare.prod isCompact_Icc)
  dsimp only [S] at hint_S ⊢
  rw [Measure.volume_eq_prod] at hint_S ⊢
  rw [MeasureTheory.setIntegral_prod _ hint_S]
  refine setIntegral_congr_fun measurableSet_unitSquare (fun y _ => ?_)
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact (MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc).symm

/-- 1-periodic coordinate FTC on `[0, 1]³`: the integral of any partial derivative of a `C¹`
1-periodic scalar function vanishes. -/
private lemma integral_unitCube_fderiv_single_eq_zero (i : Fin 3) {F : ℝ³ → ℝ}
    (hF : ContDiff ℝ 1 F) (hper : IsOnePeriodic F) :
    ∫ x in unitCube, fderiv ℝ F x (eVec i) = 0 := by
  have hcont : Continuous (fun x : ℝ³ => fderiv ℝ F x (eVec i)) :=
    (hF.continuous_fderiv (by decide)).clm_apply continuous_const
  rw [setIntegral_unitCube_eq_coord i hcont]
  have hzero : ∀ y ∈ unitSquare,
      ∫ s in (0 : ℝ)..1, fderiv ℝ F (WithLp.toLp 2 (i.insertNth s y)) (eVec i) = 0 := by
    intro y _
    let γ : ℝ → ℝ³ := fun s => WithLp.toLp 2 (i.insertNth s y)
    have hγ_eq : ∀ s : ℝ, γ s = γ 0 + s • eVec i := fun s => insertNth_succ_eq_add_single i s y
    have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (eVec i) s := by
      intro s
      have hlin : HasDerivAt (fun t : ℝ => γ 0 + t • eVec i) (eVec i) s := by
        simpa using (hasDerivAt_id s).smul_const (eVec i) |>.const_add (γ 0)
      exact hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall hγ_eq)
    have hcomp_deriv : ∀ s : ℝ,
        HasDerivAt (fun t => F (γ t)) (fderiv ℝ F (γ s) (eVec i)) s := by
      intro s
      have hFd : HasFDerivAt F (fderiv ℝ F (γ s)) (γ s) :=
        (hF.differentiable (by decide) (γ s)).hasFDerivAt
      exact hFd.comp_hasDerivAt s (hγ_deriv s)
    have hcont_d : Continuous (fun s => fderiv ℝ F (γ s) (eVec i)) :=
      hcont.comp ((continuous_insertNth_toLp i).comp (continuous_const.prodMk continuous_id))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hcomp_deriv s) (hcont_d.intervalIntegrable 0 1)
    have hper1 : F (γ 1) = F (γ 0) := by
      rw [hγ_eq 1, one_smul]
      exact hper (γ 0) i
    rw [hftc, hper1, sub_self]
  rw [setIntegral_congr_fun measurableSet_unitSquare hzero]
  simp

private lemma isOnePeriodic_fderiv_single {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ³ → E} (hper : IsOnePeriodic f) (j : Fin 3) :
    IsOnePeriodic (fun x => fderiv ℝ f x (eVec j)) := by
  intro x i
  have hshift : (fun y => f (y + eVec i)) = f := funext (fun y => hper y i)
  have hcomp : fderiv ℝ (fun y => f (y + eVec i)) x = fderiv ℝ f (x + eVec i) :=
    fderiv_comp_add_right (eVec i)
  dsimp only
  change fderiv ℝ f (x + eVec i) (eVec j) = fderiv ℝ f x (eVec j)
  rw [← hcomp, hshift]

private lemma vec_eq_sum_eVec (u : ℝ³) : u = ∑ i : Fin 3, u i • eVec i := by
  ext k
  simp only [PiLp.toLp_apply, Finset.sum_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    eVec, EuclideanSpace.single, PiLp.single_apply]
  fin_cases k <;> simp [Fin.sum_univ_three]

private lemma divergence_eq_sum_coord {u : ℝ³ → ℝ³} (x : ℝ³) :
    ∇⬝ u x = ∑ i : Fin 3, (fderiv ℝ u x (eVec i)) i := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [divergence, LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hb : b.toBasis i = eVec i := by
    ext k
    simp [b, eVec, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply]
  have hrep : ∀ v : ℝ³, b.toBasis.repr v i = v i := fun v => by
    simp [b]
  rw [hb, hrep]

private lemma inner_gradient_eq_fderiv {q : ℝ³ → ℝ} (x u : ℝ³) :
    inner ℝ u (gradient q x) = fderiv ℝ q x u := by
  rw [real_inner_comm]
  have h := congrArg (fun L : StrongDual ℝ ℝ³ => L u) (toDual_gradient (𝕜 := ℝ) (f := q) (x := x))
  simpa [InnerProductSpace.toDual_apply_apply] using h

private lemma laplacian_eq_sum_fderiv_single {w : ℝ³ → ℝ³} (hw : ContDiff ℝ 2 w) (x : ℝ³) :
    Δ w x = ∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ w y (eVec i)) x (eVec i) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis w b]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hb : b i = eVec i := by
    ext k
    simp [b, eVec, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply]
  rw [hb, iteratedFDeriv_two_apply]
  have hd : DifferentiableAt ℝ (fderiv ℝ w) x :=
    ((hw.fderiv_right (m := 1) (by decide)).differentiable (by decide) x)
  have hcomp : fderiv ℝ (fun y => fderiv ℝ w y (eVec i)) x =
      (ContinuousLinearMap.apply ℝ ℝ³ (eVec i)).comp (fderiv ℝ (fderiv ℝ w) x) :=
    ((ContinuousLinearMap.apply ℝ ℝ³ (eVec i)).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  rw [hcomp]
  rfl

/-- Periodic viscous dissipation identity: `∫_{[0, 1]³} ⟪w, Δ w⟫ ≤ 0`. -/
private lemma integral_inner_laplacian_nonpos {w : ℝ³ → ℝ³}
    (hw : ContDiff ℝ 2 w) (hper : IsOnePeriodic w) :
    ∫ x in unitCube, inner ℝ (w x) (Δ w x) ≤ 0 := by
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by decide)
  have hdw_cd : ∀ i : Fin 3, ContDiff ℝ 1 (fun x => fderiv ℝ w x (eVec i)) := fun i =>
    (ContinuousLinearMap.apply ℝ ℝ³ (eVec i)).contDiff.comp (hw.fderiv_right (by decide))
  have hterm : ∀ i : Fin 3,
      ∫ x in unitCube, (inner ℝ (w x) (fderiv ℝ (fun y => fderiv ℝ w y (eVec i)) x (eVec i)) +
        ‖fderiv ℝ w x (eVec i)‖ ^ 2) = 0 := by
    intro i
    let F : ℝ³ → ℝ := fun x => inner ℝ (w x) (fderiv ℝ w x (eVec i))
    have hF_cd : ContDiff ℝ 1 F := hw1.inner ℝ (hdw_cd i)
    have hF_per : IsOnePeriodic F := fun x j => by
      dsimp only [F]
      have hp2 := isOnePeriodic_fderiv_single hper i x j
      dsimp only at hp2
      rw [hper x j, hp2]
    have hFz := integral_unitCube_fderiv_single_eq_zero i hF_cd hF_per
    rw [← hFz]
    refine setIntegral_congr_fun measurableSet_unitCube (fun x _ => ?_)
    have hdw_at : HasFDerivAt w (fderiv ℝ w x) x :=
      (hw1.differentiable (by decide) x).hasFDerivAt
    have hddw_at : HasFDerivAt (fun y => fderiv ℝ w y (eVec i))
        (fderiv ℝ (fun y => fderiv ℝ w y (eVec i)) x) x :=
      ((hdw_cd i).differentiable (by decide) x).hasFDerivAt
    have hFd := (hdw_at.inner ℝ hddw_at).fderiv
    change _ = fderiv ℝ (fun x => inner ℝ (w x) (fderiv ℝ w x (eVec i))) x (eVec i)
    rw [hFd]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, real_inner_self_eq_norm_sq]
  have hcont_i : ∀ i : Fin 3,
      Continuous (fun x => inner ℝ (w x) (fderiv ℝ (fun y => fderiv ℝ w y (eVec i)) x (eVec i))) :=
    fun i => hw.continuous.inner (((hdw_cd i).continuous_fderiv (by decide)).clm_apply continuous_const)
  have hcont_sq : ∀ i : Fin 3, Continuous (fun x => ‖fderiv ℝ w x (eVec i)‖ ^ 2) :=
    fun i => ((hdw_cd i).continuous.norm).pow 2
  have hsplit : ∫ x in unitCube, inner ℝ (w x) (Δ w x) =
      ∑ i : Fin 3, ∫ x in unitCube,
        inner ℝ (w x) (fderiv ℝ (fun y => fderiv ℝ w y (eVec i)) x (eVec i)) := by
    have hpt : ∀ x ∈ unitCube, inner ℝ (w x) (Δ w x) =
        ∑ i : Fin 3, inner ℝ (w x) (fderiv ℝ (fun y => fderiv ℝ w y (eVec i)) x (eVec i)) := by
      intro x _
      rw [laplacian_eq_sum_fderiv_single hw x, inner_sum]
    rw [setIntegral_congr_fun measurableSet_unitCube hpt,
      integral_finset_sum _ (fun i _ => (hcont_i i).continuousOn.integrableOn_compact isCompact_unitCube)]
  rw [hsplit]
  refine Finset.sum_nonpos (fun i _ => ?_)
  have hi_eq : (∫ x in unitCube, inner ℝ (w x) (fderiv ℝ (fun y => fderiv ℝ w y (eVec i)) x (eVec i))) +
      (∫ x in unitCube, ‖fderiv ℝ w x (eVec i)‖ ^ 2) = 0 := by
    rw [← integral_add ((hcont_i i).continuousOn.integrableOn_compact isCompact_unitCube)
      ((hcont_sq i).continuousOn.integrableOn_compact isCompact_unitCube)]
    exact hterm i
  have hnn : 0 ≤ ∫ x in unitCube, ‖fderiv ℝ w x (eVec i)‖ ^ 2 :=
    setIntegral_nonneg measurableSet_unitCube (fun x _ => sq_nonneg _)
  linarith

/-- Periodic pressure orthogonality: for `C¹` 1-periodic `w, q` with `∇⬝ w = 0`,
`∫_{[0, 1]³} ⟪w, ∇ q⟫ = 0`. -/
private lemma integral_inner_gradient_eq_zero {w : ℝ³ → ℝ³} {q : ℝ³ → ℝ}
    (hw : ContDiff ℝ 1 w) (hq : ContDiff ℝ 1 q)
    (hper_w : IsOnePeriodic w) (hper_q : IsOnePeriodic q)
    (hdiv : ∀ x, ∇⬝ w x = 0) :
    ∫ x in unitCube, inner ℝ (w x) (gradient q x) = 0 := by
  have hterm : ∀ i : Fin 3,
      ∫ x in unitCube, ((fderiv ℝ w x (eVec i)) i * q x + w x i * fderiv ℝ q x (eVec i)) = 0 := by
    intro i
    let F : ℝ³ → ℝ := fun x => w x i * q x
    have hwi_cd : ContDiff ℝ 1 (fun x => w x i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hw
    have hF_cd : ContDiff ℝ 1 F := hwi_cd.mul hq
    have hF_per : IsOnePeriodic F := fun x j => by dsimp only [F]; rw [hper_w x j, hper_q x j]
    have hFz := integral_unitCube_fderiv_single_eq_zero i hF_cd hF_per
    rw [← hFz]
    refine setIntegral_congr_fun measurableSet_unitCube (fun x _ => ?_)
    have hdw_at : HasFDerivAt w (fderiv ℝ w x) x := (hw.differentiable (by decide) x).hasFDerivAt
    have hdwi_at : HasFDerivAt (fun y => w y i) ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ w x)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hdw_at
    have hdq_at : HasFDerivAt q (fderiv ℝ q x) x := (hq.differentiable (by decide) x).hasFDerivAt
    have hFd := (hdwi_at.mul hdq_at).fderiv
    change _ = fderiv ℝ ((fun y => w y i) * q) x (eVec i)
    rw [hFd]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul, EuclideanSpace.proj, PiLp.proj_apply]
    ring
  have hcont_i : ∀ i : Fin 3,
      Continuous (fun x => (fderiv ℝ w x (eVec i)) i * q x + w x i * fderiv ℝ q x (eVec i)) := by
    intro i
    have h1 : Continuous (fun x => (fderiv ℝ w x (eVec i)) i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp ((hw.continuous_fderiv (by decide)).clm_apply continuous_const)
    have h2 : Continuous (fun x => w x i) := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hw.continuous
    have h3 : Continuous (fun x => fderiv ℝ q x (eVec i)) :=
      (hq.continuous_fderiv (by decide)).clm_apply continuous_const
    exact (h1.mul hq.continuous).add (h2.mul h3)
  have hpt : ∀ x ∈ unitCube, inner ℝ (w x) (gradient q x) =
      ∑ i : Fin 3, ((fderiv ℝ w x (eVec i)) i * q x + w x i * fderiv ℝ q x (eVec i)) := by
    intro x _
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← divergence_eq_sum_coord, hdiv x, zero_mul, zero_add]
    conv_lhs => rw [inner_gradient_eq_fderiv, vec_eq_sum_eVec (w x)]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul, smul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_unitCube hpt,
    integral_finset_sum _ (fun i _ => (hcont_i i).continuousOn.integrableOn_compact isCompact_unitCube)]
  simp only [hterm, Finset.sum_const_zero]

/-- Periodic advection skew-symmetry: for `C¹` 1-periodic `v₁, w` with `∇⬝ v₁ = 0`,
`∫_{[0, 1]³} ⟪w, (v₁ · ∇) w⟫ = 0`. -/
private lemma integral_inner_advection_eq_zero {v₁ w : ℝ³ → ℝ³}
    (hv₁ : ContDiff ℝ 1 v₁) (hw : ContDiff ℝ 1 w)
    (hper_v₁ : IsOnePeriodic v₁) (hper_w : IsOnePeriodic w)
    (hdiv : ∀ x, ∇⬝ v₁ x = 0) :
    ∫ x in unitCube, inner ℝ (w x) (fderiv ℝ w x (v₁ x)) = 0 := by
  have hterm : ∀ i : Fin 3,
      ∫ x in unitCube, ((fderiv ℝ v₁ x (eVec i)) i * ((1 / 2 : ℝ) * ‖w x‖ ^ 2) +
        v₁ x i * inner ℝ (w x) (fderiv ℝ w x (eVec i))) = 0 := by
    intro i
    let q : ℝ³ → ℝ := fun x => (1 / 2 : ℝ) * inner ℝ (w x) (w x)
    let F : ℝ³ → ℝ := fun x => v₁ x i * q x
    have hv₁i_cd : ContDiff ℝ 1 (fun x => v₁ x i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hv₁
    have hq_cd : ContDiff ℝ 1 q := contDiff_const.mul (hw.inner ℝ hw)
    have hF_cd : ContDiff ℝ 1 F := hv₁i_cd.mul hq_cd
    have hF_per : IsOnePeriodic F := fun x j => by dsimp only [F, q]; rw [hper_v₁ x j, hper_w x j]
    have hFz := integral_unitCube_fderiv_single_eq_zero i hF_cd hF_per
    rw [← hFz]
    refine setIntegral_congr_fun measurableSet_unitCube (fun x _ => ?_)
    have hdv₁_at : HasFDerivAt v₁ (fderiv ℝ v₁ x) x := (hv₁.differentiable (by decide) x).hasFDerivAt
    have hdv₁i_at : HasFDerivAt (fun y => v₁ y i) ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ v₁ x)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hdv₁_at
    have hdw_at : HasFDerivAt w (fderiv ℝ w x) x := (hw.differentiable (by decide) x).hasFDerivAt
    have hdq_at := (hdw_at.inner ℝ hdw_at).const_mul (1 / 2 : ℝ)
    have hFd := (hdv₁i_at.mul hdq_at).fderiv
    change _ = fderiv ℝ ((fun y => v₁ y i) * q) x (eVec i)
    rw [hFd]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_eq_mul,
      fderivInnerCLM_apply, real_inner_self_eq_norm_sq, EuclideanSpace.proj, PiLp.proj_apply]
    rw [real_inner_comm (fderiv ℝ w x (eVec i)) (w x)]
    ring
  have hcont_i : ∀ i : Fin 3,
      Continuous (fun x => (fderiv ℝ v₁ x (eVec i)) i * ((1 / 2 : ℝ) * ‖w x‖ ^ 2) +
        v₁ x i * inner ℝ (w x) (fderiv ℝ w x (eVec i))) := by
    intro i
    have h1 : Continuous (fun x => (fderiv ℝ v₁ x (eVec i)) i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp ((hv₁.continuous_fderiv (by decide)).clm_apply continuous_const)
    have h2 : Continuous (fun x => (1 / 2 : ℝ) * ‖w x‖ ^ 2) :=
      continuous_const.mul (hw.continuous.norm.pow 2)
    have h3 : Continuous (fun x => v₁ x i) := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hv₁.continuous
    have h4 : Continuous (fun x => inner ℝ (w x) (fderiv ℝ w x (eVec i))) :=
      hw.continuous.inner ((hw.continuous_fderiv (by decide)).clm_apply continuous_const)
    exact (h1.mul h2).add (h3.mul h4)
  have hpt : ∀ x ∈ unitCube, inner ℝ (w x) (fderiv ℝ w x (v₁ x)) =
      ∑ i : Fin 3, ((fderiv ℝ v₁ x (eVec i)) i * ((1 / 2 : ℝ) * ‖w x‖ ^ 2) +
        v₁ x i * inner ℝ (w x) (fderiv ℝ w x (eVec i))) := by
    intro x _
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← divergence_eq_sum_coord, hdiv x, zero_mul, zero_add]
    conv_lhs => rw [vec_eq_sum_eVec (v₁ x)]
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul, real_inner_smul_right]
  rw [setIntegral_congr_fun measurableSet_unitCube hpt,
    integral_finset_sum _ (fun i _ => (hcont_i i).continuousOn.integrableOn_compact isCompact_unitCube)]
  simp only [hterm, Finset.sum_const_zero]

/-- A continuous nonnegative function on `[0, 1]³` with zero integral vanishes everywhere on `[0, 1]³`. -/
private lemma eq_zero_on_unitCube_of_integral_eq_zero {f : ℝ³ → ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x) (hint : ∫ x in unitCube, f x = 0) :
    ∀ x ∈ unitCube, f x = 0 := by
  intro y hy
  by_contra hne
  have hpos : 0 < f y := lt_of_le_of_ne (hf_nn y) (Ne.symm hne)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt (f y / 2) (by linarith)
  let r : ℝ := min (1 / 2 : ℝ) (δ / 4)
  have hr_pos : 0 < r := lt_min (by norm_num) (by linarith)
  have hr_half : r ≤ 1 / 2 := min_le_left _ _
  have hr_δ : r ≤ δ / 4 := min_le_right _ _
  let a : Fin 3 → ℝ := fun i => if y i ≤ 1 / 2 then y i else y i - r
  let b : Fin 3 → ℝ := fun i => a i + r
  let Q : Set ℝ³ := {z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (a i) (b i)}
  have hQ_sub : Q ⊆ unitCube := by
    intro z hz i
    have hzi := hz i
    have hyi := hy i
    dsimp only [a, b] at hzi
    split_ifs at hzi with hle
    · exact ⟨le_trans hyi.1 hzi.1, le_trans hzi.2 (by linarith)⟩
    · exact ⟨le_trans (by linarith) hzi.1, le_trans hzi.2 (by linarith [hyi.2])⟩
  have hQ_meas : MeasurableSet Q := by
    let hhomeo := PiLp.homeomorph (p := 2) (fun _ : Fin 3 => ℝ)
    have heq : Q = hhomeo ⁻¹' (Set.univ.pi (fun i => Icc (a i) (b i))) := by
      ext z; simp only [Q, mem_setOf_eq, mem_preimage, mem_univ_pi, mem_Icc]; rfl
    rw [heq]
    exact (MeasurableSet.univ_pi (fun _ => measurableSet_Icc)).preimage hhomeo.continuous.measurable
  have hQ_vol : volume.real Q = r ^ 3 := by
    have hv := volume_box a b (fun i => by dsimp only [b]; linarith)
    have hba : ∀ i : Fin 3, b i - a i = r := fun i => by dsimp only [b]; ring
    simp only [hba, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hv
    simp only [Measure.real, Q, hv, ← ENNReal.ofReal_pow hr_pos.le, ENNReal.toReal_ofReal (pow_nonneg hr_pos.le 3)]
  have hQ_lb : ∀ z ∈ Q, f y / 2 ≤ f z := by
    intro z hz
    have hdist : dist z y < δ := by
      rw [dist_eq_norm]
      have hsq : ‖z - y‖ ^ 2 ≤ 3 * r ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hsum : ∑ i : Fin 3, ‖(z - y) i‖ ^ 2 ≤ ∑ _i : Fin 3, r ^ 2 := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          have hzi := hz i
          dsimp only [a, b] at hzi
          have habs : |z i - y i| ≤ r := by
            split_ifs at hzi with hle <;> rw [abs_le] <;> constructor <;> linarith [hzi.1, hzi.2]
          rw [PiLp.sub_apply, Real.norm_eq_abs]
          nlinarith [abs_nonneg (z i - y i)]
        simpa using hsum
      have hlt : ‖z - y‖ ^ 2 < δ ^ 2 := by nlinarith
      nlinarith [norm_nonneg (z - y)]
    have hfz := hball hdist
    rw [Real.dist_eq, abs_lt] at hfz
    linarith
  have hle1 : (f y / 2) * r ^ 3 ≤ ∫ z in Q, f z := by
    have hconst : ∫ _z in Q, (f y / 2) = (f y / 2) * r ^ 3 := by
      rw [setIntegral_const, hQ_vol, smul_eq_mul, mul_comm]
    rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const (by
        have hv := volume_box a b (fun i => by dsimp only [b]; linarith)
        have : volume Q < ⊤ := by
          rw [show volume Q = ∏ i : Fin 3, ENNReal.ofReal (b i - a i) from hv]
          exact ENNReal.prod_lt_top (fun _ _ => ENNReal.ofReal_lt_top)
        exact this.ne))
      (hf_cont.continuousOn.integrableOn_compact (isCompact_unitCube.of_isClosed_subset
        (by
          let hhomeo := PiLp.homeomorph (p := 2) (fun _ : Fin 3 => ℝ)
          have heq : Q = hhomeo ⁻¹' (Set.univ.pi (fun i => Icc (a i) (b i))) := by
            ext z; simp only [Q, mem_setOf_eq, mem_preimage, mem_univ_pi, mem_Icc]; rfl
          rw [heq]
          exact (isCompact_univ_pi (fun _ => isCompact_Icc)).isClosed.preimage hhomeo.continuous) hQ_sub))
      hQ_meas hQ_lb
  have hle2 : ∫ z in Q, f z ≤ ∫ z in unitCube, f z :=
    setIntegral_mono_set (hf_cont.continuousOn.integrableOn_compact isCompact_unitCube)
      (Filter.Eventually.of_forall hf_nn) hQ_sub.eventuallyLE
  have hprod_pos : 0 < (f y / 2) * r ^ 3 := mul_pos (by linarith) (pow_pos hr_pos 3)
  linarith

/- ## Part 2: Slice Regularity & Uniqueness via Energy Dissipation + Grönwall -/

private lemma slice_x_Ico {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : ℝ³ → ℝ → F} {T : ℝ} (hw : ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ico 0 T))
    {t : ℝ} (ht : t ∈ Ico 0 T) : ContDiff ℝ ∞ (fun x => w x t) := by
  have : ContDiffOn ℝ ∞ (fun x : ℝ³ => (↿w) (x, t)) univ :=
    hw.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun x _ => ⟨mem_univ _, ht⟩)
  exact contDiffOn_univ.mp this

private lemma slice_t_Ico {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : ℝ³ → ℝ → F} {T : ℝ} (hw : ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ico 0 T)) (x : ℝ³) :
    ContDiffOn ℝ ∞ (fun t => w x t) (Ico 0 T) :=
  hw.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ ht => ⟨mem_univ _, ht⟩)

private lemma derivWithin_Ici_eq_deriv_Ioo {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} {T t : ℝ} (ht : t ∈ Ioo 0 T) :
    derivWithin g (Ici 0) t = deriv g t := by
  have hnhds : Ici (0 : ℝ) ∈ 𝓝 t :=
    Filter.mem_of_superset (Ioi_mem_nhds ht.1) Ioi_subset_Ici_self
  exact derivWithin_of_mem_nhds hnhds

private lemma derivWithin_Ici_congr_Ico {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g₁ g₂ : ℝ → F} {T t : ℝ} (ht : t ∈ Ico 0 T) (heq : ∀ s ∈ Ico 0 T, g₁ s = g₂ s) :
    derivWithin g₁ (Ici 0) t = derivWithin g₂ (Ici 0) t := by
  refine Filter.EventuallyEq.derivWithin_eq ?_ (heq t ht)
  have hmem : Ico 0 T ∈ 𝓝[Ici 0] t := by
    rw [mem_nhdsWithin]
    exact ⟨Iio T, isOpen_Iio, ht.2, fun s ⟨hs1, hs2⟩ => ⟨hs2, hs1⟩⟩
  exact Filter.eventually_of_mem hmem heq

private lemma laplacian_sub_smooth {f₁ f₂ : ℝ³ → ℝ³} (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (x : ℝ³) : Δ (fun y => f₁ y - f₂ y) x = Δ f₁ x - Δ f₂ x := by
  rw [laplacian_eq_sum_fderiv_single (hf₁.sub hf₂) x,
    laplacian_eq_sum_fderiv_single hf₁ x, laplacian_eq_sum_fderiv_single hf₂ x,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have heq : (fun y => fderiv ℝ (fun z => f₁ z - f₂ z) y (eVec i)) =
      fun y => fderiv ℝ f₁ y (eVec i) - fderiv ℝ f₂ y (eVec i) := funext fun y => by
    have hd1 : DifferentiableAt ℝ f₁ y := hf₁.differentiable (by decide) y
    have hd2 : DifferentiableAt ℝ f₂ y := hf₂.differentiable (by decide) y
    rw [fderiv_fun_sub hd1 hd2, ContinuousLinearMap.sub_apply]
  rw [heq]
  have hd1' : DifferentiableAt ℝ (fun y => fderiv ℝ f₁ y (eVec i)) x :=
    ((ContinuousLinearMap.apply ℝ ℝ³ (eVec i)).contDiff.comp
      (hf₁.fderiv_right (m := 1) (by decide))).differentiable (by decide) x
  have hd2' : DifferentiableAt ℝ (fun y => fderiv ℝ f₂ y (eVec i)) x :=
    ((ContinuousLinearMap.apply ℝ ℝ³ (eVec i)).contDiff.comp
      (hf₂.fderiv_right (m := 1) (by decide))).differentiable (by decide) x
  rw [fderiv_fun_sub hd1' hd2', ContinuousLinearMap.sub_apply]

private lemma laplacian_add_const_smooth {f : ℝ³ → ℝ³} (hf : ContDiff ℝ 2 f) (c x : ℝ³) :
    Δ (fun y => f y + c) x = Δ f x := by
  rw [laplacian_eq_sum_fderiv_single (hf.add contDiff_const) x, laplacian_eq_sum_fderiv_single hf x]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have heq : (fun y => fderiv ℝ (fun z => f z + c) y (eVec i)) =
      fun y => fderiv ℝ f y (eVec i) := funext fun y => by
    have hd : DifferentiableAt ℝ f y := hf.differentiable (by decide) y
    rw [fderiv_fun_add hd (differentiableAt_const _), fderiv_fun_const, Pi.zero_apply, add_zero]
  rw [heq]

/-- Pointwise-in-time energy dissipation inequality for the difference of two smooth 1-periodic
Navier-Stokes solutions on `[0, min T₁ T₂)`. -/
private lemma periodic_ns_energy_ineq_at {u₀ : ℝ³ → ℝ³} {T₁ T₂ s K : ℝ}
    {v₁ v₂ : ℝ³ → ℝ → ℝ³} {p₁ p₂ : ℝ³ → ℝ → ℝ}
    (h1 : SolOn u₀ T₁ v₁ p₁) (h2 : SolOn u₀ T₂ v₂ p₂)
    (hs1 : s ∈ Ioo 0 T₁) (hs2 : s ∈ Ioo 0 T₂)
    (hDv2 : ∀ z ∈ unitCube, ‖fderiv ℝ (v₂ · s) z‖ ≤ K) :
    (∫ z in unitCube, inner ℝ (v₁ z s - v₂ z s) (deriv (fun u => v₁ z u - v₂ z u) s)) ≤
      2 * K * (∫ z in unitCube, (1 / 2 : ℝ) * ‖v₁ z s - v₂ z s‖ ^ 2) := by
  rcases h1 with ⟨hns1, hdiv1, _, hv1_sm, hp1_sm, hv1_per, hp1_per⟩
  rcases h2 with ⟨hns2, hdiv2, _, hv2_sm, hp2_sm, hv2_per, hp2_per⟩
  let w : ℝ³ → ℝ → ℝ³ := fun x t => v₁ x t - v₂ x t
  let q : ℝ³ → ℝ → ℝ := fun x t => p₁ x t - p₂ x t
  have hs1' : s ∈ Ico 0 T₁ := ⟨hs1.1.le, hs1.2⟩
  have hs2' : s ∈ Ico 0 T₂ := ⟨hs2.1.le, hs2.2⟩
  have hv1s : ContDiff ℝ ∞ (fun z => v₁ z s) := slice_x_Ico hv1_sm hs1'
  have hv2s : ContDiff ℝ ∞ (fun z => v₂ z s) := slice_x_Ico hv2_sm hs2'
  have hp1s : ContDiff ℝ ∞ (fun z => p₁ z s) := slice_x_Ico hp1_sm hs1'
  have hp2s : ContDiff ℝ ∞ (fun z => p₂ z s) := slice_x_Ico hp2_sm hs2'
  have hws : ContDiff ℝ ∞ (fun z => w z s) := hv1s.sub hv2s
  have hqs : ContDiff ℝ ∞ (fun z => q z s) := hp1s.sub hp2s
  have hws_per : IsOnePeriodic (fun z => w z s) := fun z j => by
    have h1p := hv1_per s hs1' z j; have h2p := hv2_per s hs2' z j
    dsimp only [w] at h1p h2p ⊢; rw [h1p, h2p]
  have hqs_per : IsOnePeriodic (fun z => q z s) := fun z j => by
    have h1p := hp1_per s hs1' z j; have h2p := hp2_per s hs2' z j
    dsimp only [q] at h1p h2p ⊢; rw [h1p, h2p]
  have hws_div : ∀ z, ∇⬝ (fun y => w y s) z = 0 := by
    intro z
    have hd1 : DifferentiableAt ℝ (v₁ · s) z := (hv1s.differentiable (by simp) z)
    have hd2 : DifferentiableAt ℝ (v₂ · s) z := (hv2s.differentiable (by simp) z)
    have hd2' : DifferentiableAt ℝ (fun y => (-1 : ℝ) • v₂ y s) z := hd2.const_smul (-1 : ℝ)
    have hsub : (fun y => w y s) = fun y => v₁ y s + (-1 : ℝ) • v₂ y s := by
      ext y; simp [w, sub_eq_add_neg]
    rw [hsub, divergence_add hd1 hd2', divergence_smul (-1 : ℝ) hd2,
      hdiv1 z s hs1', hdiv2 z s hs2']
    ring
  have hpde_diff : ∀ z : ℝ³,
      deriv (w z ·) s =
        Δ (w · s) z - gradient (q · s) z -
        fderiv ℝ (w · s) z (v₁ z s) - fderiv ℝ (v₂ · s) z (w z s) := by
    intro z
    have hd1t : HasDerivAt (v₁ z ·) (deriv (v₁ z ·) s) s :=
      (((slice_t_Ico hv1_sm z).differentiableOn (by simp) s hs1').differentiableAt
        (Filter.mem_of_superset (Ioo_mem_nhds hs1.1 hs1.2) (fun u hu => ⟨hu.1.le, hu.2⟩))).hasDerivAt
    have hd2t : HasDerivAt (v₂ z ·) (deriv (v₂ z ·) s) s :=
      (((slice_t_Ico hv2_sm z).differentiableOn (by simp) s hs2').differentiableAt
        (Filter.mem_of_superset (Ioo_mem_nhds hs2.1 hs2.2) (fun u hu => ⟨hu.1.le, hu.2⟩))).hasDerivAt
    have hdw_sub : deriv (w z ·) s = deriv (v₁ z ·) s - deriv (v₂ z ·) s := (hd1t.sub hd2t).deriv
    have heq1 := hns1 z s hs1'
    have heq2 := hns2 z s hs2'
    rw [derivWithin_Ici_eq_deriv_Ioo (T := T₁) hs1] at heq1
    rw [derivWithin_Ici_eq_deriv_Ioo (T := T₂) hs2] at heq2
    have hlap_sub : Δ (w · s) z = Δ (v₁ · s) z - Δ (v₂ · s) z :=
      laplacian_sub_smooth (hv1s.of_le (WithTop.coe_le_coe.mpr le_top)) (hv2s.of_le (WithTop.coe_le_coe.mpr le_top)) z
    have hgrad_sub : gradient (q · s) z = gradient (p₁ · s) z - gradient (p₂ · s) z := by
      have hd1 : DifferentiableAt ℝ (p₁ · s) z := (hp1s.differentiable (by simp) z)
      have hd2 : DifferentiableAt ℝ (p₂ · s) z := (hp2s.differentiable (by simp) z)
      simp only [gradient, q]
      rw [fderiv_fun_sub hd1 hd2, map_sub]
    have hfd_sub : fderiv ℝ (w · s) z (v₁ z s) =
        fderiv ℝ (v₁ · s) z (v₁ z s) - fderiv ℝ (v₂ · s) z (v₁ z s) := by
      have hd1 : DifferentiableAt ℝ (v₁ · s) z := (hv1s.differentiable (by simp) z)
      have hd2 : DifferentiableAt ℝ (v₂ · s) z := (hv2s.differentiable (by simp) z)
      change fderiv ℝ (fun y => v₁ y s - v₂ y s) z (v₁ z s) = _
      rw [fderiv_fun_sub hd1 hd2, ContinuousLinearMap.sub_apply]
    have hfd_v2w : fderiv ℝ (v₂ · s) z (w z s) =
        fderiv ℝ (v₂ · s) z (v₁ z s) - fderiv ℝ (v₂ · s) z (v₂ z s) := by
      change fderiv ℝ (v₂ · s) z (v₁ z s - v₂ z s) = _
      rw [map_sub]
    rw [hdw_sub, hlap_sub, hgrad_sub, hfd_sub, hfd_v2w]
    have h1' : deriv (v₁ z ·) s = Δ (v₁ · s) z - gradient (p₁ · s) z - fderiv ℝ (v₁ · s) z (v₁ z s) :=
      eq_sub_of_add_eq heq1
    have h2' : deriv (v₂ z ·) s = Δ (v₂ · s) z - gradient (p₂ · s) z - fderiv ℝ (v₂ · s) z (v₂ z s) :=
      eq_sub_of_add_eq heq2
    rw [h1', h2']
    abel
  have hcont_lap : Continuous (fun z => inner ℝ (w z s) (Δ (w · s) z)) := by
    have hΔc : Continuous (Δ (w · s)) := by
      have heq : Δ (w · s) = fun z => ∑ i : Fin 3,
          fderiv ℝ (fun y => fderiv ℝ (w · s) y (eVec i)) z (eVec i) :=
        funext (laplacian_eq_sum_fderiv_single (hws.of_le (WithTop.coe_le_coe.mpr le_top)))
      rw [heq]
      refine continuous_finset_sum _ (fun i _ => ?_)
      have hcd1 : ContDiff ℝ 1 (fun y => fderiv ℝ (w · s) y (eVec i)) :=
        (ContinuousLinearMap.apply ℝ ℝ³ (eVec i)).contDiff.comp
          ((hws.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).fderiv_right (m := 1) (by decide))
      exact (hcd1.continuous_fderiv (by decide)).clm_apply continuous_const
    exact hws.continuous.inner hΔc
  have hcont_grad : Continuous (fun z => inner ℝ (w z s) (gradient (q · s) z)) := by
    have hgc : Continuous (gradient (q · s)) :=
      (toDual ℝ ℝ³).symm.continuous.comp ((hqs.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))).continuous_fderiv (by decide))
    exact hws.continuous.inner hgc
  have hcont_adv : Continuous (fun z => inner ℝ (w z s) (fderiv ℝ (w · s) z (v₁ z s))) :=
    hws.continuous.inner (((hws.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))).continuous_fderiv (by decide)).clm_apply hv1s.continuous)
  have hcont_str : Continuous (fun z => inner ℝ (w z s) (fderiv ℝ (v₂ · s) z (w z s))) :=
    hws.continuous.inner (((hv2s.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))).continuous_fderiv (by decide)).clm_apply hws.continuous)
  have hsplit : ∫ z in unitCube, inner ℝ (w z s) (deriv (w z ·) s) =
      (∫ z in unitCube, inner ℝ (w z s) (Δ (w · s) z)) -
      (∫ z in unitCube, inner ℝ (w z s) (gradient (q · s) z)) -
      (∫ z in unitCube, inner ℝ (w z s) (fderiv ℝ (w · s) z (v₁ z s))) -
      (∫ z in unitCube, inner ℝ (w z s) (fderiv ℝ (v₂ · s) z (w z s))) := by
    have hpt : ∀ z ∈ unitCube, inner ℝ (w z s) (deriv (w z ·) s) =
        inner ℝ (w z s) (Δ (w · s) z) - inner ℝ (w z s) (gradient (q · s) z) -
        inner ℝ (w z s) (fderiv ℝ (w · s) z (v₁ z s)) -
        inner ℝ (w z s) (fderiv ℝ (v₂ · s) z (w z s)) := by
      intro z _
      rw [hpde_diff z, inner_sub_right, inner_sub_right, inner_sub_right]
    rw [setIntegral_congr_fun measurableSet_unitCube hpt]
    have i1 := hcont_lap.continuousOn.integrableOn_compact (μ := volume) isCompact_unitCube
    have i2 := hcont_grad.continuousOn.integrableOn_compact (μ := volume) isCompact_unitCube
    have i3 := hcont_adv.continuousOn.integrableOn_compact (μ := volume) isCompact_unitCube
    have i4 := hcont_str.continuousOn.integrableOn_compact (μ := volume) isCompact_unitCube
    have i12 : IntegrableOn (fun z => inner ℝ (w z s) (Δ (w · s) z) - inner ℝ (w z s) (gradient (q · s) z)) unitCube volume := i1.sub i2
    have i123 : IntegrableOn (fun z => inner ℝ (w z s) (Δ (w · s) z) - inner ℝ (w z s) (gradient (q · s) z) - inner ℝ (w z s) (fderiv ℝ (w · s) z (v₁ z s))) unitCube volume := i12.sub i3
    rw [integral_sub i123 i4, integral_sub i12 i3, integral_sub i1 i2]
  change ∫ z in unitCube, inner ℝ (w z s) (deriv (w z ·) s) ≤
      2 * K * (∫ z in unitCube, (1 / 2 : ℝ) * ‖w z s‖ ^ 2)
  rw [hsplit]
  have hI1 : ∫ z in unitCube, inner ℝ (w z s) (Δ (w · s) z) ≤ 0 :=
    integral_inner_laplacian_nonpos (hws.of_le (WithTop.coe_le_coe.mpr le_top)) hws_per
  have hI2 : ∫ z in unitCube, inner ℝ (w z s) (gradient (q · s) z) = 0 :=
    integral_inner_gradient_eq_zero (hws.of_le (WithTop.coe_le_coe.mpr le_top)) (hqs.of_le (WithTop.coe_le_coe.mpr le_top))
      hws_per hqs_per hws_div
  have hI3 : ∫ z in unitCube, inner ℝ (w z s) (fderiv ℝ (w · s) z (v₁ z s)) = 0 :=
    integral_inner_advection_eq_zero (hv1s.of_le (WithTop.coe_le_coe.mpr le_top)) (hws.of_le (WithTop.coe_le_coe.mpr le_top))
      (hv1_per s hs1') hws_per (fun z => hdiv1 z s hs1')
  have hI4 : -(∫ z in unitCube, inner ℝ (w z s) (fderiv ℝ (v₂ · s) z (w z s))) ≤
      2 * K * (∫ z in unitCube, (1 / 2 : ℝ) * ‖w z s‖ ^ 2) := by
    have hneg : -(∫ z in unitCube, inner ℝ (w z s) (fderiv ℝ (v₂ · s) z (w z s))) =
        ∫ z in unitCube, -(inner ℝ (w z s) (fderiv ℝ (v₂ · s) z (w z s))) :=
      (integral_neg _).symm
    have hrhs : 2 * K * (∫ z in unitCube, (1 / 2 : ℝ) * ‖w z s‖ ^ 2) =
        ∫ z in unitCube, (2 * K) * ((1 / 2 : ℝ) * ‖w z s‖ ^ 2) :=
      (integral_const_mul (2 * K) _).symm
    rw [hneg, hrhs]
    refine setIntegral_mono_on (hcont_str.neg.continuousOn.integrableOn_compact isCompact_unitCube)
      ((continuous_const.mul (continuous_const.mul (hws.continuous.norm.pow 2))).continuousOn.integrableOn_compact
        isCompact_unitCube)
      measurableSet_unitCube (fun z hz => ?_)
    have hcs : |inner ℝ (w z s) (fderiv ℝ (v₂ · s) z (w z s))| ≤
        ‖w z s‖ * ‖fderiv ℝ (v₂ · s) z (w z s)‖ := abs_real_inner_le_norm _ _
    have hop : ‖fderiv ℝ (v₂ · s) z (w z s)‖ ≤ ‖fderiv ℝ (v₂ · s) z‖ * ‖w z s‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have hdv : ‖fderiv ℝ (v₂ · s) z‖ ≤ K := hDv2 z hz
    have h1' : -(inner ℝ (w z s) (fderiv ℝ (v₂ · s) z (w z s))) ≤
        |inner ℝ (w z s) (fderiv ℝ (v₂ · s) z (w z s))| := neg_le_abs _
    have h2' : ‖w z s‖ * ‖fderiv ℝ (v₂ · s) z (w z s)‖ ≤ K * ‖w z s‖ ^ 2 := by
      have h3' : ‖fderiv ℝ (v₂ · s) z (w z s)‖ ≤ K * ‖w z s‖ :=
        hop.trans (mul_le_mul_of_nonneg_right hdv (norm_nonneg _))
      have h4' := mul_le_mul_of_nonneg_left h3' (norm_nonneg (w z s))
      nlinarith
    linarith
  linarith

/-- Unconditional uniqueness of smooth 1-periodic 3D Navier-Stokes velocities on overlapping
intervals `[0, T₁)` and `[0, T₂)`. -/
private theorem periodic_ns_unique_velocity {u₀ : ℝ³ → ℝ³} {T₁ T₂ : ℝ}
    {v₁ v₂ : ℝ³ → ℝ → ℝ³} {p₁ p₂ : ℝ³ → ℝ → ℝ}
    (h1 : SolOn u₀ T₁ v₁ p₁) (h2 : SolOn u₀ T₂ v₂ p₂) :
    ∀ x, ∀ t ∈ Ico 0 (min T₁ T₂), v₁ x t = v₂ x t := by
  have h1_save := h1
  have h2_save := h2
  rcases h1 with ⟨_, _, hinit1, hv1_sm, _, hv1_per, _⟩
  rcases h2 with ⟨_, _, hinit2, hv2_sm, _, hv2_per, _⟩
  let T := min T₁ T₂
  have hT_le1 : T ≤ T₁ := min_le_left _ _
  have hT_le2 : T ≤ T₂ := min_le_right _ _
  let w : ℝ³ → ℝ → ℝ³ := fun x t => v₁ x t - v₂ x t
  have hw_sm : ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ico 0 T) :=
    (hv1_sm.mono (prod_mono Subset.rfl (Ico_subset_Ico_right hT_le1))).sub
      (hv2_sm.mono (prod_mono Subset.rfl (Ico_subset_Ico_right hT_le2)))
  intro x t ht
  by_cases ht0 : t = 0
  · subst ht0; rw [hinit1 x, hinit2 x]
  have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have hT_pos : 0 < T := lt_trans ht_pos ht.2
  let T' : ℝ := (t + T) / 2
  have ht_lt_T' : t < T' := by dsimp only [T']; linarith [ht.2]
  have hT'_lt_T : T' < T := by dsimp only [T']; linarith [ht.2]
  have hT'_pos : 0 < T' := lt_trans ht_pos ht_lt_T'
  have hIcc_sub : Icc 0 T' ⊆ Ico 0 T := fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 hT'_lt_T⟩
  have hcomp_prod : IsCompact (unitCube ×ˢ Icc 0 T') := isCompact_unitCube.prod isCompact_Icc
  have huniq : UniqueDiffOn ℝ (univ ×ˢ Ico 0 T) :=
    (uniqueDiffOn_univ (E := ℝ³)).prod (uniqueDiffOn_Ico 0 T)
  have hv2_fderiv_cont : ContinuousOn
      (fun z : ℝ³ × ℝ => ‖(fderivWithin ℝ (↿v₂) (univ ×ˢ Ico 0 T) z).comp
        (ContinuousLinearMap.inl ℝ ℝ³ ℝ)‖) (unitCube ×ˢ Icc 0 T') := by
    have hcd1 : ContDiffOn ℝ 1 (↿v₂) (univ ×ˢ Ico 0 T) :=
      (hv2_sm.mono (prod_mono Subset.rfl (Ico_subset_Ico_right hT_le2))).of_le (by simp)
    have hfc : ContinuousOn (fderivWithin ℝ (↿v₂) (univ ×ˢ Ico 0 T)) (univ ×ˢ Ico 0 T) :=
      hcd1.continuousOn_fderivWithin huniq (by decide)
    have hcomp_c : ContinuousOn (fun z : ℝ³ × ℝ =>
        (fderivWithin ℝ (↿v₂) (univ ×ˢ Ico 0 T) z).comp (ContinuousLinearMap.inl ℝ ℝ³ ℝ))
        (univ ×ˢ Ico 0 T) :=
      (ContinuousLinearMap.compL ℝ ℝ³ (ℝ³ × ℝ) ℝ³ |>.flip
        (ContinuousLinearMap.inl ℝ ℝ³ ℝ)).continuous.comp_continuousOn hfc
    exact (continuous_norm.comp_continuousOn hcomp_c).mono (prod_mono (subset_univ _) hIcc_sub)
  obtain ⟨K₀, hK₀⟩ := hcomp_prod.exists_bound_of_continuousOn hv2_fderiv_cont
  let K : ℝ := max K₀ 0
  have hDv2_le : ∀ z ∈ unitCube, ∀ s ∈ Icc 0 T', ‖fderiv ℝ (v₂ · s) z‖ ≤ K := by
    intro z hz s hs
    have hsT : s ∈ Ico 0 T := hIcc_sub hs
    have hd_tot : HasFDerivWithinAt (↿v₂) (fderivWithin ℝ (↿v₂) (univ ×ˢ Ico 0 T) (z, s))
        (univ ×ˢ Ico 0 T) (z, s) :=
      (((hv2_sm.mono (prod_mono Subset.rfl (Ico_subset_Ico_right hT_le2))).differentiableOn
        (by simp) (z, s) ⟨mem_univ _, hsT⟩)).hasFDerivWithinAt
    have hinl : HasFDerivWithinAt (fun y : ℝ³ => (y, s)) (ContinuousLinearMap.inl ℝ ℝ³ ℝ) univ z :=
      (hasFDerivAt_id z |>.prodMk (hasFDerivAt_const s z)).hasFDerivWithinAt
    have hmaps : MapsTo (fun y : ℝ³ => (y, s)) univ (univ ×ˢ Ico 0 T) := fun y _ => ⟨mem_univ _, hsT⟩
    have hcomp := hd_tot.comp z hinl hmaps
    have hf_eq : fderiv ℝ (v₂ · s) z =
        (fderivWithin ℝ (↿v₂) (univ ×ˢ Ico 0 T) (z, s)).comp (ContinuousLinearMap.inl ℝ ℝ³ ℝ) := by
      rw [← fderivWithin_univ]
      exact hcomp.fderivWithin uniqueDiffWithinAt_univ
    rw [hf_eq]
    have hb := hK₀ (z, s) ⟨hz, hs⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hb
    exact hb.trans (le_max_left _ _)
  let E : ℝ → ℝ := fun s => ∫ z in unitCube, (1 / 2 : ℝ) * ‖w z s‖ ^ 2
  have hE_cont : ContinuousOn E (Icc 0 T') := by
    have hF_cont : ContinuousOn (fun p : ℝ³ × ℝ => (1 / 2 : ℝ) * ‖w p.1 p.2‖ ^ 2)
        (unitCube ×ˢ Icc 0 T') :=
      (continuousOn_const.mul ((hw_sm.continuousOn.norm.pow 2))).mono
        (prod_mono (subset_univ _) hIcc_sub)
    obtain ⟨B0, hB0⟩ := hcomp_prod.exists_bound_of_continuousOn hF_cont
    refine MeasureTheory.continuousOn_of_dominated
      (bound := fun _ : ℝ³ => max B0 0) ?_ ?_ ?_ ?_
    · intro s hs
      have hc : Continuous (fun z : ℝ³ => (1 / 2 : ℝ) * ‖w z s‖ ^ 2) :=
        continuous_const.mul ((slice_x_Ico hw_sm (hIcc_sub hs)).continuous.norm.pow 2)
      exact hc.aestronglyMeasurable
    · intro s hs
      filter_upwards [ae_restrict_mem measurableSet_unitCube] with z hz
      exact (hB0 (z, s) ⟨hz, hs⟩).trans (le_max_left _ _)
    · exact integrableOn_const (by rw [volume_unitCube]; exact ENNReal.one_ne_top)
    · exact Filter.Eventually.of_forall fun z =>
        continuousOn_const.mul (((slice_t_Ico hw_sm z).continuousOn.mono hIcc_sub).norm.pow 2)
  have hdt_cont : ContinuousOn
      (fun p : ℝ³ × ℝ => inner ℝ (w p.1 p.2)
        (fderivWithin ℝ (↿w) (univ ×ˢ Ico 0 T) p (0, (1 : ℝ)))) (unitCube ×ˢ Icc 0 T') := by
    have hcd1 : ContDiffOn ℝ 1 (↿w) (univ ×ˢ Ico 0 T) := hw_sm.of_le (by simp)
    have hfc : ContinuousOn (fun p => fderivWithin ℝ (↿w) (univ ×ˢ Ico 0 T) p (0, (1 : ℝ)))
        (univ ×ˢ Ico 0 T) :=
      (hcd1.continuousOn_fderivWithin huniq (by decide)).clm_apply continuousOn_const
    exact (hw_sm.continuousOn.inner hfc).mono (prod_mono (subset_univ _) hIcc_sub)
  obtain ⟨B1, hB1⟩ := hcomp_prod.exists_bound_of_continuousOn hdt_cont
  have hE_deriv : ∀ s ∈ Ioo 0 T',
      HasDerivAt E (∫ z in unitCube, inner ℝ (w z s) (deriv (w z ·) s)) s ∧
      (∫ z in unitCube, inner ℝ (w z s) (deriv (w z ·) s)) ≤ 2 * K * E s := by
    intro s hs
    have hsT : s ∈ Ico 0 T := hIcc_sub ⟨hs.1.le, hs.2.le⟩
    have hdw_eq : ∀ z : ℝ³, ∀ τ ∈ Ioo 0 T',
        HasDerivAt (w z ·) (fderivWithin ℝ (↿w) (univ ×ˢ Ico 0 T) (z, τ) (0, (1 : ℝ))) τ := by
      intro z τ hτ
      have hτT : τ ∈ Ico 0 T := hIcc_sub ⟨hτ.1.le, hτ.2.le⟩
      have hd_tot : HasFDerivWithinAt (↿w) (fderivWithin ℝ (↿w) (univ ×ˢ Ico 0 T) (z, τ))
          (univ ×ˢ Ico 0 T) (z, τ) :=
        (hw_sm.differentiableOn (by simp) (z, τ) ⟨mem_univ _, hτT⟩).hasFDerivWithinAt
      have hopen : univ ×ˢ Ioo 0 T' ∈ 𝓝 (z, τ) :=
        (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hτ⟩
      have hsub : (univ : Set ℝ³) ×ˢ Ioo 0 T' ⊆ (univ : Set ℝ³) ×ˢ Ico 0 T :=
        prod_mono Subset.rfl (fun u hu => hIcc_sub ⟨hu.1.le, hu.2.le⟩)
      have hd_at : HasFDerivAt (↿w) (fderivWithin ℝ (↿w) (univ ×ˢ Ico 0 T) (z, τ)) (z, τ) :=
        hd_tot.hasFDerivAt (Filter.mem_of_superset hopen hsub)
      have hpath : HasDerivAt (fun u : ℝ => (z, u)) ((0 : ℝ³), (1 : ℝ)) τ :=
        (hasDerivAt_const τ z).prodMk (hasDerivAt_id τ)
      exact hd_at.comp_hasDerivAt τ hpath
    have hF_deriv : ∀ z : ℝ³, ∀ τ ∈ Ioo 0 T',
        HasDerivAt (fun u => (1 / 2 : ℝ) * ‖w z u‖ ^ 2)
          (inner ℝ (w z τ) (fderivWithin ℝ (↿w) (univ ×ˢ Ico 0 T) (z, τ) (0, (1 : ℝ)))) τ := by
      intro z τ hτ
      have hd := hdw_eq z τ hτ
      have hsq : HasDerivAt (fun u => inner ℝ (w z u) (w z u))
          (inner ℝ (w z τ) (fderivWithin ℝ (↿w) (univ ×ˢ Ico 0 T) (z, τ) (0, (1 : ℝ))) +
           inner ℝ (fderivWithin ℝ (↿w) (univ ×ˢ Ico 0 T) (z, τ) (0, (1 : ℝ))) (w z τ)) τ :=
        hd.inner ℝ hd
      have hmul := hsq.const_mul (1 / 2 : ℝ)
      have heq_fn : (fun u => (1 / 2 : ℝ) * inner ℝ (w z u) (w z u)) =
          (fun u => (1 / 2 : ℝ) * ‖w z u‖ ^ 2) := by
        ext u; rw [real_inner_self_eq_norm_sq]
      rw [heq_fn] at hmul
      have hring : (1 / 2 : ℝ) * (inner ℝ (w z τ) (fderivWithin ℝ (↿w) (univ ×ˢ Ico 0 T) (z, τ) (0, (1 : ℝ))) +
          inner ℝ (fderivWithin ℝ (↿w) (univ ×ˢ Ico 0 T) (z, τ) (0, (1 : ℝ))) (w z τ)) =
          inner ℝ (w z τ) (fderivWithin ℝ (↿w) (univ ×ˢ Ico 0 T) (z, τ) (0, (1 : ℝ))) := by
        rw [real_inner_comm (fderivWithin ℝ (↿w) (univ ×ˢ Ico 0 T) (z, τ) (0, (1 : ℝ))) (w z τ)]; ring
      rwa [hring] at hmul
    have hleib := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun τ z => (1 / 2 : ℝ) * ‖w z τ‖ ^ 2)
      (F' := fun τ z => inner ℝ (w z τ) (fderivWithin ℝ (↿w) (univ ×ˢ Ico 0 T) (z, τ) (0, (1 : ℝ))))
      (bound := fun _ : ℝ³ => max B1 0)
      (μ := volume.restrict unitCube)
      (s := Ioo 0 T') (x₀ := s)
      (isOpen_Ioo.mem_nhds hs)
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun τ hτ =>
        (continuous_const.mul ((slice_x_Ico hw_sm (hIcc_sub ⟨hτ.1.le, hτ.2.le⟩)).continuous.norm.pow 2)).aestronglyMeasurable)
      ((continuous_const.mul ((slice_x_Ico hw_sm hsT).continuous.norm.pow 2)).continuousOn.integrableOn_compact
        isCompact_unitCube)
      ((hdt_cont.comp (continuousOn_id.prodMk continuousOn_const)
        (fun z hz => ⟨hz, ⟨hs.1.le, hs.2.le⟩⟩)).aestronglyMeasurable measurableSet_unitCube)
      (by
        filter_upwards [ae_restrict_mem measurableSet_unitCube] with z hz τ hτ
        exact (hB1 (z, τ) ⟨hz, ⟨hτ.1.le, hτ.2.le⟩⟩).trans (le_max_left _ _))
      (integrableOn_const (by rw [volume_unitCube]; exact ENNReal.one_ne_top))
      (Filter.Eventually.of_forall fun z τ hτ => hF_deriv z τ hτ)
    have hder_eq : ∀ z : ℝ³, deriv (w z ·) s = fderivWithin ℝ (↿w) (univ ×ˢ Ico 0 T) (z, s) (0, (1 : ℝ)) :=
      fun z => (hdw_eq z s hs).deriv
    have hhas : HasDerivAt E (∫ z in unitCube, inner ℝ (w z s) (deriv (w z ·) s)) s := by
      simpa only [hder_eq] using hleib.2
    refine ⟨hhas, periodic_ns_energy_ineq_at h1_save h2_save
      ⟨hs.1, lt_of_lt_of_le hs.2 (le_trans hT'_lt_T.le hT_le1)⟩
      ⟨hs.1, lt_of_lt_of_le hs.2 (le_trans hT'_lt_T.le hT_le2)⟩
      (fun z hz => hDv2_le z hz s ⟨hs.1.le, hs.2.le⟩)⟩
  -- Differential Grönwall on [0, T'] via g(s) = exp(-2 K s) * E(s)
  let g : ℝ → ℝ := fun s => Real.exp (-(2 * K) * s) * E s
  have hg_cont : ContinuousOn g (Icc 0 T') :=
    ((continuous_const.mul continuous_id).rexp.continuousOn).mul hE_cont
  have hg_deriv : ∀ s ∈ Ioo 0 T',
      HasDerivAt g (Real.exp (-(2 * K) * s) *
        ((∫ z in unitCube, inner ℝ (w z s) (deriv (w z ·) s)) - 2 * K * E s)) s := by
    intro s hs
    have he1 : HasDerivAt (fun u : ℝ => Real.exp (-(2 * K) * u))
        (Real.exp (-(2 * K) * s) * (-(2 * K))) s := by
      have hlin : HasDerivAt (fun u : ℝ => -(2 * K) * u) (-(2 * K)) s := by
        simpa using (hasDerivAt_id s).const_mul (-(2 * K))
      simpa using hlin.exp
    have hmul := he1.mul (hE_deriv s hs).1
    have hring : Real.exp (-(2 * K) * s) * (-(2 * K)) * E s +
        Real.exp (-(2 * K) * s) * (∫ z in unitCube, inner ℝ (w z s) (deriv (w z ·) s)) =
        Real.exp (-(2 * K) * s) *
          ((∫ z in unitCube, inner ℝ (w z s) (deriv (w z ·) s)) - 2 * K * E s) := by ring
    rwa [hring] at hmul
  have hg_anti : AntitoneOn g (Icc 0 T') := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T') hg_cont ?_ ?_
    · rw [interior_Icc]
      exact fun s hs => (hg_deriv s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hg_deriv s hs).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hE_deriv s hs).2)
  have hg_le : g t ≤ g 0 := hg_anti ⟨le_refl 0, hT'_pos.le⟩ ⟨ht.1, ht_lt_T'.le⟩ ht.1
  have hE0 : E 0 = 0 := by
    have hz : ∀ z ∈ unitCube, (1 / 2 : ℝ) * ‖w z 0‖ ^ 2 = 0 := fun z _ => by
      simp [w, hinit1 z, hinit2 z]
    dsimp only [E]
    rw [setIntegral_congr_fun measurableSet_unitCube hz, integral_zero]
  have hEt_le : E t ≤ 0 := by
    have hg0 : g 0 = 0 := by simp [g, hE0]
    rw [hg0] at hg_le
    exact nonpos_of_mul_nonpos_right hg_le (Real.exp_pos _)
  have hEt_ge : 0 ≤ E t :=
    setIntegral_nonneg measurableSet_unitCube (fun z _ => mul_nonneg (by norm_num) (sq_nonneg _))
  have hEt_eq : E t = 0 := le_antisymm hEt_le hEt_ge
  -- Conclude w(z, t) = 0 on unitCube, hence on all of ℝ³ by 1-periodicity
  have hwt_cont : Continuous (fun z => (1 / 2 : ℝ) * ‖w z t‖ ^ 2) :=
    continuous_const.mul ((slice_x_Ico hw_sm ht).continuous.norm.pow 2)
  have hw_cube_zero : ∀ z ∈ unitCube, w z t = 0 := by
    intro z hz
    have h0 := eq_zero_on_unitCube_of_integral_eq_zero hwt_cont
      (fun u => mul_nonneg (by norm_num) (sq_nonneg _)) hEt_eq z hz
    have hsq0 : ‖w z t‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hwt_per : IsOnePeriodic (fun z => w z t) := fun z j => by
    have h1p := hv1_per t ⟨ht.1, lt_of_lt_of_le ht.2 hT_le1⟩ z j
    have h2p := hv2_per t ⟨ht.1, lt_of_lt_of_le ht.2 hT_le2⟩ z j
    dsimp only [w] at h1p h2p ⊢; rw [h1p, h2p]
  obtain ⟨y, hy, hxy⟩ := exists_unitCube_rep hwt_per x
  have hwx0 : w x t = 0 := hxy.trans (hw_cube_zero y hy)
  exact sub_eq_zero.mp hwx0

/-- Origin-normalized pressure `p x t - p 0 t` preserves all periodic Navier-Stokes solution
properties and is uniquely determined on overlapping intervals. -/

private lemma fderiv_comp_sub_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ³ → E) (a x : ℝ³) :
    fderiv ℝ (fun y => f (y - a)) x = fderiv ℝ f (x - a) := by
  have h1 : (fun y => f (y - a)) = fun y => f (y + (-a)) := by ext y; rw [sub_eq_add_neg]
  rw [h1, fderiv_comp_add_right (-a), ← sub_eq_add_neg]

private lemma laplacian_comp_sub_const {f : ℝ³ → ℝ³} (hf : ContDiff ℝ 2 f) (a x : ℝ³) :
    Δ (fun y => f (y - a)) x = Δ f (x - a) := by
  have hsub : ContDiff ℝ 2 (fun y => f (y - a)) :=
    hf.comp (contDiff_id.sub contDiff_const)
  rw [laplacian_eq_sum_fderiv_single hsub x, laplacian_eq_sum_fderiv_single hf (x - a)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have heq : (fun y => fderiv ℝ (fun z => f (z - a)) y (eVec i)) =
      fun y => fderiv ℝ f (y - a) (eVec i) := funext (fun y => by rw [fderiv_comp_sub_const])
  rw [heq]
  have h2 := fderiv_comp_sub_const (fun z => fderiv ℝ f z (eVec i)) a x
  exact congrArg (fun L => L (eVec i)) h2

private lemma gradient_comp_sub_const (q : ℝ³ → ℝ) (a x : ℝ³) :
    gradient (fun y => q (y - a)) x = gradient q (x - a) := by
  simp only [gradient, fderiv_comp_sub_const]

private lemma divergence_comp_sub_const (f : ℝ³ → ℝ³) (a x : ℝ³) :
    ∇⬝ (fun y => f (y - a)) x = ∇⬝ f (x - a) := by
  simp only [divergence, fderiv_comp_sub_const]

private lemma galilean_derivWithin {v : ℝ³ → ℝ → ℝ³} {s_t : Set ℝ}
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ s_t))
    (hs_uniq : UniqueDiffOn ℝ s_t)
    (c x : ℝ³) {t : ℝ} (ht : t ∈ s_t) :
    HasDerivWithinAt (fun s => v (x - s • c) s + c)
      (derivWithin (v (x - t • c) ·) s_t t - fderiv ℝ (v · t) (x - t • c) c) s_t t := by
  have hd_tot : HasFDerivWithinAt (↿v) (fderivWithin ℝ (↿v) (univ ×ˢ s_t) (x - t • c, t))
      (univ ×ˢ s_t) (x - t • c, t) :=
    (hv.differentiableOn (by simp) (x - t • c, t) ⟨mem_univ _, ht⟩).hasFDerivWithinAt
  let L := fderivWithin ℝ (↿v) (univ ×ˢ s_t) (x - t • c, t)
  -- Identify L (c, 0) = fderiv ℝ (v · t) (x - t • c) c
  have hLx : L (c, 0) = fderiv ℝ (v · t) (x - t • c) c := by
    have hinl : HasFDerivWithinAt (fun y : ℝ³ => (y, t)) (ContinuousLinearMap.inl ℝ ℝ³ ℝ) univ (x - t • c) :=
      (hasFDerivAt_id (x - t • c) |>.prodMk (hasFDerivAt_const t (x - t • c))).hasFDerivWithinAt
    have hmaps : MapsTo (fun y : ℝ³ => (y, t)) univ (univ ×ˢ s_t) := fun y _ => ⟨mem_univ _, ht⟩
    have hcomp := hd_tot.comp (x - t • c) hinl hmaps
    have hf : fderiv ℝ (v · t) (x - t • c) = L.comp (ContinuousLinearMap.inl ℝ ℝ³ ℝ) := by
      rw [← fderivWithin_univ]
      exact hcomp.fderivWithin uniqueDiffWithinAt_univ
    rw [hf]; rfl
  -- Identify L (0, 1) = derivWithin (v (x - t • c) ·) s_t t
  have hLt : L (0, 1) = derivWithin (v (x - t • c) ·) s_t t := by
    have hpath : HasDerivWithinAt (fun s : ℝ => (x - t • c, s)) ((0 : ℝ³), (1 : ℝ)) s_t t :=
      ((hasDerivAt_const t (x - t • c)).prodMk (hasDerivAt_id t)).hasDerivWithinAt
    have hcomp := hd_tot.comp_hasDerivWithinAt t hpath (fun s hs => ⟨mem_univ _, hs⟩)
    exact (hcomp.derivWithin (hs_uniq t ht)).symm
  -- Compose with s ↦ (x - s • c, s)
  have hγ : HasDerivWithinAt (fun s : ℝ => (x - s • c, s)) ((-c : ℝ³), (1 : ℝ)) s_t t := by
    have h1 : HasDerivAt (fun s : ℝ => x - s • c) (0 - (1 : ℝ) • c) t :=
      (hasDerivAt_const t x).sub ((hasDerivAt_id t).smul_const c)
    rw [zero_sub, one_smul] at h1
    exact (h1.prodMk (hasDerivAt_id t)).hasDerivWithinAt
  have hcomp := (HasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s : ℝ => (x - s • c, s))
    t hd_tot hγ (fun s hs => ⟨mem_univ _, hs⟩)).add_const c
  have hsplit : L (-c, (1 : ℝ)) = derivWithin (v (x - t • c) ·) s_t t - fderiv ℝ (v · t) (x - t • c) c := by
    have hvec : ((-c : ℝ³), (1 : ℝ)) = ((0 : ℝ³), (1 : ℝ)) - (c, (0 : ℝ)) := by
      ext <;> simp
    rw [hvec, map_sub, hLt, hLx]
  rw [← hsplit]
  exact hcomp

private lemma galilean_boost_global {u₀ : ℝ³ → ℝ³} (c : ℝ³) {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ}
    (h : NavierStokesExistenceAndSmoothnessPeriodic 1 (fun x => u₀ x - c) 0 v p) :
    NavierStokesExistenceAndSmoothnessPeriodic 1 u₀ 0
      (fun x t => v (x - t • c) t + c) (fun x t => p (x - t • c) t) where
  navier_stokes x t ht := by
    have hns := h.navier_stokes (x - t • c) t ht
    have hdt := (galilean_derivWithin h.velocity_smooth (uniqueDiffOn_Ici 0) c x ht).derivWithin
      (uniqueDiffOn_Ici 0 t ht)
    have hvs : ContDiff ℝ ∞ (fun y => v y t) := by
      have : ContDiffOn ℝ ∞ (fun y : ℝ³ => (↿v) (y, t)) univ :=
        h.velocity_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
          (fun y _ => ⟨mem_univ _, ht⟩)
      exact contDiffOn_univ.mp this
    have hfd_add : fderiv ℝ (fun y => v (y - t • c) t + c) x = fderiv ℝ (v · t) (x - t • c) := by
      have hd : DifferentiableAt ℝ (fun y => v (y - t • c) t) x :=
        (hvs.comp (contDiff_id.sub contDiff_const)).differentiable (by simp) x
      rw [fderiv_fun_add hd (differentiableAt_const _), fderiv_fun_const, Pi.zero_apply, add_zero]
      exact fderiv_comp_sub_const (v · t) (t • c) x
    have hlap_add : Δ (fun y => v (y - t • c) t + c) x = Δ (v · t) (x - t • c) := by
      have hcd : ContDiff ℝ 2 (fun y => v (y - t • c) t) :=
        (hvs.comp (contDiff_id.sub contDiff_const)).of_le (WithTop.coe_le_coe.mpr le_top)
      rw [laplacian_add_const_smooth hcd c x, laplacian_comp_sub_const (hvs.of_le (WithTop.coe_le_coe.mpr le_top))]
    have hgrad : gradient (fun y => p (y - t • c) t) x = gradient (p · t) (x - t • c) :=
      gradient_comp_sub_const (p · t) (t • c) x
    simp only [one_smul, Pi.zero_apply, add_zero] at hns ⊢
    rw [hdt, hfd_add, hlap_add, hgrad, map_add]
    rw [← hns]
    abel
  div_free x t ht := by
    have hvs : ContDiff ℝ ∞ (fun y => v y t) := by
      have : ContDiffOn ℝ ∞ (fun y : ℝ³ => (↿v) (y, t)) univ :=
        h.velocity_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
          (fun y _ => ⟨mem_univ _, ht⟩)
      exact contDiffOn_univ.mp this
    have hd : DifferentiableAt ℝ (fun y => v (y - t • c) t) x :=
      (hvs.comp (contDiff_id.sub contDiff_const)).differentiable (by simp) x
    rw [divergence_add hd (differentiableAt_const _), divergence_const, add_zero]
    exact (divergence_comp_sub_const (v · t) (t • c) x).trans (h.div_free (x - t • c) t ht)
  initial_condition x := by
    simp [h.initial_condition x]
  velocity_smooth := by
    have hφ : ContDiff ℝ ∞ (fun z : ℝ³ × ℝ => (z.1 - z.2 • c, z.2)) :=
      (contDiff_fst.sub (contDiff_snd.smul contDiff_const)).prodMk contDiff_snd
    exact (h.velocity_smooth.comp hφ.contDiffOn (fun z hz => ⟨mem_univ _, hz.2⟩)).add contDiffOn_const
  pressure_smooth := by
    have hφ : ContDiff ℝ ∞ (fun z : ℝ³ × ℝ => (z.1 - z.2 • c, z.2)) :=
      (contDiff_fst.sub (contDiff_snd.smul contDiff_const)).prodMk contDiff_snd
    exact h.pressure_smooth.comp hφ.contDiffOn (fun z hz => ⟨mem_univ _, hz.2⟩)
  isOnePeriodic_velocity t ht x i := by
    have heq : x + EuclideanSpace.single i 1 - t • c = (x - t • c) + EuclideanSpace.single i 1 := by abel
    have hper := h.isOnePeriodic_velocity t ht (x - t • c) i
    dsimp only at hper ⊢; rw [heq, hper]
  isOnePeriodic_pressure t ht x i := by
    have heq : x + EuclideanSpace.single i 1 - t • c = (x - t • c) + EuclideanSpace.single i 1 := by abel
    have hper := h.isOnePeriodic_pressure t ht (x - t • c) i
    dsimp only at hper ⊢; rw [heq, hper]

private lemma galilean_boost_local {u₀ : ℝ³ → ℝ³} (c : ℝ³) {T : ℝ} (hT : 0 < T)
    {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ} (h : SolOn (fun x => u₀ x - c) T v p) :
    SolOn u₀ T (fun x t => v (x - t • c) t + c) (fun x t => p (x - t • c) t) := by
  rcases h with ⟨hns, hdiv, hinit, hv_sm, hp_sm, hv_per, hp_per⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x t ht
    have hns0 := hns (x - t • c) t ht
    have hdt_Ico := (galilean_derivWithin hv_sm (uniqueDiffOn_Ico 0 T) c x ht).derivWithin
      (uniqueDiffOn_Ico 0 T t ht)
    have hdt_eq : derivWithin (fun s => v (x - s • c) s + c) (Ici 0) t =
        derivWithin (fun s => v (x - s • c) s + c) (Ico 0 T) t :=
      (derivWithin_inter (isOpen_Iio.mem_nhds ht.2)).symm
    have hdt_v_eq : derivWithin (v (x - t • c) ·) (Ico 0 T) t =
        derivWithin (v (x - t • c) ·) (Ici 0) t :=
      derivWithin_inter (isOpen_Iio.mem_nhds ht.2)
    have hvs := slice_x_Ico hv_sm ht
    have hfd_add : fderiv ℝ (fun y => v (y - t • c) t + c) x = fderiv ℝ (v · t) (x - t • c) := by
      have hd : DifferentiableAt ℝ (fun y => v (y - t • c) t) x :=
        (hvs.comp (contDiff_id.sub contDiff_const)).differentiable (by simp) x
      rw [fderiv_fun_add hd (differentiableAt_const _), fderiv_fun_const, Pi.zero_apply, add_zero]
      exact fderiv_comp_sub_const (v · t) (t • c) x
    have hlap_add : Δ (fun y => v (y - t • c) t + c) x = Δ (v · t) (x - t • c) := by
      have hcd : ContDiff ℝ 2 (fun y => v (y - t • c) t) :=
        (hvs.comp (contDiff_id.sub contDiff_const)).of_le (WithTop.coe_le_coe.mpr le_top)
      rw [laplacian_add_const_smooth hcd c x, laplacian_comp_sub_const (hvs.of_le (WithTop.coe_le_coe.mpr le_top))]
    have hgrad : gradient (fun y => p (y - t • c) t) x = gradient (p · t) (x - t • c) :=
      gradient_comp_sub_const (p · t) (t • c) x
    rw [hdt_eq, hdt_Ico, hdt_v_eq, hfd_add, hlap_add, hgrad, map_add, ← hns0]
    abel
  · intro x t ht
    have hvs := slice_x_Ico hv_sm ht
    have hd : DifferentiableAt ℝ (fun y => v (y - t • c) t) x :=
      (hvs.comp (contDiff_id.sub contDiff_const)).differentiable (by simp) x
    rw [divergence_add hd (differentiableAt_const _), divergence_const, add_zero]
    exact (divergence_comp_sub_const (v · t) (t • c) x).trans (hdiv (x - t • c) t ht)
  · intro x; simp [hinit x]
  · have hφ : ContDiff ℝ ∞ (fun z : ℝ³ × ℝ => (z.1 - z.2 • c, z.2)) :=
      (contDiff_fst.sub (contDiff_snd.smul contDiff_const)).prodMk contDiff_snd
    exact (hv_sm.comp hφ.contDiffOn (fun z hz => ⟨mem_univ _, hz.2⟩)).add contDiffOn_const
  · have hφ : ContDiff ℝ ∞ (fun z : ℝ³ × ℝ => (z.1 - z.2 • c, z.2)) :=
      (contDiff_fst.sub (contDiff_snd.smul contDiff_const)).prodMk contDiff_snd
    exact hp_sm.comp hφ.contDiffOn (fun z hz => ⟨mem_univ _, hz.2⟩)
  · intro t ht x i
    have heq : x + EuclideanSpace.single i 1 - t • c = (x - t • c) + EuclideanSpace.single i 1 := by abel
    have hper := hv_per t ht (x - t • c) i
    dsimp only at hper ⊢; rw [heq, hper]
  · intro t ht x i
    have heq : x + EuclideanSpace.single i 1 - t • c = (x - t • c) + EuclideanSpace.single i 1 := by abel
    have hper := hp_per t ht (x - t • c) i
    dsimp only at hper ⊢; rw [heq, hper]

private lemma constant_global_solution (c : ℝ³) :
    NavierStokesExistenceAndSmoothnessPeriodic 1 (fun _ => c) 0 (fun _ _ => c) (fun _ _ => 0) where
  navier_stokes x t _ := by
    simp [derivWithin_const, fderiv_const, gradient]
  div_free x t _ := divergence_const c x
  initial_condition _ := rfl
  velocity_smooth := contDiffOn_const
  pressure_smooth := contDiffOn_const
  isOnePeriodic_velocity _ _ _ _ := rfl
  isOnePeriodic_pressure _ _ _ _ := rfl

/- ## Part 5: Periodic Translation Invariance & 3D Bochner / Calderon-Zygmund Elliptic Regularity -/

private lemma integral_unitCube_shift_single (i : Fin 3) (s : ℝ) {f : ℝ³ → ℝ}
    (hf_cont : Continuous f) (hf_per : IsOnePeriodic f) :
    (∫ x in unitCube, f (x + s • eVec i)) = ∫ x in unitCube, f x := by
  have hcont_s : Continuous (fun x : ℝ³ => f (x + s • eVec i)) :=
    hf_cont.comp (continuous_id.add continuous_const)
  rw [setIntegral_unitCube_eq_coord i hcont_s, setIntegral_unitCube_eq_coord i hf_cont]
  refine setIntegral_congr_fun measurableSet_unitSquare fun y _ => ?_
  let g : ℝ → ℝ := fun r => f (WithLp.toLp 2 (i.insertNth r y))
  have hg_per : Function.Periodic g 1 := fun r => by
    dsimp only [g]
    rw [insertNth_succ_eq_add_single i (r + 1) y, insertNth_succ_eq_add_single i r y,
      add_smul, one_smul, ← add_assoc]
    exact hf_per _ i
  have hshift_pt : ∀ r : ℝ,
      f (WithLp.toLp 2 (i.insertNth r y) + s • eVec i) = g (r + s) := by
    intro r
    dsimp only [g]
    congr 1
    apply PiLp.ext
    intro k
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eVec, EuclideanSpace.single,
      PiLp.toLp_apply]
    by_cases hk : k = i
    · subst hk; simp [Fin.insertNth_apply_same]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
      simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]
  have heq_fn : (fun r : ℝ =>
      f (WithLp.toLp 2 (i.insertNth r y) + s • eVec i)) =
      fun r : ℝ => g (r + s) := funext hshift_pt
  calc (∫ r in (0 : ℝ)..1, f (WithLp.toLp 2 (i.insertNth r y) + s • eVec i))
      = ∫ r in (0 : ℝ)..1, g (r + s) := by rw [heq_fn]
    _ = ∫ r in (0 + s)..(1 + s), g r := intervalIntegral.integral_comp_add_right g s
    _ = ∫ r in (0 : ℝ)..1, g r := by
        simpa [add_comm] using hg_per.intervalIntegral_add_eq s 0

private lemma integral_unitCube_comp_add_const (a : ℝ³) {f : ℝ³ → ℝ}
    (hf_cont : Continuous f) (hf_per : IsOnePeriodic f) :
    (∫ x in unitCube, f (x + a)) = ∫ x in unitCube, f x := by
  have ha : a = a 0 • eVec 0 + a 1 • eVec 1 + a 2 • eVec 2 := by
    have h := vec_eq_sum_eVec a
    rw [Fin.sum_univ_three] at h
    exact h
  have hper_shift : ∀ (b : ℝ³), IsOnePeriodic (fun x => f (x + b)) := fun b x i => by
    have heq : x + eVec i + b = (x + b) + eVec i := by abel
    dsimp only; rw [heq]; exact hf_per (x + b) i
  have h0 := integral_unitCube_shift_single 0 (a 0) hf_cont hf_per
  have h1 := integral_unitCube_shift_single 1 (a 1) (f := fun y => f (y + a 0 • eVec 0))
    (hf_cont.comp (continuous_id.add continuous_const)) (hper_shift (a 0 • eVec 0))
  have h2 := integral_unitCube_shift_single 2 (a 2)
    (f := fun y => f (y + (a 0 • eVec 0 + a 1 • eVec 1)))
    (hf_cont.comp (continuous_id.add continuous_const)) (hper_shift (a 0 • eVec 0 + a 1 • eVec 1))
  have hfn : (fun x : ℝ³ => f (x + a)) =
      fun x : ℝ³ => (fun y => f (y + (a 0 • eVec 0 + a 1 • eVec 1))) (x + a 2 • eVec 2) := by
    ext x; dsimp only; congr 1
    calc x + a = x + (a 0 • eVec 0 + a 1 • eVec 1 + a 2 • eVec 2) := congrArg (x + ·) ha
      _ = x + a 2 • eVec 2 + (a 0 • eVec 0 + a 1 • eVec 1) := by abel
  have hfn1 : (fun x : ℝ³ => f (x + (a 0 • eVec 0 + a 1 • eVec 1))) =
      fun x : ℝ³ => (fun y => f (y + a 0 • eVec 0)) (x + a 1 • eVec 1) := by
    ext x; dsimp only; congr 1; abel
  calc (∫ x in unitCube, f (x + a))
      = ∫ x in unitCube, (fun y => f (y + (a 0 • eVec 0 + a 1 • eVec 1))) (x + a 2 • eVec 2) := by
        rw [hfn]
    _ = ∫ x in unitCube, f (x + (a 0 • eVec 0 + a 1 • eVec 1)) := h2
    _ = ∫ x in unitCube, (fun y => f (y + a 0 • eVec 0)) (x + a 1 • eVec 1) := by rw [hfn1]
    _ = ∫ x in unitCube, f (x + a 0 • eVec 0) := h1
    _ = ∫ x in unitCube, f x := h0

private noncomputable def D1 (w : ℝ³ → ℝ³) (i : Fin 3) (x : ℝ³) : ℝ³ :=
  fderiv ℝ w x (eVec i)

private noncomputable def D2 (w : ℝ³ → ℝ³) (i j : Fin 3) (x : ℝ³) : ℝ³ :=
  fderiv ℝ (D1 w i) x (eVec j)

private lemma D1_contDiff {w : ℝ³ → ℝ³} {m : ℕ} (hw : ContDiff ℝ (m + 1) w) (i : Fin 3) :
    ContDiff ℝ m (D1 w i) :=
  (hw.fderiv_right (m := (m : WithTop ℕ∞)) (by norm_cast)).clm_apply contDiff_const

private lemma D2_contDiff {w : ℝ³ → ℝ³} {m : ℕ} (hw : ContDiff ℝ (m + 2) w) (i j : Fin 3) :
    ContDiff ℝ m (D2 w i j) := by
  have h1 : ContDiff ℝ (m + 1) (D1 w i) := D1_contDiff (by
    have : ((m + 1 : ℕ) + 1 : WithTop ℕ∞) = ((m + 2 : ℕ) : WithTop ℕ∞) := by norm_cast
    rwa [this]) i
  exact D1_contDiff h1 j

private lemma D1_periodic {w : ℝ³ → ℝ³} (hw : IsOnePeriodic w) (i : Fin 3) :
    IsOnePeriodic (D1 w i) :=
  isOnePeriodic_fderiv_single hw i

private lemma D2_periodic {w : ℝ³ → ℝ³} (hw : IsOnePeriodic w) (i j : Fin 3) :
    IsOnePeriodic (D2 w i j) :=
  D1_periodic (D1_periodic hw i) j

private lemma fderiv_apply_eq_snd_fderiv {w : ℝ³ → ℝ³} (hw : ContDiff ℝ 2 w) (u v x : ℝ³) :
    fderiv ℝ (fun y => fderiv ℝ w y u) x v = fderiv ℝ (fderiv ℝ w) x v u := by
  have hd : HasFDerivAt (fderiv ℝ w) (fderiv ℝ (fderiv ℝ w) x) x :=
    ((hw.fderiv_right (m := 1) (by decide)).differentiable (by norm_num) x).hasFDerivAt
  have hcomp : HasFDerivAt (fun y => fderiv ℝ w y u)
      ((ContinuousLinearMap.apply ℝ ℝ³ u).comp (fderiv ℝ (fderiv ℝ w) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ³ u).hasFDerivAt.comp x hd
  rw [hcomp.fderiv]
  rfl

private lemma D2_symm {w : ℝ³ → ℝ³} (hw : ContDiff ℝ 2 w) (i j : Fin 3) (x : ℝ³) :
    D2 w i j x = D2 w j i x := by
  change fderiv ℝ (fun y => fderiv ℝ w y (eVec i)) x (eVec j) =
    fderiv ℝ (fun y => fderiv ℝ w y (eVec j)) x (eVec i)
  rw [fderiv_apply_eq_snd_fderiv hw, fderiv_apply_eq_snd_fderiv hw]
  exact (hw.contDiffAt.isSymmSndFDerivAt (by simp)).eq (eVec j) (eVec i)

private lemma integral_inner_D2_diag_eq_D2_sq {w : ℝ³ → ℝ³}
    (hw : ContDiff ℝ 3 w) (hw_per : IsOnePeriodic w) (i j : Fin 3) :
    (∫ x in unitCube, inner ℝ (D2 w i i x) (D2 w j j x)) =
      ∫ x in unitCube, ‖D2 w i j x‖ ^ 2 := by
  have hw2 : ContDiff ℝ 2 w := hw.of_le (by decide)
  have hD1_i2 : ContDiff ℝ 2 (D1 w i) := D1_contDiff (m := 2) hw i
  have hD1_j2 : ContDiff ℝ 2 (D1 w j) := D1_contDiff (m := 2) hw j
  have hD2_jj1 : ContDiff ℝ 1 (D2 w j j) := D2_contDiff (m := 1) hw j j
  have hD2_ij1 : ContDiff ℝ 1 (D2 w i j) := D2_contDiff (m := 1) hw i j
  -- Mixed 3rd partial symmetry: ∂_i (∂_j ∂_j w) = ∂_j (∂_i ∂_j w)
  have h3_symm : ∀ x : ℝ³,
      fderiv ℝ (D2 w j j) x (eVec i) = fderiv ℝ (D2 w i j) x (eVec j) := by
    intro x
    have hA : fderiv ℝ (D2 w j j) x (eVec i) = D2 (D1 w j) j i x := rfl
    have hB : D2 (D1 w j) j i x = D2 (D1 w j) i j x := D2_symm hD1_j2 j i x
    have hC : D1 (D1 w j) i = D2 w i j := funext fun y => (D2_symm hw2 i j y).symm
    rw [hA, hB]; dsimp only [D2]; rw [hC]
  -- IBP 1 along eVec i on F(x) = ⟪D1 w i x, D2 w j j x⟫
  have hF1 : ContDiff ℝ 1 (fun x => inner ℝ (D1 w i x) (D2 w j j x)) :=
    (hD1_i2.of_le (by decide)).inner ℝ hD2_jj1
  have hF1_per : IsOnePeriodic (fun x => inner ℝ (D1 w i x) (D2 w j j x)) := fun x k => by
    dsimp only; rw [D1_periodic hw_per i x k, D2_periodic hw_per j j x k]
  have hibp1 := integral_unitCube_fderiv_single_eq_zero i hF1 hF1_per
  have hderiv1 : ∀ x, fderiv ℝ (fun y => inner ℝ (D1 w i y) (D2 w j j y)) x (eVec i) =
      inner ℝ (D2 w i i x) (D2 w j j x) + inner ℝ (D1 w i x) (fderiv ℝ (D2 w j j) x (eVec i)) := by
    intro x
    have h1 := (hD1_i2.differentiable (by decide) x).hasFDerivAt
    have h2 := (hD2_jj1.differentiable (by norm_num) x).hasFDerivAt
    rw [(h1.inner ℝ h2).fderiv]
    simp [D2]; ring
  -- IBP 2 along eVec j on G(x) = ⟪D1 w i x, D2 w i j x⟫
  have hF2 : ContDiff ℝ 1 (fun x => inner ℝ (D1 w i x) (D2 w i j x)) :=
    (hD1_i2.of_le (by decide)).inner ℝ hD2_ij1
  have hF2_per : IsOnePeriodic (fun x => inner ℝ (D1 w i x) (D2 w i j x)) := fun x k => by
    dsimp only; rw [D1_periodic hw_per i x k, D2_periodic hw_per i j x k]
  have hibp2 := integral_unitCube_fderiv_single_eq_zero j hF2 hF2_per
  have hderiv2 : ∀ x, fderiv ℝ (fun y => inner ℝ (D1 w i y) (D2 w i j y)) x (eVec j) =
      inner ℝ (D2 w i j x) (D2 w i j x) + inner ℝ (D1 w i x) (fderiv ℝ (D2 w i j) x (eVec j)) := by
    intro x
    have h1 := (hD1_i2.differentiable (by decide) x).hasFDerivAt
    have h2 := (hD2_ij1.differentiable (by norm_num) x).hasFDerivAt
    rw [(h1.inner ℝ h2).fderiv]
    simp [D2]; ring
  -- Split integrals and compare
  have hint_A : IntegrableOn (fun x => inner ℝ (D2 w i i x) (D2 w j j x)) unitCube :=
    ((D2_contDiff (m := 1) hw i i).continuous.inner hD2_jj1.continuous).continuousOn.integrableOn_compact
      isCompact_unitCube
  have hint_B : IntegrableOn (fun x => inner ℝ (D1 w i x) (fderiv ℝ (D2 w j j) x (eVec i))) unitCube :=
    (hD1_i2.continuous.inner ((hD2_jj1.continuous_fderiv (by norm_num)).clm_apply continuous_const)).continuousOn.integrableOn_compact
      isCompact_unitCube
  have hint_C : IntegrableOn (fun x => inner ℝ (D2 w i j x) (D2 w i j x)) unitCube :=
    (hD2_ij1.continuous.inner hD2_ij1.continuous).continuousOn.integrableOn_compact isCompact_unitCube
  have hint_D : IntegrableOn (fun x => inner ℝ (D1 w i x) (fderiv ℝ (D2 w i j) x (eVec j))) unitCube :=
    (hD1_i2.continuous.inner ((hD2_ij1.continuous_fderiv (by norm_num)).clm_apply continuous_const)).continuousOn.integrableOn_compact
      isCompact_unitCube
  have h1_eq : (∫ x in unitCube, inner ℝ (D2 w i i x) (D2 w j j x)) +
      (∫ x in unitCube, inner ℝ (D1 w i x) (fderiv ℝ (D2 w j j) x (eVec i))) = 0 := by
    rw [← integral_add hint_A hint_B]
    simpa only [hderiv1] using hibp1
  have h2_eq : (∫ x in unitCube, inner ℝ (D2 w i j x) (D2 w i j x)) +
      (∫ x in unitCube, inner ℝ (D1 w i x) (fderiv ℝ (D2 w i j) x (eVec j))) = 0 := by
    rw [← integral_add hint_C hint_D]
    simpa only [hderiv2] using hibp2
  have hmid : (∫ x in unitCube, inner ℝ (D1 w i x) (fderiv ℝ (D2 w j j) x (eVec i))) =
      ∫ x in unitCube, inner ℝ (D1 w i x) (fderiv ℝ (D2 w i j) x (eVec j)) :=
    setIntegral_congr_fun measurableSet_unitCube fun x _ => by rw [h3_symm x]
  have hnorm_sq : (∫ x in unitCube, inner ℝ (D2 w i j x) (D2 w i j x)) =
      ∫ x in unitCube, ‖D2 w i j x‖ ^ 2 :=
    setIntegral_congr_fun measurableSet_unitCube fun x _ => real_inner_self_eq_norm_sq _
  linarith

private lemma integral_sum_second_partials_eq_integral_laplacian_sq {w : ℝ³ → ℝ³}
    (hw : ContDiff ℝ 3 w) (hw_per : IsOnePeriodic w) :
    (∑ i : Fin 3, ∑ j : Fin 3, ∫ x in unitCube, ‖D2 w i j x‖ ^ 2) =
      ∫ x in unitCube, ‖Δ w x‖ ^ 2 := by
  have hw2 : ContDiff ℝ 2 w := hw.of_le (by decide)
  have hpt : ∀ x : ℝ³, ‖Δ w x‖ ^ 2 =
      ∑ i : Fin 3, ∑ j : Fin 3, inner ℝ (D2 w i i x) (D2 w j j x) := by
    intro x
    rw [← real_inner_self_eq_norm_sq, laplacian_eq_sum_fderiv_single hw2 x, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    rfl
  have hint_ij : ∀ i j : Fin 3,
      IntegrableOn (fun x => inner ℝ (D2 w i i x) (D2 w j j x)) unitCube := fun i j =>
    ((D2_contDiff (m := 1) hw i i).continuous.inner
      (D2_contDiff (m := 1) hw j j).continuous).continuousOn.integrableOn_compact isCompact_unitCube
  calc (∑ i : Fin 3, ∑ j : Fin 3, ∫ x in unitCube, ‖D2 w i j x‖ ^ 2)
      = ∑ i : Fin 3, ∑ j : Fin 3, ∫ x in unitCube, inner ℝ (D2 w i i x) (D2 w j j x) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        exact (integral_inner_D2_diag_eq_D2_sq hw hw_per i j).symm
    _ = ∑ i : Fin 3, ∫ x in unitCube, ∑ j : Fin 3, inner ℝ (D2 w i i x) (D2 w j j x) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        exact (integral_finset_sum Finset.univ fun j _ => hint_ij i j).symm
    _ = ∫ x in unitCube, ∑ i : Fin 3, ∑ j : Fin 3, inner ℝ (D2 w i i x) (D2 w j j x) := by
        exact (integral_finset_sum Finset.univ fun i _ =>
          integrable_finset_sum Finset.univ fun j _ => hint_ij i j).symm
    _ = ∫ x in unitCube, ‖Δ w x‖ ^ 2 :=
        setIntegral_congr_fun measurableSet_unitCube fun x _ => (hpt x).symm

private lemma iteratedFDeriv_two_apply_eq_D2 {w : ℝ³ → ℝ³} (hw : ContDiff ℝ 2 w)
    (x : ℝ³) (m : Fin 2 → ℝ³) :
    iteratedFDeriv ℝ 2 w x m =
      ∑ i : Fin 3, ∑ j : Fin 3, (m 0 i * m 1 j) • D2 w i j x := by
  have h2 : iteratedFDeriv ℝ 2 w x m = fderiv ℝ (fderiv ℝ w) x (m 1) (m 0) := by
    rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_one_apply]
    exact (hw.contDiffAt.isSymmSndFDerivAt (by simp)).eq (m 0) (m 1)
  rw [h2]
  conv_lhs => rw [vec_eq_sum_eVec (m 1), vec_eq_sum_eVec (m 0)]
  simp only [map_sum, map_smul, ContinuousLinearMap.coe_sum', ContinuousLinearMap.coe_smul',
    Finset.sum_apply, Pi.smul_apply, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← fderiv_apply_eq_snd_fderiv hw (eVec i) (eVec j) x]
  rfl

private lemma norm_iteratedFDeriv_two_sq_le_sum_partials {w : ℝ³ → ℝ³} (hw : ContDiff ℝ 2 w)
    (x : ℝ³) :
    ‖iteratedFDeriv ℝ 2 w x‖ ^ 2 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖D2 w i j x‖ ^ 2 := by
  set S : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, ‖D2 w i j x‖ ^ 2
  have hS_nonneg : 0 ≤ S :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hop : ‖iteratedFDeriv ℝ 2 w x‖ ≤ Real.sqrt S := by
    refine ContinuousMultilinearMap.opNorm_le_bound (Real.sqrt_nonneg S) fun m => ?_
    rw [iteratedFDeriv_two_apply_eq_D2 hw x m]
    have htri : ‖∑ i : Fin 3, ∑ j : Fin 3, (m 0 i * m 1 j) • D2 w i j x‖ ≤
        ∑ p : Fin 3 × Fin 3, |m 0 p.1 * m 1 p.2| * ‖D2 w p.1 p.2 x‖ := by
      rw [← Fintype.sum_prod_type']
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [norm_smul, Real.norm_eq_abs]
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin 3 × Fin 3))
      (fun p => |m 0 p.1 * m 1 p.2|) (fun p => ‖D2 w p.1 p.2 x‖)
    have h1 : (∑ p : Fin 3 × Fin 3, |m 0 p.1 * m 1 p.2| ^ 2) = ‖m 0‖ ^ 2 * ‖m 1‖ ^ 2 := by
      have hsq : ∀ p : Fin 3 × Fin 3, |m 0 p.1 * m 1 p.2| ^ 2 = (m 0 p.1) ^ 2 * (m 1 p.2) ^ 2 :=
        fun p => by rw [sq_abs, mul_pow]
      simp_rw [hsq]
      rw [Fintype.sum_prod_type]
      dsimp only
      rw [← Finset.sum_mul_sum]
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
    have h2 : (∑ p : Fin 3 × Fin 3, ‖D2 w p.1 p.2 x‖ ^ 2) = S :=
      Fintype.sum_prod_type (fun p : Fin 3 × Fin 3 => ‖D2 w p.1 p.2 x‖ ^ 2)
    have hprod : ∏ k : Fin 2, ‖m k‖ = ‖m 0‖ * ‖m 1‖ := Fin.prod_univ_two _
    rw [h1, h2] at hcs
    have hsqrt1 : Real.sqrt (‖m 0‖ ^ 2 * ‖m 1‖ ^ 2) = ‖m 0‖ * ‖m 1‖ := by
      rw [← mul_pow, Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    rw [hsqrt1] at hcs
    rw [hprod]
    linarith [htri.trans hcs]
  calc ‖iteratedFDeriv ℝ 2 w x‖ ^ 2
      ≤ (Real.sqrt S) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hop 2
    _ = S := Real.sq_sqrt hS_nonneg

private theorem integral_norm_iteratedFDeriv_two_sq_le_laplacian_sq {w : ℝ³ → ℝ³}
    (hw : ContDiff ℝ 3 w) (hw_per : IsOnePeriodic w) :
    (∫ x in unitCube, ‖iteratedFDeriv ℝ 2 w x‖ ^ 2) ≤ ∫ x in unitCube, ‖Δ w x‖ ^ 2 := by
  have hw2 : ContDiff ℝ 2 w := hw.of_le (by decide)
  have hint_lhs : IntegrableOn (fun x => ‖iteratedFDeriv ℝ 2 w x‖ ^ 2) unitCube :=
    ((hw2.continuous_iteratedFDeriv (m := 2) le_rfl).norm.pow 2).continuousOn.integrableOn_compact
      isCompact_unitCube
  have hint_ij : ∀ i j : Fin 3, IntegrableOn (fun x => ‖D2 w i j x‖ ^ 2) unitCube := fun i j =>
    ((D2_contDiff (m := 1) hw i j).continuous.norm.pow 2).continuousOn.integrableOn_compact
      isCompact_unitCube
  have hint_rhs : IntegrableOn (fun x => ∑ i : Fin 3, ∑ j : Fin 3, ‖D2 w i j x‖ ^ 2) unitCube :=
    integrable_finset_sum Finset.univ fun i _ =>
      integrable_finset_sum Finset.univ fun j _ => hint_ij i j
  calc (∫ x in unitCube, ‖iteratedFDeriv ℝ 2 w x‖ ^ 2)
      ≤ ∫ x in unitCube, ∑ i : Fin 3, ∑ j : Fin 3, ‖D2 w i j x‖ ^ 2 :=
        setIntegral_mono_on hint_lhs hint_rhs measurableSet_unitCube
          fun x _ => norm_iteratedFDeriv_two_sq_le_sum_partials hw2 x
    _ = ∑ i : Fin 3, ∫ x in unitCube, ∑ j : Fin 3, ‖D2 w i j x‖ ^ 2 :=
        integral_finset_sum Finset.univ fun i _ =>
          integrable_finset_sum Finset.univ fun j _ => hint_ij i j
    _ = ∑ i : Fin 3, ∑ j : Fin 3, ∫ x in unitCube, ‖D2 w i j x‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ =>
          integral_finset_sum Finset.univ fun j _ => hint_ij i j
    _ = ∫ x in unitCube, ‖Δ w x‖ ^ 2 :=
        integral_sum_second_partials_eq_integral_laplacian_sq hw hw_per

end Helpers

theorem main : H1 → H2 →
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 u₀ hu₀ T hT v p hsol
  let c : ℝ³ := ∫ x in unitCube, u₀ x
  let u0m : ℝ³ → ℝ³ := fun x => u₀ x - c
  have hu0m : InitialVelocityConditionPeriodic u0m :=
    { div_free := fun x => by
        have hd : DifferentiableAt ℝ u₀ x := (hu₀.smooth.differentiable (by simp)).differentiableAt
        have heq : u0m = fun y => u₀ y + (-c) := funext fun y => sub_eq_add_neg _ _
        rw [heq, divergence_add hd (differentiableAt_const _), hu₀.div_free x, divergence_const, add_zero]
      smooth := hu₀.smooth.sub contDiff_const
      isOnePeriodic := fun x i => by dsimp only [u0m]; rw [hu₀.isOnePeriodic x i] }
  have hu0m_mean : (∫ x in unitCube, u0m x) = 0 := by
    have hint : IntegrableOn u₀ unitCube :=
      hu₀.smooth.continuous.continuousOn.integrableOn_compact isCompact_unitCube
    have hconst : IntegrableOn (fun _ : ℝ³ => c) unitCube :=
      integrableOn_const (by rw [volume_unitCube]; exact ENNReal.one_ne_top)
    rw [integral_sub hint hconst, setIntegral_const, volume_real_unitCube, one_smul, sub_self]
  by_cases hnz : ∃ x : ℝ³, u0m x ≠ 0
  · -- Nonzero mean-zero case: Galilean shift to vtilde(x,t) = v(x + t • c, t) - c
    have hsol_orig : SolOn (fun x => u0m x - (-c)) T v p := by
      have heq : (fun x => u0m x - (-c)) = u₀ := funext fun x => by dsimp only [u0m]; abel
      rwa [heq]
    have hboost := galilean_boost_local (-c) hT hsol_orig
    let vtilde : ℝ³ → ℝ → ℝ³ := fun x t => v (x - t • (-c)) t + (-c)
    let ptilde : ℝ³ → ℝ → ℝ := fun x t => p (x - t • (-c)) t
    have hE1 := h1 u0m hu0m hu0m_mean hnz T hT vtilde ptilde hboost
    obtain ⟨E₂, hE2_nonneg, hE2_lap⟩ := h2 u0m hu0m hu0m_mean hnz T hT vtilde ptilde hboost hE1
    refine ⟨E₂, hE2_nonneg, fun t ht => ?_⟩
    have hvs : ContDiff ℝ ∞ (v · t) := slice_x_Ico hsol.2.2.2.1 ht
    have hvs3 : ContDiff ℝ 3 (v · t) := hvs.of_le (WithTop.coe_le_coe.mpr le_top)
    have hvs2 : ContDiff ℝ 2 (v · t) := hvs.of_le (WithTop.coe_le_coe.mpr le_top)
    have hvper := hsol.2.2.2.2.2.1 t ht
    -- Relate Δ (vtilde · t) x = Δ (v · t) (x + t • c)
    have hlap_eq : ∀ x : ℝ³, Δ (vtilde · t) x = Δ (v · t) (x + t • c) := by
      intro x
      have hcd : ContDiff ℝ 2 (fun y => v (y - t • (-c)) t) :=
        hvs2.comp (contDiff_id.sub contDiff_const)
      have h1 := laplacian_add_const_smooth hcd (-c) x
      have h2 := laplacian_comp_sub_const hvs2 (t • (-c)) x
      have harg : x - t • (-c) = x + t • c := by rw [smul_neg, sub_neg_eq_add]
      dsimp only [vtilde]; rw [h1, h2, harg]
    have hlap_cont : Continuous (fun x => ‖Δ (v · t) x‖ ^ 2) := by
      have hlap_c : Continuous (Δ (v · t)) := by
        have heq : Δ (v · t) = fun x => ∑ i : Fin 3, D2 (v · t) i i x :=
          funext fun x => laplacian_eq_sum_fderiv_single hvs2 x
        rw [heq]
        exact continuous_finset_sum _ fun i _ => (D2_contDiff (m := 1) hvs3 i i).continuous
      exact hlap_c.norm.pow 2
    have hlap_per : IsOnePeriodic (fun x => ‖Δ (v · t) x‖ ^ 2) := by
      intro x i
      dsimp only
      have heq1 : Δ (v · t) (x + eVec i) = ∑ k : Fin 3, D2 (v · t) k k (x + eVec i) :=
        laplacian_eq_sum_fderiv_single hvs2 (x + eVec i)
      have heq2 : Δ (v · t) x = ∑ k : Fin 3, D2 (v · t) k k x :=
        laplacian_eq_sum_fderiv_single hvs2 x
      rw [heq1, heq2]
      congr 2
      exact Finset.sum_congr rfl fun k _ => D2_periodic hvper k k x i
    have htrans : (∫ x in unitCube, ‖Δ (vtilde · t) x‖ ^ 2) = ∫ x in unitCube, ‖Δ (v · t) x‖ ^ 2 := by
      have hcongr : ∀ x ∈ unitCube, ‖Δ (vtilde · t) x‖ ^ 2 = ‖Δ (v · t) (x + t • c)‖ ^ 2 :=
        fun x _ => by rw [hlap_eq x]
      rw [setIntegral_congr_fun measurableSet_unitCube hcongr]
      exact integral_unitCube_comp_add_const (t • c) hlap_cont hlap_per
    calc (∫ x in unitCube, ‖iteratedFDeriv ℝ 2 (v · t) x‖ ^ 2)
        ≤ ∫ x in unitCube, ‖Δ (v · t) x‖ ^ 2 :=
          integral_norm_iteratedFDeriv_two_sq_le_laplacian_sq hvs3 hvper
      _ = ∫ x in unitCube, ‖Δ (vtilde · t) x‖ ^ 2 := htrans.symm
      _ ≤ E₂ := hE2_lap t ht
  · -- Constant initial data u₀ = c: uniqueness forces v(x, t) = c, so D² v = 0
    push Not at hnz
    have hu₀_eq : u₀ = fun _ => c := funext fun x => sub_eq_zero.mp (hnz x)
    have hconst_sol : SolOn u₀ T (fun _ _ => c) (fun _ _ => 0) := by
      have hg := constant_global_solution c
      refine ⟨fun x t _ => by simp [gradient],
        fun x t ht => hg.div_free x t ht.1,
        fun x => by rw [hu₀_eq], hg.velocity_smooth.mono (prod_mono Subset.rfl Ico_subset_Ici_self),
        hg.pressure_smooth.mono (prod_mono Subset.rfl Ico_subset_Ici_self),
        fun t ht => hg.isOnePeriodic_velocity t ht.1, fun t ht => hg.isOnePeriodic_pressure t ht.1⟩
    have hv_eq := periodic_ns_unique_velocity hsol hconst_sol
    refine ⟨0, le_refl 0, fun t ht => ?_⟩
    have hvt_const : (v · t) = fun _ => c :=
      funext fun x => hv_eq x t (by rwa [min_self])
    have hzero : ∀ x ∈ unitCube, ‖iteratedFDeriv ℝ 2 (v · t) x‖ ^ 2 = 0 := fun x _ => by
      rw [hvt_const, iteratedFDeriv_const_of_ne (by decide : (2 : ℕ) ≠ 0)]
      simp
    rw [setIntegral_congr_fun measurableSet_unitCube hzero, integral_zero]

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_R1_H2_R1
