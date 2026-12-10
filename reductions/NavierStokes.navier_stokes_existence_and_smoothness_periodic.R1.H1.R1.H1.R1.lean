import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H1_R1
import Mathlib

-- Reduction NavierStokes.navier_stokes_existence_and_smoothness_periodic.R1.H1.R1.H1.R1 of Existence And Smoothness Of The Navier–Stokes Equation — navier stokes existence and smoothness periodic (step R1.H1.R1.H1)

/-!
# Periodic 2.5D Navier-Stokes Dimensional Reduction, 2D Div-Curl Rigidity, and Galilean Boost

We reduce `OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H1_R1.H1`
(global smooth existence for `z`-invariant 2.5D `1`-periodic initial data at viscosity `1`)
to two classical, decoupled two-dimensional subproblems on `𝕋²`:
1. `H1`: Pure 2D horizontal periodic Navier-Stokes global smooth existence for mean-zero
   rotational data (`ω₀ = ∂₀ u₁ - ∂₁ u₀ ≢ 0`).
2. `H2`: Linear 2D periodic passive scalar advection-diffusion global smooth existence for
   mean-zero nonzero scalar data `w₀` advected by a smooth `1`-periodic divergence-free
   `z`-invariant horizontal velocity field `v_h`.

What this file proves unconditionally from scratch in Mathlib (zero `sorry`, standard axioms only):
1. **Exact 2.5D Orthogonal Horizontal/Vertical Decoupling**: Every `z`-invariant smooth
   `1`-periodic divergence-free velocity field splits as `u₀ = u₀_h + w₀ • e₂` with
   `u₀_h` horizontal, `z`-invariant, `1`-periodic, smooth, and divergence-free (`∇⬝ u₀_h = 0`).
2. **2D Periodic Div-Curl Rigidity Theorem (`zero_of_mean_zero_div_free_curl_free_2d`)**:
   Using `1`-periodic integration by parts on `[0, 1]³` and Schwarz symmetry of mixed second
   derivatives (`∂₁ ∂₀ u₁ = ∂₀ ∂₁ u₁`), every smooth `1`-periodic `z`-invariant horizontal
   divergence-free mean-zero field with vanishing 2D vorticity `∂₀ u₁ - ∂₁ u₀ = 0` vanishes
   identically (`u = 0`). This unconditionally closes all irrotational 2.5D flows without `H1`.
3. **Exact 2.5D Vector Reconstruction**: Given a 2D horizontal Navier-Stokes solution `(v_h, p)`
   and a 2D passive-scalar solution `w`, the reconstructed 3D velocity `v = v_h + w • e₂` and
   pressure `p` solve the full 3D periodic Navier-Stokes equations globally on `ℝ³ × [0, ∞)`.
4. **Exact 3D Periodic Galilean Boost**: Subtracting the spatial mean `c = ∫_{[0,1]³} u₀`
   reduces to mean-zero horizontal and vertical data and lifts the global solution back via
   `v(x, t) = v⁰(x - t • c, t) + c`, `p(x, t) = p⁰(x - t • c, t)`.
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H1_R1_H1_R1

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry Filter Topology
open scoped Laplacian

/-- Global smooth existence for pure 2D horizontal periodic Navier-Stokes at viscosity `1` on
`ℝ³/ℤ³` for mean-zero rotational (`∂₀ u₁ - ∂₁ u₀ ≢ 0`) `z`-invariant initial data
(Ladyzhenskaya, 1958/1959). -/
def H1 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ →
    (∀ x : ℝ³, ∀ s : ℝ, u₀ (x + s • EuclideanSpace.single ⟨2, by decide⟩ 1) = u₀ x) →
    (∀ x : ℝ³, u₀ x ⟨2, by decide⟩ = 0) →
    (∫ x in {z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1}, u₀ x) = 0 →
    (∃ x : ℝ³, fderiv ℝ (fun y => u₀ y ⟨1, by decide⟩) x (EuclideanSpace.single ⟨0, by decide⟩ 1) -
        fderiv ℝ (fun y => u₀ y ⟨0, by decide⟩) x (EuclideanSpace.single ⟨1, by decide⟩ 1) ≠ 0) →
    ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic 1 u₀ 0 v p ∧
      (∀ x : ℝ³, ∀ t ≥ (0 : ℝ), ∀ s : ℝ,
        v (x + s • EuclideanSpace.single ⟨2, by decide⟩ 1) t = v x t) ∧
      (∀ x : ℝ³, ∀ t ≥ (0 : ℝ), v x t ⟨2, by decide⟩ = 0)

/-- Global smooth existence for the linear 2D periodic passive-scalar advection-diffusion equation
`∂_t w + (v_h · ∇) w = Δ w` on `ℝ³/ℤ³ × [0, ∞)` for any smooth `1`-periodic divergence-free
`z`-invariant horizontal velocity field `v_h` and mean-zero nonzero `z`-invariant initial scalar
`w₀` (Ladyzhenskaya-Solonnikov-Ural'tseva). -/
def H2 : Prop :=
  ∀ v_h : ℝ³ → ℝ → ℝ³,
    ContDiffOn ℝ ∞ (↿v_h) (univ ×ˢ Ici 0) →
    (∀ t ≥ (0 : ℝ), IsOnePeriodic (v_h · t)) →
    (∀ x : ℝ³, ∀ t ≥ (0 : ℝ), ∇⬝ (v_h · t) x = 0) →
    (∀ x : ℝ³, ∀ t ≥ (0 : ℝ), ∀ s : ℝ,
      v_h (x + s • EuclideanSpace.single ⟨2, by decide⟩ 1) t = v_h x t) →
    (∀ x : ℝ³, ∀ t ≥ (0 : ℝ), v_h x t ⟨2, by decide⟩ = 0) →
    ∀ w₀ : ℝ³ → ℝ, ContDiff ℝ ∞ w₀ → IsOnePeriodic w₀ →
      (∀ x : ℝ³, ∀ s : ℝ, w₀ (x + s • EuclideanSpace.single ⟨2, by decide⟩ 1) = w₀ x) →
      (∫ x in {z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1}, w₀ x) = 0 →
      (∃ x : ℝ³, w₀ x ≠ 0) →
      ∃ w : ℝ³ → ℝ → ℝ,
        (∀ x : ℝ³, ∀ t ≥ (0 : ℝ),
          derivWithin (w x ·) (Ici 0) t + fderiv ℝ (w · t) x (v_h x t) = Δ (w · t) x) ∧
        (∀ x : ℝ³, w x 0 = w₀ x) ∧
        ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ici 0) ∧
        (∀ t ≥ (0 : ℝ), IsOnePeriodic (w · t)) ∧
        (∀ x : ℝ³, ∀ t ≥ (0 : ℝ), ∀ s : ℝ,
          w (x + s • EuclideanSpace.single ⟨2, by decide⟩ 1) t = w x t)

section Helpers

private abbrev unitCube : Set ℝ³ := {z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1}

private noncomputable abbrev eVec (i : Fin 3) : ℝ³ := EuclideanSpace.single i (1 : ℝ)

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

/- ## Part 2: Differential Operator Identities & z-Invariance -/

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

private lemma laplacian_eq_sum_fderiv_single {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : ℝ³ → F} (hw : ContDiff ℝ 2 w) (x : ℝ³) :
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
      (ContinuousLinearMap.apply ℝ F (eVec i)).comp (fderiv ℝ (fderiv ℝ w) x) :=
    ((ContinuousLinearMap.apply ℝ F (eVec i)).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  rw [hcomp]
  rfl

private lemma fderiv_apply_eq_snd_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : ℝ³ → F} (hw : ContDiff ℝ 2 w) (u v x : ℝ³) :
    fderiv ℝ (fun y => fderiv ℝ w y u) x v = fderiv ℝ (fderiv ℝ w) x v u := by
  have hd : HasFDerivAt (fderiv ℝ w) (fderiv ℝ (fderiv ℝ w) x) x :=
    ((hw.fderiv_right (m := 1) (by decide)).differentiable (by norm_num) x).hasFDerivAt
  have hcomp : HasFDerivAt (fun y => fderiv ℝ w y u)
      ((ContinuousLinearMap.apply ℝ F u).comp (fderiv ℝ (fderiv ℝ w) x)) x :=
    (ContinuousLinearMap.apply ℝ F u).hasFDerivAt.comp x hd
  rw [hcomp.fderiv]
  rfl

private lemma fderiv_e2_eq_zero_of_z_indep {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ³ → F} (hf : Differentiable ℝ f)
    (hz : ∀ x : ℝ³, ∀ s : ℝ, f (x + s • eVec 2) = f x) (x : ℝ³) :
    fderiv ℝ f x (eVec 2) = 0 := by
  have hpath : HasDerivAt (fun s : ℝ => x + s • eVec 2) (eVec 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (eVec 2)).const_add x
  have hcomp : HasDerivAt (fun s : ℝ => f (x + s • eVec 2)) (fderiv ℝ f x (eVec 2)) 0 := by
    have hfd : HasFDerivAt f (fderiv ℝ f (x + (0 : ℝ) • eVec 2)) (x + (0 : ℝ) • eVec 2) :=
      (hf _).hasFDerivAt
    simpa [Function.comp_def] using hfd.comp_hasDerivAt 0 hpath
  have hconst : HasDerivAt (fun s : ℝ => f (x + s • eVec 2)) (0 : F) 0 := by
    have heq : (fun s : ℝ => f (x + s • eVec 2)) = fun _ => f x := funext (hz x)
    rw [heq]
    exact hasDerivAt_const 0 (f x)
  exact hcomp.unique hconst

private lemma fderiv_smul_e2 {w : ℝ³ → ℝ} {x : ℝ³} (hw : DifferentiableAt ℝ w x) (u : ℝ³) :
    fderiv ℝ (fun y => w y • eVec 2) x u = (fderiv ℝ w x u) • eVec 2 := by
  have hL : HasFDerivAt (fun r : ℝ => r • eVec 2)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (eVec 2)) (w x) :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (eVec 2)).hasFDerivAt
  have hcomp : HasFDerivAt (fun y => w y • eVec 2)
      (((ContinuousLinearMap.id ℝ ℝ).smulRight (eVec 2)).comp (fderiv ℝ w x)) x :=
    hL.comp x hw.hasFDerivAt
  rw [hcomp.fderiv]
  rfl

private lemma divergence_smul_e2_eq_zero {w : ℝ³ → ℝ} (hw : Differentiable ℝ w)
    (hz : ∀ x : ℝ³, ∀ s : ℝ, w (x + s • eVec 2) = w x) (x : ℝ³) :
    ∇⬝ (fun y => w y • eVec 2) x = 0 := by
  rw [divergence_eq_sum_coord]
  have hterm : ∀ i : Fin 3, (fderiv ℝ (fun y => w y • eVec 2) x (eVec i)) i = 0 := by
    intro i
    rw [fderiv_smul_e2 (hw x)]
    fin_cases i
    · simp [eVec, EuclideanSpace.single]
    · simp [eVec, EuclideanSpace.single]
    · simp [eVec, EuclideanSpace.single, fderiv_e2_eq_zero_of_z_indep hw hz x]
  simp [hterm]

private lemma laplacian_smul_e2 {w : ℝ³ → ℝ} (hw : ContDiff ℝ 2 w) (x : ℝ³) :
    Δ (fun y => w y • eVec 2) x = (Δ w x) • eVec 2 := by
  have hw_vec : ContDiff ℝ 2 (fun y => w y • eVec 2) := hw.smul contDiff_const
  rw [laplacian_eq_sum_fderiv_single hw_vec x, laplacian_eq_sum_fderiv_single hw x, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have heq : (fun y => fderiv ℝ (fun z => w z • eVec 2) y (eVec i)) =
      fun y => (fderiv ℝ w y (eVec i)) • eVec 2 :=
    funext fun y => fderiv_smul_e2 (hw.differentiable (by decide) y) (eVec i)
  rw [heq]
  have hdw_diff : DifferentiableAt ℝ (fun y => fderiv ℝ w y (eVec i)) x :=
    ((ContinuousLinearMap.apply ℝ ℝ (eVec i)).contDiff.comp
      (hw.fderiv_right (m := 1) (by decide))).differentiable (by decide) x
  exact fderiv_smul_e2 hdw_diff (eVec i)

private lemma laplacian_add_smooth {f₁ f₂ : ℝ³ → ℝ³} (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (x : ℝ³) : Δ (fun y => f₁ y + f₂ y) x = Δ f₁ x + Δ f₂ x := by
  rw [laplacian_eq_sum_fderiv_single (hf₁.add hf₂) x,
    laplacian_eq_sum_fderiv_single hf₁ x, laplacian_eq_sum_fderiv_single hf₂ x,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have heq : (fun y => fderiv ℝ (fun z => f₁ z + f₂ z) y (eVec i)) =
      fun y => fderiv ℝ f₁ y (eVec i) + fderiv ℝ f₂ y (eVec i) := funext fun y => by
    have hd1 : DifferentiableAt ℝ f₁ y := hf₁.differentiable (by decide) y
    have hd2 : DifferentiableAt ℝ f₂ y := hf₂.differentiable (by decide) y
    rw [fderiv_fun_add hd1 hd2, add_apply]
  rw [heq]
  have hd1' : DifferentiableAt ℝ (fun y => fderiv ℝ f₁ y (eVec i)) x :=
    ((ContinuousLinearMap.apply ℝ ℝ³ (eVec i)).contDiff.comp
      (hf₁.fderiv_right (m := 1) (by decide))).differentiable (by decide) x
  have hd2' : DifferentiableAt ℝ (fun y => fderiv ℝ f₂ y (eVec i)) x :=
    ((ContinuousLinearMap.apply ℝ ℝ³ (eVec i)).contDiff.comp
      (hf₂.fderiv_right (m := 1) (by decide))).differentiable (by decide) x
  rw [fderiv_fun_add hd1' hd2', add_apply]

private lemma laplacian_add_const_smooth {f : ℝ³ → ℝ³} (hf : ContDiff ℝ 2 f) (c x : ℝ³) :
    Δ (fun y => f y + c) x = Δ f x := by
  rw [laplacian_add_smooth hf contDiff_const x, laplacian_const, Pi.zero_apply, add_zero]

/- ## Part 3: 2D Periodic Div-Curl Rigidity Theorem -/

private lemma fderiv_coord_apply {u : ℝ³ → ℝ³} (hu : Differentiable ℝ u)
    (k i : Fin 3) (x : ℝ³) :
    fderiv ℝ (fun y => u y k) x (eVec i) = (fderiv ℝ u x (eVec i)) k := by
  have hcomp : HasFDerivAt (fun y => u y k)
      ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (fderiv ℝ u x)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp x (hu x).hasFDerivAt
  rw [hcomp.fderiv]
  rfl

/-- 2D Periodic Div-Curl Rigidity: any smooth, `1`-periodic, `z`-invariant, horizontal,
divergence-free, mean-zero vector field with vanishing 2D vorticity `∂₀ u₁ - ∂₁ u₀ = 0`
vanishes identically on `ℝ³`. -/
private theorem zero_of_mean_zero_div_free_curl_free_2d {u : ℝ³ → ℝ³}
    (hu : InitialVelocityConditionPeriodic u)
    (hz : ∀ x : ℝ³, ∀ s : ℝ, u (x + s • eVec 2) = u x)
    (hhor : ∀ x : ℝ³, u x 2 = 0)
    (hmean : (∫ x in unitCube, u x) = 0)
    (hcurl : ∀ x : ℝ³, fderiv ℝ (fun y => u y 1) x (eVec 0) -
        fderiv ℝ (fun y => u y 0) x (eVec 1) = 0) :
    ∀ x : ℝ³, u x = 0 := by
  have hu_diff : Differentiable ℝ u := hu.smooth.differentiable (by simp)
  let u0 : ℝ³ → ℝ := fun x => u x 0
  let u1 : ℝ³ → ℝ := fun x => u x 1
  have hu0_cd : ContDiff ℝ ∞ u0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hu.smooth
  have hu1_cd : ContDiff ℝ ∞ u1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hu.smooth
  have hu0_per : IsOnePeriodic u0 := fun x j => by dsimp only [u0]; rw [hu.isOnePeriodic x j]
  have hu1_per : IsOnePeriodic u1 := fun x j => by dsimp only [u1]; rw [hu.isOnePeriodic x j]
  have hu0_1 : ContDiff ℝ 1 u0 := hu0_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  have hu1_2 : ContDiff ℝ 2 u1 := hu1_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  have hu1_1 : ContDiff ℝ 1 u1 := hu1_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  let d0u1 : ℝ³ → ℝ := fun x => fderiv ℝ u1 x (eVec 0)
  let d1u1 : ℝ³ → ℝ := fun x => fderiv ℝ u1 x (eVec 1)
  have hd0u1_cd1 : ContDiff ℝ 1 d0u1 :=
    (ContinuousLinearMap.apply ℝ ℝ (eVec 0)).contDiff.comp (hu1_2.fderiv_right (m := 1) (by decide))
  have hd1u1_cd1 : ContDiff ℝ 1 d1u1 :=
    (ContinuousLinearMap.apply ℝ ℝ (eVec 1)).contDiff.comp (hu1_2.fderiv_right (m := 1) (by decide))
  have hd0u1_per : IsOnePeriodic d0u1 := isOnePeriodic_fderiv_single hu1_per 0
  have hd1u1_per : IsOnePeriodic d1u1 := isOnePeriodic_fderiv_single hu1_per 1
  -- Schwarz symmetry for scalar function u1: ∂₁ (∂₀ u1) = ∂₀ (∂₁ u1)
  have hschwarz : ∀ x : ℝ³, fderiv ℝ d0u1 x (eVec 1) = fderiv ℝ d1u1 x (eVec 0) := by
    intro x
    change fderiv ℝ (fun y => fderiv ℝ u1 y (eVec 0)) x (eVec 1) =
      fderiv ℝ (fun y => fderiv ℝ u1 y (eVec 1)) x (eVec 0)
    rw [fderiv_apply_eq_snd_fderiv hu1_2, fderiv_apply_eq_snd_fderiv hu1_2]
    exact (hu1_2.contDiffAt.isSymmSndFDerivAt (by simp)).eq (eVec 1) (eVec 0)
  -- IBP 1 along eVec 1 on F1 = u0 * ∂₀ u1
  have hibp1 := integral_unitCube_fderiv_single_eq_zero 1 (hu0_1.mul hd0u1_cd1)
    (fun x j => by
      change u0 (x + eVec j) * d0u1 (x + eVec j) = u0 x * d0u1 x
      rw [hu0_per x j, hd0u1_per x j])
  have hderiv1 : ∀ x : ℝ³,
      fderiv ℝ (fun y => u0 y * d0u1 y) x (eVec 1) =
        fderiv ℝ u0 x (eVec 1) * d0u1 x + u0 x * fderiv ℝ d0u1 x (eVec 1) := by
    intro x
    have h1 := (hu0_1.differentiable (by decide) x).hasFDerivAt
    have h2 := (hd0u1_cd1.differentiable (by decide) x).hasFDerivAt
    change fderiv ℝ (u0 * d0u1) x (eVec 1) = _
    rw [(h1.mul h2).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  -- IBP 2 along eVec 0 on F2 = u0 * ∂₁ u1
  have hibp2 := integral_unitCube_fderiv_single_eq_zero 0 (hu0_1.mul hd1u1_cd1)
    (fun x j => by
      change u0 (x + eVec j) * d1u1 (x + eVec j) = u0 x * d1u1 x
      rw [hu0_per x j, hd1u1_per x j])
  have hderiv2 : ∀ x : ℝ³,
      fderiv ℝ (fun y => u0 y * d1u1 y) x (eVec 0) =
        fderiv ℝ u0 x (eVec 0) * d1u1 x + u0 x * fderiv ℝ d1u1 x (eVec 0) := by
    intro x
    have h1 := (hu0_1.differentiable (by decide) x).hasFDerivAt
    have h2 := (hd1u1_cd1.differentiable (by decide) x).hasFDerivAt
    change fderiv ℝ (u0 * d1u1) x (eVec 0) = _
    rw [(h1.mul h2).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  -- Combine IBP1 - IBP2 to get ∫ (∂₁ u0 * ∂₀ u1 - ∂₀ u0 * ∂₁ u1) = 0
  have hint1 : IntegrableOn (fun x => fderiv ℝ u0 x (eVec 1) * d0u1 x) unitCube :=
    (((hu0_1.continuous_fderiv (by decide)).clm_apply continuous_const).mul
      hd0u1_cd1.continuous).continuousOn.integrableOn_compact isCompact_unitCube
  have hint2 : IntegrableOn (fun x => u0 x * fderiv ℝ d0u1 x (eVec 1)) unitCube :=
    (hu0_1.continuous.mul
      ((hd0u1_cd1.continuous_fderiv (by decide)).clm_apply continuous_const)).continuousOn.integrableOn_compact
      isCompact_unitCube
  have hint3 : IntegrableOn (fun x => fderiv ℝ u0 x (eVec 0) * d1u1 x) unitCube :=
    (((hu0_1.continuous_fderiv (by decide)).clm_apply continuous_const).mul
      hd1u1_cd1.continuous).continuousOn.integrableOn_compact isCompact_unitCube
  have hint4 : IntegrableOn (fun x => u0 x * fderiv ℝ d1u1 x (eVec 0)) unitCube :=
    (hu0_1.continuous.mul
      ((hd1u1_cd1.continuous_fderiv (by decide)).clm_apply continuous_const)).continuousOn.integrableOn_compact
      isCompact_unitCube
  have heq1 : (∫ x in unitCube, fderiv ℝ u0 x (eVec 1) * d0u1 x) +
      (∫ x in unitCube, u0 x * fderiv ℝ d0u1 x (eVec 1)) = 0 := by
    rw [← integral_add hint1 hint2]
    simpa only [hderiv1] using hibp1
  have heq2 : (∫ x in unitCube, fderiv ℝ u0 x (eVec 0) * d1u1 x) +
      (∫ x in unitCube, u0 x * fderiv ℝ d1u1 x (eVec 0)) = 0 := by
    rw [← integral_add hint3 hint4]
    simpa only [hderiv2] using hibp2
  have hmid : (∫ x in unitCube, u0 x * fderiv ℝ d0u1 x (eVec 1)) =
      ∫ x in unitCube, u0 x * fderiv ℝ d1u1 x (eVec 0) :=
    setIntegral_congr_fun measurableSet_unitCube fun x _ => by rw [hschwarz x]
  have hcross_zero :
      (∫ x in unitCube, (fderiv ℝ u0 x (eVec 1) * d0u1 x - fderiv ℝ u0 x (eVec 0) * d1u1 x)) = 0 := by
    rw [integral_sub hint1 hint3]
    linarith
  -- Pointwise algebraic identity using div = 0 and curl = 0
  let G : ℝ³ → ℝ := fun x =>
    (fderiv ℝ u0 x (eVec 0)) ^ 2 + (fderiv ℝ u0 x (eVec 1)) ^ 2 +
    (d0u1 x) ^ 2 + (d1u1 x) ^ 2
  have hG_pt : ∀ x : ℝ³,
      G x = 2 * (fderiv ℝ u0 x (eVec 1) * d0u1 x - fderiv ℝ u0 x (eVec 0) * d1u1 x) := by
    intro x
    have hdivx : fderiv ℝ u0 x (eVec 0) + d1u1 x = 0 := by
      have hd := hu.div_free x
      rw [divergence_eq_sum_coord, Fin.sum_univ_three] at hd
      have h0 : (fderiv ℝ u x (eVec 0)) 0 = fderiv ℝ u0 x (eVec 0) :=
        (fderiv_coord_apply hu_diff 0 0 x).symm
      have h1 : (fderiv ℝ u x (eVec 1)) 1 = d1u1 x :=
        (fderiv_coord_apply hu_diff 1 1 x).symm
      have h2 : (fderiv ℝ u x (eVec 2)) 2 = 0 := by
        rw [fderiv_e2_eq_zero_of_z_indep hu_diff hz x]; rfl
      linarith
    have hcurlx : d0u1 x - fderiv ℝ u0 x (eVec 1) = 0 := hcurl x
    dsimp only [G]
    nlinarith
  have hG_int : ∫ x in unitCube, G x = 0 := by
    rw [setIntegral_congr_fun measurableSet_unitCube fun x _ => hG_pt x,
      integral_const_mul, hcross_zero, mul_zero]
  have hG_cont : Continuous G := by
    have c1 : Continuous (fun x => fderiv ℝ u0 x (eVec 0)) :=
      (hu0_1.continuous_fderiv (by decide)).clm_apply continuous_const
    have c2 : Continuous (fun x => fderiv ℝ u0 x (eVec 1)) :=
      (hu0_1.continuous_fderiv (by decide)).clm_apply continuous_const
    exact (((c1.pow 2).add (c2.pow 2)).add (hd0u1_cd1.continuous.pow 2)).add
      (hd1u1_cd1.continuous.pow 2)
  have hG_nn : ∀ x : ℝ³, 0 ≤ G x := fun x => by
    dsimp only [G]; positivity
  have hG_per : IsOnePeriodic G := fun x j => by
    dsimp only [G]
    have p1 := isOnePeriodic_fderiv_single hu0_per 0 x j
    have p2 := isOnePeriodic_fderiv_single hu0_per 1 x j
    have p3 := hd0u1_per x j
    have p4 := hd1u1_per x j
    dsimp only at p1 p2 p3 p4
    rw [p1, p2, p3, p4]
  have hG_zero : ∀ x : ℝ³, G x = 0 := by
    intro x
    obtain ⟨y, hy, hxy⟩ := exists_unitCube_rep hG_per x
    exact hxy.trans (eq_zero_on_unitCube_of_integral_eq_zero hG_cont hG_nn hG_int y hy)
  -- Vanishing of G forces fderiv ℝ u x = 0 everywhere
  have hfd_zero : ∀ x : ℝ³, fderiv ℝ u x = 0 := by
    intro x
    have hGx := hG_zero x
    dsimp only [G] at hGx
    have h00 : fderiv ℝ u0 x (eVec 0) = 0 := by nlinarith
    have h01 : fderiv ℝ u0 x (eVec 1) = 0 := by nlinarith
    have h10 : d0u1 x = 0 := by nlinarith
    have h11 : d1u1 x = 0 := by nlinarith
    have h2_zero : ∀ i : Fin 3, fderiv ℝ (fun y => u y 2) x (eVec i) = 0 := by
      intro i
      have hfn : (fun y => u y 2) = fun _ => (0 : ℝ) := funext hhor
      rw [hfn]; simp
    have heVec_zero : ∀ i : Fin 3, fderiv ℝ u x (eVec i) = 0 := by
      intro i
      fin_cases i
      · ext k
        change (fderiv ℝ u x (eVec 0)) k = 0
        rw [← fderiv_coord_apply hu_diff k 0 x]
        fin_cases k
        · exact h00
        · exact h10
        · exact h2_zero 0
      · ext k
        change (fderiv ℝ u x (eVec 1)) k = 0
        rw [← fderiv_coord_apply hu_diff k 1 x]
        fin_cases k
        · exact h01
        · exact h11
        · exact h2_zero 1
      · exact fderiv_e2_eq_zero_of_z_indep hu_diff hz x
    ext v
    rw [vec_eq_sum_eVec v, map_sum]
    simp [heVec_zero]
  -- Convexity of ℝ³ forces u to be constant, and mean-zero forces u = 0
  have hu_const : ∀ x : ℝ³, u x = u 0 := fun x =>
    convex_univ.is_const_of_fderivWithin_eq_zero (hu_diff.differentiableOn)
      (fun y _ => by rw [fderivWithin_univ]; exact hfd_zero y) (mem_univ x) (mem_univ 0)
  have hu0_zero : u 0 = 0 := by
    have hcongr : (∫ x in unitCube, u x) = ∫ _x in unitCube, u 0 :=
      setIntegral_congr_fun measurableSet_unitCube fun x _ => hu_const x
    rw [hcongr, setIntegral_const, volume_real_unitCube, one_smul] at hmean
    exact hmean
  intro x
  rw [hu_const x, hu0_zero]

/- ## Part 4: Horizontal Projection, 2.5D Reconstruction, and Galilean Boost -/

private noncomputable def projH : ℝ³ →L[ℝ] ℝ³ :=
  ContinuousLinearMap.id ℝ ℝ³ - (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight (eVec 2)

private lemma projH_apply (v : ℝ³) : projH v = v - (v 2) • eVec 2 := rfl

private lemma projH_apply_two (v : ℝ³) : projH v 2 = 0 := by
  simp [projH_apply, eVec, EuclideanSpace.single]

private lemma slice_x_Ici {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : ℝ³ → ℝ → F} (hw : ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ici 0))
    {t : ℝ} (ht : 0 ≤ t) : ContDiff ℝ ∞ (fun x => w x t) := by
  have : ContDiffOn ℝ ∞ (fun x : ℝ³ => (↿w) (x, t)) univ :=
    hw.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun x _ => ⟨mem_univ _, ht⟩)
  exact contDiffOn_univ.mp this

private lemma slice_t_Ici {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : ℝ³ → ℝ → F} (hw : ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ici 0)) (x : ℝ³) :
    ContDiffOn ℝ ∞ (fun t => w x t) (Ici 0) :=
  hw.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ ht => ⟨mem_univ _, ht⟩)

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
  have hLx : L (c, 0) = fderiv ℝ (v · t) (x - t • c) c := by
    have hinl : HasFDerivWithinAt (fun y : ℝ³ => (y, t)) (ContinuousLinearMap.inl ℝ ℝ³ ℝ) univ (x - t • c) :=
      (hasFDerivAt_id (x - t • c) |>.prodMk (hasFDerivAt_const t (x - t • c))).hasFDerivWithinAt
    have hmaps : MapsTo (fun y : ℝ³ => (y, t)) univ (univ ×ˢ s_t) := fun y _ => ⟨mem_univ _, ht⟩
    have hcomp := hd_tot.comp (x - t • c) hinl hmaps
    have hf : fderiv ℝ (v · t) (x - t • c) = L.comp (ContinuousLinearMap.inl ℝ ℝ³ ℝ) := by
      rw [← fderivWithin_univ]
      exact hcomp.fderivWithin uniqueDiffWithinAt_univ
    rw [hf]; rfl
  have hLt : L (0, 1) = derivWithin (v (x - t • c) ·) s_t t := by
    have hpath : HasDerivWithinAt (fun s : ℝ => (x - t • c, s)) ((0 : ℝ³), (1 : ℝ)) s_t t :=
      ((hasDerivAt_const t (x - t • c)).prodMk (hasDerivAt_id t)).hasDerivWithinAt
    have hcomp := hd_tot.comp_hasDerivWithinAt t hpath (fun s hs => ⟨mem_univ _, hs⟩)
    exact (hcomp.derivWithin (hs_uniq t ht)).symm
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
    have hvs : ContDiff ℝ ∞ (fun y => v y t) := slice_x_Ici h.velocity_smooth ht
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
    rw [hdt, hfd_add, hlap_add, hgrad, map_add, ← hns]
    abel
  div_free x t ht := by
    have hvs : ContDiff ℝ ∞ (fun y => v y t) := slice_x_Ici h.velocity_smooth ht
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

private lemma zero_global_solution :
    NavierStokesExistenceAndSmoothnessPeriodic 1 (fun _ : ℝ³ => (0 : ℝ³)) 0
      (fun _ _ => (0 : ℝ³)) (fun _ _ => (0 : ℝ)) where
  navier_stokes x t _ := by simp [gradient]
  div_free x t _ := divergence_const 0 x
  initial_condition _ := rfl
  velocity_smooth := contDiffOn_const
  pressure_smooth := contDiffOn_const
  isOnePeriodic_velocity _ _ _ _ := rfl
  isOnePeriodic_pressure _ _ _ _ := rfl

/-- Exact 2.5D Vector Reconstruction: combines a `z`-invariant 2D horizontal Navier-Stokes
solution `(v_h, p)` with a `z`-invariant passive scalar `w` solving `∂_t w + (v_h · ∇) w = Δ w`
into a global smooth 3D periodic Navier-Stokes solution `(v_h + w • e₂, p)`. -/
private lemma reconstruct_25d_solution {u₀_h : ℝ³ → ℝ³} {w₀ : ℝ³ → ℝ}
    {v_h : ℝ³ → ℝ → ℝ³} {p w : ℝ³ → ℝ → ℝ}
    (hvh : NavierStokesExistenceAndSmoothnessPeriodic 1 u₀_h 0 v_h p)
    (hvh_z : ∀ x : ℝ³, ∀ t ≥ (0 : ℝ), ∀ s : ℝ, v_h (x + s • eVec 2) t = v_h x t)
    (hw_pde : ∀ x : ℝ³, ∀ t ≥ (0 : ℝ),
      derivWithin (w x ·) (Ici 0) t + fderiv ℝ (w · t) x (v_h x t) = Δ (w · t) x)
    (hw_init : ∀ x : ℝ³, w x 0 = w₀ x)
    (hw_sm : ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ici 0))
    (hw_per : ∀ t ≥ (0 : ℝ), IsOnePeriodic (w · t))
    (hw_z : ∀ x : ℝ³, ∀ t ≥ (0 : ℝ), ∀ s : ℝ, w (x + s • eVec 2) t = w x t) :
    NavierStokesExistenceAndSmoothnessPeriodic 1 (fun x => u₀_h x + w₀ x • eVec 2) 0
      (fun x t => v_h x t + w x t • eVec 2) p where
  navier_stokes x t ht := by
    have hv_x : ContDiff ℝ ∞ (v_h · t) := slice_x_Ici hvh.velocity_smooth ht
    have hw_x : ContDiff ℝ ∞ (w · t) := slice_x_Ici hw_sm ht
    have hv_t : DifferentiableWithinAt ℝ (v_h x ·) (Ici 0) t :=
      (slice_t_Ici hvh.velocity_smooth x).differentiableOn (by simp) t ht
    have hw_t : DifferentiableWithinAt ℝ (w x ·) (Ici 0) t :=
      (slice_t_Ici hw_sm x).differentiableOn (by simp) t ht
    have hdt_w : HasDerivWithinAt (fun s => w x s • eVec 2)
        (derivWithin (w x ·) (Ici 0) t • eVec 2) (Ici 0) t :=
      hw_t.hasDerivWithinAt.smul_const (eVec 2)
    have hdt : derivWithin (fun s => v_h x s + w x s • eVec 2) (Ici 0) t =
        derivWithin (v_h x ·) (Ici 0) t + derivWithin (w x ·) (Ici 0) t • eVec 2 :=
      (hv_t.hasDerivWithinAt.add hdt_w).derivWithin (uniqueDiffOn_Ici 0 t ht)
    have hvh_diff : Differentiable ℝ (v_h · t) := hv_x.differentiable (by simp)
    have hw_diff : Differentiable ℝ (w · t) := hw_x.differentiable (by simp)
    have hwe2_diff : DifferentiableAt ℝ (fun y => w y t • eVec 2) x :=
      (hw_diff x).smul_const (eVec 2)
    have hadv : fderiv ℝ (fun y => v_h y t + w y t • eVec 2) x (v_h x t + w x t • eVec 2) =
        fderiv ℝ (v_h · t) x (v_h x t) + (fderiv ℝ (w · t) x (v_h x t)) • eVec 2 := by
      rw [fderiv_fun_add (hvh_diff x) hwe2_diff, add_apply, map_add, map_add,
        map_smul, map_smul, fderiv_smul_e2 (hw_diff x) (v_h x t), fderiv_smul_e2 (hw_diff x) (eVec 2),
        fderiv_e2_eq_zero_of_z_indep hvh_diff (fun y s => hvh_z y t ht s) x,
        fderiv_e2_eq_zero_of_z_indep hw_diff (fun y s => hw_z y t ht s) x]
      simp
    have hlap : Δ (fun y => v_h y t + w y t • eVec 2) x =
        Δ (v_h · t) x + (Δ (w · t) x) • eVec 2 := by
      have hv2 : ContDiff ℝ 2 (v_h · t) := hv_x.of_le (WithTop.coe_le_coe.mpr le_top)
      have hw2 : ContDiff ℝ 2 (w · t) := hw_x.of_le (WithTop.coe_le_coe.mpr le_top)
      have hwe2 : ContDiff ℝ 2 (fun y => w y t • eVec 2) := hw2.smul contDiff_const
      rw [laplacian_add_smooth hv2 hwe2 x, laplacian_smul_e2 hw2 x]
    have hns_h := hvh.navier_stokes x t ht
    have hns_w := hw_pde x t ht
    simp only [one_smul, Pi.zero_apply, add_zero] at hns_h ⊢
    rw [hdt, hadv, hlap]
    calc derivWithin (v_h x ·) (Ici 0) t + derivWithin (w x ·) (Ici 0) t • eVec 2 +
            (fderiv ℝ (v_h · t) x (v_h x t) + fderiv ℝ (w · t) x (v_h x t) • eVec 2)
        = (derivWithin (v_h x ·) (Ici 0) t + fderiv ℝ (v_h · t) x (v_h x t)) +
            (derivWithin (w x ·) (Ici 0) t + fderiv ℝ (w · t) x (v_h x t)) • eVec 2 := by
          rw [add_smul]; abel
      _ = (Δ (v_h · t) x - gradient (p · t) x) + Δ (w · t) x • eVec 2 := by
          rw [hns_h, hns_w]
      _ = Δ (v_h · t) x + Δ (w · t) x • eVec 2 - gradient (p · t) x := by abel
  div_free x t ht := by
    have hv_x : ContDiff ℝ ∞ (v_h · t) := slice_x_Ici hvh.velocity_smooth ht
    have hw_x : ContDiff ℝ ∞ (w · t) := slice_x_Ici hw_sm ht
    have hv_diff : DifferentiableAt ℝ (v_h · t) x := hv_x.differentiable (by simp) x
    have hw_diff : Differentiable ℝ (w · t) := hw_x.differentiable (by simp)
    rw [divergence_add hv_diff ((hw_diff x).smul_const (eVec 2)),
      hvh.div_free x t ht, divergence_smul_e2_eq_zero hw_diff (fun y s => hw_z y t ht s) x, add_zero]
  initial_condition x := by
    simp [hvh.initial_condition x, hw_init x]
  velocity_smooth := hvh.velocity_smooth.add (hw_sm.smul contDiffOn_const)
  pressure_smooth := hvh.pressure_smooth
  isOnePeriodic_velocity t ht x i := by
    have h1 := hvh.isOnePeriodic_velocity t ht x i
    have h2 := hw_per t ht x i
    dsimp only at h1 h2 ⊢
    rw [h1, h2]
  isOnePeriodic_pressure := hvh.isOnePeriodic_pressure

end Helpers

theorem main : H1 → H2 →
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H1_R1.H1 := by
  intro h1 h2 u₀ hu₀ hz
  -- Step 1: Subtract spatial mean c = ∫_{[0,1]³} u₀
  let c : ℝ³ := ∫ x in unitCube, u₀ x
  let u0m : ℝ³ → ℝ³ := fun x => u₀ x - c
  have hu0m_div : ∀ x, ∇⬝ u0m x = 0 := fun x => by
    have hd : DifferentiableAt ℝ u₀ x := (hu₀.smooth.differentiable (by simp)).differentiableAt
    have heq : u0m = fun y => u₀ y + (-c) := funext fun y => sub_eq_add_neg _ _
    rw [heq, divergence_add hd (differentiableAt_const _), hu₀.div_free x, divergence_const, add_zero]
  have hu0m_sm : ContDiff ℝ ∞ u0m := hu₀.smooth.sub contDiff_const
  have hu0m_per : IsOnePeriodic u0m := fun x i => by dsimp only [u0m]; rw [hu₀.isOnePeriodic x i]
  have hu0m_z : ∀ x : ℝ³, ∀ s : ℝ, u0m (x + s • eVec 2) = u0m x := fun x s =>
    congrArg (· - c) (hz x s)
  have hu0m_int : IntegrableOn u0m unitCube :=
    hu0m_sm.continuous.continuousOn.integrableOn_compact isCompact_unitCube
  have hu0m_mean : (∫ x in unitCube, u0m x) = 0 := by
    have hint : IntegrableOn u₀ unitCube :=
      hu₀.smooth.continuous.continuousOn.integrableOn_compact isCompact_unitCube
    have hconst : IntegrableOn (fun _ : ℝ³ => c) unitCube :=
      integrableOn_const (by rw [volume_unitCube]; exact ENNReal.one_ne_top)
    rw [integral_sub hint hconst, setIntegral_const, volume_real_unitCube, one_smul, sub_self]
  -- Step 2: Orthogonal 2.5D split u0m = u0h + w0m • e₂
  let u0h : ℝ³ → ℝ³ := fun x => projH (u0m x)
  let w0m : ℝ³ → ℝ := fun x => u0m x 2
  have hw0m_sm : ContDiff ℝ ∞ w0m := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp hu0m_sm
  have hw0m_per : IsOnePeriodic w0m := fun x i => by dsimp only [w0m]; rw [hu0m_per x i]
  have hw0m_z : ∀ x : ℝ³, ∀ s : ℝ, w0m (x + s • eVec 2) = w0m x := fun x s => by
    dsimp only [w0m]; rw [hu0m_z x s]
  have hw0m_mean : (∫ x in unitCube, w0m x) = 0 := by
    have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).integral_comp_comm hu0m_int
    change (∫ x in unitCube, (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) (u0m x)) = 0
    rw [hcomm, hu0m_mean, map_zero]
  have hu0h_split : ∀ x : ℝ³, u0h x + w0m x • eVec 2 = u0m x := fun x => by
    dsimp only [u0h, w0m, projH_apply]; abel
  have hu0h_init : InitialVelocityConditionPeriodic u0h :=
    { div_free := fun x => by
        have hd1 : DifferentiableAt ℝ u0m x := hu0m_sm.differentiable (by simp) x
        have hw_diff : Differentiable ℝ w0m := hw0m_sm.differentiable (by simp)
        have hd2 : DifferentiableAt ℝ (fun y => (-1 : ℝ) • (w0m y • eVec 2)) x :=
          ((hw_diff x).smul_const (eVec 2)).const_smul (-1 : ℝ)
        have heq : u0h = fun y => u0m y + (-1 : ℝ) • (w0m y • eVec 2) := funext fun y => by
          dsimp only [u0h, w0m, projH_apply]; simp [sub_eq_add_neg]
        rw [heq, divergence_add hd1 hd2, divergence_smul (-1 : ℝ) ((hw_diff x).smul_const (eVec 2)),
          hu0m_div x, divergence_smul_e2_eq_zero hw_diff hw0m_z x]
        ring
      smooth := projH.contDiff.comp hu0m_sm
      isOnePeriodic := fun x i => by dsimp only [u0h]; rw [hu0m_per x i] }
  have hu0h_z : ∀ x : ℝ³, ∀ s : ℝ, u0h (x + s • eVec 2) = u0h x := fun x s => by
    dsimp only [u0h]; rw [hu0m_z x s]
  have hu0h_hor : ∀ x : ℝ³, u0h x 2 = 0 := fun x => projH_apply_two (u0m x)
  have hu0h_mean : (∫ x in unitCube, u0h x) = 0 := by
    have hcomm := projH.integral_comp_comm hu0m_int
    change (∫ x in unitCube, projH (u0m x)) = 0
    rw [hcomm, hu0m_mean, map_zero]
  -- Step 3: Solve pure 2D horizontal NS (using Div-Curl Rigidity if vorticity vanishes, else H1)
  have h2d : ∃ v_h p, NavierStokesExistenceAndSmoothnessPeriodic 1 u0h 0 v_h p ∧
      (∀ x : ℝ³, ∀ t ≥ (0 : ℝ), ∀ s : ℝ, v_h (x + s • eVec 2) t = v_h x t) ∧
      (∀ x : ℝ³, ∀ t ≥ (0 : ℝ), v_h x t 2 = 0) := by
    by_cases hrot : ∃ x : ℝ³, fderiv ℝ (fun y => u0h y 1) x (eVec 0) -
        fderiv ℝ (fun y => u0h y 0) x (eVec 1) ≠ 0
    · exact h1 u0h hu0h_init hu0h_z hu0h_hor hu0h_mean hrot
    · push Not at hrot
      have hu0h_zero : u0h = fun _ => 0 :=
        funext (zero_of_mean_zero_div_free_curl_free_2d hu0h_init hu0h_z hu0h_hor hu0h_mean hrot)
      refine ⟨fun _ _ => 0, fun _ _ => 0, ?_, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
      rw [hu0h_zero]
      exact zero_global_solution
  rcases h2d with ⟨v_h, p, hvh_sol, hvh_z, hvh_hor⟩
  -- Step 4: Solve linear 2D passive scalar for w0m (trivial w = 0 if w0m = 0, else H2)
  have hscalar : ∃ w : ℝ³ → ℝ → ℝ,
      (∀ x : ℝ³, ∀ t ≥ (0 : ℝ),
        derivWithin (w x ·) (Ici 0) t + fderiv ℝ (w · t) x (v_h x t) = Δ (w · t) x) ∧
      (∀ x : ℝ³, w x 0 = w0m x) ∧
      ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ici 0) ∧
      (∀ t ≥ (0 : ℝ), IsOnePeriodic (w · t)) ∧
      (∀ x : ℝ³, ∀ t ≥ (0 : ℝ), ∀ s : ℝ, w (x + s • eVec 2) t = w x t) := by
    by_cases hwnz : ∃ x : ℝ³, w0m x ≠ 0
    · exact h2 v_h hvh_sol.velocity_smooth hvh_sol.isOnePeriodic_velocity hvh_sol.div_free
        hvh_z hvh_hor w0m hw0m_sm hw0m_per hw0m_z hw0m_mean hwnz
    · push Not at hwnz
      refine ⟨fun _ _ => 0, ?_, fun x => (hwnz x).symm, contDiffOn_const,
        fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
      intro x t _
      simp
  rcases hscalar with ⟨w, hw_pde, hw_init, hw_sm, hw_per, hw_z⟩
  -- Step 5: Reconstruct 2.5D mean-zero solution and apply Galilean boost by c
  have h25d := reconstruct_25d_solution hvh_sol hvh_z hw_pde hw_init hw_sm hw_per hw_z
  have h25d' : NavierStokesExistenceAndSmoothnessPeriodic 1 (fun x => u₀ x - c) 0
      (fun x t => v_h x t + w x t • eVec 2) p := by
    have heq : (fun x => u0h x + w0m x • eVec 2) = fun x => u₀ x - c := funext hu0h_split
    rwa [heq] at h25d
  exact ⟨fun x t => (v_h (x - t • c) t + w (x - t • c) t • eVec 2) + c,
    fun x t => p (x - t • c) t, galilean_boost_global c h25d'⟩

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H1_R1_H1_R1
