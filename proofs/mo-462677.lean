import OMAStatements.S_mo_462677
import Mathlib

/-!
# Proof of GNS / Kolmogorov factorization for operator-valued positive-definite kernels (`mo-462677`)

For `φ : G → H →L[ℂ] H`, `PositiveDefinite φ` holds iff the sesquilinear form
`gnsInner φ x y = ∑ s u, ∑ t v, ⟪φ (star s * t) v, u⟫_ℂ` on `G →₀ H` induces a
pre-inner product space whose Hausdorff completion `K` yields bounded operators
`V s : H →L[ℂ] K` with `V s u = ↑(Finsupp.single s u)` and
`φ (star s * t) = (V s).adjoint ∘L V t`.
-/

open scoped ComplexOrder InnerProductSpace

namespace OMA.P_mo_462677

open OMA.S_mo_462677

private noncomputable def gnsInner {G H : Type} [Group G] [StarMul G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (φ : G → H →L[ℂ] H)
    (x y : G →₀ H) : ℂ :=
  y.sum fun s u => x.sum fun t v => ⟪φ (star s * t) v, u⟫_ℂ

private lemma gnsInner_add_left {G H : Type} [Group G] [StarMul G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (φ : G → H →L[ℂ] H)
    (x y z : G →₀ H) :
    gnsInner φ (x + y) z = gnsInner φ x z + gnsInner φ y z := by
  dsimp [gnsInner]
  have hterm : ∀ s u, (x + y).sum (fun t v => ⟪φ (star s * t) v, u⟫_ℂ) =
      x.sum (fun t v => ⟪φ (star s * t) v, u⟫_ℂ) +
      y.sum (fun t v => ⟪φ (star s * t) v, u⟫_ℂ) := fun s u =>
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp)
  simp_rw [hterm]
  exact Finsupp.sum_add

private lemma gnsInner_smul_left {G H : Type} [Group G] [StarMul G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (φ : G → H →L[ℂ] H)
    (x y : G →₀ H) (r : ℂ) :
    gnsInner φ (r • x) y = starRingEnd ℂ r * gnsInner φ x y := by
  dsimp [gnsInner]
  have hterm : ∀ s u, (r • x).sum (fun t v => ⟪φ (star s * t) v, u⟫_ℂ) =
      starRingEnd ℂ r * x.sum (fun t v => ⟪φ (star s * t) v, u⟫_ℂ) := by
    intro s u
    rw [Finsupp.sum_smul_index' (fun _ => by simp)]
    simp only [Finsupp.sum, map_smul, inner_smul_left, Finset.mul_sum]
  simp_rw [hterm]
  simp only [Finsupp.sum, Finset.mul_sum]

private lemma gnsInner_add_right {G H : Type} [Group G] [StarMul G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (φ : G → H →L[ℂ] H)
    (x y z : G →₀ H) :
    gnsInner φ x (y + z) = gnsInner φ x y + gnsInner φ x z := by
  dsimp [gnsInner]
  exact Finsupp.sum_add_index'
    (fun _ => by simp)
    (fun _ _ _ => by simp [Finsupp.sum_add])

private lemma gnsInner_smul_right {G H : Type} [Group G] [StarMul G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (φ : G → H →L[ℂ] H)
    (x y : G →₀ H) (r : ℂ) :
    gnsInner φ x (r • y) = r * gnsInner φ x y := by
  dsimp [gnsInner]
  rw [Finsupp.sum_smul_index' (fun _ => by simp)]
  simp only [Finsupp.sum, inner_smul_right, Finset.mul_sum]

private lemma gnsInner_single {G H : Type} [Group G] [StarMul G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (φ : G → H →L[ℂ] H)
    (t s : G) (v u : H) :
    gnsInner φ (Finsupp.single t v) (Finsupp.single s u) = ⟪φ (star s * t) v, u⟫_ℂ := by
  dsimp [gnsInner]
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

private lemma gnsInner_conj_symm {G H : Type} [Group G] [StarMul G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (φ : G → H →L[ℂ] H)
    (hφ : PositiveDefinite φ) (x y : G →₀ H) :
    starRingEnd ℂ (gnsInner φ y x) = gnsInner φ x y := by
  have him_zero : ∀ z : G →₀ H, (gnsInner φ z z).im = 0 := fun z =>
    (Complex.le_def.mp (hφ z)).2.symm
  have h1 : gnsInner φ (x + y) (x + y) =
      gnsInner φ x x + gnsInner φ x y + gnsInner φ y x + gnsInner φ y y := by
    rw [gnsInner_add_left, gnsInner_add_right, gnsInner_add_right]
    ring
  have him1 : (gnsInner φ x y).im + (gnsInner φ y x).im = 0 := by
    have h := congrArg Complex.im h1
    rw [him_zero (x + y)] at h
    simp only [Complex.add_im, him_zero x, him_zero y] at h
    linarith
  have h2 : gnsInner φ (Complex.I • x + y) (Complex.I • x + y) =
      gnsInner φ x x + (-Complex.I) * gnsInner φ x y + Complex.I * gnsInner φ y x +
      gnsInner φ y y := by
    rw [gnsInner_add_left, gnsInner_add_right, gnsInner_add_right]
    rw [gnsInner_smul_left, gnsInner_smul_left, gnsInner_smul_right, gnsInner_smul_right]
    have hstarI : starRingEnd ℂ Complex.I = -Complex.I := by simp
    rw [hstarI]
    ring_nf
    simp [Complex.I_sq]
  have hre1 : (gnsInner φ y x).re = (gnsInner φ x y).re := by
    have h := congrArg Complex.im h2
    rw [him_zero (Complex.I • x + y)] at h
    simp only [Complex.add_im, Complex.neg_im, Complex.neg_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, him_zero x, him_zero y, zero_mul, one_mul, neg_zero, add_zero, zero_add] at h
    linarith
  apply Complex.ext
  · simp [Complex.conj_re, hre1]
  · simp [Complex.conj_im]
    linarith

private lemma solve_main : ∀ (G H : Type) [Group G] [StarMul G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (φ : G → H →L[ℂ] H),
    PositiveDefinite φ ↔
      ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
        (_ : CompleteSpace K) (V : G → H →L[ℂ] K),
        ∀ s t, φ (star s * t) = (V s).adjoint ∘L V t := by
  intro G H _ _ _ _ _ φ
  constructor
  · intro hφ
    let core : PreInnerProductSpace.Core ℂ (G →₀ H) :=
      { toInner := ⟨gnsInner φ⟩
        conj_inner_symm := gnsInner_conj_symm φ hφ
        re_inner_nonneg := fun x => (Complex.le_def.mp (hφ x)).1
        add_left := gnsInner_add_left φ
        smul_left := gnsInner_smul_left φ }
    let _ : SeminormedAddCommGroup (G →₀ H) :=
      @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ (G →₀ H) _ _ _ core
    let _ : InnerProductSpace ℂ (G →₀ H) := InnerProductSpace.ofCore core
    let K := UniformSpace.Completion (G →₀ H)
    let hV_lin : G → H →ₗ[ℂ] K := fun s =>
      { toFun := fun u => ((Finsupp.single s u : G →₀ H) : K)
        map_add' := fun u v => by
          rw [Finsupp.single_add, UniformSpace.Completion.coe_add]
        map_smul' := fun c u => by
          rw [← Finsupp.smul_single, UniformSpace.Completion.coe_smul]
          rfl }
    have hV_bound : ∀ (s : G) (u : H),
        ‖hV_lin s u‖ ≤ Real.sqrt ‖φ (star s * s)‖ * ‖u‖ := by
      intro s u
      have hsq : ‖hV_lin s u‖ ^ 2 ≤ ‖φ (star s * s)‖ * ‖u‖ ^ 2 := by
        dsimp [hV_lin]
        rw [norm_sq_eq_re_inner (𝕜 := ℂ), UniformSpace.Completion.inner_coe]
        change (gnsInner φ (Finsupp.single s u) (Finsupp.single s u)).re ≤
          ‖φ (star s * s)‖ * ‖u‖ ^ 2
        rw [gnsInner_single]
        calc
          (⟪φ (star s * s) u, u⟫_ℂ).re ≤ ‖⟪φ (star s * s) u, u⟫_ℂ‖ := Complex.re_le_norm _
          _ ≤ ‖φ (star s * s) u‖ * ‖u‖ := norm_inner_le_norm _ _
          _ ≤ (‖φ (star s * s)‖ * ‖u‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ = ‖φ (star s * s)‖ * ‖u‖ ^ 2 := by ring
      have h1 : ‖hV_lin s u‖ ≤ Real.sqrt (‖hV_lin s u‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm.le
      have h2 : Real.sqrt (‖hV_lin s u‖ ^ 2) ≤ Real.sqrt (‖φ (star s * s)‖ * ‖u‖ ^ 2) :=
        Real.sqrt_le_sqrt hsq
      have h3 : Real.sqrt (‖φ (star s * s)‖ * ‖u‖ ^ 2) =
          Real.sqrt ‖φ (star s * s)‖ * ‖u‖ := by
        rw [Real.sqrt_mul (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
      exact h1.trans (h2.trans_eq h3)
    let V : G → H →L[ℂ] K := fun s =>
      (hV_lin s).mkContinuous (Real.sqrt ‖φ (star s * s)‖) (hV_bound s)
    refine ⟨K, inferInstance, inferInstance, inferInstance, V, ?_⟩
    intro s t
    ext v
    apply ext_inner_right ℂ
    intro u
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
    have hV_apply : ∀ a w, V a w = ((Finsupp.single a w : G →₀ H) : K) := fun a w => rfl
    rw [hV_apply, hV_apply, UniformSpace.Completion.inner_coe]
    change ⟪φ (star s * t) v, u⟫_ℂ = gnsInner φ (Finsupp.single t v) (Finsupp.single s u)
    rw [gnsInner_single]
  · rintro ⟨K, _, _, _, V, hV⟩ f
    have hrew : ∀ s u t v, ⟪φ (star s * t) v, u⟫_ℂ = ⟪V t v, V s u⟫_ℂ := by
      intro s u t v
      rw [hV s t, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
    simp_rw [hrew]
    have hinner1 : ∀ s u,
        (f.sum fun t v => ⟪V t v, V s u⟫_ℂ) = ⟪f.sum (fun t v => V t v), V s u⟫_ℂ := by
      intro s u
      simp only [Finsupp.sum, sum_inner]
    simp_rw [hinner1]
    rw [Finsupp.sum, ← inner_sum]
    change 0 ≤ ⟪f.sum fun t v => V t v, f.sum fun t v => V t v⟫_ℂ
    set w := f.sum fun t v => V t v
    have him : (⟪w, w⟫_ℂ).im = 0 := by
      have hconj := congrArg Complex.im (inner_conj_symm w w : starRingEnd ℂ ⟪w, w⟫_ℂ = ⟪w, w⟫_ℂ)
      simp only [Complex.conj_im] at hconj
      linarith
    exact Complex.le_def.mpr ⟨by simpa using (inner_self_nonneg (𝕜 := ℂ) (x := w)), him.symm⟩

end OMA.P_mo_462677

theorem OMA.solution : type_of% @OMA.S_mo_462677.main :=
  OMA.P_mo_462677.solve_main
