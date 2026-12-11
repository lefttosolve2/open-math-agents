import OMAStatements.S_mo_384664

open OMA.S_mo_384664
open scoped Manifold ContDiff RealInnerProductSpace
open VectorField Function

namespace OMA.P_mo_384664

abbrev Diff := Sphere ≃ₘ⟮𝓡 2, 𝓡 2⟯ Sphere
lemma symm2 (φ : Diff) : φ.symm.symm = φ := Diffeomorph.ext (fun _ => rfl)

noncomputable abbrev D (φ : Diff) (p : Sphere) := mfderiv (𝓡 2) (𝓡 2) φ p
noncomputable def pb (φ : Diff) (X : Field) : Field := mpullback (𝓡 2) (𝓡 2) φ X

lemma invD (φ : Diff) (p : Sphere) : (D φ p).IsInvertible :=
  ⟨φ.mfderivToContinuousLinearEquiv (by simp) p, rfl⟩

lemma dpb (φ : Diff) (X : Field) (p : Sphere) :
    D φ p (pb φ X p) = X (φ p) :=
  ((invD φ p).inverse_apply_eq.mp rfl).symm

lemma dcomp (φ : Diff) (p : Sphere) :
    (D φ.symm (φ p)).comp (D φ p) = ContinuousLinearMap.id ℝ (Tangent p) := by
  have H : (φ.symm : Sphere → Sphere) ∘ (φ : Sphere → Sphere) = id := by
    funext x
    simp
  rw [D, D, ← mfderiv_comp p (φ.symm.mdifferentiable (by simp) _) (φ.mdifferentiable (by simp) _), H, mfderiv_id]

lemma dcomp_apply (φ : Diff) (p : Sphere) (v : Tangent p) :
    D φ.symm (φ p) (D φ p v) = v :=
  congrArg (fun A : Tangent p →L[ℝ] Tangent p => A v) (dcomp φ p)

lemma pb_inv (φ : Diff) (X : Field) : pb φ.symm (pb φ X) = X := by
  funext q
  obtain ⟨p, rfl⟩ := φ.surjective q
  have H := dcomp_apply φ.symm (φ p) (X (φ p))
  rw [symm2] at H
  have H₁ : D φ p (D φ.symm (φ p) (X (φ p))) = X (φ p) := by
    have J := congrArg (fun q : Sphere => D φ q (D φ.symm (φ p) (X (φ p)))) (φ.symm_apply_apply p)
    exact J.symm.trans H
  have H₂ : pb φ X p = D φ.symm (φ p) (X (φ p)) :=
    (invD φ p).inverse_apply_eq.mpr H₁.symm
  have H₃ : pb φ X (φ.symm (φ p)) = pb φ X p :=
    congrArg (fun q : Sphere => (show Model from pb φ X q)) (φ.symm_apply_apply p)
  exact (invD φ.symm (φ p)).inverse_apply_eq.mpr (H₃.trans H₂)

lemma smooth_pb (φ : Diff) {X : Field} (h : SmoothField X) : SmoothField (pb φ X) :=
  h.mpullback_vectorField φ.contMDiff (invD φ) (by simp)

lemma lie_pb (φ : Diff) {X Y : Field} (hx : SmoothField X) (hy : SmoothField Y) (p : Sphere) :
    pb φ (mlieBracket (𝓡 2) X Y) p = mlieBracket (𝓡 2) (pb φ X) (pb φ Y) p :=
  mpullback_mlieBracket (hx.mdifferentiable (by simp) _) (hy.mdifferentiable (by simp) _)
    φ.contMDiffAt (by simp <;> exact WithTop.coe_le_coe.mpr le_top)

noncomputable def pull (φ : Diff) (g : MetricForm) : MetricForm :=
  fun p u v => g (φ p) (D φ p u) (D φ p v)

lemma eval_pb (φ : Diff) (g : MetricForm) (Y Z : Field) (p : Sphere) :
    pull φ g p (pb φ Y p) (pb φ Z p) = g (φ p) (Y (φ p)) (Z (φ p)) := by
  simp only [pull, dpb]

lemma pull_inv (φ : Diff) (g : MetricForm) : pull φ.symm (pull φ g) = g := by
  funext p u v
  have hu := dcomp_apply φ.symm p u
  have hv := dcomp_apply φ.symm p v
  rw [symm2] at hu hv
  change g (φ (φ.symm p)) (D φ (φ.symm p) (D φ.symm p u)) (D φ (φ.symm p) (D φ.symm p v)) = g p u v
  rw [hu, hv]
  exact congrArg (fun q : Sphere => g q u v) (φ.apply_symm_apply p)


def SmoothEval (g : MetricForm) : Prop :=
  ∀ Y Z : Field, SmoothField Y → SmoothField Z →
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun p => g p (Y p) (Z p))

lemma eval_pull (φ : Diff) {g : MetricForm} (hg : SmoothEval g) : SmoothEval (pull φ g) := by
  intro Y Z hY hZ
  have H : (fun p => pull φ g p (Y p) (Z p)) =
      (fun q => g q (pb φ.symm Y q) (pb φ.symm Z q)) ∘ φ := by
    funext p
    change pull φ g p (Y p) (Z p) = g (φ p) (pb φ.symm Y (φ p)) (pb φ.symm Z (φ p))
    rw [← eval_pb φ g (pb φ.symm Y) (pb φ.symm Z) p,
      show pb φ (pb φ.symm Y) = Y by simpa only [symm2] using pb_inv φ.symm Y,
      show pb φ (pb φ.symm Z) = Z by simpa only [symm2] using pb_inv φ.symm Z]
  rw [H]
  exact (hg _ _ (smooth_pb _ hY) (smooth_pb _ hZ)).comp φ.contMDiff

noncomputable def drv (a : Sphere → ℝ) (p : Sphere) (v : Tangent p) : ℝ :=
  mfderiv (𝓡 2) 𝓘(ℝ, ℝ) a p v

lemma ck_pull (φ : Diff) {g : MetricForm} (hg : SmoothEval g) {X : Field}
    (hx : IsConformalKilling g X) : IsConformalKilling (pull φ g) (pb φ X) := by
  obtain ⟨hX, h, hsm, hh⟩ := hx
  refine ⟨smooth_pb φ hX, h ∘ φ, hsm.comp φ.contMDiff, ?_⟩
  intro Y Z hY hZ p
  let U := pb φ.symm Y
  let V := pb φ.symm Z
  have hU := smooth_pb φ.symm hY
  have hV := smooth_pb φ.symm hZ
  have eU : pb φ U = Y := by simpa only [U, symm2] using pb_inv φ.symm Y
  have eV : pb φ V = Z := by simpa only [V, symm2] using pb_inv φ.symm Z
  rw [← eU, ← eV]
  have H : (fun q => pull φ g q (pb φ U q) (pb φ V q)) =
      (fun q => g q (U q) (V q)) ∘ φ := funext (eval_pb φ g U V)
  have Hd : drv ((fun q => g q (U q) (V q)) ∘ φ) p (pb φ X p) =
      drv (fun q => g q (U q) (V q)) (φ p) (X (φ p)) := by
    calc
      _ = drv (fun q => g q (U q) (V q)) (φ p) (D φ p (pb φ X p)) :=
        mfderiv_comp_apply p ((hg U V hU hV).mdifferentiable (by simp) _) (φ.mdifferentiable (by simp) _) _
      _ = _ := by rw [dpb]
  change drv (fun q => pull φ g q (pb φ U q) (pb φ V q)) p (pb φ X p) -
    pull φ g p (mlieBracket (𝓡 2) (pb φ X) (pb φ U) p) (pb φ V p) -
    pull φ g p (pb φ U p) (mlieBracket (𝓡 2) (pb φ X) (pb φ V) p) =
    (h ∘ φ) p * pull φ g p (pb φ U p) (pb φ V p)
  rw [H, Hd, ← lie_pb φ hX hU, ← lie_pb φ hX hV, eval_pb, eval_pb, eval_pb]
  exact hh U V hU hV (φ p)

lemma smooth_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : Sphere → F} (ha : ContMDiff (𝓡 2) 𝓘(ℝ, F) ∞ a) {X : Field} (hX : SmoothField X) :
    ContMDiff (𝓡 2) 𝓘(ℝ, F) ∞ (fun p => (show F from mfderiv (𝓡 2) 𝓘(ℝ, F) a p (X p))) := by
  exact (contMDiff_snd_tangentBundle_modelSpace F 𝓘(ℝ, F)).comp
    ((ha.contMDiff_tangentMap (m := ∞) (by simp)).comp hX)

lemma round_smooth : SmoothEval roundForm := by
  intro Y Z hy hz
  haveI : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hi : ContMDiff (𝓡 2) 𝓘(ℝ, Ambient) ∞ ((↑) : Sphere → Ambient) := contMDiff_coe_sphere
  let U : Sphere → Ambient := fun p => mfderiv (𝓡 2) 𝓘(ℝ, Ambient) ((↑) : Sphere → Ambient) p (Y p)
  let V : Sphere → Ambient := fun p => mfderiv (𝓡 2) 𝓘(ℝ, Ambient) ((↑) : Sphere → Ambient) p (Z p)
  have hUV : ContMDiff (𝓡 2) 𝓘(ℝ, Ambient × Ambient) ∞ (fun p => (U p, V p)) :=
    (contMDiff_prod_module_iff _).mpr ⟨smooth_deriv hi hy, smooth_deriv hi hz⟩
  change ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun p => ⟪U p, V p⟫)
  exact (contDiff_inner (𝕜 := ℝ) (E := Ambient)).contMDiff.comp hUV

def scale (a : Sphere → ℝ) (g : MetricForm) : MetricForm := fun p u v => a p * g p u v

lemma mvf_eq (a : Sphere → ℝ) (p : Sphere) (v : Tangent p) :
    mvfderiv (𝓡 2) a p v = (show ℝ from mfderiv (𝓡 2) 𝓘(ℝ, ℝ) a p v) := rfl

lemma scale_alg₁ {a b c d e k h : ℝ} (ha : a ≠ 0)
    (H : a*b + c*d - a*e - a*k = h*(a*c)) : b-e-k = (h-d/a)*c := by
  have hc : a*(d/a) = d := by rw [mul_comm, div_mul_cancel₀ _ ha]
  apply mul_left_cancel₀ ha
  linear_combination H + c*hc

lemma scale_alg₂ {a b c d e k h : ℝ} (ha : a ≠ 0)
    (H : b-e-k = h*c) : a*b + c*d - a*e - a*k = (h+d/a)*(a*c) := by
  have hc : a*(d/a) = d := by rw [mul_comm, div_mul_cancel₀ _ ha]
  linear_combination a*H - c*hc

lemma scale_ck {a : Sphere → ℝ} (ha : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ a) (hne : ∀ p, a p ≠ 0)
    {g : MetricForm} (hg : SmoothEval g) {X : Field} :
    IsConformalKilling (scale a g) X ↔ IsConformalKilling g X := by
  have pr (Y Z : Field) (hY : SmoothField Y) (hZ : SmoothField Z) (p : Sphere) :
      (show ℝ from mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun q => scale a g q (Y q) (Z q)) p (X p)) =
        a p * (show ℝ from mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun q => g q (Y q) (Z q)) p (X p)) +
        g p (Y p) (Z p) * (show ℝ from mfderiv (𝓡 2) 𝓘(ℝ, ℝ) a p (X p)) := by
    have H := mvfderiv_fun_mul (ha.mdifferentiable (by simp) p) ((hg Y Z hY hZ).mdifferentiable (by simp) p)
    have K : mvfderiv (𝓡 2) (fun q => a q * g q (Y q) (Z q)) p (X p) =
        a p * mvfderiv (𝓡 2) (fun q => g q (Y q) (Z q)) p (X p) +
        g p (Y p) (Z p) * mvfderiv (𝓡 2) a p (X p) := by
      simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul] using
        congrArg (fun A : Tangent p →L[ℝ] ℝ => A (X p)) H
    simpa only [mvf_eq, scale] using! K
  let da : Sphere → ℝ := fun p => mfderiv (𝓡 2) 𝓘(ℝ, ℝ) a p (X p)
  constructor
  · rintro ⟨hX, h, hsm, hh⟩
    refine ⟨hX, fun p => h p - da p / a p, hsm.sub ((smooth_deriv ha hX).div₀ ha hne), ?_⟩
    intro Y Z hY hZ p
    have H := hh Y Z hY hZ p
    rw [pr Y Z hY hZ p] at H
    unfold scale at H
    exact scale_alg₁ (hne p) H
  · rintro ⟨hX, h, hsm, hh⟩
    refine ⟨hX, fun p => h p + da p / a p, hsm.add ((smooth_deriv ha hX).div₀ ha hne), ?_⟩
    intro Y Z hY hZ p
    rw [pr Y Z hY hZ p]
    unfold scale
    have H := hh Y Z hY hZ p
    exact scale_alg₂ (hne p) H

noncomputable def pbLinear (φ : Diff) : Field →ₗ[ℝ] Field where
  toFun := pb φ
  map_add' := fun _ _ => mpullback_add
  map_smul' := fun _ _ => mpullback_const_smul

end OMA.P_mo_384664

open OMA.P_mo_384664

theorem OMA.solution : type_of% @OMA.S_mo_384664.main := by
  intro hu ⟨fields, hli, hspan⟩ g
  obtain ⟨φ, f, hf, hp, he⟩ := hu g
  have hg : (fun p u v => g.inner p u v) = scale (fun p => f p ^ 2) (pull φ roundForm) := by
    funext p u v
    exact he p u v
  rw [hg]
  have hck (X : Field) : IsConformalKilling (scale (fun p => f p ^ 2) (pull φ roundForm)) (pb φ X) ↔
      IsConformalKilling roundForm X := by
    rw [scale_ck (hf.pow 2) (fun p => pow_ne_zero 2 (hp p).ne') (eval_pull φ round_smooth)]
    constructor
    · intro h
      have H := ck_pull φ.symm (eval_pull φ round_smooth) h
      rwa [pull_inv, pb_inv] at H
    · exact ck_pull φ round_smooth
  have hi : Injective (pbLinear φ) := fun X Y H => by
    have H' := congrArg (pb φ.symm) H
    change pb φ.symm (pb φ X) = pb φ.symm (pb φ Y) at H'
    rwa [pb_inv, pb_inv] at H'
  refine ⟨(pbLinear φ) ∘ fields, hli.map' _ (LinearMap.ker_eq_bot.mpr hi), ?_⟩
  rw [Set.range_comp, ← Submodule.map_span, Submodule.map_coe, hspan]
  ext X
  constructor
  · rintro ⟨Y, hY, rfl⟩
    exact (hck Y).mpr hY
  · intro hX
    have H : pb φ (pb φ.symm X) = X := by simpa only [symm2] using pb_inv φ.symm X
    refine ⟨pb φ.symm X, ?_, H⟩
    apply (hck _).mp
    rw [H]
    exact hX
