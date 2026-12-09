import OMAStatements.S_mo_296120
import Mathlib

open scoped Manifold ContDiff Bundle

/-!
## Disproof

Although `tch(E, ∇₁, ∇₂)` and `∫_0^∞ α(t) dt` coincide identically in form degrees `1, 3, 5`
(and in all degrees whenever the curvatures commute), they diverge in form degree `7` when the
curvatures `F₁, F₂` do not commute. On `X = ℝ^7` with the trivial rank-`2` complex bundle
`E = X × ℂ^2`, take `E₁ = [[1, 0], [0, 0]]`, `E₂ = [[0, 1], [0, 0]]`, `E₃ = [[0, 0], [1, 0]]` and
connections `∇₁ = d + (x₁ dx₂ + x₃ dx₄) E₁`, `∇₂ = d + dx₀ E₃ + x₅ dx₆ E₂`. Evaluating on the
standard basis frame `e = (e₀, …, e₆)` at `0 ∈ ℝ^7` gives `tch₇(E, ∇₁, ∇₂)₀(e) = -1/36`, whereas
`α₇(t)₀(e) = -(1/24) e^{-t}` for all `t > 0` and hence `(∫_0^∞ α₇(t) dt)₀(e) = -1/24 ≠ -1/36`.
-/

namespace OMA.Disproof_mo_296120

open OMA.S_mo_296120 MeasureTheory

private abbrev X7 : Type := Model 7
private abbrev F2 : Type := Fin 2 → ℂ
private abbrev E7 : X7 → Type := Bundle.Trivial X7 F2
private abbrev Sec7 : Type := ContMDiffSection 𝓘(ℝ, X7) F2 ∞ E7
private abbrev VF7 : Type := VectorField 7 X7

private def matE1 : F2 →ₗ[ℂ] F2 where
  toFun u := ![u 0, 0]
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' c u := by ext i; fin_cases i <;> simp

private def matE2 : F2 →ₗ[ℂ] F2 where
  toFun u := ![u 1, 0]
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' c u := by ext i; fin_cases i <;> simp

private def matE3 : F2 →ₗ[ℂ] F2 where
  toFun u := ![0, u 0]
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' c u := by ext i; fin_cases i <;> simp

private lemma matE1_comp_E1 : matE1.comp matE1 = matE1 := by
  ext u i; fin_cases i <;> rfl

private lemma matE2_comp_E2 : matE2.comp matE2 = 0 := by
  ext u i; fin_cases i <;> rfl

private lemma matE3_comp_E3 : matE3.comp matE3 = 0 := by
  ext u i; fin_cases i <;> rfl

private lemma matE1_comp_E2 : matE1.comp matE2 = matE2 := by
  ext u i; fin_cases i <;> rfl

private lemma matE2_comp_E1 : matE2.comp matE1 = 0 := by
  ext u i; fin_cases i <;> rfl

private lemma matE1_comp_E3 : matE1.comp matE3 = 0 := by
  ext u i; fin_cases i <;> rfl

private lemma matE3_comp_E1 : matE3.comp matE1 = matE3 := by
  ext u i; fin_cases i <;> rfl

private lemma matE2_comp_E3 : matE2.comp matE3 = matE1 := by
  ext u i; fin_cases i <;> rfl

private lemma trace_eq_diag (T : F2 →ₗ[ℂ] F2) :
    LinearMap.trace ℂ F2 T = T (Pi.single 0 1) 0 + T (Pi.single 1 1) 1 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 2)) T]
  simp [Matrix.trace, Fin.sum_univ_two]

private lemma trace_matE1 : LinearMap.trace ℂ F2 matE1 = 1 := by
  rw [trace_eq_diag]; simp [matE1]

private lemma trace_matE2 : LinearMap.trace ℂ F2 matE2 = 0 := by
  rw [trace_eq_diag]; simp [matE2]

private lemma trace_matE3 : LinearMap.trace ℂ F2 matE3 = 0 := by
  rw [trace_eq_diag]; simp [matE3]

private lemma trace_matE3_comp_E2 : LinearMap.trace ℂ F2 (matE3.comp matE2) = 1 := by
  rw [trace_eq_diag]; simp [matE3, matE2]

private lemma contDiff_coord (i : Fin 7) : ContDiff ℝ ∞ (fun x : X7 => x i) :=
  (EuclideanSpace.proj i : X7 →L[ℝ] ℝ).contDiff

private lemma contDiff_sec (s : Sec7) : ContDiff ℝ ∞ (fun x : X7 => (s x : F2)) :=
  contMDiff_iff_contDiff.mp <| fun x => by
    have h := Bundle.contMDiffAt_totalSpace.mp (s.contMDiff x)
    simpa [trivializationAt] using h.2

private def mkSec (g : X7 → F2) (hg : ContDiff ℝ ∞ g) : Sec7 where
  toFun := g
  contMDiff_toFun x :=
    Bundle.contMDiffAt_totalSpace.mpr
      ⟨contMDiffAt_id, by simpa [trivializationAt] using
        (contMDiff_iff_contDiff.mpr hg).contMDiffAt⟩

private lemma contDiff_vf (V : VF7) : ContDiff ℝ ∞ (fun x : X7 => (V.1 x : X7)) :=
  contMDiff_iff_contDiff.mp <| fun x => by
    have h := (Bundle.contMDiffAt_totalSpace (f := fun y : X7 =>
      (⟨y, V.1 y⟩ : TangentBundle 𝓘(ℝ, X7) X7))).mp (V.2 x)
    simpa [trivializationAt, tangentBundleCore] using h.2

private def mkVF (g : X7 → X7) (hg : ContDiff ℝ ∞ g) : VF7 :=
  ⟨g, fun x => (Bundle.contMDiffAt_totalSpace (f := fun y : X7 =>
      (⟨y, g y⟩ : TangentBundle 𝓘(ℝ, X7) X7))).mpr
    ⟨contMDiffAt_id, by simpa [trivializationAt, tangentBundleCore] using
      (contMDiff_iff_contDiff.mpr hg).contMDiffAt⟩⟩

/-- Connection `1`-form `c₁ (x₁ dx₂ + x₃ dx₄) E₁ + c₂ (x₅ dx₆) E₂ + c₃ dx₀ E₃` on `X7`. -/
private noncomputable def omegaForm (c₁ c₂ c₃ : ℝ) (x v : X7) : F2 →ₗ[ℂ] F2 :=
  (((c₁ * (x 1 * v 2 + x 3 * v 4) : ℝ) : ℂ)) • matE1 +
    (((c₂ * (x 5 * v 6) : ℝ) : ℂ)) • matE2 +
    (((c₃ * v 0 : ℝ) : ℂ)) • matE3

private lemma omegaForm_add (c₁ c₂ c₃ : ℝ) (x v w : X7) :
    omegaForm c₁ c₂ c₃ x (v + w) = omegaForm c₁ c₂ c₃ x v + omegaForm c₁ c₂ c₃ x w := by
  simp only [omegaForm, PiLp.add_apply, Complex.ofReal_mul, Complex.ofReal_add]
  module

private lemma omegaForm_smul (c₁ c₂ c₃ r : ℝ) (x v : X7) :
    omegaForm c₁ c₂ c₃ x (r • v) = (r : ℂ) • omegaForm c₁ c₂ c₃ x v := by
  simp only [omegaForm, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_add]
  module

private lemma omegaForm_zero (c₁ c₂ c₃ : ℝ) (v : X7) :
    omegaForm c₁ c₂ c₃ 0 v = (((c₃ * v 0 : ℝ) : ℂ)) • matE3 := by
  simp [omegaForm]

private lemma contDiff_omegaApp (c₁ c₂ c₃ : ℝ) {g₁ g₂ : X7 → X7} {h : X7 → F2}
    (hg₂ : ContDiff ℝ ∞ g₂) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (fun x => omegaForm c₁ c₂ c₃ x (g₂ x) (h x)) := by
  have _ := g₁
  have hc1 : ContDiff ℝ ∞ (fun x : X7 =>
      (((c₁ * (x 1 * g₂ x 2 + x 3 * g₂ x 4) : ℝ) : ℂ))) :=
    Complex.ofRealCLM.contDiff.comp <| contDiff_const.mul <|
      ((contDiff_coord 1).mul ((EuclideanSpace.proj 2 : X7 →L[ℝ] ℝ).contDiff.comp hg₂)).add
        ((contDiff_coord 3).mul ((EuclideanSpace.proj 4 : X7 →L[ℝ] ℝ).contDiff.comp hg₂))
  have hc2 : ContDiff ℝ ∞ (fun x : X7 => (((c₂ * (x 5 * g₂ x 6) : ℝ) : ℂ))) :=
    Complex.ofRealCLM.contDiff.comp <| contDiff_const.mul <|
      (contDiff_coord 5).mul ((EuclideanSpace.proj 6 : X7 →L[ℝ] ℝ).contDiff.comp hg₂)
  have hc3 : ContDiff ℝ ∞ (fun x : X7 => (((c₃ * g₂ x 0 : ℝ) : ℂ))) :=
    Complex.ofRealCLM.contDiff.comp <|
      contDiff_const.mul ((EuclideanSpace.proj 0 : X7 →L[ℝ] ℝ).contDiff.comp hg₂)
  have hL (M : F2 →ₗ[ℂ] F2) : ContDiff ℝ ∞ (fun x => M (h x)) :=
    (M.restrictScalars ℝ).toContinuousLinearMap.contDiff.comp hh
  simpa [omegaForm, LinearMap.add_apply, LinearMap.smul_apply] using
    ((hc1.smul (hL matE1)).add (hc2.smul (hL matE2))).add (hc3.smul (hL matE3))

/-- Covariant derivative `d + omegaForm c₁ c₂ c₃` on `E7`. -/
private noncomputable def covOp (c₁ c₂ c₃ : ℝ) (s : Sec7) (x : X7) :
    TangentSpace 𝓘(ℝ, X7) x →ₗ[ℝ] E7 x where
  toFun v := fderiv ℝ (fun y : X7 => (s y : F2)) x v + omegaForm c₁ c₂ c₃ x v (s x)
  map_add' v w := by
    let v' : X7 := v
    let w' : X7 := w
    change (fderiv ℝ (fun y : X7 => (s y : F2)) x) (v' + w') +
        omegaForm c₁ c₂ c₃ x (v' + w') (s x) =
      ((fderiv ℝ (fun y : X7 => (s y : F2)) x) v' + omegaForm c₁ c₂ c₃ x v' (s x)) +
      ((fderiv ℝ (fun y : X7 => (s y : F2)) x) w' + omegaForm c₁ c₂ c₃ x w' (s x))
    rw [map_add, omegaForm_add, LinearMap.add_apply]
    abel
  map_smul' r v := by
    let v' : X7 := v
    change (fderiv ℝ (fun y : X7 => (s y : F2)) x) (r • v') +
        omegaForm c₁ c₂ c₃ x (r • v') (s x) =
      r • ((fderiv ℝ (fun y : X7 => (s y : F2)) x) v' + omegaForm c₁ c₂ c₃ x v' (s x))
    rw [map_smul, omegaForm_smul, LinearMap.smul_apply, smul_add]
    exact congrArg _ (algebraMap_smul ℂ r _)

private lemma smooth_covOp (c₁ c₂ c₃ : ℝ) (s : Sec7) (V : VF7) :
    ContDiff ℝ ∞ (fun x : X7 => (covOp c₁ c₂ c₃ s x (V.1 x) : F2)) := by
  have hs := contDiff_sec s
  have hV := contDiff_vf V
  have h1 : ContDiff ℝ ∞ (fun x : X7 => fderiv ℝ (fun y : X7 => (s y : F2)) x (V.1 x)) :=
    (hs.fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast)).clm_apply hV
  have h2 : ContDiff ℝ ∞ (fun x : X7 => omegaForm c₁ c₂ c₃ x (V.1 x) (s x)) :=
    contDiff_omegaApp (g₁ := id) c₁ c₂ c₃ hV hs
  exact h1.add h2

private noncomputable def mkConn (c₁ c₂ c₃ : ℝ) : Connection 7 X7 F2 E7 where
  covDeriv := covOp c₁ c₂ c₃
  smooth_covDeriv s V := ⟨mkSec _ (smooth_covOp c₁ c₂ c₃ s V), fun _ => rfl⟩
  map_add s₁ s₂ x v := by
    have h1 : DifferentiableAt ℝ (fun y : X7 => (s₁ y : F2)) x :=
      (contDiff_sec s₁).differentiable (by simp) x
    have h2 : DifferentiableAt ℝ (fun y : X7 => (s₂ y : F2)) x :=
      (contDiff_sec s₂).differentiable (by simp) x
    have hfun : (fun y : X7 => ((s₁ + s₂) y : F2)) =
        (fun y : X7 => (s₁ y : F2)) + (fun y : X7 => (s₂ y : F2)) := rfl
    let v' : X7 := v
    let u₁ : F2 := s₁ x
    let u₂ : F2 := s₂ x
    change (fderiv ℝ (fun y : X7 => ((s₁ + s₂) y : F2)) x) v' +
        omegaForm c₁ c₂ c₃ x v' (u₁ + u₂) =
      ((fderiv ℝ (fun y : X7 => (s₁ y : F2)) x) v' + omegaForm c₁ c₂ c₃ x v' u₁) +
      ((fderiv ℝ (fun y : X7 => (s₂ y : F2)) x) v' + omegaForm c₁ c₂ c₃ x v' u₂)
    rw [hfun, fderiv_add h1 h2, FunLike.coe_add, Pi.add_apply, map_add]
    abel
  leibniz f hf s fs hfs x v := by
    have hf' : ContDiff ℝ ∞ f := contMDiff_iff_contDiff.mp hf
    have hfd : DifferentiableAt ℝ f x := hf'.differentiable (by simp) x
    have hsd : DifferentiableAt ℝ (fun y : X7 => (s y : F2)) x :=
      (contDiff_sec s).differentiable (by simp) x
    have hfeq : (fun y : X7 => (fs y : F2)) = fun y => f y • (s y : F2) := funext hfs
    have hmf : mfderiv 𝓘(ℝ, X7) 𝓘(ℝ, ℂ) f x = fderiv ℝ f x := hfd.hasFDerivAt.hasMFDerivAt.mfderiv
    dsimp only [covOp, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hfeq, hfs x, hmf, fderiv_fun_smul hfd hsd]
    let v' : X7 := v
    let u : F2 := s x
    change (f x • (fderiv ℝ (fun y : X7 => (s y : F2)) x) v' + (fderiv ℝ f x) v' • u) +
        (omegaForm c₁ c₂ c₃ x v') (f x • u) =
      (fderiv ℝ f x) v' • u + f x • ((fderiv ℝ (fun y : X7 => (s y : F2)) x) v' +
        (omegaForm c₁ c₂ c₃ x v') u)
    rw [map_smul, smul_add]
    abel

private noncomputable def conn1 : Connection 7 X7 F2 E7 := mkConn 1 0 0
private noncomputable def conn2 : Connection 7 X7 F2 E7 := mkConn 0 1 1

private lemma affine_covDeriv_eq (s : ℝ) (σ : Sec7) (x : X7) :
    (1 - s) • conn1.covDeriv σ x + s • conn2.covDeriv σ x =
      covOp (1 - s) s s σ x := by
  ext v i
  simp only [conn1, conn2, mkConn, covOp, omegaForm, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_zero]
  ring

/-- Exact curvature `2`-form of `covOp c₁ c₂ c₃`. -/
private def coordT {x : X7} (u : TangentSpace 𝓘(ℝ, Model 7) x) (i : Fin 7) : ℝ :=
  (show X7 from u) i

private noncomputable def curvOp (c₁ c₂ c₃ : ℝ) : EndForm 7 X7 E7 2 :=
  fun x v =>
    (((c₁ * ((coordT (v 0) 1 * coordT (v 1) 2 - coordT (v 1) 1 * coordT (v 0) 2) +
        (coordT (v 0) 3 * coordT (v 1) 4 - coordT (v 1) 3 * coordT (v 0) 4)) : ℝ) : ℂ)) •
        matE1 +
      (((c₂ * (coordT (v 0) 5 * coordT (v 1) 6 - coordT (v 1) 5 * coordT (v 0) 6) : ℝ) : ℂ)) •
        matE2 +
      ((omegaForm c₁ c₂ c₃ x (v 0)).comp (omegaForm c₁ c₂ c₃ x (v 1)) -
        (omegaForm c₁ c₂ c₃ x (v 1)).comp (omegaForm c₁ c₂ c₃ x (v 0)))

private lemma isAlternating_curvOp (c₁ c₂ c₃ : ℝ) :
    IsAlternatingEndForm (curvOp c₁ c₂ c₃) := by
  refine ⟨fun x v i => ⟨fun u₁ u₂ => ?_, fun r u => ?_⟩, fun x v σ => ?_⟩
  · fin_cases i
    · have h10 : (1 : Fin 2) ≠ 0 := by norm_num
      simp only [curvOp, Fin.zero_eta, Fin.isValue, Function.update_self,
        Function.update_of_ne h10]
      have hca : ∀ j, coordT (u₁ + u₂) j = coordT u₁ j + coordT u₂ j := fun _ => rfl
      have hoa : omegaForm c₁ c₂ c₃ x (u₁ + u₂) =
          omegaForm c₁ c₂ c₃ x u₁ + omegaForm c₁ c₂ c₃ x u₂ :=
        omegaForm_add c₁ c₂ c₃ x u₁ u₂
      simp only [hca, hoa, LinearMap.add_comp, LinearMap.comp_add,
        Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub]
      module
    · have h01 : (0 : Fin 2) ≠ 1 := by norm_num
      simp only [curvOp, Fin.mk_one, Fin.isValue, Function.update_self,
        Function.update_of_ne h01]
      have hca : ∀ j, coordT (u₁ + u₂) j = coordT u₁ j + coordT u₂ j := fun _ => rfl
      have hoa : omegaForm c₁ c₂ c₃ x (u₁ + u₂) =
          omegaForm c₁ c₂ c₃ x u₁ + omegaForm c₁ c₂ c₃ x u₂ :=
        omegaForm_add c₁ c₂ c₃ x u₁ u₂
      simp only [hca, hoa, LinearMap.add_comp, LinearMap.comp_add,
        Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub]
      module
  · fin_cases i
    · have h10 : (1 : Fin 2) ≠ 0 := by norm_num
      simp only [curvOp, Fin.zero_eta, Fin.isValue, Function.update_self,
        Function.update_of_ne h10]
      have hcs : ∀ j, coordT (r • u) j = r * coordT u j := fun _ => rfl
      have hos : omegaForm c₁ c₂ c₃ x (r • u) = (r : ℂ) • omegaForm c₁ c₂ c₃ x u :=
        omegaForm_smul c₁ c₂ c₃ r x u
      simp only [hcs, hos, LinearMap.smul_comp, LinearMap.comp_smul,
        Complex.ofReal_mul, Complex.ofReal_add,
        Complex.ofReal_sub]
      module
    · have h01 : (0 : Fin 2) ≠ 1 := by norm_num
      simp only [curvOp, Fin.mk_one, Fin.isValue, Function.update_self,
        Function.update_of_ne h01]
      have hcs : ∀ j, coordT (r • u) j = r * coordT u j := fun _ => rfl
      have hos : omegaForm c₁ c₂ c₃ x (r • u) = (r : ℂ) • omegaForm c₁ c₂ c₃ x u :=
        omegaForm_smul c₁ c₂ c₃ r x u
      simp only [hcs, hos, LinearMap.smul_comp, LinearMap.comp_smul,
        Complex.ofReal_mul, Complex.ofReal_add,
        Complex.ofReal_sub]
      module
  · have hσ : σ = 1 ∨ σ = Equiv.swap 0 1 := by
      have h0cases : σ 0 = 0 ∨ σ 0 = 1 := by
        rcases σ 0 with ⟨v0, hv0⟩
        obtain rfl | rfl : v0 = 0 ∨ v0 = 1 := by omega
        · exact Or.inl rfl
        · exact Or.inr rfl
      have h1cases : σ 1 = 0 ∨ σ 1 = 1 := by
        rcases σ 1 with ⟨v1, hv1⟩
        obtain rfl | rfl : v1 = 0 ∨ v1 = 1 := by omega
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases h0cases with h0 | h0 <;> rcases h1cases with h1 | h1
      · exact absurd (σ.injective (h0.trans h1.symm)) (by simp)
      · left; refine Equiv.ext fun a => ?_; fin_cases a <;> assumption
      · right; refine Equiv.ext fun a => ?_; fin_cases a <;> assumption
      · exact absurd (σ.injective (h0.trans h1.symm)) (by simp)
    rcases hσ with rfl | rfl
    · simp
    · rw [Equiv.Perm.sign_swap (by simp : (0 : Fin 2) ≠ 1)]
      simp only [Units.val_neg, Units.val_one, neg_smul, one_smul, curvOp, Function.comp_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_right, Complex.ofReal_mul, Complex.ofReal_add,
        Complex.ofReal_sub]
      module

private lemma lieBracket_eq (V W B : VF7) (hB : IsLieBracket V W B) (x : X7) :
    (B.1 x : X7) = fderiv ℝ (fun y : X7 => (W.1 y : X7)) x (V.1 x) -
      fderiv ℝ (fun y : X7 => (V.1 y : X7)) x (W.1 x) := by
  have hVd : ∀ y, DifferentiableAt ℝ (fun z : X7 => (V.1 z : X7)) y :=
    (contDiff_vf V).differentiable (by simp)
  have hWd : ∀ y, DifferentiableAt ℝ (fun z : X7 => (W.1 z : X7)) y :=
    (contDiff_vf W).differentiable (by simp)
  change (show X7 from B.1 x) = _
  ext j
  let pj : X7 →L[ℝ] ℝ := EuclideanSpace.proj j
  have h := hB pj (contMDiff_iff_contDiff.mpr pj.contDiff) x
  have h0 : (show ℝ from mfderiv 𝓘(ℝ, X7) 𝓘(ℝ, ℝ) pj x (B.1 x)) = pj (B.1 x) :=
    DFunLike.congr_fun pj.hasFDerivAt.hasMFDerivAt.mfderiv (B.1 x)
  have h1 : (show ℝ from mfderiv 𝓘(ℝ, X7) 𝓘(ℝ, ℝ)
      (fun y => (show ℝ from mfderiv 𝓘(ℝ, X7) 𝓘(ℝ, ℝ) pj y (W.1 y))) x (V.1 x)) =
      pj (fderiv ℝ (fun y : X7 => (W.1 y : X7)) x (V.1 x)) := by
    have hf : (fun y : X7 => (show ℝ from mfderiv 𝓘(ℝ, X7) 𝓘(ℝ, ℝ) pj y (W.1 y))) =
        fun y => pj (W.1 y) :=
      funext fun y => DFunLike.congr_fun pj.hasFDerivAt.hasMFDerivAt.mfderiv (W.1 y)
    rw [hf]
    exact DFunLike.congr_fun (pj.hasFDerivAt.comp x (hWd x).hasFDerivAt).hasMFDerivAt.mfderiv
      (V.1 x)
  have h2 : (show ℝ from mfderiv 𝓘(ℝ, X7) 𝓘(ℝ, ℝ)
      (fun y => (show ℝ from mfderiv 𝓘(ℝ, X7) 𝓘(ℝ, ℝ) pj y (V.1 y))) x (W.1 x)) =
      pj (fderiv ℝ (fun y : X7 => (V.1 y : X7)) x (W.1 x)) := by
    have hf : (fun y : X7 => (show ℝ from mfderiv 𝓘(ℝ, X7) 𝓘(ℝ, ℝ) pj y (V.1 y))) =
        fun y => pj (V.1 y) :=
      funext fun y => DFunLike.congr_fun pj.hasFDerivAt.hasMFDerivAt.mfderiv (V.1 y)
    rw [hf]
    exact DFunLike.congr_fun (pj.hasFDerivAt.comp x (hVd x).hasFDerivAt).hasMFDerivAt.mfderiv
      (W.1 x)
  exact (h0.symm.trans h).trans (congrArg₂ Sub.sub h1 h2)

private lemma isLieBracket_const (v w : X7) :
    IsLieBracket (mkVF (fun _ => v) contDiff_const) (mkVF (fun _ => w) contDiff_const)
      (mkVF (fun _ => 0) contDiff_const) := by
  intro g hg x
  have hg' : ContDiff ℝ ∞ g := contMDiff_iff_contDiff.mp hg
  have hgd : ∀ y, DifferentiableAt ℝ g y := hg'.differentiable (by simp)
  have hf2 : ContDiff ℝ ∞ (fderiv ℝ g) := hg'.fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast)
  have hfd : DifferentiableAt ℝ (fderiv ℝ g) x := hf2.differentiable (by simp) x
  have h0 : (show ℝ from mfderiv 𝓘(ℝ, X7) 𝓘(ℝ, ℝ) g x
      ((mkVF (fun _ => 0) contDiff_const).1 x)) = 0 :=
    (DFunLike.congr_fun (hgd x).hasFDerivAt.hasMFDerivAt.mfderiv (0 : X7)).trans
      (fderiv ℝ g x).map_zero
  have h1 : (show ℝ from mfderiv 𝓘(ℝ, X7) 𝓘(ℝ, ℝ)
      (fun y => (show ℝ from mfderiv 𝓘(ℝ, X7) 𝓘(ℝ, ℝ) g y w)) x v) =
      fderiv ℝ (fderiv ℝ g) x v w := by
    have hf : (fun y : X7 => (show ℝ from mfderiv 𝓘(ℝ, X7) 𝓘(ℝ, ℝ) g y w)) =
        fun y => fderiv ℝ g y w :=
      funext fun y => DFunLike.congr_fun (hgd y).hasFDerivAt.hasMFDerivAt.mfderiv w
    rw [hf]
    exact DFunLike.congr_fun
      ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x hfd.hasFDerivAt).hasMFDerivAt.mfderiv v
  have h2 : (show ℝ from mfderiv 𝓘(ℝ, X7) 𝓘(ℝ, ℝ)
      (fun y => (show ℝ from mfderiv 𝓘(ℝ, X7) 𝓘(ℝ, ℝ) g y v)) x w) =
      fderiv ℝ (fderiv ℝ g) x w v := by
    have hf : (fun y : X7 => (show ℝ from mfderiv 𝓘(ℝ, X7) 𝓘(ℝ, ℝ) g y v)) =
        fun y => fderiv ℝ g y v :=
      funext fun y => DFunLike.congr_fun (hgd y).hasFDerivAt.hasMFDerivAt.mfderiv v
    rw [hf]
    exact DFunLike.congr_fun
      ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hfd.hasFDerivAt).hasMFDerivAt.mfderiv w
  have hsym : fderiv ℝ (fderiv ℝ g) x v w = fderiv ℝ (fderiv ℝ g) x w v :=
    ((hg'.contDiffAt.of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).isSymmSndFDerivAt (by simp)).eq v w
  exact h0.trans ((sub_self (fderiv ℝ (fderiv ℝ g) x w v)).symm.trans
    (congrArg₂ Sub.sub (hsym.symm.trans h1.symm) h2.symm))

private lemma fderiv_omegaApp (c₁ c₂ c₃ : ℝ) {W : X7 → X7} {s : X7 → F2} {x : X7}
    (hW : DifferentiableAt ℝ W x) (hs : DifferentiableAt ℝ s x) (u : X7) :
    fderiv ℝ (fun y => omegaForm c₁ c₂ c₃ y (W y) (s y)) x u =
      (((c₁ * (u 1 * W x 2 + u 3 * W x 4) : ℝ) : ℂ)) • matE1 (s x) +
        (((c₂ * (u 5 * W x 6) : ℝ) : ℂ)) • matE2 (s x) +
        omegaForm c₁ c₂ c₃ x (fderiv ℝ W x u) (s x) +
        omegaForm c₁ c₂ c₃ x (W x) (fderiv ℝ s x u) := by
  have hp (i : Fin 7) : HasFDerivAt (fun y : X7 => y i)
      (EuclideanSpace.proj i : X7 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj i : X7 →L[ℝ] ℝ).hasFDerivAt
  have hWp (i : Fin 7) : HasFDerivAt (fun y : X7 => W y i)
      ((EuclideanSpace.proj i : X7 →L[ℝ] ℝ).comp (fderiv ℝ W x)) x :=
    (EuclideanSpace.proj i : X7 →L[ℝ] ℝ).hasFDerivAt.comp x hW.hasFDerivAt
  have hL (M : F2 →ₗ[ℂ] F2) : HasFDerivAt (fun y => M (s y))
      ((M.restrictScalars ℝ).toContinuousLinearMap.comp (fderiv ℝ s x)) x :=
    (M.restrictScalars ℝ).toContinuousLinearMap.hasFDerivAt.comp x hs.hasFDerivAt
  have hf1r : HasFDerivAt (fun y : X7 => c₁ * (y 1 * W y 2 + y 3 * W y 4)) _ x :=
    (((hp 1).mul (hWp 2)).add ((hp 3).mul (hWp 4))).const_mul c₁
  have hf2r : HasFDerivAt (fun y : X7 => c₂ * (y 5 * W y 6)) _ x :=
    ((hp 5).mul (hWp 6)).const_mul c₂
  have hf3r : HasFDerivAt (fun y : X7 => c₃ * W y 0) _ x := (hWp 0).const_mul c₃
  have hf1 : HasFDerivAt (fun y : X7 => ((c₁ * (y 1 * W y 2 + y 3 * W y 4) : ℝ) : ℂ)) _ x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hf1r
  have hf2 : HasFDerivAt (fun y : X7 => ((c₂ * (y 5 * W y 6) : ℝ) : ℂ)) _ x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hf2r
  have hf3 : HasFDerivAt (fun y : X7 => ((c₃ * W y 0 : ℝ) : ℂ)) _ x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hf3r
  have htot : HasFDerivAt (fun y => omegaForm c₁ c₂ c₃ y (W y) (s y)) _ x :=
    ((hf1.smul (hL matE1)).add (hf2.smul (hL matE2))).add (hf3.smul (hL matE3))
  rw [DFunLike.congr_fun htot.fderiv u]
  have hproj : ∀ (j : Fin 7) (z : X7), (EuclideanSpace.proj j : X7 →L[ℝ] ℝ) z = z j :=
    fun _ _ => rfl
  ext i
  have hre : ∀ (r : ℝ) (z : ℂ), r • z = (r : ℂ) * z := fun _ _ => rfl
  fin_cases i <;>
    (change _ = _; simp only [omegaForm, matE1, matE2, matE3,
       ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
       FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
       LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
       Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_add]
     dsimp [EuclideanSpace.proj]
     ring)

private lemma fderiv_fderiv_app {s : X7 → F2} {W : X7 → X7} {x : X7}
    (hs : ContDiff ℝ ∞ s) (hW : DifferentiableAt ℝ W x) (u : X7) :
    fderiv ℝ (fun y => fderiv ℝ s y (W y)) x u =
      fderiv ℝ (fderiv ℝ s) x u (W x) + fderiv ℝ s x (fderiv ℝ W x u) := by
  have hds : HasFDerivAt (fderiv ℝ s) (fderiv ℝ (fderiv ℝ s) x) x :=
    ((hs.fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast)).differentiable (by simp) x).hasFDerivAt
  rw [(hds.clm_apply hW.hasFDerivAt).fderiv]
  simp [add_comm]

private lemma isCurvatureOf_covOp (c₁ c₂ c₃ : ℝ) :
    IsCurvatureOf (covOp c₁ c₂ c₃) (curvOp c₁ c₂ c₃) := by
  refine ⟨isAlternating_curvOp c₁ c₂ c₃, fun V W B s sV sW hB hsV hsW x => ?_⟩
  have hs := contDiff_sec s
  have hsd : DifferentiableAt ℝ (fun y : X7 => (s y : F2)) x := hs.differentiable (by simp) x
  have hVd : DifferentiableAt ℝ (fun y : X7 => (V.1 y : X7)) x :=
    (contDiff_vf V).differentiable (by simp) x
  have hWd : DifferentiableAt ℝ (fun y : X7 => (W.1 y : X7)) x :=
    (contDiff_vf W).differentiable (by simp) x
  have hsWeq : (fun y : X7 => (sW y : F2)) =
      fun y => fderiv ℝ (fun z : X7 => (s z : F2)) y (W.1 y) +
        omegaForm c₁ c₂ c₃ y (W.1 y) (s y) := funext hsW
  have hsVeq : (fun y : X7 => (sV y : F2)) =
      fun y => fderiv ℝ (fun z : X7 => (s z : F2)) y (V.1 y) +
        omegaForm c₁ c₂ c₃ y (V.1 y) (s y) := funext hsV
  have hd1W : DifferentiableAt ℝ (fun y => fderiv ℝ (fun z : X7 => (s z : F2)) y (W.1 y)) x :=
    (((hs.fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast)).clm_apply (contDiff_vf W)).differentiable
      (by simp)) x
  have hd2W : DifferentiableAt ℝ (fun y => omegaForm c₁ c₂ c₃ y (W.1 y) (s y)) x :=
    ((contDiff_omegaApp (g₁ := id) c₁ c₂ c₃ (contDiff_vf W) hs).differentiable (by simp)) x
  have hd1V : DifferentiableAt ℝ (fun y => fderiv ℝ (fun z : X7 => (s z : F2)) y (V.1 y)) x :=
    (((hs.fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast)).clm_apply (contDiff_vf V)).differentiable
      (by simp)) x
  have hd2V : DifferentiableAt ℝ (fun y => omegaForm c₁ c₂ c₃ y (V.1 y) (s y)) x :=
    ((contDiff_omegaApp (g₁ := id) c₁ c₂ c₃ (contDiff_vf V) hs).differentiable (by simp)) x
  have hsym : fderiv ℝ (fderiv ℝ (fun z : X7 => (s z : F2))) x (V.1 x) (W.1 x) =
      fderiv ℝ (fderiv ℝ (fun z : X7 => (s z : F2))) x (W.1 x) (V.1 x) :=
    ((hs.contDiffAt.of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).isSymmSndFDerivAt
        (by simp)).eq (V.1 x) (W.1 x)
  have hBx := lieBracket_eq V W B hB x
  change curvOp c₁ c₂ c₃ x ![V.1 x, W.1 x] (s x) =
    (fderiv ℝ (fun y : X7 => (sW y : F2)) x (V.1 x) + omegaForm c₁ c₂ c₃ x (V.1 x) (sW x)) -
    (fderiv ℝ (fun y : X7 => (sV y : F2)) x (W.1 x) + omegaForm c₁ c₂ c₃ x (W.1 x) (sV x)) -
    (fderiv ℝ (fun y : X7 => (s y : F2)) x (B.1 x) + omegaForm c₁ c₂ c₃ x (B.1 x) (s x))
  let vx : X7 := V.1 x
  let wx : X7 := W.1 x
  change curvOp c₁ c₂ c₃ x ![V.1 x, W.1 x] (s x) =
    (fderiv ℝ (fun y : X7 => (sW y : F2)) x vx + omegaForm c₁ c₂ c₃ x vx (sW x)) -
    (fderiv ℝ (fun y : X7 => (sV y : F2)) x wx + omegaForm c₁ c₂ c₃ x wx (sV x)) -
    (fderiv ℝ (fun y : X7 => (s y : F2)) x (show X7 from B.1 x) +
      omegaForm c₁ c₂ c₃ x (show X7 from B.1 x) (s x))
  have haddW : fderiv ℝ (fun y => fderiv ℝ (fun z : X7 => (s z : F2)) y (W.1 y) +
      omegaForm c₁ c₂ c₃ y (W.1 y) (s y)) x vx =
      fderiv ℝ (fun y => fderiv ℝ (fun z : X7 => (s z : F2)) y (W.1 y)) x vx +
        fderiv ℝ (fun y => omegaForm c₁ c₂ c₃ y (W.1 y) (s y)) x vx := by
    rw [fderiv_fun_add hd1W hd2W]; rfl
  have haddV : fderiv ℝ (fun y => fderiv ℝ (fun z : X7 => (s z : F2)) y (V.1 y) +
      omegaForm c₁ c₂ c₃ y (V.1 y) (s y)) x wx =
      fderiv ℝ (fun y => fderiv ℝ (fun z : X7 => (s z : F2)) y (V.1 y)) x wx +
        fderiv ℝ (fun y => omegaForm c₁ c₂ c₃ y (V.1 y) (s y)) x wx := by
    rw [fderiv_fun_add hd1V hd2V]; rfl
  rw [hsWeq, hsVeq, hsW x, hsV x, hBx, haddW, haddV,
    fderiv_fderiv_app hs hWd vx, fderiv_fderiv_app hs hVd wx,
    fderiv_omegaApp c₁ c₂ c₃ hWd hsd (V.1 x), fderiv_omegaApp c₁ c₂ c₃ hVd hsd (W.1 x),
    hsym, map_sub,
    show omegaForm c₁ c₂ c₃ x
        (fderiv ℝ (fun y : X7 => (W.1 y : X7)) x (V.1 x) -
          fderiv ℝ (fun y : X7 => (V.1 y : X7)) x (W.1 x)) (s x) =
      omegaForm c₁ c₂ c₃ x (fderiv ℝ (fun y : X7 => (W.1 y : X7)) x (V.1 x)) (s x) -
        omegaForm c₁ c₂ c₃ x (fderiv ℝ (fun y : X7 => (V.1 y : X7)) x (W.1 x)) (s x) by
      rw [sub_eq_add_neg, show -(fderiv ℝ (fun y : X7 => (V.1 y : X7)) x (W.1 x)) =
        (-1 : ℝ) • fderiv ℝ (fun y : X7 => (V.1 y : X7)) x (W.1 x) by simp,
        omegaForm_add, omegaForm_smul]; simp [sub_eq_add_neg]]
  dsimp only [covOp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [LinearMap.map_add, LinearMap.map_add]
  simp only [curvOp, coordT, Matrix.cons_val_zero, Matrix.cons_val_one,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_add, Complex.ofReal_sub]
  ring

private lemma curv_unique (c₁ c₂ c₃ : ℝ) {R : EndForm 7 X7 E7 2}
    (hR : IsCurvatureOf (covOp c₁ c₂ c₃) R) :
    R = curvOp c₁ c₂ c₃ := by
  have h0 := isCurvatureOf_covOp c₁ c₂ c₃
  funext x v
  refine LinearMap.ext fun u => ?_
  let V := mkVF (fun _ => v 0) contDiff_const
  let W := mkVF (fun _ => v 1) contDiff_const
  let B := mkVF (fun _ => 0) contDiff_const
  let s := mkSec (fun _ => u) contDiff_const
  let sV := mkSec _ (smooth_covOp c₁ c₂ c₃ s V)
  let sW := mkSec _ (smooth_covOp c₁ c₂ c₃ s W)
  have h1 := hR.2 V W B s sV sW (isLieBracket_const (v 0) (v 1)) (fun _ => rfl) (fun _ => rfl) x
  have h2 := h0.2 V W B s sV sW (isLieBracket_const (v 0) (v 1)) (fun _ => rfl) (fun _ => rfl) x
  have hv : ![V.1 x, W.1 x] = v := by ext a; fin_cases a <;> rfl
  have h12 := h1.trans h2.symm
  rw [hv] at h12
  exact h12

private lemma curvatureForm_conn1 : curvatureForm conn1 = curvOp 1 0 0 := by
  unfold curvatureForm
  have hex : ∃ R, IsCurvatureOf conn1.covDeriv R := ⟨curvOp 1 0 0, isCurvatureOf_covOp 1 0 0⟩
  rw [dif_pos hex]
  exact curv_unique 1 0 0 hex.choose_spec

private lemma curvatureForm_conn2 : curvatureForm conn2 = curvOp 0 1 1 := by
  unfold curvatureForm
  have hex : ∃ R, IsCurvatureOf conn2.covDeriv R := ⟨curvOp 0 1 1, isCurvatureOf_covOp 0 1 1⟩
  rw [dif_pos hex]
  exact curv_unique 0 1 1 hex.choose_spec

private lemma affineCurvatureForm_eq (s : ℝ) :
    affineCurvatureForm conn1 conn2 s = curvOp (1 - s) s s := by
  unfold affineCurvatureForm
  have hD : (fun σ x => (1 - s) • conn1.covDeriv σ x + s • conn2.covDeriv σ x) =
      covOp (1 - s) s s := by ext σ x v i; exact congrFun (DFunLike.congr_fun
        (affine_covDeriv_eq s σ x) v) i
  rw [hD]
  have hex : ∃ R, IsCurvatureOf (covOp (1 - s) s s) R :=
    ⟨curvOp (1 - s) s s, isCurvatureOf_covOp (1 - s) s s⟩
  rw [dif_pos hex]
  exact curv_unique (1 - s) s s hex.choose_spec

private noncomputable def diffOp : EndForm 7 X7 E7 1 :=
  fun x v => omegaForm 0 1 1 x (v 0) - omegaForm 1 0 0 x (v 0)

private lemma connDiffForm_eq : connDiffForm conn1 conn2 = diffOp := by
  have hprop : IsAlternatingEndForm diffOp ∧
      ∀ (σ : Sec7) (x : X7) (v : TangentSpace 𝓘(ℝ, X7) x),
        diffOp x ![v] (σ x) = conn2.covDeriv σ x v - conn1.covDeriv σ x v := by
    refine ⟨⟨fun x v i => ⟨fun u₁ u₂ => ?_, fun r u => ?_⟩, fun x v σ => ?_⟩, fun σ x v => ?_⟩
    · rw [Fin.eq_zero i]
      dsimp only [diffOp]
      rw [Function.update_self]
      let u₁' : X7 := u₁
      let u₂' : X7 := u₂
      change omegaForm 0 1 1 x (u₁' + u₂') - omegaForm 1 0 0 x (u₁' + u₂') =
        (omegaForm 0 1 1 x u₁' - omegaForm 1 0 0 x u₁') +
        (omegaForm 0 1 1 x u₂' - omegaForm 1 0 0 x u₂')
      rw [omegaForm_add, omegaForm_add]; abel
    · rw [Fin.eq_zero i]
      dsimp only [diffOp]
      rw [Function.update_self]
      let u' : X7 := u
      change omegaForm 0 1 1 x (r • u') - omegaForm 1 0 0 x (r • u') =
        (r : ℂ) • (omegaForm 0 1 1 x u' - omegaForm 1 0 0 x u')
      rw [omegaForm_smul, omegaForm_smul, smul_sub]
    · rw [Subsingleton.elim σ 1]; simp
    · change (omegaForm 0 1 1 x v - omegaForm 1 0 0 x v) (σ x) =
        (fderiv ℝ (fun y : X7 => (σ y : F2)) x v + omegaForm 0 1 1 x v (σ x)) -
        (fderiv ℝ (fun y : X7 => (σ y : F2)) x v + omegaForm 1 0 0 x v (σ x))
      simp only [LinearMap.sub_apply]
      abel
  unfold connDiffForm
  have hex : ∃ A : EndForm 7 X7 E7 1, IsAlternatingEndForm A ∧
      ∀ (σ : Sec7) (x : X7) (v : TangentSpace 𝓘(ℝ, X7) x),
        A x ![v] (σ x) = conn2.covDeriv σ x v - conn1.covDeriv σ x v := ⟨diffOp, hprop⟩
  rw [dif_pos hex]
  funext x v
  refine LinearMap.ext fun u => ?_
  let σ := mkSec (fun _ => u) contDiff_const
  have h1 := hex.choose_spec.2 σ x (v 0)
  have h2 := hprop.2 σ x (v 0)
  have hv : ![v 0] = v := by ext a; rw [Fin.eq_zero a]; rfl
  have h12 := h1.trans h2.symm
  rw [hv] at h12
  exact h12

/-! ### Exact scalar forms at `0 ∈ ℝ^7` and evaluation on the standard frame -/

private noncomputable def stdFrame (i : Fin 7) : X7 := EuclideanSpace.single i 1
private noncomputable abbrev stdFrame0 : Fin 7 → TangentSpace 𝓘(ℝ, Model 7) (0 : X7) :=
  fun i => stdFrame i

private noncomputable def dCoord (i : Fin 7) (u : X7) : ℂ := (u i : ℂ)

private noncomputable def pairForm (i j : Fin 7) (v : Fin 2 → X7) : ℂ :=
  dCoord i (v 0) * dCoord j (v 1) - dCoord i (v 1) * dCoord j (v 0)

private noncomputable def alpha1 (v : Fin 2 → X7) : ℂ := pairForm 1 2 v + pairForm 3 4 v
private noncomputable def alpha2 (v : Fin 2 → X7) : ℂ := pairForm 5 6 v

private lemma dCoord_std (i j : Fin 7) : dCoord i (stdFrame j) = if j = i then 1 else 0 := by
  by_cases h : j = i
  · subst h; simp [dCoord, stdFrame]
  · simp [dCoord, stdFrame, h]

private lemma connDiff_zero (v : Fin 1 → TangentSpace 𝓘(ℝ, Model 7) (0 : X7)) :
    connDiffForm conn1 conn2 0 v = dCoord 0 (v 0) • matE3 := by
  rw [connDiffForm_eq]
  dsimp only [diffOp, dCoord]
  rw [omegaForm_zero 0 1 1 (v 0), omegaForm_zero 1 0 0 (v 0)]
  simp

private lemma curv_zero (c₁ c₂ c₃ : ℝ) (v : Fin 2 → TangentSpace 𝓘(ℝ, Model 7) (0 : X7)) :
    curvOp c₁ c₂ c₃ 0 v =
      ((c₁ : ℂ) * alpha1 v) • matE1 + ((c₂ : ℂ) * alpha2 v) • matE2 := by
  dsimp only [curvOp, coordT, alpha1, alpha2, pairForm, dCoord]
  rw [omegaForm_zero c₁ c₂ c₃ (v 0), omegaForm_zero c₁ c₂ c₃ (v 1)]
  simp only [LinearMap.smul_comp, LinearMap.comp_smul, matE3_comp_E3, smul_zero, sub_self, add_zero]
  congr 2 <;> push_cast <;> ring

private lemma curv1_zero (v : Fin 2 → TangentSpace 𝓘(ℝ, Model 7) (0 : X7)) :
    curvatureForm conn1 0 v = alpha1 v • matE1 := by
  rw [curvatureForm_conn1, curv_zero]; simp

private lemma curv2_zero (v : Fin 2 → TangentSpace 𝓘(ℝ, Model 7) (0 : X7)) :
    curvatureForm conn2 0 v = alpha2 v • matE2 := by
  rw [curvatureForm_conn2, curv_zero]; simp

private lemma affCurv_zero (s : ℝ) (v : Fin 2 → TangentSpace 𝓘(ℝ, Model 7) (0 : X7)) :
    affineCurvatureForm conn1 conn2 s 0 v =
      (((1 - s : ℝ) : ℂ) * alpha1 v) • matE1 + ((s : ℂ) * alpha2 v) • matE2 := by
  rw [affineCurvatureForm_eq, curv_zero]

private lemma pairForm_std_ne_zero {i j a b : Fin 7}
    (h : pairForm i j ![stdFrame a, stdFrame b] ≠ 0) :
    (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
  simp only [pairForm, Matrix.cons_val_zero, Matrix.cons_val_one, dCoord_std] at h
  by_cases hai : a = i
  · by_cases hbj : b = j
    · exact Or.inl ⟨hai, hbj⟩
    · by_cases hbi : b = i
      · subst hai; subst hbi; simp at h
      · simp [hai, hbj, hbi] at h
  · by_cases hbi : b = i
    · by_cases haj : a = j
      · exact Or.inr ⟨haj, hbi⟩
      · simp [hai, hbi, haj] at h
    · simp [hai, hbi] at h

private lemma pairForm_mul_self_eq_zero (i j : Fin 7) (σ : Equiv.Perm (Fin 7))
    (p₁ p₂ q₁ q₂ : Fin 7) (hpq1 : q₁ ≠ p₁) (hpq2 : q₁ ≠ p₂) (hqp1 : q₂ ≠ p₁) :
    pairForm i j ![stdFrame (σ p₁), stdFrame (σ p₂)] *
      pairForm i j ![stdFrame (σ q₁), stdFrame (σ q₂)] = 0 := by
  have _ := hqp1
  by_contra hne
  rcases mul_ne_zero_iff.mp hne with ⟨h1, h2⟩
  rcases pairForm_std_ne_zero h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    rcases pairForm_std_ne_zero h2 with ⟨hc, _⟩ | ⟨hc, _⟩
  · exact hpq1 (σ.injective (hc.trans ha.symm))
  · exact hpq2 (σ.injective (hc.trans hb.symm))
  · exact hpq2 (σ.injective (hc.trans hb.symm))
  · exact hpq1 (σ.injective (hc.trans ha.symm))

private def flipPerm (b₁ b₂ b₃ : Bool) : Equiv.Perm (Fin 7) :=
  (if b₁ then Equiv.swap 1 2 else 1) *
    (if b₂ then Equiv.swap 3 4 else 1) *
    (if b₃ then Equiv.swap 5 6 else 1)

private lemma sum_std_1222 :
    ∑ σ : Equiv.Perm (Fin 7),
      (Equiv.Perm.sign σ : ℂ) *
        (dCoord 0 (stdFrame (σ 0)) *
          pairForm 1 2 ![stdFrame (σ 1), stdFrame (σ 2)] *
          pairForm 3 4 ![stdFrame (σ 3), stdFrame (σ 4)] *
          pairForm 5 6 ![stdFrame (σ 5), stdFrame (σ 6)]) = 8 := by
  let S : Finset (Equiv.Perm (Fin 7)) :=
    Finset.univ.image (fun b : Bool × Bool × Bool => flipPerm b.1 b.2.1 b.2.2)
  have hsub : ∑ σ : Equiv.Perm (Fin 7),
      (Equiv.Perm.sign σ : ℂ) *
        (dCoord 0 (stdFrame (σ 0)) *
          pairForm 1 2 ![stdFrame (σ 1), stdFrame (σ 2)] *
          pairForm 3 4 ![stdFrame (σ 3), stdFrame (σ 4)] *
          pairForm 5 6 ![stdFrame (σ 5), stdFrame (σ 6)]) =
      ∑ σ ∈ S,
        (Equiv.Perm.sign σ : ℂ) *
          (dCoord 0 (stdFrame (σ 0)) *
            pairForm 1 2 ![stdFrame (σ 1), stdFrame (σ 2)] *
            pairForm 3 4 ![stdFrame (σ 3), stdFrame (σ 4)] *
            pairForm 5 6 ![stdFrame (σ 5), stdFrame (σ 6)]) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) (fun σ _ hσ => ?_)
    by_contra hne
    have hne' := (mul_ne_zero_iff.mp hne).2
    rcases mul_ne_zero_iff.mp hne' with ⟨h012, h56⟩
    rcases mul_ne_zero_iff.mp h012 with ⟨h01, h34⟩
    rcases mul_ne_zero_iff.mp h01 with ⟨h0, h12⟩
    rw [dCoord_std] at h0
    have hs0 : σ 0 = 0 := by by_contra h; simp [h] at h0
    have h12' := pairForm_std_ne_zero h12
    have h34' := pairForm_std_ne_zero h34
    have h56' := pairForm_std_ne_zero h56
    apply hσ
    refine Finset.mem_image.mpr ?_
    refine ⟨(if σ 1 = 2 then true else false, if σ 3 = 4 then true else false,
      if σ 5 = 6 then true else false), Finset.mem_univ _, ?_⟩
    ext k
    rcases h12' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases h34' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      rcases h56' with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
      (fin_cases k <;> simp [flipPerm, Equiv.swap_apply_def, hs0, h1, h2, h3, h4, h5, h6])
  rw [hsub, Finset.sum_image]
  · have hterm : ∀ b : Bool × Bool × Bool,
        (Equiv.Perm.sign (flipPerm b.1 b.2.1 b.2.2) : ℂ) *
          (dCoord 0 (stdFrame (flipPerm b.1 b.2.1 b.2.2 0)) *
            pairForm 1 2 ![stdFrame (flipPerm b.1 b.2.1 b.2.2 1),
              stdFrame (flipPerm b.1 b.2.1 b.2.2 2)] *
            pairForm 3 4 ![stdFrame (flipPerm b.1 b.2.1 b.2.2 3),
              stdFrame (flipPerm b.1 b.2.1 b.2.2 4)] *
            pairForm 5 6 ![stdFrame (flipPerm b.1 b.2.1 b.2.2 5),
              stdFrame (flipPerm b.1 b.2.1 b.2.2 6)]) = 1 := by
      rintro ⟨b₁, b₂, b₃⟩
      cases b₁ <;> cases b₂ <;> cases b₃ <;>
        simp [flipPerm, map_mul, Equiv.swap_apply_def, pairForm, dCoord_std]
    simp [hterm]
  · rintro ⟨a₁, a₂, a₃⟩ _ ⟨b₁, b₂, b₃⟩ _ hab
    have h1 := Equiv.congr_fun hab 1
    have h3 := Equiv.congr_fun hab 3
    have h5 := Equiv.congr_fun hab 5
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> cases a₃ <;> cases b₃ <;>
      simp [flipPerm, Equiv.swap_apply_def] at h1 h3 h5 ⊢

private lemma sum_alpha_1222 :
    ∑ σ : Equiv.Perm (Fin 7),
      (Equiv.Perm.sign σ : ℂ) *
        (dCoord 0 (stdFrame (σ 0)) *
          alpha1 ![stdFrame (σ 1), stdFrame (σ 2)] *
          alpha1 ![stdFrame (σ 3), stdFrame (σ 4)] *
          alpha2 ![stdFrame (σ 5), stdFrame (σ 6)]) = 16 := by
  have hexp : ∀ σ : Equiv.Perm (Fin 7),
      (Equiv.Perm.sign σ : ℂ) *
        (dCoord 0 (stdFrame (σ 0)) *
          alpha1 ![stdFrame (σ 1), stdFrame (σ 2)] *
          alpha1 ![stdFrame (σ 3), stdFrame (σ 4)] *
          alpha2 ![stdFrame (σ 5), stdFrame (σ 6)]) =
      (Equiv.Perm.sign σ : ℂ) *
        (dCoord 0 (stdFrame (σ 0)) *
          pairForm 1 2 ![stdFrame (σ 1), stdFrame (σ 2)] *
          pairForm 3 4 ![stdFrame (σ 3), stdFrame (σ 4)] *
          pairForm 5 6 ![stdFrame (σ 5), stdFrame (σ 6)]) +
      (Equiv.Perm.sign σ : ℂ) *
        (dCoord 0 (stdFrame (σ 0)) *
          pairForm 3 4 ![stdFrame (σ 1), stdFrame (σ 2)] *
          pairForm 1 2 ![stdFrame (σ 3), stdFrame (σ 4)] *
          pairForm 5 6 ![stdFrame (σ 5), stdFrame (σ 6)]) := by
    intro σ
    have hz1 := pairForm_mul_self_eq_zero 1 2 σ 1 2 3 4
      (by simp) (by simp) (by simp)
    have hz2 := pairForm_mul_self_eq_zero 3 4 σ 1 2 3 4
      (by simp) (by simp) (by simp)
    simp only [alpha1, alpha2]
    linear_combination
      (Equiv.Perm.sign σ : ℂ) * dCoord 0 (stdFrame (σ 0)) *
        pairForm 5 6 ![stdFrame (σ 5), stdFrame (σ 6)] * (hz1 + hz2)
  simp_rw [hexp, Finset.sum_add_distrib, sum_std_1222]
  let τ : Equiv.Perm (Fin 7) := Equiv.swap 1 3 * Equiv.swap 2 4
  have hτsign : Equiv.Perm.sign τ = 1 := by
    simp [τ, map_mul, Equiv.Perm.sign_swap (by simp : (1 : Fin 7) ≠ 3),
      Equiv.Perm.sign_swap (by simp : (2 : Fin 7) ≠ 4)]
  have h2 : ∑ σ : Equiv.Perm (Fin 7),
      (Equiv.Perm.sign σ : ℂ) *
        (dCoord 0 (stdFrame (σ 0)) *
          pairForm 3 4 ![stdFrame (σ 1), stdFrame (σ 2)] *
          pairForm 1 2 ![stdFrame (σ 3), stdFrame (σ 4)] *
          pairForm 5 6 ![stdFrame (σ 5), stdFrame (σ 6)]) = 8 := by
    rw [← Equiv.sum_comp (Equiv.mulRight τ)]
    have hrew : ∀ σ : Equiv.Perm (Fin 7),
        (Equiv.Perm.sign (σ * τ) : ℂ) *
          (dCoord 0 (stdFrame ((σ * τ) 0)) *
            pairForm 3 4 ![stdFrame ((σ * τ) 1), stdFrame ((σ * τ) 2)] *
            pairForm 1 2 ![stdFrame ((σ * τ) 3), stdFrame ((σ * τ) 4)] *
            pairForm 5 6 ![stdFrame ((σ * τ) 5), stdFrame ((σ * τ) 6)]) =
        (Equiv.Perm.sign σ : ℂ) *
          (dCoord 0 (stdFrame (σ 0)) *
            pairForm 1 2 ![stdFrame (σ 1), stdFrame (σ 2)] *
            pairForm 3 4 ![stdFrame (σ 3), stdFrame (σ 4)] *
            pairForm 5 6 ![stdFrame (σ 5), stdFrame (σ 6)]) := by
      intro σ
      have h0 : τ 0 = 0 := by simp [τ, Equiv.swap_apply_def]
      have h1 : τ 1 = 3 := by simp [τ, Equiv.swap_apply_def]
      have h2' : τ 2 = 4 := by simp [τ, Equiv.swap_apply_def]
      have h3 : τ 3 = 1 := by simp [τ, Equiv.swap_apply_def]
      have h4 : τ 4 = 2 := by simp [τ, Equiv.swap_apply_def]
      have h5 : τ 5 = 5 := by simp [τ, Equiv.swap_apply_def]
      have h6 : τ 6 = 6 := by simp [τ, Equiv.swap_apply_def]
      have hs : ((Equiv.Perm.sign (σ * τ) : ℤ) : ℂ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
        rw [map_mul, hτsign, mul_one]
      rw [hs]
      simp only [Equiv.Perm.mul_apply, h0, h1, h2', h3, h4, h5, h6]
      ring
    refine (Finset.sum_congr rfl fun σ _ => hrew σ).trans sum_std_1222
  rw [h2]
  norm_num

private lemma sum_alpha_2122 :
    ∑ σ : Equiv.Perm (Fin 7),
      (Equiv.Perm.sign σ : ℂ) *
        (alpha2 ![stdFrame (σ 0), stdFrame (σ 1)] *
          dCoord 0 (stdFrame (σ 2)) *
          alpha1 ![stdFrame (σ 3), stdFrame (σ 4)] *
          alpha1 ![stdFrame (σ 5), stdFrame (σ 6)]) = 16 := by
  let τ : Equiv.Perm (Fin 7) :=
    Equiv.swap 0 2 * Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 5 *
      Equiv.swap 4 6 * Equiv.swap 0 1 * Equiv.swap 0 1
  -- Cyclic shift sending (0,1,2,3,4,5,6) -> (5,6,0,1,2,3,4), realized as (0 2 4 6 1 3 5)^{-1}:
  let ρ : Equiv.Perm (Fin 7) :=
    Equiv.swap 0 5 * Equiv.swap 5 3 * Equiv.swap 3 1 *
      Equiv.swap 1 6 * Equiv.swap 6 4 * Equiv.swap 4 2
  have _ := τ
  have hρsign : Equiv.Perm.sign ρ = 1 := by
    simp [ρ, map_mul]
  rw [← Equiv.sum_comp (Equiv.mulRight ρ)]
  have hrew : ∀ σ : Equiv.Perm (Fin 7),
      (Equiv.Perm.sign (σ * ρ) : ℂ) *
        (alpha2 ![stdFrame ((σ * ρ) 0), stdFrame ((σ * ρ) 1)] *
          dCoord 0 (stdFrame ((σ * ρ) 2)) *
          alpha1 ![stdFrame ((σ * ρ) 3), stdFrame ((σ * ρ) 4)] *
          alpha1 ![stdFrame ((σ * ρ) 5), stdFrame ((σ * ρ) 6)]) =
      (Equiv.Perm.sign σ : ℂ) *
        (dCoord 0 (stdFrame (σ 0)) *
          alpha1 ![stdFrame (σ 1), stdFrame (σ 2)] *
          alpha1 ![stdFrame (σ 3), stdFrame (σ 4)] *
          alpha2 ![stdFrame (σ 5), stdFrame (σ 6)]) := by
    intro σ
    have h0 : ρ 0 = 5 := by simp [ρ, Equiv.swap_apply_def]
    have h1 : ρ 1 = 6 := by simp [ρ, Equiv.swap_apply_def]
    have h2 : ρ 2 = 0 := by simp [ρ]
    have h3 : ρ 3 = 1 := by simp [ρ, Equiv.swap_apply_def]
    have h4 : ρ 4 = 2 := by simp [ρ, Equiv.swap_apply_def]
    have h5 : ρ 5 = 3 := by simp [ρ, Equiv.swap_apply_def]
    have h6 : ρ 6 = 4 := by simp [ρ, Equiv.swap_apply_def]
    have hs : ((Equiv.Perm.sign (σ * ρ) : ℤ) : ℂ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
      rw [map_mul, hρsign, mul_one]
    rw [hs]
    simp only [Equiv.Perm.mul_apply, h0, h1, h2, h3, h4, h5, h6]
    ring
  exact (Finset.sum_congr rfl fun σ _ => hrew σ).trans sum_alpha_1222

/-! ### Unfolding associative iterated `endWedge` at a point -/

private lemma comp_sum_left {ι : Type*} (S : Finset ι) (f : ι → (F2 →ₗ[ℂ] F2))
    (g : F2 →ₗ[ℂ] F2) : (∑ a ∈ S, f a).comp g = ∑ a ∈ S, (f a).comp g :=
  LinearMap.ext fun u => by simp [LinearMap.sum_apply]

private lemma comp_sum_right {ι : Type*} (S : Finset ι) (g : F2 →ₗ[ℂ] F2)
    (f : ι → (F2 →ₗ[ℂ] F2)) : g.comp (∑ a ∈ S, f a) = ∑ a ∈ S, g.comp (f a) :=
  LinearMap.ext fun u => by simp [LinearMap.sum_apply, map_sum]

private lemma endWedge_eq_zero_of_left {p q : ℕ}
    (α : EndForm 7 X7 E7 p) (β : EndForm 7 X7 E7 q) (x : X7)
    (v : Fin (p + q) → TangentSpace 𝓘(ℝ, Model 7) x)
    (h : ∀ σ : Equiv.Perm (Fin (p + q)), α x (fun i => v (σ (Fin.castAdd q i))) = 0) :
    endWedge α β x v = 0 :=
  smul_eq_zero_of_right _
    (Finset.sum_eq_zero fun σ _ => by rw [h σ, LinearMap.zero_comp, smul_zero])

private lemma endWedge_eq_zero_of_right {p q : ℕ}
    (α : EndForm 7 X7 E7 p) (β : EndForm 7 X7 E7 q) (x : X7)
    (v : Fin (p + q) → TangentSpace 𝓘(ℝ, Model 7) x)
    (h : ∀ σ : Equiv.Perm (Fin (p + q)), β x (fun j => v (σ (Fin.natAdd p j))) = 0) :
    endWedge α β x v = 0 :=
  smul_eq_zero_of_right _
    (Finset.sum_eq_zero fun σ _ => by rw [h σ, LinearMap.comp_zero, smul_zero])

private lemma endWedge_eq_zero_of_comp {p q : ℕ}
    (α : EndForm 7 X7 E7 p) (β : EndForm 7 X7 E7 q) (x : X7)
    (v : Fin (p + q) → TangentSpace 𝓘(ℝ, Model 7) x)
    (h : ∀ σ : Equiv.Perm (Fin (p + q)),
      (α x (fun i => v (σ (Fin.castAdd q i)))).comp (β x (fun j => v (σ (Fin.natAdd p j)))) = 0) :
    endWedge α β x v = 0 :=
  smul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ => by rw [h σ, smul_zero])

private lemma endWedge_congr_left {p q : ℕ}
    (α₁ α₂ : EndForm 7 X7 E7 p) (β : EndForm 7 X7 E7 q) (x : X7)
    (v : Fin (p + q) → TangentSpace 𝓘(ℝ, Model 7) x)
    (h : ∀ w, α₁ x w = α₂ x w) :
    endWedge α₁ β x v = endWedge α₂ β x v :=
  congrArg (fun S : F2 →ₗ[ℂ] F2 => (((p.factorial * q.factorial : ℕ) : ℂ))⁻¹ • S)
    (Finset.sum_congr rfl fun _ _ => congrArg _ (congrArg (fun T : F2 →ₗ[ℂ] F2 => T.comp _) (h _)))

private lemma endWedge_add_left {p q : ℕ}
    (α₁ α₂ : EndForm 7 X7 E7 p) (β : EndForm 7 X7 E7 q) (x : X7)
    (v : Fin (p + q) → TangentSpace 𝓘(ℝ, Model 7) x) :
    endWedge (fun y w => α₁ y w + α₂ y w) β x v = endWedge α₁ β x v + endWedge α₂ β x v := by
  unfold endWedge
  rw [← smul_add, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ => by rw [LinearMap.add_comp, smul_add])

private lemma zsmul_sign_eq {M : Type*} [AddCommGroup M] [Module ℂ M]
    (s : ℤˣ) (m : M) : (s : ℤ) • m = ((s : ℤ) : ℂ) • m := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp

private lemma endWedge_smul_left {p q : ℕ} (c : ℂ)
    (α : EndForm 7 X7 E7 p) (β : EndForm 7 X7 E7 q) (x : X7)
    (v : Fin (p + q) → TangentSpace 𝓘(ℝ, Model 7) x) :
    endWedge (fun y w => c • α y w) β x v = c • endWedge α β x v := by
  unfold endWedge
  rw [smul_comm]
  refine congrArg (fun S : F2 →ₗ[ℂ] F2 => (((p.factorial * q.factorial : ℕ) : ℂ))⁻¹ • S) ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [zsmul_sign_eq, LinearMap.smul_comp, smul_comm, ← zsmul_sign_eq]



private lemma endWedge_assoc_right {p q r : ℕ}
    (α : EndForm 7 X7 E7 p) (β : EndForm 7 X7 E7 q) (γ : EndForm 7 X7 E7 r)
    (x : X7) (v : Fin (p + q + r) → TangentSpace 𝓘(ℝ, Model 7) x) :
    endWedge (endWedge α β) γ x v =
      (((p.factorial * q.factorial * r.factorial : ℕ) : ℂ))⁻¹ •
        ∑ σ : Equiv.Perm (Fin (p + q + r)),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) •
            (((α x (fun i => v (σ (Fin.castAdd r (Fin.castAdd q i))))).comp
              (β x (fun j => v (σ (Fin.castAdd r (Fin.natAdd p j)))))).comp
              (γ x (fun l => v (σ (Fin.natAdd (p + q) l))))) := by
  simp only [endWedge, zsmul_sign_eq, LinearMap.smul_comp, comp_sum_left, smul_smul,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  let lift (τ : Equiv.Perm (Fin (p + q))) : Equiv.Perm (Fin (p + q + r)) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr τ (Equiv.refl (Fin r))).trans finSumFinEquiv)
  have hlift_sign : ∀ τ, Equiv.Perm.sign (lift τ) = Equiv.Perm.sign τ := by
    intro τ
    simp [lift, Equiv.Perm.sign_sumCongr]
  have hlift_L : ∀ τ (i : Fin (p + q)), lift τ (Fin.castAdd r i) = Fin.castAdd r (τ i) := by
    intro τ i; simp [lift]
  have hlift_R : ∀ τ (l : Fin r), lift τ (Fin.natAdd (p + q) l) = Fin.natAdd (p + q) l := by
    intro τ l; simp [lift]
  have hinner : ∀ τ : Equiv.Perm (Fin (p + q)),
      ∑ σ : Equiv.Perm (Fin (p + q + r)),
        ((((p + q).factorial * r.factorial : ℕ) : ℂ)⁻¹ *
          (((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ((((p.factorial * q.factorial : ℕ) : ℂ)⁻¹ * ((Equiv.Perm.sign τ : ℤ) : ℂ))))) •
          (((α x (fun i => v (σ (Fin.castAdd r (τ (Fin.castAdd q i)))))).comp
            (β x (fun j => v (σ (Fin.castAdd r (τ (Fin.natAdd p j))))))).comp
            (γ x (fun l => v (σ (Fin.natAdd (p + q) l))))) =
      ((((p + q).factorial : ℕ) : ℂ)⁻¹ *
        (((p.factorial * q.factorial * r.factorial : ℕ) : ℂ)⁻¹)) •
        ∑ ρ : Equiv.Perm (Fin (p + q + r)),
          ((Equiv.Perm.sign ρ : ℤ) : ℂ) •
            (((α x (fun i => v (ρ (Fin.castAdd r (Fin.castAdd q i))))).comp
              (β x (fun j => v (ρ (Fin.castAdd r (Fin.natAdd p j)))))).comp
              (γ x (fun l => v (ρ (Fin.natAdd (p + q) l))))) := by
    intro τ
    rw [← Equiv.sum_comp (Equiv.mulRight (lift τ)⁻¹), Finset.smul_sum]
    refine Finset.sum_congr rfl (fun ρ _ => ?_)
    have hL : ∀ i : Fin (p + q), (ρ * (lift τ)⁻¹) (Fin.castAdd r (τ i)) =
        ρ (Fin.castAdd r i) := by
      intro i
      simp [Equiv.Perm.mul_apply, ← hlift_L τ i]
    have hR : ∀ l : Fin r, (ρ * (lift τ)⁻¹) (Fin.natAdd (p + q) l) =
        ρ (Fin.natAdd (p + q) l) := by
      intro l
      have : (lift τ)⁻¹ (Fin.natAdd (p + q) l) = Fin.natAdd (p + q) l := by
        rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, hlift_R]
      exact congrArg ρ this
    have hsgn : ((Equiv.Perm.sign (ρ * (lift τ)⁻¹) : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) =
        ((Equiv.Perm.sign ρ : ℤ) : ℂ) := by
      rw [map_mul, map_inv, hlift_sign, Int.units_inv_eq_self]
      push_cast
      rw [mul_assoc]
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    dsimp only [Equiv.coe_mulRight]
    simp_rw [hL, hR]
    rw [smul_smul]
    congr 1
    calc ((((p + q).factorial * r.factorial : ℕ) : ℂ)⁻¹ *
          (((Equiv.Perm.sign (ρ * (lift τ)⁻¹) : ℤ) : ℂ) *
            ((((p.factorial * q.factorial : ℕ) : ℂ)⁻¹ * ((Equiv.Perm.sign τ : ℤ) : ℂ)))))
        = ((((p + q).factorial * r.factorial : ℕ) : ℂ)⁻¹ *
            (((p.factorial * q.factorial : ℕ) : ℂ)⁻¹)) *
          (((Equiv.Perm.sign (ρ * (lift τ)⁻¹) : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) := by
            ring
      _ = ((((p + q).factorial : ℕ) : ℂ)⁻¹ *
            (((p.factorial * q.factorial * r.factorial : ℕ) : ℂ)⁻¹)) *
          ((Equiv.Perm.sign ρ : ℤ) : ℂ) := by
            rw [hsgn]; push_cast; ring
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_mul]
  simp only [Finset.smul_sum, smul_smul]

private lemma endWedge_assoc_left {p q r : ℕ}
    (α : EndForm 7 X7 E7 p) (β : EndForm 7 X7 E7 q) (γ : EndForm 7 X7 E7 r)
    (x : X7) (v : Fin (p + (q + r)) → TangentSpace 𝓘(ℝ, Model 7) x) :
    endWedge α (endWedge β γ) x v =
      (((p.factorial * q.factorial * r.factorial : ℕ) : ℂ))⁻¹ •
        ∑ σ : Equiv.Perm (Fin (p + (q + r))),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) •
            ((α x (fun i => v (σ (Fin.castAdd (q + r) i)))).comp
              ((β x (fun j => v (σ (Fin.natAdd p (Fin.castAdd r j))))).comp
                (γ x (fun l => v (σ (Fin.natAdd p (Fin.natAdd q l))))))) := by
  simp only [endWedge, zsmul_sign_eq, LinearMap.comp_smul, comp_sum_right, smul_smul,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  let lift (τ : Equiv.Perm (Fin (q + r))) : Equiv.Perm (Fin (p + (q + r))) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin p)) τ).trans finSumFinEquiv)
  have hlift_sign : ∀ τ, Equiv.Perm.sign (lift τ) = Equiv.Perm.sign τ := by
    intro τ
    simp [lift, Equiv.Perm.sign_sumCongr]
  have hlift_L : ∀ τ (i : Fin p), lift τ (Fin.castAdd (q + r) i) = Fin.castAdd (q + r) i := by
    intro τ i; simp [lift]
  have hlift_R : ∀ τ (j : Fin (q + r)), lift τ (Fin.natAdd p j) = Fin.natAdd p (τ j) := by
    intro τ j; simp [lift]
  have hinner : ∀ τ : Equiv.Perm (Fin (q + r)),
      ∑ σ : Equiv.Perm (Fin (p + (q + r))),
        (((p.factorial * (q + r).factorial : ℕ) : ℂ)⁻¹ *
          (((Equiv.Perm.sign σ : ℤ) : ℂ) *
            (((q.factorial * r.factorial : ℕ) : ℂ)⁻¹ * ((Equiv.Perm.sign τ : ℤ) : ℂ)))) •
          ((α x (fun i => v (σ (Fin.castAdd (q + r) i)))).comp
            ((β x (fun j => v (σ (Fin.natAdd p (τ (Fin.castAdd r j)))))).comp
              (γ x (fun l => v (σ (Fin.natAdd p (τ (Fin.natAdd q l)))))))) =
      ((((q + r).factorial : ℕ) : ℂ)⁻¹ *
        (((p.factorial * q.factorial * r.factorial : ℕ) : ℂ)⁻¹)) •
        ∑ ρ : Equiv.Perm (Fin (p + (q + r))),
          ((Equiv.Perm.sign ρ : ℤ) : ℂ) •
            ((α x (fun i => v (ρ (Fin.castAdd (q + r) i)))).comp
              ((β x (fun j => v (ρ (Fin.natAdd p (Fin.castAdd r j))))).comp
                (γ x (fun l => v (ρ (Fin.natAdd p (Fin.natAdd q l))))))) := by
    intro τ
    rw [← Equiv.sum_comp (Equiv.mulRight (lift τ)⁻¹), Finset.smul_sum]
    refine Finset.sum_congr rfl (fun ρ _ => ?_)
    have hL : ∀ i : Fin p, (ρ * (lift τ)⁻¹) (Fin.castAdd (q + r) i) =
        ρ (Fin.castAdd (q + r) i) := by
      intro i
      have : (lift τ)⁻¹ (Fin.castAdd (q + r) i) = Fin.castAdd (q + r) i := by
        rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, hlift_L]
      exact congrArg ρ this
    have hR : ∀ j : Fin (q + r), (ρ * (lift τ)⁻¹) (Fin.natAdd p (τ j)) =
        ρ (Fin.natAdd p j) := by
      intro j
      simp [Equiv.Perm.mul_apply, ← hlift_R τ j]
    have hsgn : ((Equiv.Perm.sign (ρ * (lift τ)⁻¹) : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) =
        ((Equiv.Perm.sign ρ : ℤ) : ℂ) := by
      rw [map_mul, map_inv, hlift_sign, Int.units_inv_eq_self]
      push_cast
      rw [mul_assoc]
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    dsimp only [Equiv.coe_mulRight]
    simp_rw [hL, hR]
    rw [smul_smul]
    congr 1
    calc (((p.factorial * (q + r).factorial : ℕ) : ℂ)⁻¹ *
          (((Equiv.Perm.sign (ρ * (lift τ)⁻¹) : ℤ) : ℂ) *
            (((q.factorial * r.factorial : ℕ) : ℂ)⁻¹ * ((Equiv.Perm.sign τ : ℤ) : ℂ))))
        = (((p.factorial * (q + r).factorial : ℕ) : ℂ)⁻¹ *
            (((q.factorial * r.factorial : ℕ) : ℂ)⁻¹)) *
          (((Equiv.Perm.sign (ρ * (lift τ)⁻¹) : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) := by
            ring
      _ = ((((q + r).factorial : ℕ) : ℂ)⁻¹ *
            (((p.factorial * q.factorial * r.factorial : ℕ) : ℂ)⁻¹)) *
          ((Equiv.Perm.sign ρ : ℤ) : ℂ) := by
            rw [hsgn]; push_cast; ring
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_mul]
  simp only [Finset.smul_sum, smul_smul]

private lemma endWedge4_eq {p₁ p₂ p₃ p₄ : ℕ}
    (α₁ : EndForm 7 X7 E7 p₁) (α₂ : EndForm 7 X7 E7 p₂)
    (α₃ : EndForm 7 X7 E7 p₃) (α₄ : EndForm 7 X7 E7 p₄)
    (x : X7) (v : Fin (p₁ + p₂ + p₃ + p₄) → TangentSpace 𝓘(ℝ, Model 7) x) :
    endWedge (endWedge (endWedge α₁ α₂) α₃) α₄ x v =
      (((p₁.factorial * p₂.factorial * p₃.factorial * p₄.factorial : ℕ) : ℂ))⁻¹ •
        ∑ σ : Equiv.Perm (Fin (p₁ + p₂ + p₃ + p₄)),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) •
            ((((α₁ x (fun i =>
                v (σ (Fin.castAdd p₄ (Fin.castAdd p₃ (Fin.castAdd p₂ i)))))).comp
              (α₂ x (fun i =>
                v (σ (Fin.castAdd p₄ (Fin.castAdd p₃ (Fin.natAdd p₁ i))))))).comp
              (α₃ x (fun i =>
                v (σ (Fin.castAdd p₄ (Fin.natAdd (p₁ + p₂) i)))))).comp
              (α₄ x (fun i =>
                v (σ (Fin.natAdd (p₁ + p₂ + p₃) i))))) := by
  rw [endWedge_assoc_right (endWedge α₁ α₂) α₃ α₄]
  have h1 := endWedge_assoc_right α₁ α₂ (endWedge α₃ α₄)
  have _ := h1
  -- Apply `endWedge_assoc_right` on `(α₁ ∧ α₂)` and reindex by `S_{p₁+p₂}`:
  simp only [endWedge, zsmul_sign_eq, LinearMap.smul_comp, comp_sum_left, smul_smul,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  let lift (τ : Equiv.Perm (Fin (p₁ + p₂))) : Equiv.Perm (Fin (p₁ + p₂ + p₃ + p₄)) :=
    let τ' : Equiv.Perm (Fin (p₁ + p₂ + p₃)) :=
      finSumFinEquiv.symm.trans ((Equiv.sumCongr τ (Equiv.refl (Fin p₃))).trans finSumFinEquiv)
    finSumFinEquiv.symm.trans ((Equiv.sumCongr τ' (Equiv.refl (Fin p₄))).trans finSumFinEquiv)
  have hsign : ∀ τ, Equiv.Perm.sign (lift τ) = Equiv.Perm.sign τ := by
    intro τ
    simp [lift, Equiv.Perm.sign_sumCongr]
  have hinner : ∀ τ : Equiv.Perm (Fin (p₁ + p₂)),
      ∑ σ : Equiv.Perm (Fin (p₁ + p₂ + p₃ + p₄)),
        ((((p₁ + p₂).factorial * p₃.factorial * p₄.factorial : ℕ) : ℂ)⁻¹ *
          (((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ((((p₁.factorial * p₂.factorial : ℕ) : ℂ)⁻¹ * ((Equiv.Perm.sign τ : ℤ) : ℂ))))) •
          ((((α₁ x (fun i =>
              v (σ (Fin.castAdd p₄ (Fin.castAdd p₃ (τ (Fin.castAdd p₂ i))))))).comp
            (α₂ x (fun i =>
              v (σ (Fin.castAdd p₄ (Fin.castAdd p₃ (τ (Fin.natAdd p₁ i)))))))).comp
            (α₃ x (fun i => v (σ (Fin.castAdd p₄ (Fin.natAdd (p₁ + p₂) i)))))).comp
            (α₄ x (fun i => v (σ (Fin.natAdd (p₁ + p₂ + p₃) i))))) =
      ((((p₁ + p₂).factorial : ℕ) : ℂ)⁻¹ *
        (((p₁.factorial * p₂.factorial * p₃.factorial * p₄.factorial : ℕ) : ℂ)⁻¹)) •
        ∑ ρ : Equiv.Perm (Fin (p₁ + p₂ + p₃ + p₄)),
          ((Equiv.Perm.sign ρ : ℤ) : ℂ) •
            ((((α₁ x (fun i =>
                v (ρ (Fin.castAdd p₄ (Fin.castAdd p₃ (Fin.castAdd p₂ i)))))).comp
              (α₂ x (fun i =>
                v (ρ (Fin.castAdd p₄ (Fin.castAdd p₃ (Fin.natAdd p₁ i))))))).comp
              (α₃ x (fun i => v (ρ (Fin.castAdd p₄ (Fin.natAdd (p₁ + p₂) i)))))).comp
              (α₄ x (fun i => v (ρ (Fin.natAdd (p₁ + p₂ + p₃) i))))) := by
    intro τ
    rw [← Equiv.sum_comp (Equiv.mulRight (lift τ)⁻¹), Finset.smul_sum]
    refine Finset.sum_congr rfl (fun ρ _ => ?_)
    have hA : ∀ i : Fin (p₁ + p₂),
        (lift τ)⁻¹ (Fin.castAdd p₄ (Fin.castAdd p₃ (τ i))) =
          Fin.castAdd p₄ (Fin.castAdd p₃ i) := by
      intro i; rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; simp [lift]
    have hB : ∀ i : Fin p₃,
        (lift τ)⁻¹ (Fin.castAdd p₄ (Fin.natAdd (p₁ + p₂) i)) =
          Fin.castAdd p₄ (Fin.natAdd (p₁ + p₂) i) := by
      intro i; rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; simp [lift]
    have hC : ∀ i : Fin p₄,
        (lift τ)⁻¹ (Fin.natAdd (p₁ + p₂ + p₃) i) = Fin.natAdd (p₁ + p₂ + p₃) i := by
      intro i; rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; simp [lift]
    have hsgn : ((Equiv.Perm.sign (ρ * (lift τ)⁻¹) : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) =
        ((Equiv.Perm.sign ρ : ℤ) : ℂ) := by
      rw [map_mul, map_inv, hsign, Int.units_inv_eq_self]
      push_cast; rw [mul_assoc]
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    have hA' : ∀ i, (ρ * (lift τ)⁻¹) (Fin.castAdd p₄ (Fin.castAdd p₃ (τ i))) =
        ρ (Fin.castAdd p₄ (Fin.castAdd p₃ i)) := fun i => congrArg ρ (hA i)
    have hB' : ∀ i, (ρ * (lift τ)⁻¹) (Fin.castAdd p₄ (Fin.natAdd (p₁ + p₂) i)) =
        ρ (Fin.castAdd p₄ (Fin.natAdd (p₁ + p₂) i)) := fun i => congrArg ρ (hB i)
    have hC' : ∀ i, (ρ * (lift τ)⁻¹) (Fin.natAdd (p₁ + p₂ + p₃) i) =
        ρ (Fin.natAdd (p₁ + p₂ + p₃) i) := fun i => congrArg ρ (hC i)
    dsimp only [Equiv.coe_mulRight]
    simp_rw [hA', hB', hC']
    rw [smul_smul]
    congr 1
    calc ((((p₁ + p₂).factorial * p₃.factorial * p₄.factorial : ℕ) : ℂ)⁻¹ *
          (((Equiv.Perm.sign (ρ * (lift τ)⁻¹) : ℤ) : ℂ) *
            ((((p₁.factorial * p₂.factorial : ℕ) : ℂ)⁻¹ * ((Equiv.Perm.sign τ : ℤ) : ℂ)))))
        = ((((p₁ + p₂).factorial * p₃.factorial * p₄.factorial : ℕ) : ℂ)⁻¹ *
            (((p₁.factorial * p₂.factorial : ℕ) : ℂ)⁻¹)) *
          (((Equiv.Perm.sign (ρ * (lift τ)⁻¹) : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) := by
            ring
      _ = ((((p₁ + p₂).factorial : ℕ) : ℂ)⁻¹ *
            (((p₁.factorial * p₂.factorial * p₃.factorial * p₄.factorial : ℕ) : ℂ)⁻¹)) *
          ((Equiv.Perm.sign ρ : ℤ) : ℂ) := by
            rw [hsgn]; push_cast; ring
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_mul]
  simp only [Finset.smul_sum, smul_smul]

private lemma endWedge4_cast {p₁ p₂ p₃ p₄ k : ℕ} (hk : p₁ + p₂ + p₃ + p₄ = k)
    (α₁ : EndForm 7 X7 E7 p₁) (α₂ : EndForm 7 X7 E7 p₂)
    (α₃ : EndForm 7 X7 E7 p₃) (α₄ : EndForm 7 X7 E7 p₄)
    (x : X7) (v : Fin k → TangentSpace 𝓘(ℝ, Model 7) x) :
    endWedge (endWedge (endWedge α₁ α₂) α₃) α₄ x (fun i => v (Fin.cast hk i)) =
      (((p₁.factorial * p₂.factorial * p₃.factorial * p₄.factorial : ℕ) : ℂ))⁻¹ •
        ∑ σ : Equiv.Perm (Fin k),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) •
            ((((α₁ x (fun i =>
                v (σ (Fin.cast hk (Fin.castAdd p₄ (Fin.castAdd p₃ (Fin.castAdd p₂ i))))))).comp
              (α₂ x (fun i =>
                v (σ (Fin.cast hk (Fin.castAdd p₄ (Fin.castAdd p₃ (Fin.natAdd p₁ i)))))))).comp
              (α₃ x (fun i =>
                v (σ (Fin.cast hk (Fin.castAdd p₄ (Fin.natAdd (p₁ + p₂) i))))))).comp
              (α₄ x (fun i =>
                v (σ (Fin.cast hk (Fin.natAdd (p₁ + p₂ + p₃) i)))))) := by
  subst hk
  exact endWedge4_eq α₁ α₂ α₃ α₄ x v

private lemma trace_endWedge4_cast {p₁ p₂ p₃ p₄ k : ℕ} (hk : p₁ + p₂ + p₃ + p₄ = k)
    (α₁ : EndForm 7 X7 E7 p₁) (α₂ : EndForm 7 X7 E7 p₂)
    (α₃ : EndForm 7 X7 E7 p₃) (α₄ : EndForm 7 X7 E7 p₄)
    (x : X7) (v : Fin k → TangentSpace 𝓘(ℝ, Model 7) x) :
    LinearMap.trace ℂ F2
      (endWedge (endWedge (endWedge α₁ α₂) α₃) α₄ x (fun i => v (Fin.cast hk i))) =
      (((p₁.factorial * p₂.factorial * p₃.factorial * p₄.factorial : ℕ) : ℂ))⁻¹ *
        ∑ σ : Equiv.Perm (Fin k),
          LinearMap.trace ℂ F2
            (((Equiv.Perm.sign σ : ℤ) : ℂ) •
              ((((α₁ x (fun i =>
                  v (σ (Fin.cast hk (Fin.castAdd p₄ (Fin.castAdd p₃ (Fin.castAdd p₂ i))))))).comp
                (α₂ x (fun i =>
                  v (σ (Fin.cast hk (Fin.castAdd p₄ (Fin.castAdd p₃ (Fin.natAdd p₁ i)))))))).comp
                (α₃ x (fun i =>
                  v (σ (Fin.cast hk (Fin.castAdd p₄ (Fin.natAdd (p₁ + p₂) i))))))).comp
                (α₄ x (fun i =>
                  v (σ (Fin.cast hk (Fin.natAdd (p₁ + p₂ + p₃) i))))))) := by
  rw [endWedge4_cast hk, map_smul, map_sum, smul_eq_mul]

private lemma trace_endWedge4_eq7 {p₁ p₂ p₃ p₄ : ℕ} (hk : p₁ + p₂ + p₃ + p₄ = 7)
    (α₁ : EndForm 7 X7 E7 p₁) (α₂ : EndForm 7 X7 E7 p₂)
    (α₃ : EndForm 7 X7 E7 p₃) (α₄ : EndForm 7 X7 E7 p₄)
    (v : Fin (p₁ + p₂ + p₃ + p₄) → TangentSpace 𝓘(ℝ, Model 7) (0 : X7))
    (hv : ∀ i, v i = stdFrame0 (Fin.cast hk i)) :
    LinearMap.trace ℂ F2 (endWedge (endWedge (endWedge α₁ α₂) α₃) α₄ 0 v) =
      (((p₁.factorial * p₂.factorial * p₃.factorial * p₄.factorial : ℕ) : ℂ))⁻¹ *
        ∑ σ : Equiv.Perm (Fin 7),
          LinearMap.trace ℂ F2
            (((Equiv.Perm.sign σ : ℤ) : ℂ) •
              ((((α₁ 0 (fun i =>
                  stdFrame0 (σ (Fin.cast hk (Fin.castAdd p₄ (Fin.castAdd p₃
                    (Fin.castAdd p₂ i))))))).comp
                (α₂ 0 (fun i =>
                  stdFrame0 (σ (Fin.cast hk (Fin.castAdd p₄ (Fin.castAdd p₃
                    (Fin.natAdd p₁ i)))))))).comp
                (α₃ 0 (fun i =>
                  stdFrame0 (σ (Fin.cast hk (Fin.castAdd p₄ (Fin.natAdd (p₁ + p₂) i))))))).comp
                (α₄ 0 (fun i =>
                  stdFrame0 (σ (Fin.cast hk (Fin.natAdd (p₁ + p₂ + p₃) i))))))) := by
  rw [show v = fun i => stdFrame0 (Fin.cast hk i) from funext hv]
  exact trace_endWedge4_cast hk α₁ α₂ α₃ α₄ 0 stdFrame0

private lemma endWedge_zero_left {q : ℕ} (α : EndForm 7 X7 E7 0) (β : EndForm 7 X7 E7 q)
    (hβ : ∀ x v (σ : Equiv.Perm (Fin q)), β x (v ∘ σ) = (Equiv.Perm.sign σ : ℤ) • β x v)
    (x : X7) (v : Fin (0 + q) → TangentSpace 𝓘(ℝ, Model 7) x) :
    endWedge α β x v = (α x Fin.elim0).comp (β x (fun j => v (Fin.natAdd 0 j))) := by
  simp only [endWedge, Nat.factorial_zero, one_mul]
  let e : Fin q ≃ Fin (0 + q) :=
    { toFun := Fin.natAdd 0
      invFun := Fin.cast (Nat.zero_add q)
      left_inv := fun j => by ext; simp
      right_inv := fun j => by ext; simp }
  have hterm : ∀ σ : Equiv.Perm (Fin (0 + q)),
      (Equiv.Perm.sign σ : ℤ) •
        ((α x (fun i => v (σ (Fin.castAdd q i)))).comp
          (β x (fun j => v (σ (Fin.natAdd 0 j))))) =
      (α x Fin.elim0).comp (β x (fun j => v (Fin.natAdd 0 j))) := by
    intro σ
    let σ' : Equiv.Perm (Fin q) := e.symm.permCongr σ
    have hfun : (fun j : Fin q => v (σ (Fin.natAdd 0 j))) =
        (fun j : Fin q => v (Fin.natAdd 0 j)) ∘ σ' := by
      ext j; simp [σ', e]
    have ha : (fun i : Fin 0 => v (σ (Fin.castAdd q i))) = Fin.elim0 := by
      ext i; exact Fin.elim0 i
    have hs : Equiv.Perm.sign σ' = Equiv.Perm.sign σ :=
      Equiv.Perm.sign_permCongr e.symm σ
    rw [ha, hfun, hβ, hs, LinearMap.comp_smul, smul_smul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Nat.zero_add,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)), one_smul]

private lemma endWedge_zero_right {p : ℕ} (α : EndForm 7 X7 E7 p) (β : EndForm 7 X7 E7 0)
    (hα : ∀ x v (σ : Equiv.Perm (Fin p)), α x (v ∘ σ) = (Equiv.Perm.sign σ : ℤ) • α x v)
    (x : X7) (v : Fin (p + 0) → TangentSpace 𝓘(ℝ, Model 7) x) :
    endWedge α β x v = (α x (fun i => v (Fin.castAdd 0 i))).comp (β x Fin.elim0) := by
  simp only [endWedge, Nat.factorial_zero, mul_one]
  have hterm : ∀ σ : Equiv.Perm (Fin (p + 0)),
      (Equiv.Perm.sign σ : ℤ) •
        ((α x (fun i => v (σ (Fin.castAdd 0 i)))).comp
          (β x (fun j => v (σ (Fin.natAdd p j))))) =
      (α x (fun i => v (Fin.castAdd 0 i))).comp (β x Fin.elim0) := by
    intro σ
    have hb : (fun j : Fin 0 => v (σ (Fin.natAdd p j))) = Fin.elim0 := by
      ext j; exact Fin.elim0 j
    have hfun : (fun i : Fin p => v (σ (Fin.castAdd 0 i))) = v ∘ σ := rfl
    rw [hb, hfun, hα x v σ, LinearMap.smul_comp, smul_smul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Nat.add_zero,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)), one_smul]

private lemma endWedge_skew {p q : ℕ} (α : EndForm 7 X7 E7 p) (β : EndForm 7 X7 E7 q)
    (x : X7) (v : Fin (p + q) → TangentSpace 𝓘(ℝ, Model 7) x) (τ : Equiv.Perm (Fin (p + q))) :
    endWedge α β x (v ∘ τ) = (Equiv.Perm.sign τ : ℤ) • endWedge α β x v := by
  unfold endWedge
  rw [zsmul_sign_eq, smul_comm]
  refine congrArg (fun S : F2 →ₗ[ℂ] F2 => (((p.factorial * q.factorial : ℕ) : ℂ))⁻¹ • S) ?_
  rw [Finset.smul_sum, ← Equiv.sum_comp (Equiv.mulLeft τ⁻¹)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  dsimp only [Equiv.coe_mulLeft]
  rw [zsmul_sign_eq, zsmul_sign_eq, smul_smul,
    show ((Equiv.Perm.sign (τ⁻¹ * σ) : ℤ) : ℂ) =
      ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) by
      rw [map_mul, map_inv, Int.units_inv_eq_self]; push_cast; rfl]
  have hcan : ∀ a, (v ∘ τ) ((τ⁻¹ * σ) a) = v (σ a) :=
    fun a => congrArg v (Equiv.apply_symm_apply τ (σ a))
  exact congrArg (fun T : F2 →ₗ[ℂ] F2 =>
    (((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ)) • T)
    (congrArg₂ LinearMap.comp (congrArg (α x) (funext fun _ => hcan _))
      (congrArg (β x) (funext fun _ => hcan _)))

private lemma endWedge_assoc {a b c : ℕ}
    (α : EndForm 7 X7 E7 a) (β : EndForm 7 X7 E7 b) (δ : EndForm 7 X7 E7 c) (x : X7)
    (w : Fin (a + b + c) → TangentSpace 𝓘(ℝ, Model 7) x) :
    endWedge α (endWedge β δ) x (fun i => w (Fin.cast (Nat.add_assoc a b c).symm i)) =
      endWedge (endWedge α β) δ x w := by
  rw [endWedge_assoc_left, endWedge_assoc_right]
  refine congrArg (fun S : F2 →ₗ[ℂ] F2 =>
    (((a.factorial * b.factorial * c.factorial : ℕ) : ℂ))⁻¹ • S) ?_
  let e : Fin (a + (b + c)) ≃ Fin (a + b + c) := finCongr (Nat.add_assoc a b c).symm
  rw [← Equiv.sum_comp (Equiv.permCongr e.symm)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Equiv.Perm.sign_permCongr]
  refine congrArg (fun T : F2 →ₗ[ℂ] F2 => ((Equiv.Perm.sign σ : ℤ) : ℂ) • T) ?_
  have hA : (fun i : Fin a => w (Fin.cast (Nat.add_assoc a b c).symm
      ((Equiv.permCongr e.symm σ) (Fin.castAdd (b + c) i)))) =
      (fun i => w (σ (Fin.castAdd c (Fin.castAdd b i)))) :=
    funext fun i => congrArg w (by simp [e, Equiv.permCongr_apply]; exact Fin.ext rfl)
  have hB : (fun j : Fin b => w (Fin.cast (Nat.add_assoc a b c).symm
      ((Equiv.permCongr e.symm σ) (Fin.natAdd a (Fin.castAdd c j))))) =
      (fun j => w (σ (Fin.castAdd c (Fin.natAdd a j)))) :=
    funext fun j => congrArg w (by simp [e, Equiv.permCongr_apply]; exact Fin.ext rfl)
  have hC : (fun l : Fin c => w (Fin.cast (Nat.add_assoc a b c).symm
      ((Equiv.permCongr e.symm σ) (Fin.natAdd a (Fin.natAdd b l))))) =
      (fun l => w (σ (Fin.natAdd (a + b) l))) :=
    funext fun l => congrArg w (by
      simp [e, Equiv.permCongr_apply]; exact Fin.ext (by dsimp; omega))
  rw [hA, hB, hC, LinearMap.comp_assoc]

private lemma endWedge_cast_arg {p q k : ℕ} (hk : p + q = k)
    (α : EndForm 7 X7 E7 p) (β : EndForm 7 X7 E7 q) (x : X7)
    (v : Fin k → TangentSpace 𝓘(ℝ, Model 7) x)
    (w : Fin (p + q) → TangentSpace 𝓘(ℝ, Model 7) x)
    (hw : w = fun i => v (Fin.cast hk i)) :
    endWedge α β x w = endWedge α β x (fun i => v (Fin.cast hk i)) :=
  congrArg (endWedge α β x) hw

private lemma endWedge_cw_cast {p₁ p₂ p₃ p₄ k : ℕ}
    (hk1 : p₁ + (p₂ + p₃ + p₄) = k) (hk2 : p₁ + p₂ + p₃ + p₄ = k)
    (α₁ : EndForm 7 X7 E7 p₁) (α₂ : EndForm 7 X7 E7 p₂)
    (α₃ : EndForm 7 X7 E7 p₃) (α₄ : EndForm 7 X7 E7 p₄)
    (x : X7) (v : Fin k → TangentSpace 𝓘(ℝ, Model 7) x) :
    endWedge α₁ (endWedge (endWedge α₂ α₃) α₄) x (fun i => v (Fin.cast hk1 i)) =
      endWedge (endWedge (endWedge α₁ α₂) α₃) α₄ x (fun i => v (Fin.cast hk2 i)) := by
  subst hk2
  have h1 := endWedge_assoc α₁ (endWedge α₂ α₃) α₄ x
    (fun i => v (Fin.cast (show p₁ + (p₂ + p₃) + p₄ = p₁ + p₂ + p₃ + p₄ by omega) i))
  have hcast : ∀ {a b : ℕ} (ha : a = b) (β₁ : EndForm 7 X7 E7 a) (β₂ : EndForm 7 X7 E7 b)
      (hc : a + p₄ = b + p₄) (u : Fin (b + p₄) → TangentSpace 𝓘(ℝ, Model 7) x),
      (∀ (w : Fin b → TangentSpace 𝓘(ℝ, Model 7) x),
        β₁ x (fun i => w (Fin.cast ha i)) = β₂ x w) →
      endWedge β₁ α₄ x (fun i => u (Fin.cast hc i)) = endWedge β₂ α₄ x u := by
    intro a b ha β₁ β₂ hc u hβ; cases ha
    simp only [Fin.cast_eq_self] at hβ ⊢
    exact endWedge_congr_left β₁ β₂ α₄ x u hβ
  have h2 := hcast (Nat.add_assoc p₁ p₂ p₃).symm (endWedge α₁ (endWedge α₂ α₃))
    (endWedge (endWedge α₁ α₂) α₃) (by omega) v (fun w => endWedge_assoc α₁ α₂ α₃ x w)
  have h0 : endWedge α₁ (endWedge (endWedge α₂ α₃) α₄) x (fun i => v (Fin.cast hk1 i)) =
      endWedge α₁ (endWedge (endWedge α₂ α₃) α₄) x
        (fun i => v (Fin.cast (show p₁ + (p₂ + p₃) + p₄ = p₁ + p₂ + p₃ + p₄ by omega)
          (Fin.cast (Nat.add_assoc p₁ (p₂ + p₃) p₄).symm i))) :=
    congrArg (endWedge α₁ (endWedge (endWedge α₂ α₃) α₄) x) (funext fun _ => rfl)
  exact (h0.trans h1).trans h2

/-! ### Step 1: Evaluation of `chernWeilTransgression conn1 conn2 7 0 stdFrame0 = -1/36` -/

private lemma trace_affPow3 (a₁ a₂ b₁ b₂ c₁ c₂ d : ℂ) :
    LinearMap.trace ℂ F2
      ((d • matE3).comp
        (((a₁ • matE1 + a₂ • matE2).comp (b₁ • matE1 + b₂ • matE2)).comp
          (c₁ • matE1 + c₂ • matE2))) =
      d * a₁ * b₁ * c₂ := by
  simp only [LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul,
    matE1_comp_E1, matE1_comp_E2, matE2_comp_E1, matE2_comp_E2, matE3_comp_E1, smul_zero,
    add_zero, zero_add, smul_smul, map_add, map_smul, trace_matE3,
    trace_matE3_comp_E2, smul_eq_mul, mul_zero, mul_one]
  ring

private lemma chernWeil_eval :
    chernWeilTransgression conn1 conn2 7 0 stdFrame0 = -(1 / 36 : ℂ) := by
  have hcw_odd : ∀ (m : ℕ) (hm : 1 + 2 * m = 7),
      (if h : 1 + 2 * m = 7 then
        ∫ s in (0 : ℝ)..1,
          ((-1 : ℂ) ^ m / (m.factorial : ℂ)) *
            traceForm (endWedge (connDiffForm conn1 conn2)
              (endWedgePow (affineCurvatureForm conn1 conn2 s) m)) 0
              (fun i => stdFrame0 (Fin.cast h i))
      else 0) =
      ∫ s in (0 : ℝ)..1,
        ((-1 : ℂ) ^ m / (m.factorial : ℂ)) *
          traceForm (endWedge (connDiffForm conn1 conn2)
            (endWedgePow (affineCurvatureForm conn1 conn2 s) m)) 0
            (fun i => stdFrame0 (Fin.cast hm i)) := fun m hm => dif_pos hm
  have hk : 1 + 2 * (7 / 2) = 7 := rfl
  unfold chernWeilTransgression
  rw [hcw_odd (7 / 2) hk]
  have hint : ∀ s : ℝ,
      ((-1 : ℂ) ^ (3 : ℕ) / ((Nat.factorial 3 : ℕ) : ℂ)) *
        traceForm
          (endWedge (connDiffForm conn1 conn2)
            (endWedgePow (affineCurvatureForm conn1 conn2 s) 3))
          0 (fun i => stdFrame0 (Fin.cast (show 1 + 2 * 3 = 7 by omega) i)) =
      (-(1 / 3 : ℂ)) * (((1 - s) ^ 2 * s : ℝ) : ℂ) := by
    intro s
    let γ := affineCurvatureForm conn1 conn2 s
    have hγskew : ∀ y w (σ : Equiv.Perm (Fin 2)), γ y (w ∘ σ) = (Equiv.Perm.sign σ : ℤ) • γ y w :=
      fun y w σ => by
        simpa [γ, affineCurvatureForm_eq s] using (isAlternating_curvOp (1 - s) s s).2 y w σ
    have hpow1 : endWedgePow γ 1 = γ := by
      funext y w
      change endWedge (fun _ _ => LinearMap.id) γ y w = γ y w
      rw [endWedge_zero_left _ _ hγskew, LinearMap.id_comp]
      congr 1; ext j; exact congrArg w (Fin.ext (Nat.zero_add j.1))
    have hpow3 : endWedgePow γ 3 = endWedge (endWedge γ γ) γ := by
      change endWedge (endWedge (endWedgePow γ 1) γ) γ = _
      rw [hpow1]
    have h7b : 1 + 2 + 2 + 2 = 7 := by omega
    unfold traceForm
    rw [hpow3,
      endWedge_cw_cast (show 1 + (2 + 2 + 2) = 7 by omega) h7b
        (connDiffForm conn1 conn2) γ γ γ 0 stdFrame0,
      trace_endWedge4_cast h7b (connDiffForm conn1 conn2) γ γ γ 0 stdFrame0]
    have htr : ∀ σ : Equiv.Perm (Fin 7),
        LinearMap.trace ℂ F2
          (((Equiv.Perm.sign σ : ℤ) : ℂ) •
            ((((connDiffForm conn1 conn2 0 (fun i => stdFrame0 (σ (Fin.cast h7b
                (Fin.castAdd 2 (Fin.castAdd 2 (Fin.castAdd 2 i))))))).comp
              (γ 0 (fun i => stdFrame0 (σ (Fin.cast h7b
                (Fin.castAdd 2 (Fin.castAdd 2 (Fin.natAdd 1 i)))))))).comp
              (γ 0 (fun i => stdFrame0 (σ (Fin.cast h7b
                (Fin.castAdd 2 (Fin.natAdd (1 + 2) i))))))).comp
              (γ 0 (fun i => stdFrame0 (σ (Fin.cast h7b
                (Fin.natAdd (1 + 2 + 2) i))))))) =
        (((1 - s) ^ 2 * s : ℝ) : ℂ) *
          ((Equiv.Perm.sign σ : ℂ) *
            (dCoord 0 (stdFrame (σ 0)) *
              alpha1 ![stdFrame (σ 1), stdFrame (σ 2)] *
              alpha1 ![stdFrame (σ 3), stdFrame (σ 4)] *
              alpha2 ![stdFrame (σ 5), stdFrame (σ 6)])) := fun σ => by
      have hf0 : (fun i : Fin 1 => stdFrame0 (σ (Fin.cast h7b
          (Fin.castAdd 2 (Fin.castAdd 2 (Fin.castAdd 2 i)))))) = ![stdFrame0 (σ 0)] :=
        funext fun i => by fin_cases i; rfl
      have hf1 : (fun i : Fin 2 => stdFrame0 (σ (Fin.cast h7b
          (Fin.castAdd 2 (Fin.castAdd 2 (Fin.natAdd 1 i)))))) =
          ![stdFrame0 (σ 1), stdFrame0 (σ 2)] := funext fun i => by fin_cases i <;> rfl
      have hf2 : (fun i : Fin 2 => stdFrame0 (σ (Fin.cast h7b
          (Fin.castAdd 2 (Fin.natAdd (1 + 2) i))))) =
          ![stdFrame0 (σ 3), stdFrame0 (σ 4)] := funext fun i => by fin_cases i <;> rfl
      have hf3 : (fun i : Fin 2 => stdFrame0 (σ (Fin.cast h7b
          (Fin.natAdd (1 + 2 + 2) i)))) =
          ![stdFrame0 (σ 5), stdFrame0 (σ 6)] := funext fun i => by fin_cases i <;> rfl
      rw [hf0, hf1, hf2, hf3, LinearMap.comp_assoc, LinearMap.comp_assoc,
        ← LinearMap.comp_assoc (γ 0 _), map_smul, smul_eq_mul, connDiff_zero]
      simp only [γ, affCurv_zero, trace_affPow3, Matrix.cons_val_zero]
      change ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          (dCoord 0 (stdFrame (σ 0)) *
            (((1 - s : ℝ) : ℂ) * alpha1 ![stdFrame (σ 1), stdFrame (σ 2)]) *
            (((1 - s : ℝ) : ℂ) * alpha1 ![stdFrame (σ 3), stdFrame (σ 4)]) *
            ((s : ℂ) * alpha2 ![stdFrame (σ 5), stdFrame (σ 6)])) = _
      push_cast; ring
    rw [Finset.sum_congr rfl fun σ _ => htr σ, ← Finset.mul_sum, sum_alpha_1222]
    have hfac : Nat.factorial 1 * Nat.factorial 2 * Nat.factorial 2 * Nat.factorial 2 = 8 := rfl
    have h3f : Nat.factorial 3 = 6 := rfl
    rw [hfac, h3f]; push_cast; ring
  have hcongr : (∫ s in (0 : ℝ)..1,
      ((-1 : ℂ) ^ (7 / 2) / ((7 / 2).factorial : ℂ)) *
        traceForm (endWedge (connDiffForm conn1 conn2)
          (endWedgePow (affineCurvatureForm conn1 conn2 s) (7 / 2))) 0
          (fun i => stdFrame0 (Fin.cast hk i))) =
      ∫ s in (0 : ℝ)..1, (-(1 / 3 : ℂ)) * (((1 - s) ^ 2 * s : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun s _ => ?_
    have htf : ∀ {m : ℕ} (hm : m = 3) (hc : 1 + 2 * m = 7),
        ((-1 : ℂ) ^ m / (m.factorial : ℂ)) *
          traceForm (endWedge (connDiffForm conn1 conn2)
            (endWedgePow (affineCurvatureForm conn1 conn2 s) m)) 0
            (fun i => stdFrame0 (Fin.cast hc i)) =
        ((-1 : ℂ) ^ (3 : ℕ) / ((Nat.factorial 3 : ℕ) : ℂ)) *
          traceForm (endWedge (connDiffForm conn1 conn2)
            (endWedgePow (affineCurvatureForm conn1 conn2 s) 3)) 0
            (fun i => stdFrame0 (Fin.cast (show 1 + 2 * 3 = 7 by omega) i)) := by
      intro m hm hc; subst hm; rfl
    exact (htf rfl hk).trans (hint s)
  rw [hcongr]
  rw [intervalIntegral.integral_const_mul]
  have hreal : ∫ s in (0 : ℝ)..1, (((1 - s) ^ 2 * s : ℝ) : ℂ) =
      (((∫ s in (0 : ℝ)..1, (1 - s) ^ 2 * s : ℝ) : ℂ)) :=
    intervalIntegral.integral_ofReal
  rw [hreal]
  have hint_poly : (∫ s in (0 : ℝ)..1, (1 - s) ^ 2 * s) = 1 / 12 := by
    have heq : (fun s : ℝ => (1 - s) ^ 2 * s) = fun s => s - 2 * s ^ 2 + s ^ 3 := by
      ext s; ring
    rw [heq]
    have hF : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => x ^ 2 / 2 - 2 * (x ^ 3 / 3) + x ^ 4 / 4)
          (s - 2 * s ^ 2 + s ^ 3) s := by
      intro s _
      have h2 := (hasDerivAt_pow 2 s).div_const 2
      have h3 := ((hasDerivAt_pow 3 s).div_const 3).const_mul 2
      have h4 := (hasDerivAt_pow 4 s).div_const 4
      have h234 : HasDerivAt (fun x : ℝ => x ^ 2 / 2 - 2 * (x ^ 3 / 3) + x ^ 4 / 4)
          ((2 : ℕ) * s ^ (2 - 1) / 2 - 2 * ((3 : ℕ) * s ^ (3 - 1) / 3) +
            (4 : ℕ) * s ^ (4 - 1) / 4) s := (h2.sub h3).add h4
      exact h234.congr_deriv (by push_cast; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous (fun s : ℝ => s - 2 * s ^ 2 + s ^ 3)).intervalIntegrable 0 1)]
    norm_num
  rw [hint_poly]
  push_cast; norm_num

/-! ### Step 2: Evaluation of `superTransgression conn1 conn2 7 0 stdFrame0 = -1/24` -/

/-- Positive-degree part `N_t = -√t [∇, D] - ∇²` of `-𝔸_t² = (-t) · 1 + N_t`. -/
private noncomputable def redCurv (t : ℝ) : SuperEndForm 7 X7 E7
  | 1, i, j =>
    if i = 0 ∧ j = 1 then fun x v => (Real.sqrt t : ℂ) • connDiffForm conn1 conn2 x v
    else if i = 1 ∧ j = 0 then fun x v => (-(Real.sqrt t : ℂ)) • connDiffForm conn1 conn2 x v
    else 0
  | 2, i, j =>
    if i = 0 ∧ j = 0 then -curvatureForm conn1
    else if i = 1 ∧ j = 1 then -curvatureForm conn2
    else 0
  | 0, _, _ => 0
  | _ + 3, _, _ => 0

private lemma superMul_term {Φ Ψ : SuperEndForm 7 X7 E7} {k p q : ℕ} (hpq : p + q = k)
    (pIdx : Fin (k + 1)) (hp : pIdx.1 = p) (i j l : Fin 2) (x : X7)
    (v : Fin k → TangentSpace 𝓘(ℝ, Model 7) x) :
    (if i = l then (1 : ℂ) else (-1 : ℂ) ^ (k - pIdx.1)) •
      endWedge (Φ pIdx.1 i l) (Ψ (k - pIdx.1) l j) x
        (fun idx => v (Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ pIdx.2)) idx)) =
    (if i = l then (1 : ℂ) else (-1 : ℂ) ^ q) •
      endWedge (Φ p i l) (Ψ q l j) x (fun idx => v (Fin.cast hpq idx)) := by
  rcases pIdx with ⟨pv, plt⟩
  dsimp only at hp ⊢
  subst pv
  have hq : k - p = q := by omega
  subst q
  rfl

private def IsSkewSuper (Φ : SuperEndForm 7 X7 E7) : Prop :=
  ∀ k i j x v (σ : Equiv.Perm (Fin k)),
    Φ k i j x (v ∘ σ) = (Equiv.Perm.sign σ : ℤ) • Φ k i j x v

private lemma isSkewSuper_superOne : IsSkewSuper (superOne (n := 7) (X := X7) (E := E7)) := by
  intro k i j x v σ
  cases k with
  | zero => rw [Subsingleton.elim σ 1]; simp
  | succ k => simp [superOne]

private lemma isSkewSuper_mul {Φ Ψ : SuperEndForm 7 X7 E7} :
    IsSkewSuper (superMul Φ Ψ) := by
  intro k i j x v σ
  unfold superMul; rw [zsmul_sign_eq, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  have hpq : p.1 + (k - p.1) = k := Nat.add_sub_of_le (Nat.le_of_lt_succ p.2)
  let e : Fin (p.1 + (k - p.1)) ≃ Fin k := finCongr hpq
  let σ' : Equiv.Perm (Fin (p.1 + (k - p.1))) := e.symm.permCongr σ
  have hfun : (fun idx => v (σ (Fin.cast hpq idx))) =
      (fun idx => v (Fin.cast hpq idx)) ∘ σ' := by ext idx; simp [σ', e]
  have hsgn : Equiv.Perm.sign σ' = Equiv.Perm.sign σ := Equiv.Perm.sign_permCongr e.symm σ
  have hw : endWedge (Φ p.1 i l) (Ψ (k - p.1) l j) x
      (fun idx => (v ∘ σ) (Fin.cast hpq idx)) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) •
        endWedge (Φ p.1 i l) (Ψ (k - p.1) l j) x (fun idx => v (Fin.cast hpq idx)) := by
    rw [show (fun idx => (v ∘ σ) (Fin.cast hpq idx)) =
        (fun idx => v (Fin.cast hpq idx)) ∘ σ' from hfun,
      endWedge_skew, hsgn, zsmul_sign_eq]
  rw [hw, smul_comm]

private lemma isSkewSuper_pow (Φ : SuperEndForm 7 X7 E7) : ∀ r, IsSkewSuper (superPow Φ r)
  | 0 => isSkewSuper_superOne
  | _ + 1 => isSkewSuper_mul

private lemma superMul_add_right (Φ Ψ₁ Ψ₂ : SuperEndForm 7 X7 E7) (k : ℕ) (i j : Fin 2)
    (x : X7) (v : Fin k → TangentSpace 𝓘(ℝ, Model 7) x) :
    superMul Φ (fun d a b y w => Ψ₁ d a b y w + Ψ₂ d a b y w) k i j x v =
      superMul Φ Ψ₁ k i j x v + superMul Φ Ψ₂ k i j x v := by
  unfold superMul; simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun l _ => ?_))
  rw [← smul_add]
  congr 1
  simp [endWedge, LinearMap.comp_add, Finset.sum_add_distrib, smul_add]

private lemma superMul_add_left (Φ₁ Φ₂ Ψ : SuperEndForm 7 X7 E7) (k : ℕ) (i j : Fin 2)
    (x : X7) (v : Fin k → TangentSpace 𝓘(ℝ, Model 7) x) :
    superMul (fun d a b y w => Φ₁ d a b y w + Φ₂ d a b y w) Ψ k i j x v =
      superMul Φ₁ Ψ k i j x v + superMul Φ₂ Ψ k i j x v := by
  unfold superMul; simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun l _ => ?_))
  rw [← smul_add]
  congr 1
  simp [endWedge, LinearMap.add_comp, Finset.sum_add_distrib, smul_add]

private lemma superMul_smul_left (c : ℂ) (Φ Ψ : SuperEndForm 7 X7 E7) (k : ℕ) (i j : Fin 2)
    (x : X7) (v : Fin k → TangentSpace 𝓘(ℝ, Model 7) x) :
    superMul (fun d a b y w => c • Φ d a b y w) Ψ k i j x v =
      c • superMul Φ Ψ k i j x v := by
  unfold superMul; simp_rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun l _ => ?_))
  rw [smul_comm c]
  congr 1
  simp [endWedge, LinearMap.smul_comp, Finset.smul_sum, smul_comm c]

private lemma superMul_smul_right (c : ℂ) (Φ Ψ : SuperEndForm 7 X7 E7) (k : ℕ) (i j : Fin 2)
    (x : X7) (v : Fin k → TangentSpace 𝓘(ℝ, Model 7) x) :
    superMul Φ (fun d a b y w => c • Ψ d a b y w) k i j x v =
      c • superMul Φ Ψ k i j x v := by
  unfold superMul; simp_rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun l _ => ?_))
  rw [smul_comm c]
  congr 1
  simp [endWedge, LinearMap.comp_smul, Finset.smul_sum, smul_comm c]

private lemma superMul_superOne_right {Φ : SuperEndForm 7 X7 E7} (hΦ : IsSkewSuper Φ)
    (k : ℕ) (i j : Fin 2) (x : X7) (v : Fin k → TangentSpace 𝓘(ℝ, Model 7) x) :
    superMul Φ superOne k i j x v = Φ k i j x v := by
  unfold superMul
  rw [Finset.sum_eq_single (Fin.last k)]
  · rw [Finset.sum_eq_single j]
    · rw [superMul_term (Nat.add_zero k) (Fin.last k) (Fin.val_last k)]
      simp only [superOne, ↓reduceIte, pow_zero, ite_self, one_smul,
        endWedge_zero_right _ _ (hΦ k i j), LinearMap.comp_id]
      rfl
    · intro l _ hlj
      rw [superMul_term (Nat.add_zero k) (Fin.last k) (Fin.val_last k)]
      simp [superOne, hlj, endWedge]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro p _ hne
    have hlt : p.1 < k := lt_of_le_of_ne (Nat.le_of_lt_succ p.2) (fun h => hne (Fin.ext h))
    obtain ⟨q', hq'⟩ := Nat.exists_eq_succ_of_ne_zero (show k - p.1 ≠ 0 by omega)
    refine Finset.sum_eq_zero (fun l _ => ?_)
    rw [superMul_term (show p.1 + (q' + 1) = k by omega) p rfl]
    simp [superOne, endWedge]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma superMul_superOne_left {Ψ : SuperEndForm 7 X7 E7} (hΨ : IsSkewSuper Ψ)
    (k : ℕ) (i j : Fin 2) (x : X7) (v : Fin k → TangentSpace 𝓘(ℝ, Model 7) x) :
    superMul superOne Ψ k i j x v = Ψ k i j x v := by
  unfold superMul
  rw [Finset.sum_eq_single (0 : Fin (k + 1))]
  · rw [Finset.sum_eq_single i]
    · rw [superMul_term (Nat.zero_add k) 0 rfl]
      simp only [superOne, ↓reduceIte, one_smul, endWedge_zero_left _ _ (hΨ k i j),
        LinearMap.id_comp]
      congr 1; ext a; exact congrArg v (Fin.ext (Nat.zero_add a.1))
    · intro l _ hli
      rw [superMul_term (Nat.zero_add k) 0 rfl]
      simp [superOne, Ne.symm hli, endWedge]
    · intro h; exact absurd (Finset.mem_univ i) h
  · intro p _ hne
    obtain ⟨p', hp'⟩ := Nat.exists_eq_succ_of_ne_zero (show p.1 ≠ 0 from fun h => hne (Fin.ext h))
    refine Finset.sum_eq_zero (fun l _ => ?_)
    rw [superMul_term (show (p' + 1) + (k - p.1) = k by have := p.2; omega) p hp']
    simp [superOne, endWedge]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma superNeg_curv_eq (t : ℝ) :
    superNeg (superCurvature conn1 conn2 t) =
      fun k i j x v => (-(t : ℂ)) • superOne k i j x v + redCurv t k i j x v := by
  funext k i j x v
  refine LinearMap.ext fun u => ?_
  rcases k with _ | _ | _ | k <;> fin_cases i <;> fin_cases j <;>
    simp [superNeg, superCurvature, superOne, redCurv, neg_smul]

private lemma isSkewSuper_redCurv (t : ℝ) : IsSkewSuper (redCurv t) := by
  intro k i j x v σ
  rcases k with _ | _ | _ | k
  · simp [redCurv]
  · have hσ : σ = 1 := Equiv.ext fun a => by rw [Fin.eq_zero (σ a), Fin.eq_zero a]; rfl
    subst hσ; simp
  · dsimp only [redCurv]
    split_ifs
    · simp [curvatureForm_conn1, (isAlternating_curvOp 1 0 0).2 x v σ]
    · simp [curvatureForm_conn2, (isAlternating_curvOp 0 1 1).2 x v σ]
    · simp
  · simp [redCurv]

private lemma superPow_binomial (t : ℝ) :
    ∀ (m : ℕ) (k : ℕ) (i j : Fin 2) (x : X7) (v : Fin k → TangentSpace 𝓘(ℝ, Model 7) x),
      superPow (superNeg (superCurvature conn1 conn2 t)) m k i j x v =
        ∑ r ∈ Finset.range (m + 1),
          ((m.choose r : ℂ) * (-(t : ℂ)) ^ (m - r)) • superPow (redCurv t) r k i j x v
  | 0, k, i, j, x, v => by simp [superPow]
  | m + 1, k, i, j, x, v => by
    have hstep : superPow (superNeg (superCurvature conn1 conn2 t)) (m + 1) k i j x v =
        (-(t : ℂ)) • superPow (superNeg (superCurvature conn1 conn2 t)) m k i j x v +
          superMul (superPow (superNeg (superCurvature conn1 conn2 t)) m)
            (redCurv t) k i j x v := by
      change superMul (superPow (superNeg (superCurvature conn1 conn2 t)) m)
        (superNeg (superCurvature conn1 conn2 t)) k i j x v = _
      conv_lhs => arg 2; rw [superNeg_curv_eq t]
      rw [superMul_add_right, superMul_smul_right,
        superMul_superOne_right (isSkewSuper_pow _ m)]
    have hmul_sum : superMul (superPow (superNeg (superCurvature conn1 conn2 t)) m)
        (redCurv t) k i j x v =
        ∑ r ∈ Finset.range (m + 1),
          ((m.choose r : ℂ) * (-(t : ℂ)) ^ (m - r)) •
            superPow (redCurv t) (r + 1) k i j x v := by
      have ih : superPow (superNeg (superCurvature conn1 conn2 t)) m =
          fun d a b y w => ∑ r ∈ Finset.range (m + 1),
            ((m.choose r : ℂ) * (-(t : ℂ)) ^ (m - r)) •
              superPow (redCurv t) r d a b y w := by
        funext d a b y w
        exact superPow_binomial t m d a b y w
      rw [ih]
      have hpull : ∀ (p : Fin (k + 1)) (l : Fin 2),
          (if i = l then (1 : ℂ) else (-1 : ℂ) ^ (k - p.1)) •
            endWedge (fun y w => ∑ r ∈ Finset.range (m + 1),
              ((m.choose r : ℂ) * (-(t : ℂ)) ^ (m - r)) • superPow (redCurv t) r p.1 i l y w)
              (redCurv t (k - p.1) l j) x
              (fun idx => v (Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2)) idx)) =
          ∑ r ∈ Finset.range (m + 1),
            ((m.choose r : ℂ) * (-(t : ℂ)) ^ (m - r)) •
              ((if i = l then (1 : ℂ) else (-1 : ℂ) ^ (k - p.1)) •
                endWedge (superPow (redCurv t) r p.1 i l) (redCurv t (k - p.1) l j) x
                  (fun idx => v (Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2)) idx))) := by
        intro p l
        unfold endWedge
        simp only [zsmul_sign_eq, comp_sum_left, LinearMap.smul_comp, Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun σ _ => ?_))
        simp only [smul_smul]; congr 1; ring
      unfold superMul
      simp_rw [hpull]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      change _ = ((m.choose r : ℂ) * (-(t : ℂ)) ^ (m - r)) •
        superMul (superPow (redCurv t) r) (redCurv t) k i j x v
      let cr : ℂ := (m.choose r : ℂ) * (-(t : ℂ)) ^ (m - r)
      change _ = cr • ∑ p : Fin (k + 1), ∑ l : Fin 2,
        (if i = l then (1 : ℂ) else (-1 : ℂ) ^ (k - p.1)) •
          endWedge (superPow (redCurv t) r p.1 i l) (redCurv t (k - p.1) l j) x
            (fun idx => v (Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2)) idx))
      have hsmul_sum2 : ∀ (g : Fin 2 → (F2 →ₗ[ℂ] F2)),
          ∑ l : Fin 2, cr • g l = cr • ∑ l : Fin 2, g l := fun g =>
        (Finset.smul_sum (r := cr) (f := g) (s := Finset.univ)).symm
      rw [Finset.sum_comm, Finset.smul_sum]
      exact Finset.sum_congr rfl fun p _ => hsmul_sum2 _
    rw [hstep, superPow_binomial t m, hmul_sum, Finset.smul_sum]
    let term (r : ℕ) := superPow (redCurv t) r k i j x v
    change ∑ r ∈ Finset.range (m + 1),
        (-(t : ℂ)) • (((m.choose r : ℂ) * (-(t : ℂ)) ^ (m - r)) • term r) +
      ∑ r ∈ Finset.range (m + 1),
        ((m.choose r : ℂ) * (-(t : ℂ)) ^ (m - r)) • term (r + 1) =
      ∑ r ∈ Finset.range (m + 2),
        (((m + 1).choose r : ℂ) * (-(t : ℂ)) ^ (m + 1 - r)) • term r
    rw [Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ' _ m,
      Finset.sum_range_succ _ m, Finset.sum_range_succ _ m]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero,
      Nat.sub_self, pow_zero, smul_smul, Nat.add_sub_add_right]
    have h0 : (-(t : ℂ)) * (-(t : ℂ)) ^ m = (-(t : ℂ)) ^ (m + 1) := (pow_succ' _ m).symm
    have hmid : ∑ r ∈ Finset.range m,
        ((-(t : ℂ)) * ((m.choose (r + 1) : ℂ) * (-(t : ℂ)) ^ (m - (r + 1)))) • term (r + 1) +
        ∑ r ∈ Finset.range m,
          ((m.choose r : ℂ) * (-(t : ℂ)) ^ (m - r)) • term (r + 1) =
        ∑ r ∈ Finset.range m,
          (((m + 1).choose (r + 1) : ℂ) * (-(t : ℂ)) ^ (m - r)) • term (r + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun r hr => ?_)
      have hlt : r < m := Finset.mem_range.mp hr
      have hch : (((m + 1).choose (r + 1) : ℕ) : ℂ) =
          ((m.choose r : ℕ) : ℂ) + ((m.choose (r + 1) : ℕ) : ℂ) := by
        exact_mod_cast Nat.choose_succ_succ m r
      have hpow : (-(t : ℂ)) * (-(t : ℂ)) ^ (m - (r + 1)) = (-(t : ℂ)) ^ (m - r) := by
        rw [← pow_succ']
        exact congrArg ((-(t : ℂ)) ^ ·) (by omega)
      rw [← add_smul]
      refine congrArg (· • term (r + 1)) ?_
      rw [hch]
      linear_combination ((m.choose (r + 1) : ℕ) : ℂ) * hpow
    rw [h0, ← hmid]
    abel

/-! ### Degree/support vanishing of `superPow (redCurv t) r` at `0` on `stdFrame` -/

private lemma redCurv_eq_zero_of_deg {t : ℝ} {q : ℕ} (hq : q ≠ 1 ∧ q ≠ 2) (i j : Fin 2) :
    redCurv t q i j = 0 := by
  rcases q with _ | _ | _ | q
  · rfl
  · exact absurd rfl hq.1
  · exact absurd rfl hq.2
  · rfl

private lemma superPow_redCurv_zero_of_gt (t : ℝ) :
    ∀ r k, 2 * r < k → ∀ i j x v, superPow (redCurv t) r k i j x v = 0
  | 0, k, hk, i, j, x, v => by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega); rfl
  | r + 1, k, hk, i, j, x, v => by
    simp only [superPow, superMul]
    refine Finset.sum_eq_zero (fun p _ => Finset.sum_eq_zero (fun l _ => ?_))
    have hle : p.1 ≤ k := Nat.le_of_lt_succ p.2
    by_cases hq : k - p.1 = 1 ∨ k - p.1 = 2
    · have hp : 2 * r < p.1 := by omega
      simp [endWedge, superPow_redCurv_zero_of_gt t r p.1 hp]
    · rw [not_or] at hq
      simp [endWedge, redCurv_eq_zero_of_deg hq]

private lemma superPow_redCurv_zero_of_not_zero (t : ℝ) :
    ∀ r k, k < 2 * r → ∀ (f : Fin k → Fin 7), (∀ a, f a ≠ 0) →
      ∀ i j, superPow (redCurv t) r k i j 0 (fun a => stdFrame0 (f a)) = 0
  | 0, k, hk, _, _, _, _ => by omega
  | r + 1, k, hk, f, hf, i, j => by
    simp only [superPow, superMul]
    refine Finset.sum_eq_zero (fun p _ => Finset.sum_eq_zero (fun l _ => ?_))
    have hpq : p.1 + (k - p.1) = k := Nat.add_sub_of_le (Nat.le_of_lt_succ p.2)
    by_cases hq2 : k - p.1 = 2
    · have hp : p.1 < 2 * r := by omega
      have hzero : ∀ σ : Equiv.Perm (Fin (p.1 + (k - p.1))),
          superPow (redCurv t) r p.1 i l 0
            (fun a => stdFrame0 (f (Fin.cast hpq (σ (Fin.castAdd (k - p.1) a))))) = 0 :=
        fun _ => superPow_redCurv_zero_of_not_zero t r p.1 hp _ (fun _ => hf _) i l
      simp [endWedge, hzero]
    · by_cases hq1 : k - p.1 = 1
      · have hcast : p.1 + 1 = k := by omega
        rw [superMul_term hcast p rfl i j l 0 (fun a => stdFrame0 (f a))]
        have hrc : ∀ a : Fin k, redCurv t 1 l j 0 ![stdFrame0 (f a)] = 0 := by
          intro a
          have hd : dCoord 0 (stdFrame (f a)) = 0 := by simp [dCoord_std, hf a]
          have hc : connDiffForm conn1 conn2 0 ![stdFrame0 (f a)] = 0 := by
            rw [connDiff_zero]; simp [hd]
          dsimp only [redCurv]; split_ifs <;> simp [hc]
        have hzero : ∀ σ : Equiv.Perm (Fin (p.1 + 1)),
            redCurv t 1 l j 0
              (fun b => stdFrame0 (f (Fin.cast hcast (σ (Fin.natAdd p.1 b))))) = 0 := by
          intro σ
          have hfn : (fun b : Fin 1 => (stdFrame0 (f (Fin.cast hcast (σ (Fin.natAdd p.1 b)))) :
              TangentSpace 𝓘(ℝ, Model 7) (0 : X7))) =
              ![stdFrame0 (f (Fin.cast hcast (σ (Fin.natAdd p.1 0))))] := by
            ext b; rw [Fin.eq_zero b]; rfl
          rw [hfn, hrc]
        simp [endWedge, hzero]
      · simp [endWedge, redCurv_eq_zero_of_deg ⟨hq1, hq2⟩]

private lemma superPow_redCurv_zero_of_lt_sub1 (t : ℝ) :
    ∀ r k, k + 1 < 2 * r → ∀ (f : Fin k → Fin 7), Function.Injective f →
      ∀ i j, superPow (redCurv t) r k i j 0 (fun a => stdFrame0 (f a)) = 0
  | 0, k, hk, _, _, _, _ => by omega
  | r + 1, k, hk, f, hf, i, j => by
    simp only [superPow, superMul]
    refine Finset.sum_eq_zero (fun p _ => Finset.sum_eq_zero (fun l _ => ?_))
    have hpq : p.1 + (k - p.1) = k := Nat.add_sub_of_le (Nat.le_of_lt_succ p.2)
    by_cases hq2 : k - p.1 = 2
    · have hp : p.1 + 1 < 2 * r := by omega
      have hzero : ∀ σ : Equiv.Perm (Fin (p.1 + (k - p.1))),
          superPow (redCurv t) r p.1 i l 0
            (fun a => stdFrame0 (f (Fin.cast hpq (σ (Fin.castAdd (k - p.1) a))))) = 0 := by
        intro σ
        refine superPow_redCurv_zero_of_lt_sub1 t r p.1 hp _ ?_ i l
        intro a b hab
        exact Fin.castAdd_injective _ _ (σ.injective (Fin.cast_injective hpq (hf hab)))
      simp [endWedge, hzero]
    · by_cases hq1 : k - p.1 = 1
      · have hp : p.1 < 2 * r := by omega
        have hcast : p.1 + 1 = k := by omega
        rw [superMul_term hcast p rfl i j l 0 (fun a => stdFrame0 (f a))]
        have hzero : ∀ σ : Equiv.Perm (Fin (p.1 + 1)),
            (superPow (redCurv t) r p.1 i l 0
              (fun a => stdFrame0 (f (Fin.cast hcast (σ (Fin.castAdd 1 a)))))).comp
              (redCurv t 1 l j 0
                (fun b => stdFrame0 (f (Fin.cast hcast (σ (Fin.natAdd p.1 b)))))) = 0 := by
          intro σ
          let idxR := Fin.cast hcast (σ (Fin.natAdd p.1 0))
          by_cases h0 : f idxR = 0
          · have hnot0 : ∀ a : Fin p.1, f (Fin.cast hcast (σ (Fin.castAdd 1 a))) ≠ 0 := by
              intro a ha
              have heq : σ (Fin.castAdd 1 a) = σ (Fin.natAdd p.1 0) :=
                Fin.cast_injective hcast (hf (ha.trans h0.symm))
              have := congrArg Fin.val (σ.injective heq)
              simp at this; omega
            rw [superPow_redCurv_zero_of_not_zero t r p.1 hp _ hnot0, LinearMap.zero_comp]
          · have hfn : (fun b : Fin 1 => (stdFrame0 (f (Fin.cast hcast (σ (Fin.natAdd p.1 b)))) :
                TangentSpace 𝓘(ℝ, Model 7) (0 : X7))) =
                ![stdFrame0 (f idxR)] := by ext b; rw [Fin.eq_zero b]; rfl
            have hd : dCoord 0 (stdFrame (f idxR)) = 0 := by simp [dCoord_std, h0]
            have hr0 : redCurv t 1 l j 0 ![stdFrame0 (f idxR)] = 0 := by
              have hc : connDiffForm conn1 conn2 0 ![stdFrame0 (f idxR)] = 0 := by
                rw [connDiff_zero]; simp [hd]
              dsimp only [redCurv]; split_ifs <;> simp [hc]
            rw [hfn, hr0, LinearMap.comp_zero]
        simp [endWedge, hzero]
      · simp [endWedge, redCurv_eq_zero_of_deg ⟨hq1, hq2⟩]

private lemma superPow_redCurv_7_ne4 (t : ℝ) {r : ℕ} (hr : r ≠ 4) (i j : Fin 2) :
    superPow (redCurv t) r 7 i j 0 stdFrame0 = 0 := by
  by_cases hlt : r < 4
  · exact superPow_redCurv_zero_of_gt t r 7 (by omega) i j 0 stdFrame0
  · exact superPow_redCurv_zero_of_lt_sub1 t r 7 (by omega) id Function.injective_id i j

/-! ### Exact evaluation of `superPow (redCurv t) 4 7` at `0` on `stdFrame` -/

private lemma superMul_step_explicit (t : ℝ) {Φ : SuperEndForm 7 X7 E7} {k p₁ p₂ : ℕ}
    (hp1 : p₁ + 1 = k) (hp2 : p₂ + 2 = k)
    (i j : Fin 2) (v : Fin k → TangentSpace 𝓘(ℝ, Model 7) (0 : X7)) :
    superMul Φ (redCurv t) k i j 0 v =
      (∑ l : Fin 2,
        (if i = l then (1 : ℂ) else -1) •
          endWedge (Φ p₁ i l) (redCurv t 1 l j) 0 (fun idx => v (Fin.cast hp1 idx))) +
      (∑ l : Fin 2,
        endWedge (Φ p₂ i l) (redCurv t 2 l j) 0 (fun idx => v (Fin.cast hp2 idx))) := by
  have hk : 2 ≤ k := by omega
  have he1 : p₁ = k - 1 := by omega
  have he2 : p₂ = k - 2 := by omega
  subst he1; subst he2
  unfold superMul
  let p1 : Fin (k + 1) := ⟨k - 1, by omega⟩
  let p2 : Fin (k + 1) := ⟨k - 2, by omega⟩
  have hne : p1 ≠ p2 := by intro h; have := congrArg Fin.val h; dsimp [p1, p2] at this; omega
  have hsub : ∑ p : Fin (k + 1),
      ∑ l : Fin 2,
        (if i = l then (1 : ℂ) else (-1 : ℂ) ^ (k - p.1)) •
          endWedge (Φ p.1 i l) (redCurv t (k - p.1) l j) 0
            (fun idx => v (Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2)) idx)) =
      ∑ p ∈ ({p1, p2} : Finset (Fin (k + 1))),
        ∑ l : Fin 2,
          (if i = l then (1 : ℂ) else (-1 : ℂ) ^ (k - p.1)) •
            endWedge (Φ p.1 i l) (redCurv t (k - p.1) l j) 0
              (fun idx => v (Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2)) idx)) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) (fun p _ hp => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    have hle : p.1 ≤ k := Nat.le_of_lt_succ p.2
    have hq1 : k - p.1 ≠ 1 := fun h => hp.1 (Fin.ext (by dsimp [p1]; omega))
    have hq2 : k - p.1 ≠ 2 := fun h => hp.2 (Fin.ext (by dsimp [p2]; omega))
    simp [endWedge, redCurv_eq_zero_of_deg ⟨hq1, hq2⟩]
  rw [hsub, Finset.sum_pair hne]
  congr 1
  · refine Finset.sum_congr rfl (fun l _ => ?_)
    simpa using superMul_term hp1 p1 rfl i j l 0 v
  · refine Finset.sum_congr rfl (fun l _ => ?_)
    simpa using superMul_term hp2 p2 rfl i j l 0 v

private lemma superMul_step_only12 (t : ℝ) {Φ : SuperEndForm 7 X7 E7} {k : ℕ}
    (hk : 2 ≤ k) (i j : Fin 2) (v : Fin k → TangentSpace 𝓘(ℝ, Model 7) (0 : X7)) :
    superMul Φ (redCurv t) k i j 0 v =
      (∑ l : Fin 2,
        (if i = l then (1 : ℂ) else -1) •
          endWedge (Φ (k - 1) i l) (redCurv t 1 l j) 0
            (fun idx => v (Fin.cast (by omega : k - 1 + 1 = k) idx))) +
      (∑ l : Fin 2,
        endWedge (Φ (k - 2) i l) (redCurv t 2 l j) 0
          (fun idx => v (Fin.cast (by omega : k - 2 + 2 = k) idx))) :=
  superMul_step_explicit t (by omega) (by omega) i j v

private lemma superPow1_eq (t : ℝ) (k : ℕ) (i j : Fin 2)
    (v : Fin k → TangentSpace 𝓘(ℝ, Model 7) (0 : X7)) :
    superPow (redCurv t) 1 k i j 0 v = redCurv t k i j 0 v :=
  superMul_superOne_left (isSkewSuper_redCurv t) k i j 0 v

private lemma redCurv2_off {t : ℝ} {i j : Fin 2} (h : i ≠ j) : redCurv t 2 i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [redCurv]

private lemma redCurv1_diag (t : ℝ) (i : Fin 2) : redCurv t 1 i i = 0 := by
  fin_cases i <;> simp [redCurv]

private lemma superPow2_deg4_off (t : ℝ) {i j : Fin 2} (h : i ≠ j)
    (v : Fin 4 → TangentSpace 𝓘(ℝ, Model 7) (0 : X7)) :
    superPow (redCurv t) 2 4 i j 0 v = 0 := by
  change superMul (superPow (redCurv t) 1) (redCurv t) 4 i j 0 v = 0
  rw [superMul_step_only12 t (by omega)]
  have h1 : ∀ l w, superPow (redCurv t) 1 3 i l 0 w = 0 := fun l w => by
    simp [superPow1_eq, redCurv]
  have hL : ∀ l, endWedge (superPow (redCurv t) 1 3 i l) (redCurv t 1 l j) 0 v = 0 :=
    fun l => by simp [endWedge, h1]
  have hR : ∀ l, endWedge (superPow (redCurv t) 1 2 i l) (redCurv t 2 l j) 0 v = 0 := fun l => by
    by_cases hil : i = l
    · subst hil; simp [endWedge, redCurv2_off h]
    · simp [endWedge, superPow1_eq, redCurv2_off hil]
  simp [hL, hR]

private lemma superPow2_deg4_11 (t : ℝ) (v : Fin 4 → TangentSpace 𝓘(ℝ, Model 7) (0 : X7)) :
    superPow (redCurv t) 2 4 1 1 0 v = 0 := by
  change superMul (superPow (redCurv t) 1) (redCurv t) 4 1 1 0 v = 0
  rw [superMul_step_only12 t (by omega), Fin.sum_univ_two, Fin.sum_univ_two]
  simp [superPow1_eq, redCurv, endWedge, curv2_zero, LinearMap.smul_comp,
    LinearMap.comp_smul, matE2_comp_E2]

private lemma superPow2_deg4_00 (t : ℝ) (v : Fin 4 → TangentSpace 𝓘(ℝ, Model 7) (0 : X7)) :
    superPow (redCurv t) 2 4 0 0 0 v =
      endWedge (-curvatureForm conn1) (-curvatureForm conn1) 0 v := by
  change superMul (superPow (redCurv t) 1) (redCurv t) 4 0 0 0 v = _
  rw [superMul_step_only12 t (by omega), Fin.sum_univ_two, Fin.sum_univ_two]
  have h3 : ∀ l, superPow (redCurv t) 1 3 0 l 0 = 0 := fun l => by
    ext w u a; simp [superPow1_eq, redCurv_eq_zero_of_deg (q := 3)]
  have h1 : endWedge (superPow (redCurv t) 1 2 0 0) (redCurv t 2 0 0) 0 v =
      endWedge (-curvatureForm conn1) (-curvatureForm conn1) 0 v := by
    simp [endWedge, superPow1_eq, redCurv]
  have h2 : endWedge (superPow (redCurv t) 1 2 0 1) (redCurv t 2 1 0) 0 v = 0 := by
    simp [endWedge, redCurv]
  simp only [show ∀ w, endWedge (superPow (redCurv t) 1 3 0 0) (redCurv t 1 0 0) 0 w = 0 from
      fun w => by simp [endWedge, h3],
    show ∀ w, endWedge (superPow (redCurv t) 1 3 0 1) (redCurv t 1 1 0) 0 w = 0 from
      fun w => by simp [endWedge, h3],
    smul_zero, add_zero, zero_add]
  simpa [h2] using h1

private lemma superPow2_deg3_diag (t : ℝ) (i : Fin 2)
    (v : Fin 3 → TangentSpace 𝓘(ℝ, Model 7) (0 : X7)) :
    superPow (redCurv t) 2 3 i i 0 v = 0 := by
  change superMul (superPow (redCurv t) 1) (redCurv t) 3 i i 0 v = 0
  rw [superMul_step_only12 t (by omega), Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> simp [endWedge, superPow1_eq, redCurv]

private lemma superPow2_deg3_01 (t : ℝ) (v : Fin 3 → TangentSpace 𝓘(ℝ, Model 7) (0 : X7)) :
    superPow (redCurv t) 2 3 0 1 0 v =
      (Real.sqrt t : ℂ) • endWedge (-curvatureForm conn1) (connDiffForm conn1 conn2) 0 v +
        (Real.sqrt t : ℂ) • endWedge (connDiffForm conn1 conn2) (-curvatureForm conn2) 0 v := by
  change superMul (superPow (redCurv t) 1) (redCurv t) 3 0 1 0 v = _
  rw [superMul_step_only12 t (by omega), Fin.sum_univ_two, Fin.sum_univ_two]
  have hA : endWedge (superPow (redCurv t) 1 2 0 0) (redCurv t 1 0 1) 0 v =
      (Real.sqrt t : ℂ) • endWedge (-curvatureForm conn1) (connDiffForm conn1 conn2) 0 v := by
    simp [endWedge, superPow1_eq, redCurv, LinearMap.comp_smul, Finset.smul_sum,
      smul_comm (Real.sqrt t : ℂ)]
  have hB : endWedge (superPow (redCurv t) 1 1 0 1) (redCurv t 2 1 1) 0 v =
      (Real.sqrt t : ℂ) • endWedge (connDiffForm conn1 conn2) (-curvatureForm conn2) 0 v := by
    simp [endWedge, superPow1_eq, redCurv, LinearMap.smul_comp, Finset.smul_sum,
      smul_comm (Real.sqrt t : ℂ)]
  have hA0 : endWedge (superPow (redCurv t) 1 2 0 1) (redCurv t 1 1 1) 0 v = 0 := by
    simp [endWedge, redCurv]
  have hB0 : endWedge (superPow (redCurv t) 1 1 0 0) (redCurv t 2 0 1) 0 v = 0 := by
    simp [endWedge, redCurv]
  have hv1 : (fun idx : Fin (2 + 1) => v idx) = v := rfl
  have hv2 : (fun idx : Fin (1 + 2) => v idx) = v := rfl
  simp [hv1, hA, hB, hA0, hB0]

private lemma superPow2_deg3_01_eq (t : ℝ) (v : Fin 3 → TangentSpace 𝓘(ℝ, Model 7) (0 : X7)) :
    superPow (redCurv t) 2 3 0 1 0 v =
      (Real.sqrt t : ℂ) • endWedge (connDiffForm conn1 conn2) (-curvatureForm conn2) 0 v := by
  rw [superPow2_deg3_01]
  have hz : endWedge (-curvatureForm conn1) (connDiffForm conn1 conn2) 0 v = 0 := by
    simp [endWedge, curv1_zero, connDiff_zero, LinearMap.neg_comp, LinearMap.smul_comp,
      LinearMap.comp_smul, matE1_comp_E3]
  rw [hz, smul_zero, zero_add]

private lemma superPow2_deg3_10 (t : ℝ) (v : Fin 3 → TangentSpace 𝓘(ℝ, Model 7) (0 : X7)) :
    superPow (redCurv t) 2 3 1 0 0 v =
      (-(Real.sqrt t : ℂ)) • endWedge (-curvatureForm conn2) (connDiffForm conn1 conn2) 0 v +
        (-(Real.sqrt t : ℂ)) • endWedge (connDiffForm conn1 conn2) (-curvatureForm conn1) 0 v := by
  change superMul (superPow (redCurv t) 1) (redCurv t) 3 1 0 0 v = _
  rw [superMul_step_only12 t (by omega), Fin.sum_univ_two, Fin.sum_univ_two]
  have hA : endWedge (superPow (redCurv t) 1 2 1 1) (redCurv t 1 1 0) 0 v =
      (-(Real.sqrt t : ℂ)) • endWedge (-curvatureForm conn2) (connDiffForm conn1 conn2) 0 v := by
    simp [endWedge, superPow1_eq, redCurv, LinearMap.comp_smul, Finset.smul_sum,
      smul_comm (-(Real.sqrt t : ℂ))]
  have hB : endWedge (superPow (redCurv t) 1 1 1 0) (redCurv t 2 0 0) 0 v =
      (-(Real.sqrt t : ℂ)) • endWedge (connDiffForm conn1 conn2) (-curvatureForm conn1) 0 v := by
    simp [endWedge, superPow1_eq, redCurv, LinearMap.smul_comp, Finset.smul_sum,
      smul_comm (-(Real.sqrt t : ℂ))]
  have hA0 : endWedge (superPow (redCurv t) 1 2 1 0) (redCurv t 1 0 0) 0 v = 0 := by
    simp [endWedge, redCurv]
  have hB0 : endWedge (superPow (redCurv t) 1 1 1 1) (redCurv t 2 1 0) 0 v = 0 := by
    simp [endWedge, redCurv]
  have hv1 : (fun idx : Fin (2 + 1) => v idx) = v := rfl
  have hv2 : (fun idx : Fin (1 + 2) => v idx) = v := rfl
  simp [hv1, hA, hB, hA0, hB0]

private lemma f1_wedge3_zero (v : Fin 6 → TangentSpace 𝓘(ℝ, Model 7) (0 : X7))
    (hv : ∃ f : Fin 6 → Fin 7, Function.Injective f ∧ v = fun a => stdFrame0 (f a)) :
    endWedge (endWedge (-curvatureForm conn1) (-curvatureForm conn1))
      (-curvatureForm conn1) 0 v = 0 := by
  rcases hv with ⟨f, hf, rfl⟩
  rw [endWedge_assoc_right]
  suffices ∀ σ : Equiv.Perm (Fin 6),
      alpha1 ![stdFrame (f (σ 0)), stdFrame (f (σ 1))] *
        alpha1 ![stdFrame (f (σ 2)), stdFrame (f (σ 3))] *
        alpha1 ![stdFrame (f (σ 4)), stdFrame (f (σ 5))] = 0 by
    simp only [Pi.neg_apply, curv1_zero, LinearMap.neg_comp, LinearMap.comp_neg,
      LinearMap.smul_comp, LinearMap.comp_smul, matE1_comp_E1, neg_neg, smul_neg, smul_smul]
    refine smul_eq_zero_of_right _ (Finset.sum_eq_zero (fun σ _ => ?_))
    have h01 : alpha1 (fun i : Fin 2 => stdFrame0 (f (σ (Fin.castAdd 2 (Fin.castAdd 2 i))))) =
        alpha1 ![stdFrame (f (σ 0)), stdFrame (f (σ 1))] :=
      congrArg alpha1 (funext fun i => by fin_cases i <;> rfl)
    have h23 : alpha1 (fun i : Fin 2 => stdFrame0 (f (σ (Fin.castAdd 2 (Fin.natAdd 2 i))))) =
        alpha1 ![stdFrame (f (σ 2)), stdFrame (f (σ 3))] :=
      congrArg alpha1 (funext fun i => by fin_cases i <;> rfl)
    have h45 : alpha1 (fun i : Fin 2 => stdFrame0 (f (σ (Fin.natAdd 4 i)))) =
        alpha1 ![stdFrame (f (σ 4)), stdFrame (f (σ 5))] :=
      congrArg alpha1 (funext fun i => by fin_cases i <;> rfl)
    rw [h01, h23, h45]
    have hrev : alpha1 ![stdFrame (f (σ 4)), stdFrame (f (σ 5))] *
        (alpha1 ![stdFrame (f (σ 2)), stdFrame (f (σ 3))] *
          alpha1 ![stdFrame (f (σ 0)), stdFrame (f (σ 1))]) = 0 := by
      linear_combination this σ
    rw [hrev, mul_zero, zero_smul, neg_zero]
  intro σ
  by_contra hne
  rcases mul_ne_zero_iff.mp hne with ⟨h0123, h45⟩
  rcases mul_ne_zero_iff.mp h0123 with ⟨h01, h23⟩
  let g4 : Fin 4 → Fin 7 := ![1, 2, 3, 4]
  have hmem : ∀ a b : Fin 6, alpha1 ![stdFrame (f (σ a)), stdFrame (f (σ b))] ≠ 0 →
      (∃ i, g4 i = f (σ a)) ∧ (∃ i, g4 i = f (σ b)) := by
    intro a b hab
    have hor : pairForm 1 2 ![stdFrame (f (σ a)), stdFrame (f (σ b))] ≠ 0 ∨
        pairForm 3 4 ![stdFrame (f (σ a)), stdFrame (f (σ b))] ≠ 0 := by
      by_contra h; rw [not_or, not_ne_iff, not_ne_iff] at h; simp [alpha1, h.1, h.2] at hab
    rcases hor with hp | hp
    · rcases pairForm_std_ne_zero hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨⟨0, h1.symm⟩, ⟨1, h2.symm⟩⟩
      · exact ⟨⟨1, h1.symm⟩, ⟨0, h2.symm⟩⟩
    · rcases pairForm_std_ne_zero hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨⟨2, h1.symm⟩, ⟨3, h2.symm⟩⟩
      · exact ⟨⟨3, h1.symm⟩, ⟨2, h2.symm⟩⟩
  have hm0 := hmem 0 1 h01
  have hm2 := hmem 2 3 h23
  have hm4 := hmem 4 5 h45
  have hex : ∀ k : Fin 6, ∃ i : Fin 4, g4 i = f (σ k) := fun k => by
    fin_cases k
    · exact hm0.1
    · exact hm0.2
    · exact hm2.1
    · exact hm2.2
    · exact hm4.1
    · exact hm4.2
  choose idx hidx using hex
  have hinj : Function.Injective idx := fun a b hab =>
    σ.injective (hf ((hidx a).symm.trans ((congrArg g4 hab).trans (hidx b))))
  have hle := Fintype.card_le_of_injective idx hinj
  simp at hle

private lemma superPow3_deg6_std (t : ℝ) (i j : Fin 2) (f : Fin 6 → Fin 7)
    (hf : Function.Injective f) :
    superPow (redCurv t) 3 6 i j 0 (fun a => stdFrame0 (f a)) = 0 := by
  let vf : Fin 6 → TangentSpace 𝓘(ℝ, Model 7) (0 : X7) := fun a => stdFrame0 (f a)
  change superMul (superPow (redCurv t) 2) (redCurv t) 6 i j 0 vf = 0
  rw [superMul_step_explicit t (rfl : 5 + 1 = 6) (rfl : 4 + 2 = 6),
    Finset.sum_eq_zero (fun l _ => by
      rw [endWedge_eq_zero_of_left _ _ 0 _
        (fun _ => superPow_redCurv_zero_of_gt t 2 5 (by omega) i l 0 _), smul_zero]),
    zero_add, Fin.sum_univ_two]
  have h01 : ∀ w, superPow (redCurv t) 2 4 0 1 0 w = 0 :=
    superPow2_deg4_off t (by simp : (0 : Fin 2) ≠ 1)
  have h10 : ∀ w, superPow (redCurv t) 2 4 1 0 0 w = 0 :=
    superPow2_deg4_off t (by simp : (1 : Fin 2) ≠ 0)
  have hfin : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a => by fin_cases a <;> simp
  rcases hfin i with rfl | rfl <;> rcases hfin j with rfl | rfl
  · rw [endWedge_eq_zero_of_left _ _ 0 _ (fun _ => h01 _), add_zero]
    have hrc : redCurv t 2 0 0 = -curvatureForm conn1 := rfl
    rw [hrc, endWedge_congr_left _ _ _ 0 _ (superPow2_deg4_00 t)]
    exact f1_wedge3_zero _ ⟨f, hf, rfl⟩
  · rw [endWedge_eq_zero_of_right _ _ 0 _ (fun _ => rfl),
      endWedge_eq_zero_of_left _ _ 0 _ (fun _ => h01 _), add_zero]
  · rw [endWedge_eq_zero_of_left _ _ 0 _ (fun _ => h10 _),
      endWedge_eq_zero_of_right _ _ 0 _ (fun _ => rfl), add_zero]
  · rw [endWedge_eq_zero_of_left _ _ 0 _ (fun _ => h10 _),
      endWedge_eq_zero_of_left _ _ 0 _ (fun _ => superPow2_deg4_11 t _), add_zero]

private lemma superPow3_deg5_01 (t : ℝ) (v : Fin 5 → TangentSpace 𝓘(ℝ, Model 7) (0 : X7)) :
    superPow (redCurv t) 3 5 0 1 0 v = 0 := by
  change superMul (superPow (redCurv t) 2) (redCurv t) 5 0 1 0 v = 0
  rw [superMul_step_only12 t (by omega), Fin.sum_univ_two, Fin.sum_univ_two]
  have h1 : ∀ (w : Fin ((5 - 1) + 1) → TangentSpace 𝓘(ℝ, Model 7) (0 : X7)),
      endWedge (superPow (redCurv t) 2 (5 - 1) 0 0) (redCurv t 1 0 1) 0 w = 0 := fun w => by
    have hcomp : ∀ (w1 : Fin 4 → TangentSpace 𝓘(ℝ, Model 7) (0 : X7))
        (w2 : Fin 1 → TangentSpace 𝓘(ℝ, Model 7) (0 : X7)),
        (superPow (redCurv t) 2 4 0 0 0 w1).comp (redCurv t 1 0 1 0 w2) = 0 := by
      intro w1 w2
      rw [superPow2_deg4_00, show redCurv t 1 0 1 0 w2 =
        (Real.sqrt t : ℂ) • connDiffForm conn1 conn2 0 w2 from rfl, connDiff_zero]
      unfold endWedge
      rw [LinearMap.smul_comp, comp_sum_left]
      refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ => ?_)
      rw [zsmul_sign_eq, LinearMap.smul_comp]
      simp only [Pi.neg_apply, curv1_zero, LinearMap.neg_comp, LinearMap.comp_neg,
        LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.comp_assoc, matE1_comp_E3,
        LinearMap.comp_zero, smul_zero, neg_zero]
    exact endWedge_eq_zero_of_comp _ _ 0 _ (fun _ => hcomp _ _)
  have h2 : ∀ (w : Fin ((5 - 1) + 1) → TangentSpace 𝓘(ℝ, Model 7) (0 : X7)),
      endWedge (superPow (redCurv t) 2 (5 - 1) 0 1) (redCurv t 1 1 1) 0 w = 0 :=
    fun w => endWedge_eq_zero_of_right _ _ 0 w (fun _ => rfl)
  have h3 : ∀ (w : Fin ((5 - 2) + 2) → TangentSpace 𝓘(ℝ, Model 7) (0 : X7)),
      endWedge (superPow (redCurv t) 2 (5 - 2) 0 0) (redCurv t 2 0 1) 0 w = 0 :=
    fun w => endWedge_eq_zero_of_right _ _ 0 w (fun _ => rfl)
  have h4 : ∀ (w : Fin ((5 - 2) + 2) → TangentSpace 𝓘(ℝ, Model 7) (0 : X7)),
      endWedge (superPow (redCurv t) 2 (5 - 2) 0 1) (redCurv t 2 1 1) 0 w = 0 := fun w => by
    have hcomp : ∀ (w1 : Fin 3 → TangentSpace 𝓘(ℝ, Model 7) (0 : X7))
        (w2 : Fin 2 → TangentSpace 𝓘(ℝ, Model 7) (0 : X7)),
        (superPow (redCurv t) 2 3 0 1 0 w1).comp (redCurv t 2 1 1 0 w2) = 0 := by
      intro w1 w2
      rw [superPow2_deg3_01_eq, show redCurv t 2 1 1 0 w2 = -curvatureForm conn2 0 w2 from rfl,
        curv2_zero]
      unfold endWedge
      rw [LinearMap.smul_comp, LinearMap.smul_comp, comp_sum_left]
      refine smul_eq_zero_of_right _ (smul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ => ?_))
      rw [zsmul_sign_eq, LinearMap.smul_comp, connDiff_zero]
      dsimp only [Pi.neg_apply]
      rw [curv2_zero]
      simp only [LinearMap.comp_neg, LinearMap.neg_comp, LinearMap.smul_comp, LinearMap.comp_smul,
        LinearMap.comp_assoc, matE2_comp_E2, LinearMap.comp_zero, smul_zero, neg_zero]
    exact endWedge_eq_zero_of_comp _ _ 0 _ (fun _ => hcomp _ _)
  have hv1 : (fun idx : Fin (4 + 1) => v idx) = v := rfl
  have hv2 : (fun idx : Fin (3 + 2) => v idx) = v := rfl
  rw [h1, h2, h3, h4]; simp

private lemma superPow3_deg5_diag (t : ℝ) (i : Fin 2)
    (v : Fin 5 → TangentSpace 𝓘(ℝ, Model 7) (0 : X7)) :
    superPow (redCurv t) 3 5 i i 0 v = 0 := by
  change superMul (superPow (redCurv t) 2) (redCurv t) 5 i i 0 v = 0
  rw [superMul_step_only12 t (by omega), Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;>
    simp [endWedge, redCurv, superPow2_deg4_off t (by simp : (0 : Fin 2) ≠ 1),
      superPow2_deg4_off t (by simp : (1 : Fin 2) ≠ 0), superPow2_deg3_diag]

private lemma superPow4_deg7_01 (t : ℝ) :
    superPow (redCurv t) 4 7 0 1 0 stdFrame0 = 0 := by
  change superMul (superPow (redCurv t) 3) (redCurv t) 7 0 1 0 stdFrame0 = 0
  rw [superMul_step_only12 t (by omega : 2 ≤ 7)]
  have h6w : ∀ l (hc : (7 - 1) + 1 = 7),
      endWedge (superPow (redCurv t) 3 (7 - 1) 0 l) (redCurv t 1 l 1) 0
        (fun idx => stdFrame0 (Fin.cast hc idx)) = 0 :=
    fun l hc => endWedge_eq_zero_of_left _ _ 0 _ fun σ =>
      superPow3_deg6_std t 0 l _
        ((Fin.cast_injective hc).comp (σ.injective.comp (Fin.castAdd_injective 6 1)))
  have h5w : ∀ l (hc : (7 - 2) + 2 = 7),
      endWedge (superPow (redCurv t) 3 (7 - 2) 0 l) (redCurv t 2 l 1) 0
        (fun idx => stdFrame0 (Fin.cast hc idx)) = 0 := fun l _ => by
    fin_cases l
    · exact endWedge_eq_zero_of_left _ _ 0 _ (fun _ => superPow3_deg5_diag t 0 _)
    · exact endWedge_eq_zero_of_left _ _ 0 _ (fun _ => superPow3_deg5_01 t _)
  rw [Finset.sum_eq_zero (fun l _ => by rw [h6w, smul_zero]),
    Finset.sum_eq_zero (fun l _ => h5w l _), add_zero]

private lemma endWedge_congr_cast_left {p p' p'' q k : ℕ}
    (hp' : p' = p) (hp'' : p'' = p) (hk : p + q = k) (c : ℂ)
    (Φ : EndForm 7 X7 E7 p) (α₁ : EndForm 7 X7 E7 p') (α₂ : EndForm 7 X7 E7 p'')
    (β : EndForm 7 X7 E7 q) (x : X7) (v : Fin k → TangentSpace 𝓘(ℝ, Model 7) x)
    (h : ∀ w : Fin p → TangentSpace 𝓘(ℝ, Model 7) x,
      Φ x w = c • α₁ x (fun i => w (Fin.cast hp' i)) +
        c • α₂ x (fun i => w (Fin.cast hp'' i))) :
    endWedge Φ β x (fun i => v (Fin.cast hk i)) =
      c • endWedge α₁ β x (fun i => v (Fin.cast (show p' + q = k by omega) i)) +
      c • endWedge α₂ β x (fun i => v (Fin.cast (show p'' + q = k by omega) i)) := by
  cases hp'; cases hp''; cases hk
  simp only [Fin.cast_eq_self] at h ⊢
  rw [endWedge_congr_left Φ (fun y u => c • α₁ y u + c • α₂ y u) β x v h,
    endWedge_add_left, endWedge_smul_left, endWedge_smul_left]

private lemma superPow2_deg3_10_cast (t : ℝ) (h21 : 2 + 1 = 3) (h12 : 1 + 2 = 3)
    (w : Fin 3 → TangentSpace 𝓘(ℝ, Model 7) (0 : X7)) :
    superPow (redCurv t) 2 3 1 0 0 w =
      (-(Real.sqrt t : ℂ)) • endWedge (-curvatureForm conn2) (connDiffForm conn1 conn2) 0
        (fun i => w (Fin.cast h21 i)) +
      (-(Real.sqrt t : ℂ)) • endWedge (connDiffForm conn1 conn2) (-curvatureForm conn1) 0
        (fun i => w (Fin.cast h12 i)) := superPow2_deg3_10 t w

private lemma superPow3_deg5_10 (t : ℝ) (w : Fin 5 → TangentSpace 𝓘(ℝ, Model 7) (0 : X7)) :
    superPow (redCurv t) 3 5 1 0 0 w =
      (-(Real.sqrt t : ℂ)) •
        endWedge (endWedge (-curvatureForm conn2) (connDiffForm conn1 conn2))
          (-curvatureForm conn1) 0 (fun i => w (Fin.cast (show 2 + 1 + 2 = 5 by omega) i)) +
      (-(Real.sqrt t : ℂ)) •
        endWedge (endWedge (connDiffForm conn1 conn2) (-curvatureForm conn1))
          (-curvatureForm conn1) 0 (fun i => w (Fin.cast (show 1 + 2 + 2 = 5 by omega) i)) := by
  change superMul (superPow (redCurv t) 2) (redCurv t) 5 1 0 0 w = _
  have h41 : 4 + 1 = 5 := by omega
  have h32 : 3 + 2 = 5 := by omega
  rw [superMul_step_explicit t h41 h32,
    Finset.sum_eq_zero (fun l _ => by
      have hl : l = 0 ∨ l = 1 := by fin_cases l <;> simp
      rcases hl with rfl | rfl
      · rw [endWedge_eq_zero_of_right (superPow (redCurv t) 2 4 1 0) (redCurv t 1 0 0) 0 _
          (fun _ => rfl), smul_zero]
      · rw [endWedge_eq_zero_of_left (superPow (redCurv t) 2 4 1 1) (redCurv t 1 1 0) 0 _
          (fun _ => superPow2_deg4_11 t _), smul_zero]),
    zero_add,
    Finset.sum_eq_single (0 : Fin 2)
      (fun l _ hl0 => by
        have hl1 : l = 1 := by fin_cases l <;> simp_all
        subst hl1
        exact endWedge_eq_zero_of_right (superPow (redCurv t) 2 3 1 1) (redCurv t 2 1 0) 0 _
          (fun _ => rfl))
      (fun h => absurd (Finset.mem_univ _) h)]
  have hrc : redCurv t 2 0 0 = -curvatureForm conn1 := rfl
  have h21 : 2 + 1 = 3 := by omega
  have h12 : 1 + 2 = 3 := by omega
  rw [hrc, endWedge_congr_cast_left h21 h12 h32 (-(Real.sqrt t : ℂ))
    (superPow (redCurv t) 2 3 1 0)
    (endWedge (-curvatureForm conn2) (connDiffForm conn1 conn2))
    (endWedge (connDiffForm conn1 conn2) (-curvatureForm conn1))
    (-curvatureForm conn1) 0 w (superPow2_deg3_10_cast t h21 h12)]

private lemma sum_trace_2122 (h7a : 2 + 1 + 2 + 2 = 7) :
    ∑ σ : Equiv.Perm (Fin 7),
      LinearMap.trace ℂ F2
        (((Equiv.Perm.sign σ : ℤ) : ℂ) •
          (((((-curvatureForm conn2) 0
              (fun i => stdFrame0 (σ (Fin.cast h7a
                (Fin.castAdd 2 (Fin.castAdd 2 (Fin.castAdd 1 i))))))).comp
            (connDiffForm conn1 conn2 0
              (fun i => stdFrame0 (σ (Fin.cast h7a
                (Fin.castAdd 2 (Fin.castAdd 2 (Fin.natAdd 2 i)))))))).comp
            ((-curvatureForm conn1) 0
              (fun i => stdFrame0 (σ (Fin.cast h7a
                (Fin.castAdd 2 (Fin.natAdd (2 + 1) i))))))).comp
            ((-curvatureForm conn1) 0
              (fun i => stdFrame0 (σ (Fin.cast h7a
                (Fin.natAdd (2 + 1 + 2) i))))))) = -16 := by
  have htr : ∀ σ : Equiv.Perm (Fin 7),
      LinearMap.trace ℂ F2
        (((Equiv.Perm.sign σ : ℤ) : ℂ) •
          (((((-curvatureForm conn2) 0
              (fun i => stdFrame0 (σ (Fin.cast h7a
                (Fin.castAdd 2 (Fin.castAdd 2 (Fin.castAdd 1 i))))))).comp
            (connDiffForm conn1 conn2 0
              (fun i => stdFrame0 (σ (Fin.cast h7a
                (Fin.castAdd 2 (Fin.castAdd 2 (Fin.natAdd 2 i)))))))).comp
            ((-curvatureForm conn1) 0
              (fun i => stdFrame0 (σ (Fin.cast h7a
                (Fin.castAdd 2 (Fin.natAdd (2 + 1) i))))))).comp
            ((-curvatureForm conn1) 0
              (fun i => stdFrame0 (σ (Fin.cast h7a
                (Fin.natAdd (2 + 1 + 2) i))))))) =
      -((Equiv.Perm.sign σ : ℂ) *
        (alpha2 ![stdFrame (σ 0), stdFrame (σ 1)] *
          dCoord 0 (stdFrame (σ 2)) *
          alpha1 ![stdFrame (σ 3), stdFrame (σ 4)] *
          alpha1 ![stdFrame (σ 5), stdFrame (σ 6)])) := fun σ => by
    simp only [Pi.neg_apply, curv2_zero, connDiff_zero, curv1_zero,
      LinearMap.neg_comp, LinearMap.comp_neg, LinearMap.smul_comp, LinearMap.comp_smul,
      matE2_comp_E3, matE1_comp_E1, map_smul, map_neg, trace_matE1, smul_neg, neg_neg,
      smul_eq_mul]
    have ha0 : alpha2 (fun i : Fin 2 => stdFrame0 (σ (Fin.cast h7a
        (Fin.castAdd 2 (Fin.castAdd 2 (Fin.castAdd 1 i)))))) =
        alpha2 ![stdFrame (σ 0), stdFrame (σ 1)] :=
      congrArg alpha2 (funext fun i => by fin_cases i <;> rfl)
    have ha1 : dCoord 0 (stdFrame0 (σ (Fin.cast h7a
        (Fin.castAdd 2 (Fin.castAdd 2 (Fin.natAdd 2 (0 : Fin 1))))))) =
        dCoord 0 (stdFrame (σ 2)) := rfl
    have ha2 : alpha1 (fun i : Fin 2 => stdFrame0 (σ (Fin.cast h7a
        (Fin.castAdd 2 (Fin.natAdd (2 + 1) i))))) =
        alpha1 ![stdFrame (σ 3), stdFrame (σ 4)] :=
      congrArg alpha1 (funext fun i => by fin_cases i <;> rfl)
    have ha3 : alpha1 (fun i : Fin 2 => stdFrame0 (σ (Fin.cast h7a
        (Fin.natAdd (2 + 1 + 2) i)))) =
        alpha1 ![stdFrame (σ 5), stdFrame (σ 6)] :=
      congrArg alpha1 (funext fun i => by fin_cases i <;> rfl)
    rw [ha0, ha1, ha2, ha3]; ring
  rw [Finset.sum_congr rfl fun σ _ => htr σ, Finset.sum_neg_distrib, sum_alpha_2122]

private lemma sum_trace_1222_zero (h7b : 1 + 2 + 2 + 2 = 7) :
    ∑ σ : Equiv.Perm (Fin 7),
      LinearMap.trace ℂ F2
        (((Equiv.Perm.sign σ : ℤ) : ℂ) •
          ((((connDiffForm conn1 conn2 0
              (fun i => stdFrame0 (σ (Fin.cast h7b
                (Fin.castAdd 2 (Fin.castAdd 2 (Fin.castAdd 2 i))))))).comp
            ((-curvatureForm conn1) 0
              (fun i => stdFrame0 (σ (Fin.cast h7b
                (Fin.castAdd 2 (Fin.castAdd 2 (Fin.natAdd 1 i)))))))).comp
            ((-curvatureForm conn1) 0
              (fun i => stdFrame0 (σ (Fin.cast h7b
                (Fin.castAdd 2 (Fin.natAdd (1 + 2) i))))))).comp
            ((-curvatureForm conn1) 0
              (fun i => stdFrame0 (σ (Fin.cast h7b
                (Fin.natAdd (1 + 2 + 2) i))))))) = 0 :=
  Finset.sum_eq_zero fun σ _ => by
    simp [connDiff_zero, curv1_zero, LinearMap.smul_comp, LinearMap.comp_smul,
      LinearMap.comp_neg, matE3_comp_E1, trace_matE3]

private lemma superPow4_step (t : ℝ) {k p₁ p₂ : ℕ} (hp1 : p₁ + 1 = k) (hp2 : p₂ + 2 = k)
    (v : Fin k → TangentSpace 𝓘(ℝ, Model 7) (0 : X7))
    (h1 : ∀ l : Fin 2, endWedge (superPow (redCurv t) 3 p₁ 1 l) (redCurv t 1 l 0) 0
      (fun idx => v (Fin.cast hp1 idx)) = 0) :
    superPow (redCurv t) 4 k 1 0 0 v =
      endWedge (superPow (redCurv t) 3 p₂ 1 0) (-curvatureForm conn1) 0
        (fun idx => v (Fin.cast hp2 idx)) := by
  change superMul (superPow (redCurv t) 3) (redCurv t) k 1 0 0 v = _
  rw [superMul_step_explicit t hp1 hp2,
    Finset.sum_eq_zero (fun l _ => by rw [h1 l, smul_zero]), zero_add,
    Finset.sum_eq_single (0 : Fin 2)
      (fun l _ hl0 => by
        have hl1 : l = 1 := by fin_cases l <;> simp_all
        subst hl1
        exact endWedge_eq_zero_of_right _ _ 0 _ (fun _ => rfl))
      (fun h => absurd (Finset.mem_univ _) h)]
  rfl

private lemma trace_superPow4_deg7_10 (t : ℝ) :
    LinearMap.trace ℂ F2 (superPow (redCurv t) 4 7 1 0 0 stdFrame0) =
      2 * (Real.sqrt t : ℂ) := by
  have h61 : 6 + 1 = 7 := by omega
  have h52 : 5 + 2 = 7 := by omega
  rw [superPow4_step t h61 h52 stdFrame0 (fun l =>
    endWedge_eq_zero_of_left _ _ 0 _ fun σ =>
      superPow3_deg6_std t 1 l _
        ((Fin.cast_injective h61).comp (σ.injective.comp (Fin.castAdd_injective 6 1)))),
    endWedge_congr_cast_left (by omega : 2 + 1 + 2 = 5) (by omega : 1 + 2 + 2 = 5) h52
      (-(Real.sqrt t : ℂ)) (superPow (redCurv t) 3 5 1 0)
      (endWedge (endWedge (-curvatureForm conn2) (connDiffForm conn1 conn2)) (-curvatureForm conn1))
      (endWedge (endWedge (connDiffForm conn1 conn2) (-curvatureForm conn1)) (-curvatureForm conn1))
      (-curvatureForm conn1) 0 stdFrame0 (superPow3_deg5_10 t),
    map_add, map_smul, map_smul,
    trace_endWedge4_cast _ (-curvatureForm conn2) (connDiffForm conn1 conn2)
      (-curvatureForm conn1) (-curvatureForm conn1) 0 stdFrame0,
    trace_endWedge4_cast _ (connDiffForm conn1 conn2) (-curvatureForm conn1)
      (-curvatureForm conn1) (-curvatureForm conn1) 0 stdFrame0,
    sum_trace_2122 _, sum_trace_1222_zero _]
  have hf1 : Nat.factorial 2 * Nat.factorial 1 * Nat.factorial 2 * Nat.factorial 2 = 8 := rfl
  rw [hf1]; simp only [smul_eq_mul]; push_cast; ring

private lemma superMul_deriv_diag {Ψ : SuperEndForm 7 X7 E7} (hΨ : IsSkewSuper Ψ)
    (t : ℝ) {k : ℕ} (hk : Odd k) (x : X7) (v : Fin k → TangentSpace 𝓘(ℝ, Model 7) x)
    (i j : Fin 2) (hij : i ≠ j) :
    superMul (superConnDeriv t) Ψ k i i x v =
      (-(((2 * Real.sqrt t : ℝ) : ℂ))⁻¹) • Ψ k j i x v := by
  let c : ℂ := (((2 * Real.sqrt t : ℝ) : ℂ))⁻¹
  have hneg : (-1 : ℂ) ^ k = -1 := hk.neg_one_pow
  have hw : ∀ a b : Fin 2,
      endWedge (superConnDeriv t 0 a b) (Ψ k b i) x
        (fun idx => v (Fin.cast (Nat.zero_add k) idx)) =
      (superConnDeriv t 0 a b x Fin.elim0).comp (Ψ k b i x v) := fun a b => by
    rw [endWedge_zero_left _ _ (hΨ k b i)]
    exact congrArg _ (congrArg (Ψ k b i x)
      (funext fun m => congrArg v (Fin.ext (Nat.zero_add m.1))))
  have hpos : ∀ p : Fin (k + 1), p ≠ 0 →
      (∑ l : Fin 2, (if i = l then (1 : ℂ) else (-1 : ℂ) ^ (k - p.1)) •
        endWedge (superConnDeriv t p.1 i l) (Ψ (k - p.1) l i) x
          (fun idx => v (Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2)) idx))) = 0 :=
    fun p hne => by
      obtain ⟨p', hp'⟩ := Nat.exists_eq_succ_of_ne_zero (show p.1 ≠ 0 from fun h => hne (Fin.ext h))
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [superMul_term (show (p' + 1) + (k - p.1) = k by have := p.2; omega) p hp',
        endWedge_eq_zero_of_left _ _ x _ (fun _ => rfl), smul_zero]
  unfold superMul
  rw [Finset.sum_eq_single (0 : Fin (k + 1)) (fun p _ hp => hpos p hp)
    (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single j
      (fun l _ hlj => by
        rw [superMul_term (Nat.zero_add k) 0 rfl, hw i l]
        have heq : l = i := by fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all
        subst heq
        have hz : superConnDeriv (n := 7) (X := X7) (E := E7) t 0 l l x Fin.elim0 = 0 := by
          simp [superConnDeriv]
        rw [hz, LinearMap.zero_comp, smul_zero])
      (fun h => absurd (Finset.mem_univ _) h),
    superMul_term (Nat.zero_add k) 0 rfl, hw i j, if_neg hij, hneg]
  have hsd : superConnDeriv (n := 7) (X := X7) (E := E7) t 0 i j x Fin.elim0 =
      c • LinearMap.id := by simp [superConnDeriv, hij, c]
  rw [hsd, LinearMap.smul_comp, LinearMap.id_comp, smul_smul, neg_one_mul]

private lemma superTrace_deriv_mul {Ψ : SuperEndForm 7 X7 E7} (hΨ : IsSkewSuper Ψ)
    (t : ℝ) :
    superTrace (superMul (superConnDeriv t) Ψ) 7 0 stdFrame0 =
      -((((2 * Real.sqrt t : ℝ) : ℂ))⁻¹ *
        (LinearMap.trace ℂ F2 (Ψ 7 1 0 0 stdFrame0) -
          LinearMap.trace ℂ F2 (Ψ 7 0 1 0 stdFrame0))) := by
  have hk : Odd (7 : ℕ) := ⟨3, rfl⟩
  unfold superTrace traceForm
  rw [superMul_deriv_diag hΨ t hk 0 stdFrame0 0 1 (by simp),
    superMul_deriv_diag hΨ t hk 0 stdFrame0 1 0 (by simp),
    map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

private lemma superIntegrand_eval {t : ℝ} (ht : 0 < t) :
    superTransgressionIntegrand conn1 conn2 t 7 0 stdFrame0 =
      (-(1 / 24 : ℂ)) * ((Real.exp (-t) : ℝ) : ℂ) := by
  unfold superTransgressionIntegrand
  have hsqrt : ((Real.sqrt t : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr ht)
  have hterm : ∀ m : ℕ,
      ((m.factorial : ℂ))⁻¹ *
        superTrace
          (superMul (superConnDeriv t)
            (superPow (superNeg (superCurvature conn1 conn2 t)) m))
          7 0 stdFrame0 =
      if 4 ≤ m then
        (-(1 / 24 : ℂ)) * ((-(t : ℂ)) ^ (m - 4) / (((m - 4).factorial : ℕ) : ℂ))
      else 0 := by
    intro m
    rw [superTrace_deriv_mul (isSkewSuper_pow _ m) t,
      superPow_binomial t m 7 1 0 0 stdFrame,
      superPow_binomial t m 7 0 1 0 stdFrame, map_sum, map_sum]
    by_cases hm : 4 ≤ m
    · rw [if_pos hm]
      have hmem : 4 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single 4
        (fun r _ hr => by simp [superPow_redCurv_7_ne4 t hr])
        (fun h => absurd hmem h),
        Finset.sum_eq_single 4
          (fun r _ hr => by simp [superPow_redCurv_7_ne4 t hr])
          (fun h => absurd hmem h)]
      rw [map_smul, map_smul, trace_superPow4_deg7_10 t, superPow4_deg7_01 t, map_zero,
        smul_zero, sub_zero, smul_eq_mul]
      have hch : ((m.factorial : ℂ))⁻¹ * (m.choose 4 : ℂ) =
          (1 / 24 : ℂ) / (((m - 4).factorial : ℕ) : ℂ) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial hm
        have hcast : (m.choose 4 : ℂ) * 24 * (((m - 4).factorial : ℕ) : ℂ) =
            (m.factorial : ℂ) := by
          exact_mod_cast (by simpa [Nat.factorial] using hnat)
        have hmf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have hdf : (((m - 4).factorial : ℕ) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hmf, hdf]
        linear_combination hcast
      have hcancel : (((2 * Real.sqrt t : ℝ) : ℂ))⁻¹ * (2 * (Real.sqrt t : ℂ)) = 1 := by
        push_cast; field_simp [hsqrt]
      calc ((m.factorial : ℂ))⁻¹ *
            -((((2 * Real.sqrt t : ℝ) : ℂ))⁻¹ *
              (((m.choose 4 : ℂ) * (-(t : ℂ)) ^ (m - 4)) * (2 * (Real.sqrt t : ℂ))))
          = -((((m.factorial : ℂ))⁻¹ * (m.choose 4 : ℂ)) * (-(t : ℂ)) ^ (m - 4) *
              ((((2 * Real.sqrt t : ℝ) : ℂ))⁻¹ * (2 * (Real.sqrt t : ℂ)))) := by ring
        _ = (-(1 / 24 : ℂ)) * ((-(t : ℂ)) ^ (m - 4) / (((m - 4).factorial : ℕ) : ℂ)) := by
            rw [hch, hcancel]; ring
    · rw [if_neg hm]
      have hs1 : ∑ r ∈ Finset.range (m + 1),
          LinearMap.trace ℂ F2
            (((m.choose r : ℂ) * (-(t : ℂ)) ^ (m - r)) •
              superPow (redCurv t) r 7 1 0 0 stdFrame) = 0 :=
        Finset.sum_eq_zero (fun r hr => by
          have hr4 : r ≠ 4 := by have := Finset.mem_range.mp hr; omega
          simp [superPow_redCurv_7_ne4 t hr4])
      have hs2 : ∑ r ∈ Finset.range (m + 1),
          LinearMap.trace ℂ F2
            (((m.choose r : ℂ) * (-(t : ℂ)) ^ (m - r)) •
              superPow (redCurv t) r 7 0 1 0 stdFrame) = 0 :=
        Finset.sum_eq_zero (fun r hr => by
          have hr4 : r ≠ 4 := by have := Finset.mem_range.mp hr; omega
          simp [superPow_redCurv_7_ne4 t hr4])
      rw [hs1, hs2]; simp
  simp_rw [hterm]
  have hsum_exp : Summable (fun d : ℕ => (-(t : ℂ)) ^ d / ((d.factorial : ℕ) : ℂ)) :=
    NormedSpace.expSeries_div_summable (-(t : ℂ))
  have hsum_shift : Summable (fun d : ℕ =>
      if 4 ≤ d + 4 then
        (-(1 / 24 : ℂ)) * ((-(t : ℂ)) ^ (d + 4 - 4) / (((d + 4 - 4).factorial : ℕ) : ℂ))
      else 0) := by
    simpa using hsum_exp.mul_left (-(1 / 24 : ℂ))
  have hsum_all : Summable (fun m : ℕ =>
      if 4 ≤ m then
        (-(1 / 24 : ℂ)) * ((-(t : ℂ)) ^ (m - 4) / (((m - 4).factorial : ℕ) : ℂ))
      else 0) :=
    (summable_nat_add_iff 4).mp hsum_shift
  rw [← hsum_all.sum_add_tsum_nat_add 4]
  have hhead : ∑ i ∈ Finset.range 4,
      (if 4 ≤ i then
        (-(1 / 24 : ℂ)) * ((-(t : ℂ)) ^ (i - 4) / (((i - 4).factorial : ℕ) : ℂ))
      else 0) = 0 :=
    Finset.sum_eq_zero (fun i hi => if_neg (by have := Finset.mem_range.mp hi; omega))
  simp only [hhead, zero_add, show ∀ i : ℕ, 4 ≤ i + 4 from fun _ => by omega, ↓reduceIte,
    Nat.add_sub_cancel, tsum_mul_left]
  rw [← congrFun NormedSpace.exp_eq_tsum_div (-(t : ℂ)), ← Complex.exp_eq_exp_ℂ]
  rw [show (-(t : ℂ)) = ((-t : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_exp]

private lemma superTransgression_eval :
    superTransgression conn1 conn2 7 0 stdFrame0 = -(1 / 24 : ℂ) := by
  unfold superTransgression
  have hae : (fun t : ℝ => superTransgressionIntegrand conn1 conn2 t 7 0 stdFrame0) =ᵐ[
      volume.restrict (Set.Ioi (0 : ℝ))]
      fun t : ℝ => (-(1 / 24 : ℂ)) * ((Real.exp (-t) : ℝ) : ℂ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact superIntegrand_eval ht
  have hreal : (∫ t in Set.Ioi (0 : ℝ), ((Real.exp (-t) : ℝ) : ℂ)) =
      ((∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) : ℝ) : ℂ) := integral_ofReal
  rw [integral_congr_ae hae, integral_const_mul, hreal]
  have hexp : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t)) = 1 := by
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun x : ℝ => -Real.exp (-x)) (Real.exp (-t)) t := fun t _ => by
      have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-t) * (-1)) t :=
        Real.hasDerivAt_exp (-t) |>.comp t (hasDerivAt_neg t)
      simpa using h1.fun_neg
    have hint : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi (0 : ℝ)) := by
      simpa using exp_neg_integrableOn_Ioi (0 : ℝ) one_pos
    have htend : Filter.Tendsto (fun x : ℝ => -Real.exp (-x)) Filter.atTop (nhds 0) := by
      simpa using (Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot).neg
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
    simp
  rw [hexp]
  norm_num

theorem refutation : ¬ (type_of% @OMA.S_mo_296120.main) := by
  intro h
  have heq := h 7 X7 F2 E7 conn1 conn2
  have hval : chernWeilTransgression conn1 conn2 7 0 stdFrame0 =
      superTransgression conn1 conn2 7 0 stdFrame0 := by
    rw [heq]
  rw [chernWeil_eval, superTransgression_eval] at hval
  norm_num at hval

end OMA.Disproof_mo_296120

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_296120.main) :=
  OMA.Disproof_mo_296120.refutation
