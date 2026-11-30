import OMAStatements.S_mo_510530
import Mathlib

open Bundle
open scoped Manifold ContDiff

namespace P510530

lemma md (f f' : ℝ → ℝ) (hf' : ∀ x, HasDerivAt f (f' x) x) (p w : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f p : ℝ → ℝ) w = f' p * w := by
  have := (hf' p).hasFDerivAt.fderiv
  rw [mfderiv_eq_fderiv, this]
  show w • f' p = f' p * w
  rw [smul_eq_mul, mul_comm]

-- derivative of tangent map on model space
lemma key (f f' : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hf' : ∀ x, HasDerivAt f (f' x) x)
    (v : TangentBundle 𝓘(ℝ, ℝ) ℝ) (z : ℝ × ℝ) :
    (mfderiv ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ)))
      (tangentMap 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f) v : ℝ × ℝ → ℝ × ℝ) z =
    fderiv ℝ (fun x : ℝ × ℝ => (f x.1, f' x.1 * x.2)) (v.1, v.2) z := by
  have hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f := hf.contMDiff
  have h2 := (hc.contMDiff_tangentMap (m := ∞) (by simp)).mdifferentiableAt (x := v) (by simp)
  rw [h2.mfderiv]
  simp [writtenInExtChartAt, extChartAt]
  congr 2
  funext x
  show (f x.1, (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f x.1 : ℝ → ℝ) x.2) = _
  rw [md f f' hf']
  rfl

lemma tm (f f' : ℝ → ℝ) (hf' : ∀ x, HasDerivAt f (f' x) x) (p w : ℝ) :
    tangentMap 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f (⟨p, w⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) = ⟨f p, f' p * w⟩ := by
  show (⟨f p, (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f p : ℝ → ℝ) w⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) = _
  rw [md f f' hf']

lemma inj (S : OMA.S_mo_510530.Identifications) (u1 u2 : TangentBundle 𝓘(ℝ, ℝ) ℝ) (h : u1 = u2)
    (z1 z2 : ℝ × ℝ) (r : ℝ × ℝ)
    (h1 : (S ℝ ℝ u1 z1 : ℝ × ℝ) = r) (h2 : (S ℝ ℝ u2 z2 : ℝ × ℝ) = r) : z1 = z2 := by
  subst h
  exact (S ℝ ℝ u1).injective (h1.trans h2.symm)

noncomputable def g : ℝ ≃ ℝ where
  toFun x := Real.cosh 1 * (x - 1) + Real.sinh 1
  invFun y := (y - Real.sinh 1) / Real.cosh 1 + 1
  left_inv x := by
    have := (Real.cosh_pos 1).ne'
    field_simp
    ring
  right_inv y := by
    have := (Real.cosh_pos 1).ne'
    field_simp
    ring

end P510530

open P510530 in
theorem OMA.solution : type_of% @OMA.S_mo_510530.main := by
  rintro ⟨S, hS⟩
  have hc := (Real.cosh_pos 1).ne'
  have hf1 : ContDiff ℝ ∞ (Real.sinhEquiv : ℝ → ℝ) := Real.contDiff_sinh
  have hf2 : ContDiff ℝ ∞ (Real.sinhEquiv.symm : ℝ → ℝ) := Real.contDiff_arsinh
  have hg1 : ContDiff ℝ ∞ (g : ℝ → ℝ) := by
    show ContDiff ℝ ∞ (fun x : ℝ => Real.cosh 1 * (x - 1) + Real.sinh 1)
    fun_prop
  have hg2 : ContDiff ℝ ∞ (g.symm : ℝ → ℝ) := by
    show ContDiff ℝ ∞ (fun y : ℝ => (y - Real.sinh 1) / Real.cosh 1 + 1)
    fun_prop
  have dF : ∀ x, HasDerivAt (Real.sinhEquiv : ℝ → ℝ) (Real.cosh x) x := Real.hasDerivAt_sinh
  have dG : ∀ x, HasDerivAt (g : ℝ → ℝ) ((fun _ => Real.cosh 1) x) x := by
    intro x
    show HasDerivAt (fun x : ℝ => Real.cosh 1 * (x - 1) + Real.sinh 1) (Real.cosh 1) x
    have := (((hasDerivAt_id x).sub_const 1).const_mul (Real.cosh 1)).add_const (Real.sinh 1)
    simpa using this
  let v : TangentBundle 𝓘(ℝ, ℝ) ℝ := ⟨1, 1⟩
  have h1 := hS ℝ ℝ ℝ ℝ Real.sinhEquiv hf1.contMDiff hf2.contMDiff v ((1, 0) : ℝ × ℝ)
  have h2 := hS ℝ ℝ ℝ ℝ g hg1.contMDiff hg2.contMDiff v ((1, 0) : ℝ × ℝ)
  have hg0 : (g : ℝ → ℝ) 1 = Real.sinhEquiv 1 := by
    show Real.cosh 1 * (1 - 1) + Real.sinh 1 = Real.sinh 1
    simp
  have e := inj S _ _ ((tm _ _ dF 1 1).trans ((tm _ _ dG 1 1).trans (by rw [hg0])).symm) _ _
    ((Real.cosh 1 * (@id (ℝ × ℝ) (S ℝ ℝ v ((1, 0) : ℝ × ℝ))).1,
      Real.cosh 1 * (@id (ℝ × ℝ) (S ℝ ℝ v ((1, 0) : ℝ × ℝ))).2) : ℝ × ℝ)
    (h1.trans (Prod.ext (md _ _ dF 1 _) (md _ _ dF 1 _)))
    (h2.trans (Prod.ext (md _ _ dG 1 _) (md _ _ dG 1 _)))
  rw [key _ _ hf1 dF, key _ _ hg1 dG] at e
  have e2 : ((fderiv ℝ (fun x : ℝ × ℝ => (Real.sinhEquiv x.1, Real.cosh x.1 * x.2))
      ((1, 1) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ)).2 =
      ((fderiv ℝ (fun x : ℝ × ℝ => (g x.1, Real.cosh 1 * x.2))
      ((1, 1) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ)).2 := congrArg Prod.snd e
  have a0 := ((Real.hasDerivAt_cosh 1).comp_hasFDerivAt ((1, 1) : ℝ × ℝ)
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((1, 1) : ℝ × ℝ)))).mul
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((1, 1) : ℝ × ℝ)))
  have a1 : HasFDerivAt (fun x : ℝ × ℝ => Real.cosh x.1 * x.2) _ ((1, 1) : ℝ × ℝ) := a0
  have a2 : HasFDerivAt (fun x : ℝ × ℝ => Real.cosh 1 * x.2) _ ((1, 1) : ℝ × ℝ) :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((1, 1) : ℝ × ℝ))).const_mul (Real.cosh 1)
  have b1 : DifferentiableAt ℝ (fun x : ℝ × ℝ => Real.sinhEquiv x.1) ((1, 1) : ℝ × ℝ) :=
    (Real.differentiable_sinh.differentiableAt).comp _ differentiableAt_fst
  have b2 : DifferentiableAt ℝ (fun x : ℝ × ℝ => g x.1) ((1, 1) : ℝ × ℝ) :=
    DifferentiableAt.comp ((1, 1) : ℝ × ℝ) (g := (g : ℝ → ℝ)) (f := Prod.fst) (dG 1).differentiableAt differentiableAt_fst
  rw [b1.fderiv_prodMk a1.differentiableAt, b2.fderiv_prodMk a2.differentiableAt,
    a1.fderiv, a2.fderiv] at e2
  simp at e2
