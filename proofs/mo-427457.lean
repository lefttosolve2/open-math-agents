import OMAStatements.S_mo_427457

open scoped ContDiff Manifold
open OMA.S_mo_427457

namespace OMA.S_mo_427457_Proof

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

private def e0 : E2 := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0)
private def e1 : E2 := WithLp.toLp 2 (fun i : Fin 2 => if i = 1 then (1 : ℝ) else 0)

private lemma e0_apply_zero : e0 0 = 1 := rfl
private lemma e0_apply_one : e0 1 = 0 := rfl
private lemma e1_apply_zero : e1 0 = 0 := rfl
private lemma e1_apply_one : e1 1 = 1 := rfl

private lemma eq_lin_comb (w : E2) : w = w 0 • e0 + w 1 • e1 := by
  ext i
  fin_cases i <;> simp [e0, e1]

private noncomputable def coordCLM (i : Fin 2) : E2 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => x i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private lemma coordCLM_apply (i : Fin 2) (x : E2) : coordCLM i x = x i := rfl

private lemma contDiff_of_smoothFun (f : SmoothFun 2 E2) : ContDiff ℝ ∞ (f : E2 → ℝ) :=
  contMDiff_iff_contDiff.mp f.contMDiff

private lemma differentiable_of_smoothFun (f : SmoothFun 2 E2) : Differentiable ℝ (f : E2 → ℝ) :=
  (contDiff_of_smoothFun f).differentiable (by simp)

private lemma contDiff_fderiv_dir (f : SmoothFun 2 E2) (v : E2) :
    ContDiff ℝ ∞ (fun x : E2 => fderiv ℝ (f : E2 → ℝ) x v) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ (f : E2 → ℝ)) :=
    (contDiff_of_smoothFun f).fderiv_right (by simp)
  exact h1.clm_apply contDiff_const

private lemma fderiv_dir_comm (f : SmoothFun 2 E2) (x u v : E2) :
    fderiv ℝ (fun y : E2 => fderiv ℝ (f : E2 → ℝ) y u) x v =
      fderiv ℝ (fun y : E2 => fderiv ℝ (f : E2 → ℝ) y v) x u := by
  have hfd' : ContDiff ℝ ∞ (fderiv ℝ (f : E2 → ℝ)) :=
    (contDiff_of_smoothFun f).fderiv_right (by simp)
  have hfd : Differentiable ℝ (fderiv ℝ (f : E2 → ℝ)) := hfd'.differentiable (by simp)
  have hu := ((hfd x).hasFDerivAt.clm_apply (hasFDerivAt_const u x)).fderiv
  have hv := ((hfd x).hasFDerivAt.clm_apply (hasFDerivAt_const v x)).fderiv
  rw [hu, hv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    map_zero, zero_apply, zero_add]
  have hsymm : IsSymmSndFDerivAt ℝ (f : E2 → ℝ) x :=
    (contDiff_of_smoothFun f).contDiffAt.isSymmSndFDerivAt (by simp; decide)
  exact hsymm.eq v u

private noncomputable def stdBracketFun (f g : SmoothFun 2 E2) : SmoothFun 2 E2 :=
  ⟨fun x =>
      fderiv ℝ (f : E2 → ℝ) x e0 * fderiv ℝ (g : E2 → ℝ) x e1 -
        fderiv ℝ (f : E2 → ℝ) x e1 * fderiv ℝ (g : E2 → ℝ) x e0,
    contMDiff_iff_contDiff.mpr <|
      ((contDiff_fderiv_dir f e0).mul (contDiff_fderiv_dir g e1)).sub
        ((contDiff_fderiv_dir f e1).mul (contDiff_fderiv_dir g e0))⟩

private noncomputable def stdBracketLinear (f : SmoothFun 2 E2) :
    SmoothFun 2 E2 →ₗ[ℝ] SmoothFun 2 E2 where
  toFun := stdBracketFun f
  map_add' g h := by
    ext x
    have hg := differentiable_of_smoothFun g x
    have hh := differentiable_of_smoothFun h x
    change fderiv ℝ (f : E2 → ℝ) x e0 * fderiv ℝ (⇑g + ⇑h) x e1 -
        fderiv ℝ (f : E2 → ℝ) x e1 * fderiv ℝ (⇑g + ⇑h) x e0 =
      (fderiv ℝ (f : E2 → ℝ) x e0 * fderiv ℝ (g : E2 → ℝ) x e1 -
        fderiv ℝ (f : E2 → ℝ) x e1 * fderiv ℝ (g : E2 → ℝ) x e0) +
      (fderiv ℝ (f : E2 → ℝ) x e0 * fderiv ℝ (h : E2 → ℝ) x e1 -
        fderiv ℝ (f : E2 → ℝ) x e1 * fderiv ℝ (h : E2 → ℝ) x e0)
    rw [fderiv_add hg hh]
    simp only [add_apply]
    ring
  map_smul' c g := by
    ext x
    have hg := differentiable_of_smoothFun g x
    change fderiv ℝ (f : E2 → ℝ) x e0 * fderiv ℝ (c • (g : E2 → ℝ)) x e1 -
        fderiv ℝ (f : E2 → ℝ) x e1 * fderiv ℝ (c • (g : E2 → ℝ)) x e0 =
      c * (fderiv ℝ (f : E2 → ℝ) x e0 * fderiv ℝ (g : E2 → ℝ) x e1 -
        fderiv ℝ (f : E2 → ℝ) x e1 * fderiv ℝ (g : E2 → ℝ) x e0)
    rw [fderiv_const_smul hg]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring

private noncomputable def stdBracket :
    SmoothFun 2 E2 →ₗ[ℝ] SmoothFun 2 E2 →ₗ[ℝ] SmoothFun 2 E2 where
  toFun := stdBracketLinear
  map_add' f g := by
    ext h x
    have hf := differentiable_of_smoothFun f x
    have hg := differentiable_of_smoothFun g x
    change fderiv ℝ (⇑f + ⇑g) x e0 * fderiv ℝ (h : E2 → ℝ) x e1 -
        fderiv ℝ (⇑f + ⇑g) x e1 * fderiv ℝ (h : E2 → ℝ) x e0 =
      (fderiv ℝ (f : E2 → ℝ) x e0 * fderiv ℝ (h : E2 → ℝ) x e1 -
        fderiv ℝ (f : E2 → ℝ) x e1 * fderiv ℝ (h : E2 → ℝ) x e0) +
      (fderiv ℝ (g : E2 → ℝ) x e0 * fderiv ℝ (h : E2 → ℝ) x e1 -
        fderiv ℝ (g : E2 → ℝ) x e1 * fderiv ℝ (h : E2 → ℝ) x e0)
    rw [fderiv_add hf hg]
    simp only [add_apply]
    ring
  map_smul' c f := by
    ext h x
    have hf := differentiable_of_smoothFun f x
    change fderiv ℝ (c • (f : E2 → ℝ)) x e0 * fderiv ℝ (h : E2 → ℝ) x e1 -
        fderiv ℝ (c • (f : E2 → ℝ)) x e1 * fderiv ℝ (h : E2 → ℝ) x e0 =
      c * (fderiv ℝ (f : E2 → ℝ) x e0 * fderiv ℝ (h : E2 → ℝ) x e1 -
        fderiv ℝ (f : E2 → ℝ) x e1 * fderiv ℝ (h : E2 → ℝ) x e0)
    rw [fderiv_const_smul hf]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring

private lemma stdBracket_apply (f g : SmoothFun 2 E2) (x : E2) :
    stdBracket f g x =
      fderiv ℝ (f : E2 → ℝ) x e0 * fderiv ℝ (g : E2 → ℝ) x e1 -
        fderiv ℝ (f : E2 → ℝ) x e1 * fderiv ℝ (g : E2 → ℝ) x e0 := rfl

private lemma isPoissonBracket_stdBracket : IsPoissonBracket 2 E2 stdBracket where
  antisymm f g := by
    ext x
    simp only [stdBracket_apply, ContMDiffMap.coe_neg, Pi.neg_apply]
    ring
  leibniz f g h := by
    ext x
    have hg := differentiable_of_smoothFun g x
    have hh := differentiable_of_smoothFun h x
    simp only [stdBracket_apply, ContMDiffMap.coe_add, ContMDiffMap.coe_mul,
      Pi.add_apply, Pi.mul_apply]
    change fderiv ℝ f x e0 * fderiv ℝ (⇑g * ⇑h) x e1 -
        fderiv ℝ f x e1 * fderiv ℝ (⇑g * ⇑h) x e0 = _
    rw [fderiv_mul hg hh]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  jacobi f g h := by
    ext x
    have df_d : ∀ u : SmoothFun 2 E2, ∀ v : E2,
        Differentiable ℝ (fun y : E2 => fderiv ℝ (u : E2 → ℝ) y v) := fun u v =>
      (contDiff_fderiv_dir u v).differentiable (by simp)
    have hB_eq : ∀ (u v : SmoothFun 2 E2) (w : E2),
        fderiv ℝ (stdBracket u v : E2 → ℝ) x w =
          fderiv ℝ (fun y => fderiv ℝ (u : E2 → ℝ) y e0) x w * fderiv ℝ (v : E2 → ℝ) x e1 +
          fderiv ℝ (u : E2 → ℝ) x e0 * fderiv ℝ (fun y => fderiv ℝ (v : E2 → ℝ) y e1) x w -
          (fderiv ℝ (fun y => fderiv ℝ (u : E2 → ℝ) y e1) x w * fderiv ℝ (v : E2 → ℝ) x e0 +
          fderiv ℝ (u : E2 → ℝ) x e1 * fderiv ℝ (fun y => fderiv ℝ (v : E2 → ℝ) y e0) x w) := by
      intro u v w
      have h1 := (((df_d u e0 x).hasFDerivAt.mul (df_d v e1 x).hasFDerivAt).sub
        ((df_d u e1 x).hasFDerivAt.mul (df_d v e0 x).hasFDerivAt)).fderiv
      have h1w := congrArg (fun L : E2 →L[ℝ] ℝ => L w) h1
      change fderiv ℝ (stdBracket u v : E2 → ℝ) x w = _ at h1w
      simp only [sub_apply, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h1w
      rw [h1w]
      ring
    simp only [stdBracket_apply, ContMDiffMap.coe_add, Pi.add_apply]
    rw [hB_eq g h e1, hB_eq g h e0, hB_eq f g e0, hB_eq f g e1, hB_eq f h e0, hB_eq f h e1]
    rw [fderiv_dir_comm f x e1 e0, fderiv_dir_comm g x e1 e0, fderiv_dir_comm h x e1 e0]
    ring

private noncomputable def coordFun (i : Fin 2) : SmoothFun 2 E2 :=
  ⟨fun x => x i, contMDiff_iff_contDiff.mpr (coordCLM i).contDiff⟩

private lemma fderiv_coordFun (i : Fin 2) (x v : E2) :
    fderiv ℝ (coordFun i : E2 → ℝ) x v = v i := by
  have h := (coordCLM i).hasFDerivAt (x := x)
  change fderiv ℝ (coordCLM i) x v = v i
  rw [h.fderiv]
  rfl

private noncomputable def Hsum : SmoothFun 2 E2 := coordFun 0 + coordFun 1

private noncomputable def H_fn (p : E2 × ℝ) : ℝ := p.1 0 + p.2 * p.1 1

private lemma H_smooth : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ H_fn := by
  have h0 : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : E2 × ℝ => p.1 0) :=
    (contMDiff_iff_contDiff.mpr (coordCLM 0).contDiff).comp contMDiff_fst
  have h1 : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : E2 × ℝ => p.1 1) :=
    (contMDiff_iff_contDiff.mpr (coordCLM 1).contDiff).comp contMDiff_fst
  have ht : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : E2 × ℝ => p.2) := contMDiff_snd
  exact h0.add (ht.mul h1)

private lemma counterexample :
    ¬ (∃ (H₀ : SmoothFun 2 E2)
        (B : ℝ → SmoothFun 2 E2 →ₗ[ℝ] SmoothFun 2 E2 →ₗ[ℝ] SmoothFun 2 E2),
        (∀ t, IsPoissonBracket 2 E2 (B t)) ∧
        (∀ f g : SmoothFun 2 E2,
          ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : E2 × ℝ => B p.2 f g p.1)) ∧
        (∀ (t : ℝ) (Ht : SmoothFun 2 E2), (∀ x, Ht x = H_fn (x, t)) →
          ∀ f : SmoothFun 2 E2, stdBracket Ht f = B t H₀ f)) := by
  rintro ⟨H₀, B, hB_pois, _, hMatch⟩
  have hB_self : ∀ t : ℝ, B t H₀ H₀ = 0 := by
    intro t
    have ha := (hB_pois t).antisymm H₀ H₀
    ext x
    have hax : (B t H₀ H₀) x = -(B t H₀ H₀) x := by
      simpa [ContMDiffMap.coe_neg, Pi.neg_apply] using
        congrArg (fun f : SmoothFun 2 E2 => f x) ha
    simp only [ContMDiffMap.coe_zero, Pi.zero_apply]
    linarith
  have h0 : stdBracket (coordFun 0) H₀ = 0 := by
    rw [hMatch 0 (coordFun 0) (fun x => by simp [coordFun, H_fn]) H₀, hB_self 0]
  have hderiv1 : ∀ x : E2, fderiv ℝ (H₀ : E2 → ℝ) x e1 = 0 := by
    intro x
    have hx := congrArg (fun f : SmoothFun 2 E2 => f x) h0
    simp only [stdBracket_apply, ContMDiffMap.coe_zero, Pi.zero_apply,
      fderiv_coordFun, e0_apply_zero, e1_apply_zero] at hx
    linarith
  have hHsum_deriv : ∀ x v : E2, fderiv ℝ (Hsum : E2 → ℝ) x v = v 0 + v 1 := by
    intro x v
    have hc0 := (differentiable_of_smoothFun (coordFun 0)) x
    have hc1 := (differentiable_of_smoothFun (coordFun 1)) x
    change fderiv ℝ ((coordFun 0 : E2 → ℝ) + (coordFun 1 : E2 → ℝ)) x v = v 0 + v 1
    rw [fderiv_add hc0 hc1, add_apply, fderiv_coordFun, fderiv_coordFun]
  have h1 : stdBracket Hsum H₀ = 0 := by
    rw [hMatch 1 Hsum (fun x => by
      change (coordFun 0) x + (coordFun 1) x = H_fn (x, 1)
      simp [coordFun, H_fn]) H₀, hB_self 1]
  have hderiv0 : ∀ x : E2, fderiv ℝ (H₀ : E2 → ℝ) x e0 = 0 := by
    intro x
    have hx := congrArg (fun f : SmoothFun 2 E2 => f x) h1
    simp only [stdBracket_apply, ContMDiffMap.coe_zero, Pi.zero_apply,
      hHsum_deriv, e0_apply_zero, e0_apply_one, e1_apply_zero, e1_apply_one] at hx
    linarith [hderiv1 x]
  have hfderiv_zero : ∀ x : E2, fderiv ℝ (H₀ : E2 → ℝ) x = 0 := by
    intro x
    ext w
    rw [eq_lin_comb w, map_add, map_smul, map_smul, hderiv0 x, hderiv1 x]
    simp
  have hconst : ∀ x : E2, H₀ x = H₀ 0 := fun x =>
    is_const_of_fderiv_eq_zero (differentiable_of_smoothFun H₀) hfderiv_zero x 0
  let c : ℝ := H₀ 0
  have hH₀_eq : H₀ = c • (1 : SmoothFun 2 E2) := by
    ext x
    simp [c, hconst x]
  have hB1_zero : (B 0 1 (coordFun 1)) 0 = 0 := by
    have hleib := (hB_pois 0).leibniz (coordFun 1) 1 1
    have hx := congrArg (fun f : SmoothFun 2 E2 => f 0) hleib
    simp only [one_mul, mul_one, ContMDiffMap.coe_add, Pi.add_apply] at hx
    have hf1 : (B 0 (coordFun 1) 1) 0 = 0 := by linarith
    have ha := congrArg (fun f : SmoothFun 2 E2 => f 0)
      ((hB_pois 0).antisymm 1 (coordFun 1))
    simp only [ContMDiffMap.coe_neg, Pi.neg_apply] at ha
    linarith
  have hLHS : (stdBracket (coordFun 0) (coordFun 1)) 0 = 1 := by
    simp [stdBracket_apply, fderiv_coordFun, e0_apply_zero, e0_apply_one,
      e1_apply_zero, e1_apply_one]
  have hRHS : (B 0 H₀ (coordFun 1)) 0 = 0 := by
    rw [hH₀_eq, map_smul, LinearMap.smul_apply]
    simp [hB1_zero]
  have h_eq := congrArg (fun f : SmoothFun 2 E2 => f 0)
    (hMatch 0 (coordFun 0) (fun x => by simp [coordFun, H_fn]) (coordFun 1))
  linarith

end OMA.S_mo_427457_Proof

/-- Disproof of the general affirmative claim: on `ℝ²` with standard Poisson bracket and
`H(x, t) = x₀ + t x₁`, antisymmetry of `B_t` forces `{H(., t), H₀} = 0` for all `t`, making
`H₀` constant and `{H₀, f}_t = 0 ≠ 1 = {x₀, x₁}`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427457.main) := by
  intro hmain
  exact OMA.S_mo_427457_Proof.counterexample
    (hmain 2 OMA.S_mo_427457_Proof.E2 OMA.S_mo_427457_Proof.stdBracket
      OMA.S_mo_427457_Proof.isPoissonBracket_stdBracket
      OMA.S_mo_427457_Proof.H_fn OMA.S_mo_427457_Proof.H_smooth)
