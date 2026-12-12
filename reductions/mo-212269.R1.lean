import OMAStatements.S_mo_212269

/-!
# Testing knotted-geodesic metrics by first variation

An ambient smooth bilinear field restricts to a smooth metric on the sphere when
its values there are symmetric and positive definite. Every smooth periodic
tangent field along a loop gives a global periodic variation by normalizing the
perturbed loop. The two remaining problems are the metric construction with an
explicit nonzero first-variation test and the derivative formula for the energy
of that normalized variation.
-/

open Set Metric
open scoped Manifold ContDiff InnerProductSpace

open OMA.S_mo_212269

namespace OMA.R_mo_212269_R1

private theorem smooth_sphere_coe :
    ContMDiff (𝓡 3) (𝓘(ℝ, Ambient)) ∞ (fun x : ThreeSphere => (x : Ambient)) := by
  letI : Fact (Module.finrank ℝ Ambient = 3 + 1) := ⟨by simp [Ambient]⟩
  exact contMDiff_coe_sphere

private theorem normalized_variation {γ : ℝ → ThreeSphere} {V : ℝ → Ambient}
    (hγ : ContMDiff (𝓘(ℝ, ℝ)) (𝓡 3) ∞ γ) (hpγ : Function.Periodic γ 1)
    (hV : ContDiff ℝ ∞ V) (hpV : Function.Periodic V 1)
    (hT : ∀ t, ⟪(γ t : Ambient), V t⟫_ℝ = 0) :
    ∃ F : ℝ × ℝ → ThreeSphere,
      ContMDiff (𝓘(ℝ, ℝ × ℝ)) (𝓡 3) ∞ F ∧
      (∀ s, Function.Periodic (fun t => F (s, t)) 1) ∧
      (∀ t, F (0, t) = γ t) ∧
      ∀ s t, (F (s, t) : Ambient) =
        let y := (γ t : Ambient) + s • V t
        ‖y‖⁻¹ • y := by
  let y (p : ℝ × ℝ) : Ambient := (γ p.2 : Ambient) + p.1 • V p.2
  have hy (p : ℝ × ℝ) : y p ≠ 0 := by
    have hi : ⟪(γ p.2 : Ambient), y p⟫_ℝ = 1 := by
      simp [y, inner_add_right, real_inner_smul_right, hT]
    intro hz
    simp [hz] at hi
  let c (p : ℝ × ℝ) : Ambient := ‖y p‖⁻¹ • y p
  have hc (p : ℝ × ℝ) : c p ∈ sphere (0 : Ambient) 1 := by
    rw [mem_sphere_zero_iff_norm, show c p = ‖y p‖⁻¹ • y p from rfl,
      norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hy p))]
  have hg : ContDiff ℝ ∞ (fun t => (γ t : Ambient)) :=
    contMDiff_iff_contDiff.mp (smooth_sphere_coe.comp hγ)
  have hyDiff : ContDiff ℝ ∞ y :=
    (hg.comp contDiff_snd).add (contDiff_fst.smul (hV.comp contDiff_snd))
  have hcDiff : ContDiff ℝ ∞ c :=
    ((hyDiff.norm ℝ hy).inv fun p => norm_ne_zero_iff.mpr (hy p)).smul hyDiff
  letI : Fact (Module.finrank ℝ Ambient = 3 + 1) := ⟨by simp [Ambient]⟩
  refine ⟨Set.codRestrict c _ hc, (contMDiff_iff_contDiff.mpr hcDiff).codRestrict_sphere hc,
    ?_, ?_, fun _ _ => rfl⟩
  · intro s t
    apply Subtype.ext
    change c (s, t + 1) = c (s, t)
    simp [c, y, hpγ t, hpV t]
  · intro t
    apply Subtype.ext
    change c (0, t) = (γ t : Ambient)
    simp [c, y]

/-- Construct a metric whose ambient first-variation integral is nonzero for some
periodic tangent field along every regular, simple, unknotted loop. -/
def H1 : Prop :=
  ∃ G : Ambient → AmbientBilinear, ContDiff ℝ ∞ G ∧
    (∀ x : ThreeSphere, ∀ u v, G x u v = G x v u) ∧
    (∀ x : ThreeSphere, ∀ u, u ≠ 0 → 0 < G x u u) ∧
    ∀ γ : ℝ → ThreeSphere,
      ContMDiff (𝓘(ℝ, ℝ)) (𝓡 3) ∞ γ → Function.Periodic γ 1 →
      InjOn γ (Ico 0 1) → (∀ t, deriv (fun u => (γ u : Ambient)) t ≠ 0) →
      (∃ h : ThreeSphere ≃ₜ ThreeSphere, h '' range γ = equator) →
      ∃ V : ℝ → Ambient, ContDiff ℝ ∞ V ∧ Function.Periodic V 1 ∧
        (∀ t, ⟪(γ t : Ambient), V t⟫_ℝ = 0) ∧
        (∫ t in (0 : ℝ)..1,
          let x := (γ t : Ambient)
          let v := deriv (fun u => (γ u : Ambient)) t
          fderiv ℝ G x (V t) v v + G x (deriv V t) v + G x v (deriv V t)) ≠ 0

/-- Differentiate the energy of the normalized perturbation in the tangent direction. -/
def H2 : Prop :=
  ∀ (G : Ambient → AmbientBilinear), ContDiff ℝ ∞ G →
    ∀ (γ : ℝ → ThreeSphere), ContMDiff (𝓘(ℝ, ℝ)) (𝓡 3) ∞ γ →
    ∀ (V : ℝ → Ambient), ContDiff ℝ ∞ V → (∀ t, ⟪(γ t : Ambient), V t⟫_ℝ = 0) →
    HasDerivAt (fun s : ℝ =>
      let c (t : ℝ) : Ambient :=
        let y := (γ t : Ambient) + s • V t
        ‖y‖⁻¹ • y
      ∫ t in (0 : ℝ)..1, G (c t) (deriv c t) (deriv c t))
      (∫ t in (0 : ℝ)..1,
        let x := (γ t : Ambient)
        let v := deriv (fun u => (γ u : Ambient)) t
        fderiv ℝ G x (V t) v v + G x (deriv V t) v + G x v (deriv V t)) 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_212269.main := by
  rintro ⟨G, hG, hsymm, hpos, htest⟩ hderiv
  let g := fun x : ThreeSphere => G (x : Ambient)
  refine ⟨g, (contMDiff_iff_contDiff.mpr hG).comp smooth_sphere_coe, hsymm, hpos, ?_⟩
  intro γ hγ hpγ hsimple hregular hstat hunknot
  obtain ⟨V, hV, hpV, hT, hne⟩ := htest γ hγ hpγ hsimple hregular hunknot
  obtain ⟨F, hF, hpF, hF0, hFa⟩ := normalized_variation hγ hpγ hV hpV hT
  have hzero := hstat F hF hpF hF0
  have he := hderiv G hG γ hγ V hV hT
  have heq (s : ℝ) : (fun t => (F (s, t) : Ambient)) = fun t =>
      let y := (γ t : Ambient) + s • V t
      ‖y‖⁻¹ • y := funext (hFa s)
  simp only [loopEnergy, g, heq, hFa] at hzero
  exact hne (he.unique hzero)

end OMA.R_mo_212269_R1
