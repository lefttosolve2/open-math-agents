import OMAStatements.S_mo_149701
import Mathlib

namespace OMA.P_mo_149701

theorem lift {R X Y Z : Type} [Ring R] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [AddCommGroup Z] [Module R Z] (f : X →ₗ[R] Y) (hf : Function.Injective f) (φ : Z →ₗ[R] Y)
    (hφ : ∀ z, φ z ∈ Set.range f) : ∃ u : Z →ₗ[R] X, f.comp u = φ := by
  refine ⟨(LinearEquiv.ofInjective f hf).symm.toLinearMap.comp
    (φ.codRestrict (LinearMap.range f) (fun z => by
      obtain ⟨x, hx⟩ := hφ z; exact ⟨x, hx⟩)), ?_⟩
  ext z
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
  generalize hw : φ.codRestrict (LinearMap.range f) _ z = w
  have e : (((LinearEquiv.ofInjective f hf) ((LinearEquiv.ofInjective f hf).symm w)) : Y) =
      f ((LinearEquiv.ofInjective f hf).symm w) := LinearEquiv.ofInjective_apply _ _
  rw [LinearEquiv.apply_symm_apply] at e
  rw [← e, ← hw]
  rfl

end OMA.P_mo_149701

open OMA.P_mo_149701 in
theorem OMA.solution : type_of% @OMA.S_mo_149701.main := by
  intro R A B C D E F _ _ _ _ _ _ _ _ _ _ _ _ _ f g k h γ β α hf hfg hk hkh h1 h2
  have hgf : ∀ a, g (f a) = 0 := fun a => (hfg (f a)).mpr ⟨a, rfl⟩
  have hhk : ∀ d, h (k d) = 0 := fun d => (hkh (k d)).mpr ⟨d, rfl⟩
  -- the difference of two splittings maps into the image of the kernel map
  have hσ : ∀ (s₀ : C →ₗ[R] B) (t₀ : F →ₗ[R] E), g.comp s₀ = LinearMap.id →
      h.comp t₀ = LinearMap.id → ∃ σ : C →ₗ[R] D, k.comp σ = β.comp s₀ - t₀.comp α := by
    intro s₀ t₀ hs ht
    apply lift k hk
    intro c
    apply (hkh _).mp
    have e1 : h (β (s₀ c)) = α (g (s₀ c)) := LinearMap.congr_fun h2 (s₀ c)
    have e2 : g (s₀ c) = c := LinearMap.congr_fun hs c
    have e3 : h (t₀ (α c)) = α c := LinearMap.congr_fun ht (α c)
    simp only [LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply, map_sub]
    rw [e1, e2, e3, sub_self]
  constructor
  · rintro ⟨s, t, hs, ht, hst⟩
    refine ⟨⟨s, t, hs, ht⟩, fun s₀ t₀ hs₀ ht₀ => ?_⟩
    obtain ⟨σ, hσk⟩ := hσ s₀ t₀ hs₀ ht₀
    obtain ⟨u, hu⟩ := lift f hf (s - s₀) (fun c => by
      apply (hfg _).mp
      have a1 : g (s c) = c := LinearMap.congr_fun hs c
      have a2 : g (s₀ c) = c := LinearMap.congr_fun hs₀ c
      simp [a1, a2])
    obtain ⟨v, hv⟩ := lift k hk (t - t₀) (fun c => by
      apply (hkh _).mp
      have a1 : h (t c) = c := LinearMap.congr_fun ht c
      have a2 : h (t₀ c) = c := LinearMap.congr_fun ht₀ c
      simp [a1, a2])
    refine ⟨σ, hσk, u, v, ?_⟩
    ext c
    apply hk
    have b1 : k (σ c) = β (s₀ c) - t₀ (α c) := LinearMap.congr_fun hσk c
    have b2 : f (u c) = s c - s₀ c := LinearMap.congr_fun hu c
    have b3 : k (v (α c)) = t (α c) - t₀ (α c) := LinearMap.congr_fun hv (α c)
    have b4 : β (f (u c)) = k (γ (u c)) := LinearMap.congr_fun h1 (u c)
    have b5 : β (s c) = t (α c) := LinearMap.congr_fun hst c
    simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply, map_add]
    rw [← b4, b1, b3, b2, map_sub, b5]
    abel
  · rintro ⟨⟨s₀, t₀, hs₀, ht₀⟩, hcond⟩
    obtain ⟨σ, hσk, u, v, huv⟩ := hcond s₀ t₀ hs₀ ht₀
    refine ⟨s₀ + f.comp u, t₀ + k.comp v, ?_, ?_, ?_⟩
    · ext c
      have a2 : g (s₀ c) = c := LinearMap.congr_fun hs₀ c
      simp [a2, hgf]
    · ext c
      have a2 : h (t₀ c) = c := LinearMap.congr_fun ht₀ c
      simp [a2, hhk]
    · ext c
      have b1 : k (σ c) = β (s₀ c) - t₀ (α c) := LinearMap.congr_fun hσk c
      have b4 : β (f (u c)) = k (γ (u c)) := LinearMap.congr_fun h1 (u c)
      have b6 : γ (u c) + σ c = v (α c) := LinearMap.congr_fun huv c
      simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply, map_add]
      rw [b4, ← b6, map_add, b1]
      abel
