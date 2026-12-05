import OMAStatements.S_mo_463245

-- Problem: Classification of bundles with fixed total space
-- Upstream: formal-conjectures statements/mo-463245.lean:0 (declaration OMA.S_mo_463245.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Two quotient maps out of `E` whose fibres correspond under a homeomorphism `h` of `E` have
homeomorphic targets, compatibly with `h` (descend `p₂ ∘ h` and `p₁ ∘ h⁻¹` through the quotient
maps). Part 1: a bundle with action `a` has base homeomorphic to the orbit space, compatibly with
the projections, and local trivialisations transfer along such a homeomorphism; conversely the
orbit space with the quotient map is a bundle when it has charts. Part 2: an equivariant
homeomorphism matches orbits, hence fibres, so it descends to a homeomorphism of the bases.
-/

namespace OMA.MO463245

open OMA.S_mo_463245 Topology

universe u

theorem descend {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {p : X → Y} (hp : IsQuotientMap p) (f : X → Z) (hf : Continuous f)
    (h : ∀ x y, p x = p y → f x = f y) : ∃ g : Y → Z, Continuous g ∧ ∀ x, g (p x) = f x := by
  refine ⟨fun y => f (Function.surjInv hp.surjective y), ?_, ?_⟩
  · rw [hp.continuous_iff]
    have : (fun y => f (Function.surjInv hp.surjective y)) ∘ p = f := by
      funext x
      exact h _ _ (Function.surjInv_eq hp.surjective (p x))
    rw [this]; exact hf
  · intro x
    exact h _ _ (Function.surjInv_eq hp.surjective (p x))

theorem match_homeo {X B₁ B₂ : Type*} [TopologicalSpace X] [TopologicalSpace B₁]
    [TopologicalSpace B₂] {p₁ : X → B₁} {p₂ : X → B₂} (h₁ : IsQuotientMap p₁)
    (h₂ : IsQuotientMap p₂) (h : X ≃ₜ X) (hf : ∀ x y, p₁ x = p₁ y ↔ p₂ (h x) = p₂ (h y)) :
    ∃ k : B₁ ≃ₜ B₂, ∀ x, k (p₁ x) = p₂ (h x) := by
  obtain ⟨g, hg, hgp⟩ := descend h₁ (p₂ ∘ h) (h₂.continuous.comp h.continuous)
    (fun x y hxy => (hf x y).mp hxy)
  obtain ⟨g', hg', hg'p⟩ := descend h₂ (p₁ ∘ h.symm) (h₁.continuous.comp h.symm.continuous)
    (fun x y hxy => by
      have := (hf (h.symm x) (h.symm y)).mpr (by simpa using hxy)
      simpa using this)
  have linv : ∀ b, g' (g b) = b := by
    intro b
    obtain ⟨x, rfl⟩ := h₁.surjective b
    rw [hgp, Function.comp_apply, hg'p, Function.comp_apply, Homeomorph.symm_apply_apply]
  have rinv : ∀ b, g (g' b) = b := by
    intro b
    obtain ⟨x, rfl⟩ := h₂.surjective b
    rw [hg'p, Function.comp_apply, hgp, Function.comp_apply, Homeomorph.apply_symm_apply]
  exact ⟨⟨⟨g, g', linv, rinv⟩, hg, hg'⟩, hgp⟩

variable {G E : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace E]

theorem charts_transfer (a : Act G E) {B₁ B₂ : Type u} [TopologicalSpace B₁] [TopologicalSpace B₂]
    (p₁ : E → B₁) (p₂ : E → B₂) (k : B₁ ≃ₜ B₂) (hk : ∀ x, k (p₁ x) = p₂ x)
    (hc : Charts a p₂) : Charts a p₁ := by
  intro b
  obtain ⟨U', hU', hb', h', h1, h2⟩ := hc (k b)
  have hset : p₁ ⁻¹' (k ⁻¹' U') = p₂ ⁻¹' U' := by
    ext x; simp [hk]
  let ks : ↥(k ⁻¹' U') ≃ₜ ↥U' := k.subtype (fun _ => Iff.rfl)
  let e : ↥(p₁ ⁻¹' (k ⁻¹' U')) ≃ₜ (↥(k ⁻¹' U') × G) :=
    (Homeomorph.setCongr hset).trans (h'.trans (Homeomorph.prodCongr ks.symm (Homeomorph.refl G)))
  refine ⟨k ⁻¹' U', hU'.preimage k.continuous, hb', e, ?_, ?_⟩
  · intro x
    have hx := h1 (Homeomorph.setCongr hset x)
    change k.symm ((h' (Homeomorph.setCongr hset x)).1 : B₂) = p₁ x
    rw [hx]
    change k.symm (p₂ x) = p₁ x
    rw [← hk, Homeomorph.symm_apply_apply]
  · intro g x hx
    have hx' : p₂ (a.smul g x) ∈ U' := by
      have := hx; simp only [Set.mem_preimage, hk] at this; exact this
    exact h2 g (Homeomorph.setCongr hset x) hx'

theorem orbit_iff (a c : Act G E) (h : E ≃ₜ E) (hc : Conj a c h) (x y : E) :
    (Orb a).r x y ↔ (Orb c).r (h x) (h y) := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g, ?_⟩
    change c.smul g (h y) = h x
    rw [← hc]
    exact congrArg h hg
  · rintro ⟨g, hg⟩
    refine ⟨g, ?_⟩
    change a.smul g y = x
    apply h.injective
    rw [hc]
    exact hg

end OMA.MO463245

open OMA.S_mo_463245 OMA.MO463245 Topology in
theorem OMA.solution : type_of% @OMA.S_mo_463245.main := by
  intro G E _ _ _ _
  refine ⟨fun a => ⟨?_, ?_⟩, fun P Q h => ⟨fun hc => ⟨hc, ?_⟩, fun hh => hh.1⟩⟩
  · rintro ⟨P, rfl⟩
    have hq : IsQuotientMap (Quotient.mk (Orb P.act)) := isQuotientMap_quotient_mk'
    letI := P.top
    obtain ⟨k, hk⟩ := match_homeo hq P.quot (Homeomorph.refl E)
      (fun x y => by
        rw [Quotient.eq]
        exact (P.fibers x y).symm)
    exact charts_transfer P.act _ P.p k hk P.charts
  · intro hc
    exact ⟨BundleData.mk a (Base a) inferInstance (Quotient.mk (Orb a)) isQuotientMap_quotient_mk'
      (fun x y => Quotient.eq) hc, rfl⟩
  · letI := P.top
    letI := Q.top
    exact match_homeo P.quot Q.quot h (fun x y => by
      rw [P.fibers, Q.fibers]
      exact orbit_iff P.act Q.act h hc x y)
