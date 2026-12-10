import OMAStatements.S_mo_439215
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_439215.main := by
  intro V _ _ R s hfin hspan himg _ _ G _ _ ⟨f, hf⟩
  have himgW : ∀ w ∈ Subgroup.closure (Set.range s), (w : V → V) '' R = R := by
    intro w hw
    induction hw using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact himg a
    | one => simp
    | mul x y _ _ hx hy =>
      have e : (⇑(x * y) : V → V) = ⇑x ∘ ⇑y := by funext v; rfl
      rw [e, Set.image_comp, hy, hx]
    | inv x _ hx =>
      conv_lhs => rw [← hx]
      rw [← Set.image_comp]
      have : (⇑x⁻¹ ∘ ⇑x) = id := by
        funext v; simp [LinearEquiv.coe_inv]
      rw [this, Set.image_id]
  have hmem : ∀ (w : Subgroup.closure (Set.range s)) (r : R), (w : V ≃ₗ[ℝ] V) r ∈ R := by
    intro w r
    exact (himgW w.1 w.2).subset (Set.mem_image_of_mem _ r.2)
  let φ : Subgroup.closure (Set.range s) → (R → R) := fun w r => ⟨(w : V ≃ₗ[ℝ] V) r, hmem w r⟩
  have hinj : Function.Injective φ := by
    intro w1 w2 h
    apply Subtype.ext
    apply LinearEquiv.toLinearMap_injective
    apply LinearMap.ext_on hspan
    intro v hv
    have := congrArg (fun g => (g ⟨v, hv⟩ : V)) h
    simpa [φ] using this
  haveI : Finite R := hfin.to_subtype
  haveI : Finite (Subgroup.closure (Set.range s)) := Finite.of_injective φ hinj
  haveI : Finite G := Finite.of_surjective f hf
  exact not_finite G
