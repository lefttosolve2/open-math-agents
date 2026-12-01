import OMAStatements.S_mo_451319

/-!
Proof. Let `Z' = closure Z`, a closed set inside `interior A`. Excising `Z'` from `(X, A)` is a
bijection by hypothesis. Inside `Y = X \ Z`, the set `Z' ∩ Y` is closed and contained in the
interior of `A ∩ Y`, so excising it from `(Y, A ∩ Y)` is a bijection too. The composite inclusion
`(Y \ Z', …) → (Y, …) → (X, A)` agrees with `(X \ Z', …) → (X, A)` after the canonical
homeomorphism `Y \ Z' ≅ X \ Z'`, whose induced map is a bijection by functoriality. Hence the
inclusion `(Y, A ∩ Y) → (X, A)` induces a bijection, i.e. `Z` can be excised.
-/

open OMA.S_mo_451319

theorem OMA.solution : type_of% @OMA.S_mo_451319.main := by
  intro h F hyp X _ A Z hZ
  set Z' := closure Z with hZ'
  have E1 := hyp X A Z' isClosed_closure hZ
  -- the subspace Y = X \ Z
  let ZY : Set (↥Zᶜ) := Subtype.val ⁻¹' Z'
  let AY : Set (↥Zᶜ) := Subtype.val ⁻¹' A
  have hZYc : IsClosed ZY := isClosed_closure.preimage continuous_subtype_val
  have hZYi : ZY ⊆ interior AY := by
    intro y hy
    exact preimage_interior_subset_interior_preimage continuous_subtype_val (hZ hy)
  have E2 := hyp (↥Zᶜ) AY ZY hZYc hZYi
  -- the canonical homeomorphism Y \ Z' ≅ X \ Z'
  let φ : ↥ZYᶜ → ↥Z'ᶜ := fun y => ⟨y.1.1, y.2⟩
  let ψ : ↥Z'ᶜ → ↥ZYᶜ := fun x => ⟨⟨x.1, fun hx => x.2 (subset_closure hx)⟩, x.2⟩
  have hφ : Continuous φ := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hψ : Continuous ψ :=
    (continuous_subtype_val.subtype_mk _).subtype_mk _
  have hφbij : Function.Bijective
      (F.map (A := Subtype.val ⁻¹' AY) (B := Subtype.val ⁻¹' A) φ hφ (fun _ hx => hx)) := by
    have key : ∀ a, F.map (A := Subtype.val ⁻¹' A) (B := Subtype.val ⁻¹' AY) ψ hψ (fun _ hx => hx)
        (F.map (A := Subtype.val ⁻¹' AY) (B := Subtype.val ⁻¹' A) φ hφ (fun _ hx => hx) a) = a := by
      intro a
      exact (F.map_comp φ ψ hφ hψ (fun _ hx => hx) (fun _ hx => hx) a).symm.trans
        (F.map_id (Subtype.val ⁻¹' AY : Set ↥ZYᶜ) a)
    have key2 : ∀ b, F.map (A := Subtype.val ⁻¹' AY) (B := Subtype.val ⁻¹' A) φ hφ (fun _ hx => hx)
        (F.map (A := Subtype.val ⁻¹' A) (B := Subtype.val ⁻¹' AY) ψ hψ (fun _ hx => hx) b) = b := by
      intro b
      exact (F.map_comp ψ φ hψ hφ (fun _ hx => hx) (fun _ hx => hx) b).symm.trans
        (F.map_id (Subtype.val ⁻¹' A : Set ↥Z'ᶜ) b)
    exact ⟨Function.LeftInverse.injective key, Function.RightInverse.surjective key2⟩
  -- the two composites agree
  have hcomp : (F.map (A := AY) (B := A) (Subtype.val : ↥Zᶜ → X) continuous_subtype_val
        (fun _ hx => hx)) ∘
      (F.map (A := Subtype.val ⁻¹' AY) (B := AY) (Subtype.val : ↥ZYᶜ → ↥Zᶜ)
        continuous_subtype_val (fun _ hx => hx)) =
      (F.map (A := Subtype.val ⁻¹' A) (B := A) (Subtype.val : ↥Z'ᶜ → X) continuous_subtype_val
        (fun _ hx => hx)) ∘
      (F.map (A := Subtype.val ⁻¹' AY) (B := Subtype.val ⁻¹' A) φ hφ (fun _ hx => hx)) := by
    funext a
    exact (F.map_comp (A := Subtype.val ⁻¹' AY) (B := AY) (C := A)
      (Subtype.val : ↥ZYᶜ → ↥Zᶜ) (Subtype.val : ↥Zᶜ → X) continuous_subtype_val
      continuous_subtype_val (fun _ hx => hx) (fun _ hx => hx) a).symm.trans
      (F.map_comp (A := Subtype.val ⁻¹' AY) (B := Subtype.val ⁻¹' A) (C := A)
      φ (Subtype.val : ↥Z'ᶜ → X) hφ continuous_subtype_val (fun _ hx => hx) (fun _ hx => hx) a)
  have hbij := E1.comp hφbij
  rw [← hcomp] at hbij
  exact (Function.Bijective.of_comp_iff _ E2).1 hbij
