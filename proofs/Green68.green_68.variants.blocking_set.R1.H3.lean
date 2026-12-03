import OMAReductions.R_Green68_green_68_variants_blocking_set_R1

-- Step Green68.green_68.variants.blocking_set.R1.H3: hypothesis H3 of reduction Green68.green_68.variants.blocking_set.R1
-- Credit: @Typelin

/-!
# Pencils of lines in the projective plane over `ZMod p`

Every line of `L` passes through a point of `E`, so `L` is covered by the pencils through the
points of `E`. A line through `x` is determined by its image in `V ⧸ x`, which is a
one-dimensional subspace of a two-dimensional space, and there are exactly `p + 1` of those
(`Projectivization.card_of_finrank_two`). Hence each pencil has at most `p + 1` lines.
-/

open Module

namespace OMA.G68StepH3

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A plane containing the point `x` has a one-dimensional image in `V ⧸ x`. -/
lemma finrank_map_mkQ {x W : Submodule K V} (hxW : x ≤ W) :
    finrank K (W.map x.mkQ) + finrank K x = finrank K W := by
  let f : W →ₗ[K] V ⧸ x := x.mkQ.comp W.subtype
  have hrange : LinearMap.range f = W.map x.mkQ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hker : LinearMap.ker f = x.comap W.subtype := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker, (Submodule.comapSubtypeEquivOfLe hxW).finrank_eq] at h
  exact h

omit [FiniteDimensional K V] in
/-- Planes through `x` are determined by their image in `V ⧸ x`. -/
lemma eq_of_map_mkQ_eq {x W₁ W₂ : Submodule K V} (h₁ : x ≤ W₁) (h₂ : x ≤ W₂)
    (h : W₁.map x.mkQ = W₂.map x.mkQ) : W₁ = W₂ := by
  have e₁ := Submodule.comap_map_mkQ x W₁
  have e₂ := Submodule.comap_map_mkQ x W₂
  rw [sup_eq_right.2 h₁] at e₁
  rw [sup_eq_right.2 h₂] at e₂
  rw [← e₁, ← e₂, h]

end OMA.G68StepH3

open OMA.G68StepH3 in
theorem OMA.solution : OMA.R_Green68_green_68_variants_blocking_set_R1.H3 := by
  classical
  intro p _ E L hL
  have : Finite (Submodule (ZMod p) (Fin 3 → ZMod p)) := Finite.of_injective _ SetLike.coe_injective
  have hfinV : finrank (ZMod p) (Fin 3 → ZMod p) = 3 := Module.finrank_fin_fun (ZMod p)
  -- choose a point of `E` on each line of `L`
  have hchoice : ∀ W : Submodule (ZMod p) (Fin 3 → ZMod p), ∃ x : Projectivization (ZMod p) (Fin 3 → ZMod p),
      W ∈ L → x ∈ E ∧ x.submodule ≤ W := by
    intro W
    by_cases hW : W ∈ L
    · obtain ⟨x, hxE, hxW⟩ := (hL W hW).2
      exact ⟨x, fun _ => ⟨hxE, hxW⟩⟩
    · have : Nonempty (Projectivization (ZMod p) (Fin 3 → ZMod p)) := by
        have : (Pi.single (0 : Fin 3) (1 : ZMod p) : Fin 3 → ZMod p) ≠ 0 := by
          intro h
          have := congrFun h 0
          simp at this
        exact ⟨Projectivization.mk (ZMod p) _ this⟩
      exact ⟨Classical.arbitrary _, fun h => absurd h hW⟩
  choose g hg using hchoice
  set Lf := L.toFinite.toFinset
  set Ef := E.toFinite.toFinset
  have hmaps : ∀ W ∈ Lf, g W ∈ Ef := by
    intro W hW
    rw [Set.Finite.mem_toFinset] at hW ⊢
    exact (hg W hW).1
  -- each point lies on at most `p + 1` lines
  have hfiber : ∀ x ∈ Ef, (Lf.filter (fun W => g W = x)).card ≤ p + 1 := by
    intro x _
    have : Finite (Submodule (ZMod p) ((Fin 3 → ZMod p) ⧸ x.submodule)) := Finite.of_injective _ SetLike.coe_injective
    have hQ : finrank (ZMod p) ((Fin 3 → ZMod p) ⧸ x.submodule) = 2 := by
      have := Submodule.finrank_quotient_add_finrank x.submodule
      rw [x.finrank_submodule, hfinV] at this
      omega
    set T : Set (Submodule (ZMod p) ((Fin 3 → ZMod p) ⧸ x.submodule)) := {U | finrank (ZMod p) U = 1}
    have hTcard : T.toFinite.toFinset.card = p + 1 := by
      rw [← Set.ncard_eq_toFinset_card T T.toFinite, ← Nat.card_coe_set_eq]
      have e : Nat.card T = Nat.card (Projectivization (ZMod p) ((Fin 3 → ZMod p) ⧸ x.submodule)) :=
        Nat.card_congr (Projectivization.equivSubmodule (ZMod p) ((Fin 3 → ZMod p) ⧸ x.submodule)).symm
      rw [e, Projectivization.card_of_finrank_two (ZMod p) _ hQ, Nat.card_zmod]
    rw [← hTcard]
    apply Finset.card_le_card_of_injOn (fun W => W.map x.submodule.mkQ)
    · intro W hW
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Lf, Set.Finite.mem_toFinset] at hW
      obtain ⟨hWL, rfl⟩ := hW
      have h := finrank_map_mkQ (hg W hWL).2
      rw [(g W).finrank_submodule, (hL W hWL).1] at h
      have h1 : finrank (ZMod p) (W.map (g W).submodule.mkQ) = 1 := by omega
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      exact h1
    · intro W₁ hW₁ W₂ hW₂ h
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Lf, Set.Finite.mem_toFinset] at hW₁ hW₂
      obtain ⟨h₁L, rfl⟩ := hW₁
      obtain ⟨h₂L, h₂⟩ := hW₂
      have hx₂ : (g W₁).submodule ≤ W₂ := h₂ ▸ (hg W₂ h₂L).2
      exact eq_of_map_mkQ_eq (hg W₁ h₁L).2 hx₂ h
  have key := Finset.card_le_mul_card_image_of_maps_to hmaps (p + 1) hfiber
  rw [Set.ncard_eq_toFinset_card L L.toFinite, Set.ncard_eq_toFinset_card E E.toFinite]
  rw [mul_comm]
  exact key
