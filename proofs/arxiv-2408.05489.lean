import OMAStatements.S_arxiv_2408_05489

open OMA.S_arxiv_2408_05489

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_05489.main := by
  intro X Y G _ _ A K f hgen hf hmap
  let a : FreeGroup X →* G := FreeGroup.lift A.element
  let b : FreeGroup X →* K.inner := FreeGroup.lift (K.innerTranslation ∘ f)
  have ha : Function.Surjective a :=
    FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr hgen
  have hb : Function.Surjective b := by
    have hs : (K.inner.subtype.comp b).range = K.inner := by
      have hcomp : K.inner.subtype.comp b = FreeGroup.lift (K.translation ∘ f) := by
        apply FreeGroup.ext_hom
        intro x
        simp [b, Kei.innerTranslation]
      rw [hcomp, FreeGroup.range_lift_eq_closure, Set.range_comp, hf.range_eq, Set.image_univ]
      rfl
    intro y
    have hy : y.val ∈ (K.inner.subtype.comp b).range := hs.symm ▸ y.property
    obtain ⟨z, hz⟩ := hy
    exact ⟨z, Subtype.ext hz⟩
  have hact (z : FreeGroup X) : ∀ x, (b z).val (f x) = f (a z • x) := by
    induction z using FreeGroup.induction_on with
    | C1 => intro x; simp
    | of x => intro y; simpa [a, b, Kei.innerTranslation, Kei.translation] using (hmap x y).symm
    | inv_of z hz =>
      intro x
      apply (b (FreeGroup.of z)).val.injective
      rw [map_inv, map_inv]
      change (b (FreeGroup.of z)).val ((b (FreeGroup.of z)).val.symm (f x)) =
        (b (FreeGroup.of z)).val (f ((a (FreeGroup.of z))⁻¹ • x))
      rw [Equiv.apply_symm_apply, hz, smul_inv_smul]
    | mul z w hz hw =>
      intro x
      rw [map_mul, map_mul]
      change (b z).val ((b w).val (f x)) = f ((a z * a w) • x)
      rw [hw, hz, mul_smul]
  have hker : a.ker ≤ b.ker := by
    intro z hz
    change a z = 1 at hz
    change b z = 1
    apply Subtype.ext
    apply Equiv.ext
    intro y
    obtain ⟨x, rfl⟩ := hf y
    simpa [hz] using hact z x
  let e := QuotientGroup.liftEquiv a.ker ha rfl
  let ρ : G →* K.inner := (QuotientGroup.lift a.ker b hker).comp e.symm.toMonoidHom
  have hρ (z : FreeGroup X) : ρ (a z) = b z := by
    change QuotientGroup.lift a.ker b hker (e.symm (e (z : FreeGroup X ⧸ a.ker))) = b z
    rw [MulEquiv.symm_apply_apply]
    rfl
  have hgenρ : ∀ x, ρ (A.element x) = K.innerTranslation (f x) := by
    intro x
    simpa [a, b] using hρ (FreeGroup.of x)
  have huniq (σ : G →* K.inner) (hσ : ∀ x, σ (A.element x) = K.innerTranslation (f x)) :
      σ = ρ := by
    have heq : σ.comp a = b := by
      apply FreeGroup.ext_hom
      intro x
      simpa [a, b] using hσ x
    ext g
    obtain ⟨z, rfl⟩ := ha g
    rw [hρ, ← heq]
    rfl
  refine ⟨⟨ρ, ⟨hgenρ, ?_⟩, fun σ hσ => huniq σ hσ.1⟩, ?_⟩
  · intro g x
    obtain ⟨z, rfl⟩ := ha g
    rw [hρ, hact]
  · intro σ hσ y
    obtain ⟨z, hz⟩ := hb y
    exact ⟨a z, (congrArg (fun τ : G →* K.inner => τ (a z)) (huniq σ hσ)).trans
      ((hρ z).trans hz)⟩
