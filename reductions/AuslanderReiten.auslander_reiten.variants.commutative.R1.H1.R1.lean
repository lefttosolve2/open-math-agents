import OMAReductions.R_AuslanderReiten_auslander_reiten_variants_commutative_R1

namespace OMA.R_AuslanderReiten_auslander_reiten_variants_commutative_R1_H1_R1

open CategoryTheory CategoryTheory.Abelian IsLocalRing

/-- For an Artinian nonfield, find a presentation with injective residue-field relation inclusion. -/
def H1 : Prop :=
  ∀ (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Countable A]
    [IsArtinianRing A], maximalIdeal A ≠ ⊥ →
    ∀ (M : ModuleCat A) [Module.Finite A M],
      (∀ n : ℕ, Subsingleton (Ext M (ModuleCat.of A A) (n + 1))) →
      (∀ n : ℕ, Subsingleton (Ext M M (n + 1))) →
      ∃ (d : ℕ) (f : (Fin d → A) →ₗ[A] M), Function.Surjective f ∧
        Function.Injective ((LinearMap.ker f).subtype.lTensor (ResidueField A))

/-- For a non-Artinian depth-zero ring, use a square-zero socle element and punctured freeness
    to establish the residue-field relation condition. -/
def H2 : Prop :=
  ∀ (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Countable A],
    ¬ IsArtinianRing A →
    ∀ s ∈ maximalIdeal A, s ≠ 0 → (∀ r ∈ maximalIdeal A, r * s = 0) →
    ∀ (M : ModuleCat A) [Module.Finite A M],
      (∀ q : PrimeSpectrum A, q.asIdeal ≠ maximalIdeal A → q ∈ Module.freeLocus A M) →
      (∀ n : ℕ, Subsingleton (Ext M (ModuleCat.of A A) (n + 1))) →
      (∀ n : ℕ, Subsingleton (Ext M M (n + 1))) →
      ∃ (d : ℕ) (f : (Fin d → A) →ₗ[A] M), Function.Surjective f ∧
        Function.Injective ((LinearMap.ker f).subtype.lTensor (ResidueField A))

universe u
variable {R : Type u} [CommRing R]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/061b5b8d8dbbd3f7caf95d2529a95dc41fc285c4/proofs/AuslanderReiten.auslander_reiten.variants.commutative.R1.H3.lean#L760-L775 (via LTS Wiki)
private theorem socle_element [IsLocalRing R] (Z : ModuleCat.{u} R)
    (hn : ¬ Subsingleton (Ext (ModuleCat.of R (ResidueField R)) Z 0)) :
    ∃ z : Z, z ≠ 0 ∧ ∀ r ∈ maximalIdeal R, r • z = 0 := by
  let k := ModuleCat.of R (ResidueField R)
  have nh : ¬ Subsingleton (k →ₗ[R] Z) := fun h =>
    hn ((Ext.addEquiv₀.trans (ModuleCat.homAddEquiv (M := k) (N := Z))).subsingleton_congr.mpr h)
  obtain ⟨a, ha⟩ : ∃ a : k →ₗ[R] Z, a ≠ 0 := by
    by_contra! h
    exact nh ⟨fun x y => (h x).trans (h y).symm⟩
  obtain ⟨x, hx⟩ : ∃ x : k, a x ≠ 0 := by
    by_contra! h
    exact ha (LinearMap.ext h)
  refine ⟨a x, hx, fun r hr => ?_⟩
  rw [← a.map_smul]
  change a (residue R r * x) = 0
  rw [(residue_eq_zero_iff _).mpr hr, zero_mul, map_zero]

private theorem free_of_residuePresentation {A : Type} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (M : ModuleCat A) [Module.Finite A M]
    (h : ∃ (d : ℕ) (f : (Fin d → A) →ₗ[A] M), Function.Surjective f ∧
      Function.Injective ((LinearMap.ker f).subtype.lTensor (ResidueField A))) :
    Module.Free A M := by
  obtain ⟨d, f, hf, hker⟩ := h
  exact Module.free_of_lTensor_residueField_injective (LinearMap.ker f).subtype f hf
    (LinearMap.exact_subtype_ker_map f) hker

theorem main : H1 → H2 → OMA.R_AuslanderReiten_auslander_reiten_variants_commutative_R1.H1 := by
  intro artinian positiveDim A _ _ _ _ depthZero M _ puncture ringExt selfExt
  classical
  by_cases hfield : maximalIdeal A = ⊥
  · let : Field A := (isField_iff_maximalIdeal_eq.mpr hfield).toField
    exact Module.Free.of_divisionRing A M
  apply free_of_residuePresentation M
  by_cases hart : IsArtinianRing A
  · let : IsArtinianRing A := hart
    exact artinian A hfield M ringExt selfExt
  obtain ⟨s, hs, kill⟩ := socle_element (ModuleCat.of A A) depthZero
  have hkill : ∀ r ∈ maximalIdeal A, r * s = 0 := kill
  have hmem : s ∈ maximalIdeal A := by
    by_contra h
    obtain ⟨v, hv⟩ := notMem_maximalIdeal.mp h
    apply hfield
    apply le_antisymm _ bot_le
    intro r hr
    rw [Ideal.mem_bot]
    calc
      r = (r * (v : A)) * (↑v⁻¹ : A) := by simp [mul_assoc]
      _ = 0 := by rw [hv, hkill r hr, zero_mul]
  exact positiveDim A hart s hmem hs hkill M puncture ringExt selfExt

end OMA.R_AuslanderReiten_auslander_reiten_variants_commutative_R1_H1_R1
