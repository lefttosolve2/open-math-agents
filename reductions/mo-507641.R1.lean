import OMAStatements.S_mo_507641

-- Reduction mo-507641.R1 of Is there a $\lambda$-set on the real line that is not a $Q$-set?
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_507641_R1

open Filter Topology

/-- Existence of a lambda-set given by an increasing unbounded sequence of minimum size. -/
def H1 : Prop :=
  ∃ (κ : Cardinal) (f : κ.ord.ToType → (ℕ → ℕ)),
    Cardinal.aleph0 < κ ∧
    (∀ a b, a < b → ∀ᶠ n in atTop, f a n < f b n) ∧
    (∀ g : ℕ → ℕ, ∃ a, ¬ (∀ᶠ n in atTop, f a n ≤ g n)) ∧
    (∀ T : Set (ℕ → ℕ), Cardinal.mk T < κ →
      ∃ g : ℕ → ℕ, ∀ t ∈ T, ∀ᶠ n in atTop, t n ≤ g n) ∧
    ∀ C : Set (Set.range f), C.Countable → IsGδ C

/-- The square of an increasing unbounded sequence of minimum size has a non-G-delta subset. -/
def H2 : Prop :=
  ∀ (κ : Cardinal) (f : κ.ord.ToType → (ℕ → ℕ)),
    Cardinal.aleph0 < κ →
    (∀ a b, a < b → ∀ᶠ n in atTop, f a n < f b n) →
    (∀ g : ℕ → ℕ, ∃ a, ¬ (∀ᶠ n in atTop, f a n ≤ g n)) →
    (∀ T : Set (ℕ → ℕ), Cardinal.mk T < κ →
      ∃ g : ℕ → ℕ, ∀ t ∈ T, ∀ᶠ n in atTop, t n ≤ g n) →
    ∃ C : Set (Set.range f × Set.range f), ¬ IsGδ C

/-- The product of two copies of Baire space embeds topologically in the real line. -/
def H3 : Prop :=
  ∃ e : (ℕ → ℕ) × (ℕ → ℕ) → ℝ, IsEmbedding e

private theorem isGδ_square_of_countable {X : Type} [TopologicalSpace X] [T1Space X]
    (h : ∀ C : Set X, C.Countable → IsGδ C) {C : Set (X × X)} (hC : C.Countable) :
    IsGδ C := by
  let D := (Prod.fst '' C) ×ˢ (Prod.snd '' C)
  have hD : D.Countable := (hC.image Prod.fst).prod (hC.image Prod.snd)
  have hDG : IsGδ D :=
    ((h _ (hC.image Prod.fst)).preimage (f := Prod.fst) continuous_fst).inter
      ((h _ (hC.image Prod.snd)).preimage (f := Prod.snd) continuous_snd)
  have hDC : C ⊆ D := fun x hx => ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩
  let _ : Countable ↥(D \ C) := (hD.mono Set.sdiff_subset).to_subtype
  have hRemoved : IsGδ (⋂ z : ↥(D \ C), ({z.val} : Set (X × X))ᶜ) :=
    IsGδ.iInter_of_isOpen fun _ => isClosed_singleton.isOpen_compl
  have heq : D ∩ (⋂ z : ↥(D \ C), ({z.val} : Set (X × X))ᶜ) = C := by
    ext x
    constructor
    · rintro ⟨hxD, hx⟩
      by_contra hxC
      exact (Set.mem_iInter.mp hx ⟨x, hxD, hxC⟩) (Set.mem_singleton x)
    · intro hx
      exact ⟨hDC hx, Set.mem_iInter.mpr fun z hz =>
        z.property.2 ((Set.mem_singleton_iff.mp hz) ▸ hx)⟩
  exact heq ▸ hDG.inter hRemoved

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_507641.main := by
  intro hScale hSquare hEmbed
  obtain ⟨κ, f, hUncountable, hIncreasing, hUnbounded, hMinimal, hLambda⟩ := hScale
  obtain ⟨bad, hBad⟩ := hSquare κ f hUncountable hIncreasing hUnbounded hMinimal
  obtain ⟨e, he⟩ := hEmbed
  have hf : Function.Injective f := by
    intro a b hab
    rcases lt_trichotomy a b with hlt | hab' | hgt
    · obtain ⟨n, hn⟩ := (hIncreasing a b hlt).exists
      rw [hab] at hn
      exact (lt_irrefl _ hn).elim
    · exact hab'
    · obtain ⟨n, hn⟩ := (hIncreasing b a hgt).exists
      rw [hab] at hn
      exact (lt_irrefl _ hn).elim
  let g : Set.range f × Set.range f → ℝ :=
    fun x => e (x.1.val, x.2.val)
  have hg : IsEmbedding g := he.comp (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal)
  let h := hg.toHomeomorph
  refine ⟨Set.range g, ?_, ?_, ?_⟩
  · intro hCount
    obtain ⟨base, _⟩ := hUnbounded (fun _ => 0)
    let k : κ.ord.ToType → Set.range f × Set.range f := fun a =>
      (⟨f a, ⟨a, rfl⟩⟩, ⟨f base, ⟨base, rfl⟩⟩)
    have hk : Function.Injective k := by
      intro a b hab
      apply hf
      exact congrArg (fun x : Set.range f × Set.range f => x.1.val) hab
    have hLe := Cardinal.mk_le_of_injective (h.injective.comp hk)
    rw [Cardinal.mk_ord_toType] at hLe
    exact (not_le_of_gt hUncountable) (hLe.trans (Cardinal.mk_le_aleph0_iff.mpr hCount))
  · intro C hC
    have hPre : (h ⁻¹' C).Countable := hC.preimage h.injective
    have hG := (isGδ_square_of_countable hLambda hPre).preimage h.symm.continuous
    simpa [Set.preimage_preimage] using hG
  · refine ⟨h.symm ⁻¹' bad, ?_⟩
    intro hG
    have hPre := hG.preimage h.continuous
    exact hBad (by simpa [Set.preimage_preimage] using hPre)

end OMA.R_mo_507641_R1
