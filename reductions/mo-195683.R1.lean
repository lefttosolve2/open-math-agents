import OMAStatements.S_mo_195683

-- Reduction mo-195683.R1 of Groups with a proper finite-index subgroup isomorphic to themselves
-- Credit: @para1lel

namespace OMA.R_mo_195683_R1

open scoped Pointwise

/-- Construct an infinite group with a finite symmetric generating set, superpolynomial
word growth, a proper finite-index self-embedding, and finite-index normal closures
of individual nonidentity elements. -/
def H1 : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : DecidableEq G) (s : Finset G) (f : G →* G),
    Infinite G ∧ 1 ∈ s ∧ s⁻¹ = s ∧ Subgroup.closure (s : Set G) = ⊤ ∧
    (∀ C d : ℕ, ∃ n : ℕ, C * (n + 1) ^ d < (s ^ n).card) ∧
    Function.Injective f ∧ f.range.FiniteIndex ∧ f.range ≠ ⊤ ∧
    ∀ g : G, g ≠ 1 → (Subgroup.normalClosure ({g} : Set G)).FiniteIndex

/-- The polynomial growth bound for a finite symmetric generating set of a virtually
nilpotent group, from the growth theorem of Wolf and the finite-index comparison. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] (s : Finset G),
    1 ∈ s → s⁻¹ = s → Subgroup.closure (s : Set G) = ⊤ →
    (∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H) →
    ∃ C d : ℕ, ∀ n : ℕ, (s ^ n).card ≤ C * (n + 1) ^ d

theorem main : H1 → H2 → type_of% @OMA.S_mo_195683.main := by
  intro hConstruction hPolynomial
  obtain ⟨G, _, _, s, f, hInf, hOne, hSymm, hGen, hGrowth, hInj, hIndex, hProper,
    hNormalClosure⟩ := hConstruction
  refine ⟨G, inferInstance, Group.fg_def.mpr ⟨s, hGen⟩, ⟨hInf, ?_⟩, ?_,
    f.range, hIndex, hProper, ⟨(MonoidHom.ofInjective hInj).symm⟩⟩
  · intro N hNormal hNontrivial
    let _ : N.Normal := hNormal
    rcases N.bot_or_exists_ne_one with hBot | ⟨g, hg, hne⟩
    · exact (hNontrivial hBot).elim
    · let _ := hNormalClosure g hne
      exact Subgroup.finiteIndex_of_le (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr hg))
  · intro hNilpotent
    obtain ⟨C, d, hBound⟩ := hPolynomial G s hOne hSymm hGen hNilpotent
    obtain ⟨n, hn⟩ := hGrowth C d
    exact (not_lt_of_ge (hBound n)) hn

end OMA.R_mo_195683_R1
