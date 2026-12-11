import OMAStatements.S_mo_209438

namespace OMA.R_mo_209438_R1

open OMA.S_mo_209438

/-- A finite p-group with a minimum generating rank for which the kernel of every
    epimorphism from that free rank needs more than the cohomological number of
    normal generators. It suffices to rule out tuples of exactly that length. -/
def H1 : Prop :=
  ∃ (p : ℕ) (prime : Fact p.Prime) (G : Type) (group : Group G) (_ : Finite G),
    letI := prime
    letI := group
    IsPGroup p G ∧ ∃ d : ℕ,
      GeneratedBy (G := G) d ∧
      (∀ e : ℕ, GeneratedBy (G := G) e → d ≤ e) ∧
      ∀ f : FreeGroup (Fin d) →* G, Function.Surjective f →
        ∀ a : Fin (cohomologyDimension p G) → FreeGroup (Fin d),
          Subgroup.normalClosure (Set.range a) ≠ f.ker

/-- An epimorphism from a finite-rank free group to a finite group has finitely
    normally generated kernel, by the finite-index subgroup theorem. -/
def H2 : Prop :=
  ∀ (d : ℕ) (G : Type) [Group G] [Finite G] (f : FreeGroup (Fin d) →* G),
    Function.Surjective f →
      ∃ (r : ℕ) (a : Fin r → FreeGroup (Fin d)),
        Subgroup.normalClosure (Set.range a) = f.ker

section

private theorem padNormalClosure {G : Type} [Group G] {r s : ℕ} (hrs : r ≤ s)
    (a : Fin r → G) : ∃ b : Fin s → G,
      Subgroup.normalClosure (Set.range b) = Subgroup.normalClosure (Set.range a) := by
  let b (i : Fin s) := if hi : i.val < r then a ⟨i.val, hi⟩ else 1
  refine ⟨b, le_antisymm (Subgroup.normalClosure_le_normal ?_) (Subgroup.normalClosure_mono ?_)⟩
  · rintro _ ⟨i, rfl⟩
    dsimp [b]
    split
    · exact Subgroup.subset_normalClosure (Set.mem_range_self _)
    · exact Subgroup.one_mem _
  · rintro _ ⟨i, rfl⟩
    refine ⟨⟨i.val, i.isLt.trans_le hrs⟩, ?_⟩
    simp [b, i.isLt]

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_209438.main := by
  intro h1 h2
  obtain ⟨p, hp, G, inst, hfin, hpgroup, d, hgen, hmin, hgap⟩ := h1
  refine ⟨p, hp, G, inst, hfin, hpgroup, d, hgen, hmin, ?_, ?_⟩
  · obtain ⟨g, htop⟩ := hgen
    let f := FreeGroup.lift g
    have hf : Function.Surjective f := FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr htop
    obtain ⟨r, a, ha⟩ := h2 d G f hf
    exact ⟨r, a, ⟨(QuotientGroup.quotientMulEquivOfEq ha).trans
      (QuotientGroup.quotientKerEquivOfSurjective f hf)⟩⟩
  · intro r hr
    obtain ⟨a, ⟨e⟩⟩ := hr
    let f := e.toMonoidHom.comp (PresentedGroup.mk (Set.range a))
    have hf : Function.Surjective f := e.surjective.comp (PresentedGroup.mk_surjective _)
    have hk : f.ker = Subgroup.normalClosure (Set.range a) := by
      rw [show f = e.toMonoidHom.comp (PresentedGroup.mk (Set.range a)) from rfl,
        MonoidHom.ker_comp_of_injective _ _ e.injective]
      exact QuotientGroup.ker_mk' _
    by_contra! hle
    obtain ⟨b, hb⟩ := padNormalClosure hle a
    exact hgap f hf b (hb.trans hk.symm)

end OMA.R_mo_209438_R1
