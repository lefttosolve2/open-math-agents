import OMAStatements.S_mo_275684

namespace OMA.R_mo_275684_R1

open OMA.S_mo_275684

/-- The non-split central double cover of the six-dimensional symplectic group. -/
def H1 : Prop :=
  ∃ (C : Type) (g : Group C),
    letI := g
    ∃ π : C →* Sp6F2, Function.Surjective π ∧ Nat.card π.ker = 2 ∧
      π.ker ≤ Subgroup.center C ∧
      (¬ ∃ s : Sp6F2 →* C, π.comp s = MonoidHom.id Sp6F2)

/-- A weak solution to the embedding problem over some symplectic realization.
    The lift is allowed to have arbitrary image, but its projection is surjective. -/
def H2 : Prop :=
  ∀ (C : Type) [Group C] (π : C →* Sp6F2), Function.Surjective π →
    Nat.card π.ker = 2 → π.ker ≤ Subgroup.center C →
    (¬ ∃ s : Sp6F2 →* C, π.comp s = MonoidHom.id Sp6F2) →
    ∃ (L : Type) (f : Field L),
      letI := f
      ∃ a : Algebra ℚ L,
        letI := a
        FiniteDimensional ℚ L ∧ IsGalois ℚ L ∧
          ∃ ρ : (L ≃ₐ[ℚ] L) →* C, Function.Surjective (π.comp ρ)

section

private theorem surjectiveLift {A C B : Type} [Group A] [Group C] [Group B]
    (π : C →* B) (ρ : A →* C) (hcard : Nat.card π.ker = 2)
    (hnonsplit : ¬ ∃ s : B →* C, π.comp s = MonoidHom.id B)
    (hproj : Function.Surjective (π.comp ρ)) : Function.Surjective ρ := by
  let p : ρ.range →* B := π.comp ρ.range.subtype
  have hp : Function.Surjective p := by
    intro b
    obtain ⟨a, ha⟩ := hproj b
    exact ⟨ρ.rangeRestrict a, ha⟩
  have hnoninj : ¬ Function.Injective p := by
    intro hinj
    let e := MulEquiv.ofBijective p ⟨hinj, hp⟩
    apply hnonsplit
    refine ⟨ρ.range.subtype.comp e.symm.toMonoidHom, ?_⟩
    ext b
    exact e.apply_symm_apply b
  have hker : p.ker ≠ ⊥ := fun h => hnoninj ((p.ker_eq_bot_iff).mp h)
  obtain ⟨x, hx, hx1⟩ : ∃ x ∈ p.ker, x ≠ 1 := by
    by_contra! hn
    exact hker (bot_unique fun x hx => Subgroup.mem_bot.mpr (hn x hx))
  let xπ : π.ker := ⟨x, hx⟩
  have hxπ : xπ ≠ 1 := by
    intro h
    exact hx1 (Subtype.ext (congrArg (fun z : π.ker => (z : C)) h))
  obtain ⟨k, hk, huniq⟩ := (Nat.card_eq_two_iff' (1 : π.ker)).mp hcard
  have hall : π.ker ≤ ρ.range := by
    intro y hy
    let yπ : π.ker := ⟨y, hy⟩
    by_cases hy1 : yπ = 1
    · have he : y = 1 := congrArg (fun z : π.ker => (z : C)) hy1
      simpa [he] using ρ.range.one_mem
    · have he : yπ = xπ := (huniq yπ hy1).trans (huniq xπ hxπ).symm
      have hey : y = (x : C) := congrArg (fun z : π.ker => (z : C)) he
      simpa [hey] using x.property
  intro c
  obtain ⟨a, ha⟩ := hproj (π c)
  have hm : (ρ a)⁻¹ * c ∈ π.ker := by
    change π ((ρ a)⁻¹ * c) = 1
    rw [map_mul, map_inv, show π (ρ a) = π c from ha, inv_mul_cancel]
  have hc : c ∈ ρ.range := by
    simpa using ρ.range.mul_mem (show ρ a ∈ ρ.range from ⟨a, rfl⟩) (hall hm)
  exact MonoidHom.mem_range.mp hc

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_275684.main := by
  intro h1 h2
  obtain ⟨C, g, π, hπ, hcard, hcent, hns⟩ := h1
  letI := g
  obtain ⟨L, f, a, hfinite, hgal, ρ, hρ⟩ := h2 C π hπ hcard hcent hns
  letI := f
  letI := a
  letI := hfinite
  letI := hgal
  let E := IntermediateField.fixedField ρ.ker
  letI : Algebra ℚ E := E.algebra'
  let e : (E ≃ₐ[ℚ] E) ≃* C :=
    (IsGalois.normalAutEquivQuotient ρ.ker).symm.trans
      (QuotientGroup.quotientKerEquivOfSurjective ρ (surjectiveLift π ρ hcard hns hρ))
  let p := π.comp e.toMonoidHom
  have hker : p.ker = π.ker.comap e.toMonoidHom := rfl
  have hkerEquiv : p.ker ≃* π.ker := by
    rw [hker]
    let m := e.toMonoidHom.subgroupComap π.ker
    refine MulEquiv.ofBijective m ⟨?_, ?_⟩
    · intro x y h
      exact Subtype.ext (e.injective (congrArg Subtype.val h))
    · intro x
      refine ⟨⟨e.symm x, ?_⟩, ?_⟩
      · change e (e.symm x) ∈ π.ker
        simpa using x.property
      · exact Subtype.ext (e.apply_symm_apply x)
  refine ⟨E, inferInstance, E.algebra', inferInstance, inferInstance, p,
    hπ.comp e.surjective, (Nat.card_congr hkerEquiv.toEquiv).trans hcard, ?_, ?_⟩
  · intro x hx
    have hx' : e x ∈ Subgroup.center C := hcent (show e x ∈ π.ker from hx)
    apply Subgroup.mem_center_iff.mpr
    intro y
    apply e.injective
    simpa only [map_mul] using Subgroup.mem_center_iff.mp hx' (e y)
  · rintro ⟨s, hs⟩
    refine hns ⟨e.toMonoidHom.comp s, ?_⟩
    change π.comp (e.toMonoidHom.comp s) = MonoidHom.id Sp6F2
    rw [← MonoidHom.comp_assoc]
    exact hs

end OMA.R_mo_275684_R1
