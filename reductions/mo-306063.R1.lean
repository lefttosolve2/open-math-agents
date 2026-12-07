import OMAStatements.S_mo_306063

-- Reduction mo-306063.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_306063_R1

open OMA.S_mo_306063

def H1 : Prop := ∀ (k G : Type) [CommRing k] [Group G] (S : Subgroup G) (A : Rep k S), (∀ (f : Rep.coind S.subtype A), (evalOne S A).hom f = f.1 1)

def H2 : Prop := ∀ (k G : Type) [CommRing k] [Group G] (S : Subgroup G) (A : Rep k S), (∀ (i : ℕ) (c : (Fin i → G) → Rep.coind S.subtype A) (h : Fin i → S),
        ((groupCohomology.cochainsMap S.subtype (evalOne S A)).f i c) h =
          (c (fun j => (h j : G))).1 1)

def H3 : Prop := ∀ (k G : Type) [CommRing k] [Group G] (S : Subgroup G) (A : Rep k S), Nonempty { e : HomotopyEquiv
          (groupCohomology.inhomogeneousCochains (Rep.coind S.subtype A))
          (groupCohomology.inhomogeneousCochains A) //
        e.hom = groupCohomology.cochainsMap S.subtype (evalOne S A) }

def H4 : Prop := ∀ (k G : Type) [CommRing k] [Group G] (S : Subgroup G) (A : Rep k S), (∀ (i : ℕ),
        groupCohomology.map S.subtype (evalOne S A) i = (groupCohomology.coindIso A i).hom ∧
        IsIso (groupCohomology.map S.subtype (evalOne S A) i)) ∧ (∀ [Finite G],
        (∀ (g : G) (a : A),
          (projSubgroup S A).hom (IndV.mk S.subtype A.ρ g a) =
            open scoped Classical in
            if hg : g ∈ S then A.ρ ⟨g, hg⟩⁻¹ a else 0) ∧
        (∀ (i : ℕ) (c : (Fin i → G) → Rep.ind S.subtype A) (h : Fin i → S),
          ((groupCohomology.cochainsMap S.subtype (projSubgroup S A)).f i c) h =
            (projSubgroup S A).hom (c (fun j => (h j : G)))) ∧
        Nonempty { e : HomotopyEquiv
            (groupCohomology.inhomogeneousCochains (Rep.ind S.subtype A))
            (groupCohomology.inhomogeneousCochains A) //
          e.hom = groupCohomology.cochainsMap S.subtype (projSubgroup S A) } ∧
        (∀ (i : ℕ), IsIso (groupCohomology.map S.subtype (projSubgroup S A) i)))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_306063.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_306063_R1
