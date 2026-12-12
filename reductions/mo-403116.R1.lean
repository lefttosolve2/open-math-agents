import OMAStatements.S_mo_403116

-- Reduction mo-403116.R1 of A finite group with nontrivial H² but vanishing H⁴, H⁵, H⁶
-- Credit: @para1lel

namespace OMA.R_mo_403116_R1

open CategoryTheory

/-- The Cartan–Eilenberg stable elements theorem for a Sylow 2-subgroup.
The equivalence is induced by restriction. Stability means agreement of pullbacks
along inclusion and conjugation for each subgroup of the Sylow subgroup.
See https://arxiv.org/html/0711.5014v1. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (P : Subgroup G), IsPGroup 2 P → Odd P.index →
    ∀ n : ℕ,
      ∃ e : groupCohomology (Rep.trivial (ZMod 2) G (ZMod 2)) n ≃
          {x : groupCohomology (Rep.trivial (ZMod 2) P (ZMod 2)) n //
            ∀ (Q : Subgroup P) (f : Q →* P) (g : G),
              (∀ q : Q, (f q : G) = g * ((q : P) : G) * g⁻¹) →
                groupCohomology.map Q.subtype (𝟙 (Rep.trivial (ZMod 2) Q (ZMod 2))) n x =
                  groupCohomology.map f (𝟙 (Rep.trivial (ZMod 2) Q (ZMod 2))) n x},
        ∀ x, (e x).1 = groupCohomology.map P.subtype (𝟙 (Rep.trivial (ZMod 2) P (ZMod 2))) n x

/-- A construction in terms of a 2-group and the fusion maps on its subgroups.
The stable cohomology is nonzero in degree two and vanishes in degrees four through six. -/
def H2 : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Finite G) (P : Subgroup G),
    IsPGroup 2 P ∧ Odd P.index ∧
    let Stable := fun n : ℕ =>
      {x : groupCohomology (Rep.trivial (ZMod 2) P (ZMod 2)) n //
        ∀ (Q : Subgroup P) (f : Q →* P) (g : G),
          (∀ q : Q, (f q : G) = g * ((q : P) : G) * g⁻¹) →
            groupCohomology.map Q.subtype (𝟙 (Rep.trivial (ZMod 2) Q (ZMod 2))) n x =
              groupCohomology.map f (𝟙 (Rep.trivial (ZMod 2) Q (ZMod 2))) n x}
    Nontrivial (Stable 2) ∧ ∀ n : ℕ, 4 ≤ n → n ≤ 6 → Subsingleton (Stable n)

theorem main : H1 → H2 → type_of% @OMA.S_mo_403116.main := by
  intro hStable hConstruction
  obtain ⟨G, _, _, P, hp, hIndex, hNontrivial, hVanish⟩ := hConstruction
  have h₂ : Nontrivial (groupCohomology (Rep.trivial (ZMod 2) G (ZMod 2)) 2) := by
    obtain ⟨e, _⟩ := hStable G P hp hIndex 2
    obtain ⟨x, y, hne⟩ := hNontrivial.exists_pair_ne
    exact ⟨⟨e.symm x, e.symm y, e.symm.injective.ne hne⟩⟩
  have hHigher (n : ℕ) (hlo : 4 ≤ n) (hhi : n ≤ 6) :
      Subsingleton (groupCohomology (Rep.trivial (ZMod 2) G (ZMod 2)) n) := by
    obtain ⟨e, _⟩ := hStable G P hp hIndex n
    exact ⟨fun x y => e.injective ((hVanish n hlo hhi).elim (e x) (e y))⟩
  exact ⟨G, inferInstance, inferInstance, h₂,
    hHigher 4 (by decide) (by decide), hHigher 5 (by decide) (by decide),
    hHigher 6 (by decide) (by decide)⟩

end OMA.R_mo_403116_R1
