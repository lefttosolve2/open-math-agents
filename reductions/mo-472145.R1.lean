import OMAStatements.S_mo_472145
import Mathlib

namespace OMA.R_mo_472145_R1

/-- A maximal subgroup of prime-power index admits a prime-power derangement
on its coset space. This case follows from a transitive Sylow subgroup and
its nontrivial center after passing to the faithful coset action. -/
def H1 : Prop :=
  ∀ (L : Type) [Group L] [Finite L] (M : Subgroup L), IsCoatom M →
    (∃ q j : ℕ, q.Prime ∧ 0 < j ∧ M.index = q ^ j) →
    ∃ (x : L) (p k : ℕ), p.Prime ∧ 0 < k ∧ orderOf x = p ^ k ∧
      ∀ y : L, y⁻¹ * x * y ∉ M

/-- The remaining maximal-subgroup indices in the Fein–Kantor–Schacher theorem. -/
def H2 : Prop :=
  ∀ (L : Type) [Group L] [Finite L] (M : Subgroup L), IsCoatom M →
    (¬ ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ M.index = q ^ j) →
    ∃ (x : L) (p k : ℕ), p.Prime ∧ 0 < k ∧ orderOf x = p ^ k ∧
      ∀ y : L, y⁻¹ * x * y ∉ M

theorem main : H1 → H2 → type_of% @OMA.S_mo_472145.main := by
  classical
  intro h₁ h₂ G X _ _ _ _ hcard htrans a
  let := Fintype.ofFinite X
  have hsize : Fintype.card Bool < Fintype.card X := by
    rw [Fintype.card_bool, Fintype.card_eq_nat_card]
    exact hcard
  obtain ⟨b, c, hbc, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun x : X => decide (x = a)) hsize
  have hba : b ≠ a := by
    intro h
    subst b
    have hca : c = a := by simpa using heq
    exact hbc hca.symm
  have hca : c ≠ a := by
    intro h
    subst c
    exact hbc (by simpa using heq)
  let L := MulAction.stabilizer G a
  let K := MulAction.stabilizer L b
  have move (d : X) (hda : d ≠ a) : ∃ g : L, g • b = d := by
    obtain ⟨g, hga, hgb⟩ := htrans a b a d hba.symm hda.symm
    exact ⟨⟨g, MulAction.mem_stabilizer_iff.mpr hga⟩, hgb⟩
  obtain ⟨t, ht⟩ := move c hca
  have hK : K ≠ ⊤ := by
    intro h
    have hm : t ∈ K := h ▸ Subgroup.mem_top t
    exact hbc ((MulAction.mem_stabilizer_iff.mp hm).symm.trans ht)
  let : Finite (Subgroup L) :=
    Finite.of_injective (fun U : Subgroup L => (U : Set L)) SetLike.coe_injective
  obtain ⟨M, hM, hKM⟩ := (eq_top_or_exists_le_coatom K).resolve_left hK
  have hder : ∃ (x : L) (p k : ℕ), p.Prime ∧ 0 < k ∧ orderOf x = p ^ k ∧
      ∀ y : L, y⁻¹ * x * y ∉ M := by
    by_cases h : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ M.index = q ^ j
    · exact h₁ L M hM h
    · exact h₂ L M hM h
  obtain ⟨x, p, k, hp, hk, hx, havoid⟩ := hder
  have ha : (x : G) • a = a := MulAction.mem_stabilizer_iff.mp x.property
  refine ⟨x, p, k, hp, hk, (orderOf_injective L.subtype Subtype.coe_injective x).trans hx, ?_⟩
  intro d
  refine ⟨?_, fun h => h ▸ ha⟩
  intro hd
  by_contra hda
  obtain ⟨y, hy⟩ := move d hda
  have hconj : (y⁻¹ * x * y) • b = b := by
    rw [mul_smul, hy, mul_smul]
    change y⁻¹ • ((x : G) • d) = b
    rw [hd, ← hy, inv_smul_smul]
  exact havoid y (hKM (MulAction.mem_stabilizer_iff.mpr hconj))

end OMA.R_mo_472145_R1
