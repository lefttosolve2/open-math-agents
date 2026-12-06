import OMAStatements.S_mo_299260
import Mathlib

/-!
# Proof of mo-299260

Proves the centralizer characterization of the stabilizer in `G` and the
double-coset parametrization of `G`-conjugacy classes inside an ambient
`L`-conjugacy class for homomorphisms `H →* L`.
-/

namespace OMA.P_mo_299260

open OMA.S_mo_299260

private lemma twist_apply {H L : Type*} [Group H] [Group L] (a : L) (f : H →* L) (h : H) :
    twist a f h = a * f h * a⁻¹ := by
  simp [twist, MulAut.conj_apply]

private lemma twist_comp {H L : Type*} [Group H] [Group L] (a b : L) (f : H →* L) :
    twist a (twist b f) = twist (a * b) f := by
  ext h
  simp only [twist_apply]
  group

private lemma twist_eq_iff {H L : Type*} [Group H] [Group L] (a b : L) (f : H →* L) :
    twist a f = twist b f ↔ b⁻¹ * a ∈ Subgroup.centralizer (Set.range f) := by
  rw [DFunLike.ext_iff, Subgroup.mem_centralizer_iff]
  constructor
  · intro hab x hx
    rcases hx with ⟨h, rfl⟩
    have hh := hab h
    simp only [twist_apply] at hh
    calc f h * (b⁻¹ * a)
        = b⁻¹ * (b * f h * b⁻¹) * a := by group
      _ = b⁻¹ * (a * f h * a⁻¹) * a := by rw [← hh]
      _ = (b⁻¹ * a) * f h := by group
  · intro hcent h
    have hh := hcent (f h) ⟨h, rfl⟩
    simp only [twist_apply]
    calc a * f h * a⁻¹
        = b * (b⁻¹ * a * f h) * a⁻¹ := by group
      _ = b * (f h * (b⁻¹ * a)) * a⁻¹ := by rw [hh]
      _ = b * f h * b⁻¹ := by group

/-- Both the stabilizer equality and the double-coset parametrization of `G`-orbits
follow directly from `twist_eq_iff` and `twist_comp`. -/
private theorem main_proof : type_of% @OMA.S_mo_299260.main := by
  intro H L _ _ _ G f
  refine ⟨?_, ?_⟩
  · ext g
    change twist (g : L) f = f ↔ (g : L) ∈ Subgroup.centralizer (Set.range f)
    have h1 : twist (1 : L) f = f := by
      ext h
      simp [twist_apply]
    simpa [h1] using twist_eq_iff (g : L) (1 : L) f
  · intro a b _ _
    constructor
    · rintro ⟨g, hg⟩
      rw [twist_comp, twist_eq_iff] at hg
      have hmem : a⁻¹ * (g : L)⁻¹ * b ∈ Subgroup.centralizer (Set.range f) := by
        simpa [mul_assoc] using (Subgroup.centralizer (Set.range f)).inv_mem hg
      refine ⟨g, ⟨a⁻¹ * (g : L)⁻¹ * b, hmem⟩, ?_⟩
      group
    · rintro ⟨g, c, rfl⟩
      refine ⟨g, ?_⟩
      rw [twist_comp, twist_eq_iff]
      simp [mul_assoc, (Subgroup.centralizer (Set.range f)).inv_mem c.2]

end OMA.P_mo_299260

theorem OMA.solution : type_of% @OMA.S_mo_299260.main := OMA.P_mo_299260.main_proof
