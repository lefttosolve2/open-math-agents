import OMAStatements.S_mo_345550
import Mathlib

namespace OMA.R_mo_345550_R1

open OMA.S_mo_345550

/-- A word-hyperbolic group has finitely many conjugacy classes of torsion elements. -/
def H1 : Prop :=
  ∀ (H : Type) [Group H], WordHyperbolic H →
    ∃ R : Finset H, (∀ t ∈ R, t ≠ 1 ∧ IsOfFinOrder t) ∧
      ∀ x : H, x ≠ 1 → IsOfFinOrder x → ∃ t ∈ R, ∃ c : H, x = c * t * c⁻¹

/-- A nonidentity ambient torsion element can be separated from the conjugates
of the embedded subgroup in a finite quotient. -/
def H2 : Prop :=
  ∀ (G H : Type) [Group G] [Group H], Group.IsFinitelyPresented G → TorsionFree G →
    WordHyperbolic H → ∀ f : G →* H, Function.Injective f →
      ∀ t : H, t ≠ 1 → IsOfFinOrder t →
        ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (q : H →* Q),
          ∀ (c : H) (g : G), q t ≠ q (c * f g * c⁻¹)

/-- Finite-index subgroups of word-hyperbolic groups are word-hyperbolic. -/
def H3 : Prop :=
  ∀ (H : Type) [Group H], WordHyperbolic H →
    ∀ K : Subgroup H, K.FiniteIndex → WordHyperbolic K

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_345550.main := by
  classical
  intro h₁ h₂ h₃ G _ hfp htf ⟨H, grpH, hh, f, hf⟩
  letI : Group H := grpH
  obtain ⟨R, hR, hcover⟩ := h₁ H hh
  have witnesses (t : ↥R) := h₂ G H hfp htf hh f hf t (hR t t.property).1 (hR t t.property).2
  choose Q qGroup qFinite q hq using witnesses
  letI (t : ↥R) : Group (Q t) := qGroup t
  let (t : ↥R) : Finite (Q t) := qFinite t
  let π : H →* ((t : ↥R) → Q t) := {
    toFun := fun x t => q t x
    map_one' := funext fun t => map_one (q t)
    map_mul' := fun x y => funext fun t => map_mul (q t) x y }
  let K := (π.comp f).range.comap π
  have hker : π.ker ≤ K := fun x hx => by
    change π x = 1 at hx
    change π x ∈ (π.comp f).range
    rw [hx]
    exact (π.comp f).range.one_mem
  have hi : K.FiniteIndex := Subgroup.finiteIndex_of_le hker
  have hmem (g : G) : f g ∈ K := by
    change π (f g) ∈ (π.comp f).range
    exact ⟨g, rfl⟩
  refine ⟨K, inferInstance, h₃ H hh K hi, ?_, f.codRestrict K hmem,
    fun x y h => hf (congrArg Subtype.val h)⟩
  intro x hx
  apply Subtype.ext
  change (x : H) = 1
  by_contra hne
  obtain ⟨t, ht, c, hc⟩ := hcover x hne (K.subtype.isOfFinOrder hx)
  have hxK : π x ∈ (π.comp f).range := x.property
  obtain ⟨g, hg⟩ := hxK
  let i : ↥R := ⟨t, ht⟩
  have hcoord : q i (f g) = q i (x : H) := congrFun hg i
  have hconj : c⁻¹ * (x : H) * (c⁻¹)⁻¹ = t := by
    rw [hc]
    group
  apply hq i c⁻¹ g
  calc
    q i t = q i (c⁻¹ * (x : H) * (c⁻¹)⁻¹) := congrArg (q i) hconj.symm
    _ = q i (c⁻¹ * f g * (c⁻¹)⁻¹) := by simp only [map_mul, hcoord]

end OMA.R_mo_345550_R1
