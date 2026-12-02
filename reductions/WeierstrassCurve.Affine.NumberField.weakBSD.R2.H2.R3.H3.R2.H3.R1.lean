import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H3_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H3.R2.H3.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H3.R2.H3
-- Credit: @LiJiaHua1024

/-!
Decouples the combined analytic-and-descent certificate in H3 into two independent parts
linked by the shifted central order `b`:
- `H1`: Analytic factorization of `(z - 1) * L z` at `s = 1` as `(z - 1) ^ b * G z` with `G`
  analytic at `1` and `meromorphicOrderAt L 1 = b - 1`.
- `H2`: Arithmetic two-descent certificate at exact shifted order `b`, producing `t` separated
  locally trivial two-Selmer cocycles with `Nat.card S₂ < 2 ^ (b + 1) * |E(K)[2]| * t`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H3_R2_H3_R1

open CategoryTheory Limits ContinuousCohomology TopRep WeierstrassCurve Filter Topology
open scoped Classical

/-- Analytic factorization of `(z - 1) * L z` at `s = 1` matching the shifted meromorphic order. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 ≠ ⊤ →
    ∃ (b : ℕ) (G : ℂ → ℂ),
      meromorphicOrderAt L 1 = (((b : ℤ) - 1 : ℤ) : WithTop ℤ) ∧
      AnalyticAt ℂ G 1 ∧
      (fun z : ℂ => (z - 1) * L z) =ᶠ[𝓝[≠] 1] fun z => (z - 1) ^ b * G z

/-- Arithmetic two-descent certificate at exact shifted central order `b`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ b : ℕ, meromorphicOrderAt L 1 = (((b : ℤ) - 1 : ℤ) : WithTop ℤ) →
    let C := homogeneousCochains E.galoisRepresentation
    let d := (ConcreteCategory.hom (C.toCycles 0 1)).toLinearMap.toAddMonoidHom
    let f := (ConcreteCategory.hom (π E.galoisRepresentation 1)).toLinearMap.toAddMonoidHom
    let Z₂ := (E.tateShafarevich.comap f ⊓ (nsmulAddMonoidHom 2).«ker»)
    let S₂ := Z₂ ⧸ ((nsmulAddMonoidHom 2).«ker».«map» d).comap Z₂.subtype
    ∃ (t : ℕ) (c : Fin t → Z₂),
      (∀ i j, i ≠ j → (c i).val - (c j).val ∉ d.range ∨
        ∃ k : ℕ, ¬ ∃ w : (E.tateShafarevich.comap f ⊓ (nsmulAddMonoidHom (2 * 2 ^ k)).«ker» : AddSubgroup _),
          (2 ^ k : ℕ) • w.val = (c i).val - (c j).val) ∧
      Nat.card S₂ < 2 ^ (b + 1) * Nat.card (nsmulAddMonoidHom (α := E.«Point») 2).«ker» * t

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H3_R2.H3 := by
  intro h1 h2 K _ _ _ E _ L hL hne
  obtain ⟨b, G, hord, hG, hfg⟩ := h1 K E L hL hne
  obtain ⟨t, c, hsep, hcard⟩ := h2 K E L hL b hord
  exact ⟨b, t, c, G, hsep, hcard, hG, hfg⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H3_R2_H3_R1
