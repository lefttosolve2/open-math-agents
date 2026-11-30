import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R2_H2_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R2.H1.R2.H2.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R2.H1.R2.H2.R1.H2
-- Credit: @LiJiaHua1024

/-!
Reduces finiteness of the 2-primary component of the Tate-Shafarevich group to two inputs:

1. `H1`: the 2-primary component has uniformly bounded exponent `2 ^ n`.
2. `H2`: the 2-torsion subgroup `{x // 2 • x = 0}` is finite.

By induction on `n`, finite 2-torsion forces every `2 ^ n`-torsion layer to be finite via
finite doubling fibres, and a uniform exponent `2 ^ n` embeds the full 2-primary component
into that finite layer.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R2_H2_R1_H2_R1

/-- Uniformly bounded 2-primary exponent on the Tate-Shafarevich group. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ n : ℕ, ∀ x : E.tateShafarevich, (∃ k : ℕ, (2 ^ k : ℕ) • x = 0) → (2 ^ n : ℕ) • x = 0

/-- Finiteness of the 2-torsion subgroup of the Tate-Shafarevich group. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

lemma fiber_finite {A : Type*} [AddCommGroup A]
    (hK : {a : A | (2 : ℕ) • a = 0}.Finite) (z : A) :
    {w : A | (2 : ℕ) • w = z}.Finite := by
  by_cases h : ∃ w₀ : A, (2 : ℕ) • w₀ = z
  · obtain ⟨w₀, h₀⟩ := h
    refine (hK.image (w₀ + ·)).subset fun w hw ↦ ⟨w - w₀, ?_, show w₀ + (w - w₀) = w by abel⟩
    change (2 : ℕ) • (w - w₀) = 0
    rw [smul_sub, show (2 : ℕ) • w = z from hw, h₀, sub_self]
  · exact Set.finite_empty.subset fun w hw ↦ absurd ⟨w, hw⟩ h

lemma layer_finite {A : Type*} [AddCommGroup A]
    (hK : {a : A | (2 : ℕ) • a = 0}.Finite) (n : ℕ) :
    {a : A | (2 ^ n : ℕ) • a = 0}.Finite := by
  induction n with
  | zero => exact (Set.finite_singleton (0 : A)).subset fun a ha ↦ by simpa using ha
  | succ n ih =>
    refine (ih.preimage' (f := fun a : A ↦ (2 : ℕ) • a) fun b _ ↦ fiber_finite hK b).subset fun a ha ↦ ?_
    change (2 ^ n : ℕ) • (2 : ℕ) • a = 0
    rw [smul_smul, ← pow_succ]
    exact ha

lemma finite_primary_of_bounded_exponent (A : Type*) [AddCommGroup A]
    (hbound : ∃ n : ℕ, ∀ x : A, (∃ k : ℕ, (2 ^ k : ℕ) • x = 0) → (2 ^ n : ℕ) • x = 0)
    (hK : Finite {x : A // (2 : ℕ) • x = 0}) :
    Finite (AddCommGroup.primaryComponent A 2) := by
  obtain ⟨n, hn⟩ := hbound
  have hK' : {a : A | (2 : ℕ) • a = 0}.Finite := Set.finite_coe_iff.«mp» hK
  haveI : Finite {a : A // (2 ^ n : ℕ) • a = 0} := Set.finite_coe_iff.mpr (layer_finite hK' n)
  exact Finite.«of_injective»
    (fun x : AddCommGroup.primaryComponent A 2 ↦
      (⟨x.val, hn x.val x.«property»⟩ : {a : A // (2 ^ n : ℕ) • a = 0}))
    (fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h))

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R2_H2_R1.H2 := by
  intro hbound hK E _
  exact finite_primary_of_bounded_exponent E.tateShafarevich (hbound E) (hK E)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R2_H2_R1_H2_R1
