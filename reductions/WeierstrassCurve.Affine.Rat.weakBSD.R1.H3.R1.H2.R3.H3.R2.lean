import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R3.H3.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R3.H3
-- Credit: @LiJiaHua1024

/-!
Reduces the 3-5 switch to elliptic curves `E` over `ℚ` that are not already good at 3
(since curves already good at 3 witness themselves with `M = 1`), split by integrality of `E.«j»`:
- `H1`: 3-5 switch for curves not good at 3 with integral `j`-invariant (`E.«j».den = 1`).
- `H2`: 3-5 switch for curves not good at 3 with non-integral `j`-invariant (`E.«j».den ≠ 1`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H3_R2

/-- 3-5 switch for elliptic curves over `ℚ` not good at 3 with integral `j`-invariant (`E.«j».den = 1`). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ¬((¬∃ H : AddSubgroup E.galoisRepresentation.V, Nat.card H = 3 ∧
        ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E.galoisRepresentation.ρ σ x ∈ H) ∧
      ∃ σ τ : Field.absoluteGaloisGroup ℚ,
        (∀ w : AlgebraicClosure ℚ, w ^ 2 = -3 → σ.«toAlgHom» w = w ∧ τ.«toAlgHom» w = w) ∧
        ∃ x : E.galoisRepresentation.V, 3 • x = 0 ∧
          E.galoisRepresentation.ρ σ (E.galoisRepresentation.ρ τ x) ≠
            E.galoisRepresentation.ρ τ (E.galoisRepresentation.ρ σ x)) →
    E.«j».den = 1 →
    ∃ E' : WeierstrassCurve.Affine ℚ, ∃ _ : E'.IsElliptic,
      ((¬∃ H : AddSubgroup E'.galoisRepresentation.V, Nat.card H = 3 ∧
        ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E'.galoisRepresentation.ρ σ x ∈ H) ∧
      ∃ σ τ : Field.absoluteGaloisGroup ℚ,
        (∀ w : AlgebraicClosure ℚ, w ^ 2 = -3 → σ.«toAlgHom» w = w ∧ τ.«toAlgHom» w = w) ∧
        ∃ x : E'.galoisRepresentation.V, 3 • x = 0 ∧
          E'.galoisRepresentation.ρ σ (E'.galoisRepresentation.ρ τ x) ≠
            E'.galoisRepresentation.ρ τ (E'.galoisRepresentation.ρ σ x)) ∧
      ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, n.Coprime M → (5 : ℤ) ∣ E'.LFunction n - E.LFunction n

/-- 3-5 switch for elliptic curves over `ℚ` not good at 3 with non-integral `j`-invariant (`E.«j».den ≠ 1`). -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ¬((¬∃ H : AddSubgroup E.galoisRepresentation.V, Nat.card H = 3 ∧
        ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E.galoisRepresentation.ρ σ x ∈ H) ∧
      ∃ σ τ : Field.absoluteGaloisGroup ℚ,
        (∀ w : AlgebraicClosure ℚ, w ^ 2 = -3 → σ.«toAlgHom» w = w ∧ τ.«toAlgHom» w = w) ∧
        ∃ x : E.galoisRepresentation.V, 3 • x = 0 ∧
          E.galoisRepresentation.ρ σ (E.galoisRepresentation.ρ τ x) ≠
            E.galoisRepresentation.ρ τ (E.galoisRepresentation.ρ σ x)) →
    E.«j».den ≠ 1 →
    ∃ E' : WeierstrassCurve.Affine ℚ, ∃ _ : E'.IsElliptic,
      ((¬∃ H : AddSubgroup E'.galoisRepresentation.V, Nat.card H = 3 ∧
        ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E'.galoisRepresentation.ρ σ x ∈ H) ∧
      ∃ σ τ : Field.absoluteGaloisGroup ℚ,
        (∀ w : AlgebraicClosure ℚ, w ^ 2 = -3 → σ.«toAlgHom» w = w ∧ τ.«toAlgHom» w = w) ∧
        ∃ x : E'.galoisRepresentation.V, 3 • x = 0 ∧
          E'.galoisRepresentation.ρ σ (E'.galoisRepresentation.ρ τ x) ≠
            E'.galoisRepresentation.ρ τ (E'.galoisRepresentation.ρ σ x)) ∧
      ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, n.Coprime M → (5 : ℤ) ∣ E'.LFunction n - E.LFunction n

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3.H3 := by
  intro hgoodj hmultj E hE
  classical
  by_cases hg :
      ((¬∃ H : AddSubgroup E.galoisRepresentation.V, Nat.card H = 3 ∧
        ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E.galoisRepresentation.ρ σ x ∈ H) ∧
      ∃ σ τ : Field.absoluteGaloisGroup ℚ,
        (∀ w : AlgebraicClosure ℚ, w ^ 2 = -3 → σ.«toAlgHom» w = w ∧ τ.«toAlgHom» w = w) ∧
        ∃ x : E.galoisRepresentation.V, 3 • x = 0 ∧
          E.galoisRepresentation.ρ σ (E.galoisRepresentation.ρ τ x) ≠
            E.galoisRepresentation.ρ τ (E.galoisRepresentation.ρ σ x))
  · exact ⟨E, hE, hg, 1, (by omega), fun n _ => by rw [sub_self]; exact dvd_zero 5⟩
  · by_cases hj : E.«j».den = 1
    · exact hgoodj E hg hj
    · exact hmultj E hg hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H3_R2
