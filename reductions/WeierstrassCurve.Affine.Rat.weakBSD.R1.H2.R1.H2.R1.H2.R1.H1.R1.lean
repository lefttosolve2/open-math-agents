import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1

/-! Reduction of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R1.H1
into its three classical/open ingredients: modularity (existence of a continuation
with natural-number order), finiteness of the 2-power descent counts, and the
Selmer-rank upper bound. -/

open scoped Topology

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-- Modularity: an analytic continuation of the Hasse-Weil L-function whose order
at s = 1 is a natural number. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = a

/-- Finiteness: the 2-power descent quotient and the 2-torsion of Sha are
nonempty finite groups at every level. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (n : ℕ),
    0 < Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range) ∧
    0 < Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}

/-- Selmer-rank upper bound: once the analytic order is at least two, the
descent counts are bounded by C * 2^(a*n) along unboundedly many levels. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a → 2 ≤ a →
    ∃ C : ℕ, ∀ B : ℕ, ∃ n ≥ B,
      let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
      let s := Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
      D * s ≤ C * 2 ^ (a * n)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro hmod hfin hselmer E hE hhigh
  obtain ⟨L, a, hL, ha⟩ := hmod E
  have htwo : 2 ≤ a := by
    by_contra! hlt
    have h : a = 0 ∨ a = 1 := by omega
    rcases h with h | h
    · exact hhigh ⟨L, hL, Or.inl (by simpa [h] using ha)⟩
    · exact hhigh ⟨L, hL, Or.inr (by simpa [h] using ha)⟩
  obtain ⟨C, hsample⟩ := hselmer E L a hL ha htwo
  refine ⟨L, a, C, hL, ha, ?_⟩
  intro B
  obtain ⟨n, hn, hbound⟩ := hsample B
  have hD : 0 < Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range) :=
    (hfin E n).1
  have hs : 0 < Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0} :=
    (hfin E n).2
  have hpos : 0 <
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range) *
      Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0} :=
    Nat.mul_pos hD hs
  exact ⟨n, hn, hpos, hbound⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H1_R1