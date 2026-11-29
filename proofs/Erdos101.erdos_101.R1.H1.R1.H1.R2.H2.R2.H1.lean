import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2
import Mathlib

/-!
# H1: a four-rich line family has at most n(n-1)/12 members

Double counting: each line with exactly four points of S contains twelve
ordered pairs of distinct points of S, and a pair of distinct points
determines at most one line in the family.
-/

open EuclideanGeometry
open scoped BigOperators Classical

namespace OMAProof

private lemma four_card {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    (T.filter (fun p => p ∈ L)).card = 4 := by
  classical
  have he : ((T.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) =
      (L : Set ℝ²) ∩ (T : Set ℝ²) := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

theorem solution :
    ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * A.card ≤ S.card * S.card - S.card := by
  intro S A hA
  classical
  let Y : Finset (Σ _L : AffineSubspace ℝ ℝ², ℝ² × ℝ²) :=
    A.sigma (fun L => (S.filter (fun p => p ∈ L)).offDiag)
  have hYcard : Y.card = 12 * A.card := by
    rw [Finset.card_sigma]
    calc
      (∑ L ∈ A, ((S.filter (fun p => p ∈ L)).offDiag).card) =
          ∑ L ∈ A, 12 := by
        apply Finset.sum_congr rfl
        intro L hL
        rw [Finset.offDiag_card, four_card (hA L hL)]
      _ = A.card * 12 := by
        exact Finset.sum_const_nat (by intro x hx; rfl)
      _ = 12 * A.card := by omega
  let f : (Σ _L : AffineSubspace ℝ ℝ², ℝ² × ℝ²) → ℝ² × ℝ² := fun x => x.2
  have hmaps : Set.MapsTo f (↑Y : Set (Σ _L : AffineSubspace ℝ ℝ², ℝ² × ℝ²))
      (↑S.offDiag : Set (ℝ² × ℝ²)) := by
    intro x hx
    have hx' : x.1 ∈ A ∧ x.2 ∈ (S.filter (fun p => p ∈ x.1)).offDiag := by
      simpa [Y] using hx
    change x.2 ∈ S.offDiag
    have hoff := Finset.mem_offDiag.mp hx'.2
    exact Finset.mem_offDiag.mpr
      ⟨(Finset.mem_filter.mp hoff.1).1, (Finset.mem_filter.mp hoff.2.1).1, hoff.2.2⟩
  have hinj : Set.InjOn f (↑Y : Set (Σ _L : AffineSubspace ℝ ℝ², ℝ² × ℝ²)) := by
    intro x hx y hy hxy
    have hx' : x.1 ∈ A ∧ x.2 ∈ (S.filter (fun p => p ∈ x.1)).offDiag := by
      simpa [Y] using hx
    have hy' : y.1 ∈ A ∧ y.2 ∈ (S.filter (fun p => p ∈ y.1)).offDiag := by
      simpa [Y] using hy
    have hpq : x.2 = y.2 := by simpa [f] using hxy
    have hpxmem : x.2.1 ∈ x.1 ∧ x.2.2 ∈ x.1 ∧ x.2.1 ≠ x.2.2 := by
      have hoff := Finset.mem_offDiag.mp hx'.2
      exact ⟨(Finset.mem_filter.mp hoff.1).2, (Finset.mem_filter.mp hoff.2.1).2, hoff.2.2⟩
    have hpymem : x.2.1 ∈ y.1 ∧ x.2.2 ∈ y.1 := by
      rw [hpq]
      have hoff := Finset.mem_offDiag.mp hy'.2
      exact ⟨(Finset.mem_filter.mp hoff.1).2, (Finset.mem_filter.mp hoff.2.1).2⟩
    obtain ⟨a, haS, b, hbS, habne, hab⟩ := (hA x.1 hx'.1).1
    have hxa : x.2.1 ∈ line[ℝ, a, b] := by rw [hab]; exact hpxmem.1
    have hxb : x.2.2 ∈ line[ℝ, a, b] := by rw [hab]; exact hpxmem.2.1
    have hxline : line[ℝ, x.2.1, x.2.2] = x.1 := by
      rw [affineSpan_pair_eq_of_mem_of_mem_of_ne hxa hxb hpxmem.2.2, hab]
    obtain ⟨c, hcS, d, hdS, hcdne, hcd⟩ := (hA y.1 hy'.1).1
    have hya : x.2.1 ∈ line[ℝ, c, d] := by rw [hcd]; exact hpymem.1
    have hyb : x.2.2 ∈ line[ℝ, c, d] := by rw [hcd]; exact hpymem.2
    have hyline : line[ℝ, x.2.1, x.2.2] = y.1 := by
      rw [affineSpan_pair_eq_of_mem_of_mem_of_ne hya hyb hpxmem.2.2, hcd]
    have hline : x.1 = y.1 := hxline.symm.trans hyline
    cases x with
    | mk xl xp =>
      cases y with
      | mk yl yp =>
        simp only at hline hpq
        subst hline
        subst hpq
        rfl
  have hle := Finset.card_le_card_of_injOn f hmaps hinj
  rw [hYcard, Finset.offDiag_card] at hle
  exact hle

end OMAProof

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2.H1 :=
  OMAProof.solution
