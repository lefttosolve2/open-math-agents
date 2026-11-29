import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H2_R1
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R3.H2.R1.H1`

Some point of `U` exists since `1 <= |T| <= 2 |U|`; its four distinct witnesses in `B` give
`|B| >= 4`. If there were no four-point lines then `3 |T|^2 <= 0`, contradicting `|T| >= 1`.
-/

namespace OMAProofR53927H1

open EuclideanGeometry
open scoped Classical

theorem main : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H2_R1.H1 := by
  intro s hs T B hT
  intro U hTU h3 hU _
  constructor
  · have hUpos : 0 < U.card := by omega
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hUpos
    obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd, -⟩ := hU p hp
    have hsub : ({a, b, c, d} : Finset ℝ²) ⊆ B := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hcard : ({a, b, c, d} : Finset ℝ²).card = 4 := by
      have h1 : a ∉ ({b, c, d} : Finset ℝ²) := by simp [hab, hac, had]
      have h2 : b ∉ ({c, d} : Finset ℝ²) := by simp [hbc, hbd]
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_pair hcd]
    have := Finset.card_le_card hsub
    omega
  · by_contra h
    push Not at h
    have h0 : (linesWithPointsFor 4 (U : Set ℝ²)).ncard = 0 := by omega
    rw [h0] at h3
    have : 1 ≤ T.card ^ 2 := Nat.one_le_pow _ _ hT
    omega

end OMAProofR53927H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H2_R1.H1 := OMAProofR53927H1.main
