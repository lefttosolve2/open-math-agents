import OMAReductions.R_Erdos274_erdos_274_R1
import Mathlib

-- Proof of Erdos274.erdos_274.R1.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos274.erdos_274.R1.H1`

If `P.parts i = ⊤` in an exact covering of size `k ≥ 2`, then the coset `P.reps i • (⊤ : Set G)`
equals `Set.univ`, colliding with any element of the nonempty coset `P.reps j • P.parts j` for
`j ≠ i`.
-/

namespace OMA.P_Erdos274_erdos_274_R1_H1

open scoped Pointwise
open Erdos274

private lemma parts_ne_top {G : Type} [Group G] {k : ℕ} (P : Group.ExactCovering G (Fin k))
    (hk : 2 ≤ k) (i : Fin k) : P.parts i ≠ ⊤ := by
  intro htop
  have hj_ex : ∃ j : Fin k, j ≠ i := by
    by_cases hi0 : i.val = 0
    · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
      have hv := congrArg Fin.val h
      dsimp at hv
      omega
    · refine ⟨⟨0, by omega⟩, fun h => ?_⟩
      have hv := congrArg Fin.val h
      dsimp at hv
      omega
  obtain ⟨j, hji⟩ := hj_ex
  have hdisj := P.disjoint (Set.mem_univ i) (Set.mem_univ j) (Ne.symm hji)
  obtain ⟨b, hb⟩ := P.nonempty j
  have hmem_j : P.reps j * b ∈ P.reps j • (P.parts j : Set G) := ⟨b, hb, rfl⟩
  have hmem_i : P.reps j * b ∈ P.reps i • (P.parts i : Set G) := by
    refine ⟨(P.reps i)⁻¹ * (P.reps j * b), ?_, ?_⟩
    · rw [htop]
      trivial
    · change P.reps i * ((P.reps i)⁻¹ * (P.reps j * b)) = P.reps j * b
      group
  exact Set.disjoint_left.mp hdisj hmem_i hmem_j

theorem proof : OMA.R_Erdos274_erdos_274_R1.H1 := by
  constructor
  · rintro ⟨G, hGrp, hGcard, k, P, hk, _, hdist⟩
    exact ⟨G, hGrp, hGcard, k, P, hk, hdist⟩
  · rintro ⟨G, hGrp, hGcard, k, P, hk, hdist⟩
    exact ⟨G, hGrp, hGcard, k, P, hk, fun i => parts_ne_top P hk i, hdist⟩

end OMA.P_Erdos274_erdos_274_R1_H1

theorem OMA.solution : OMA.R_Erdos274_erdos_274_R1.H1 :=
  OMA.P_Erdos274_erdos_274_R1_H1.proof
