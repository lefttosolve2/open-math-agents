import OMAStatements.S_mo_379654
import Mathlib

/-!
Every vertex set has at most `Nat.card V` elements, so every total is at most `3 * Nat.card V`.
For attainment, take any cover by three trees and enlarge each tree to a spanning tree of the
connected graph `G`: the three spanning trees still lie in `G`, still cover all its edges, and
each has all of `V` as vertex set.
-/

theorem OMA.solution : type_of% @OMA.S_mo_379654.main := by
  intro V _ G hG hne
  obtain ⟨_, T₁, T₂, T₃, _, _, _, h1, h2, h3, hcov, t1, t2, t3, -⟩ := hne
  obtain ⟨U₁, hU1, hU1G, hU1T⟩ := hG.exists_isTree_le_of_le_of_isAcyclic h1 t1.2.1
  obtain ⟨U₂, hU2, hU2G, hU2T⟩ := hG.exists_isTree_le_of_le_of_isAcyclic h2 t2.2.1
  obtain ⟨U₃, hU3, hU3G, hU3T⟩ := hG.exists_isTree_le_of_le_of_isAcyclic h3 t3.2.1
  have hV : Nonempty V := hG.nonempty
  have key : ∀ U : SimpleGraph V, U.IsTree → OMA.S_mo_379654.IsTreeOn U Set.univ := by
    intro U hU
    obtain ⟨hc, ha⟩ := hU
    exact ⟨Set.univ_nonempty, ha, fun _ _ _ => ⟨Set.mem_univ _, Set.mem_univ _⟩,
      fun u _ v _ => hc.preconnected u v⟩
  constructor
  · refine ⟨U₁, U₂, U₃, Set.univ, Set.univ, Set.univ, hU1G, hU2G, hU3G, ?_,
      key U₁ hU1T, key U₂ hU2T, key U₃ hU3T, ?_⟩
    · exact le_trans hcov (sup_le_sup (sup_le_sup hU1 hU2) hU3)
    · rw [Set.ncard_univ]
      omega
  · rintro m ⟨_, _, _, S₁, S₂, S₃, -, -, -, -, -, -, -, rfl⟩
    have hb : ∀ S : Set V, S.ncard ≤ Nat.card V := by
      intro S
      rw [← Set.ncard_univ]
      exact Set.ncard_le_ncard (Set.subset_univ S)
    have b1 := hb S₁
    have b2 := hb S₂
    have b3 := hb S₃
    omega
