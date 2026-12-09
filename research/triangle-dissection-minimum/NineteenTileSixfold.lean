import TwoUnmatchedMatching
import TwoUnmatchedPairBound
import NinePairConstruction

open Fig8 TriLower.LatticeTable TriLower.JunctionValence
namespace TriLower

/-- If full shared sides pair all but two tiles, then there are at least 20 tiles. -/
theorem twenty_le_of_two_unmatched {n D : ℕ} {T : Fin n → Tile} (C : CertifiedTable D T)
    (two : 2*(FullMatch.touchingPairs T).card+2=n) : 20≤n := by
  obtain ⟨a,b,ne,pa,pb,total,⟨P⟩⟩ := TwoUnmatched.matching_complement C two
  have nine := P.nine_le C ne pa pb total
  rw [Fintype.card_coe] at nine
  omega

/-- Moroń's order-nine squared rectangle attains the lower bound on an integral board. -/
theorem least_two_unmatched_order : IsLeast
    {n : ℕ | ∃ D : ℕ, ∃ T : Fin n → Tile, CertifiedTable D T ∧
      2*(FullMatch.touchingPairs T).card+2=n} 20 := by
  refine ⟨⟨65,TwoUnmatched.Moron.table,TwoUnmatched.Moron.certified,?_⟩,?_⟩
  · rw [TwoUnmatched.Moron.touching_pair_count]
  · rintro n ⟨D,T,C,two⟩
    exact twenty_le_of_two_unmatched C two

/-- A sixfold vertex in a perfect certified dissection forces at least 19 tiles. -/
theorem nineteen_le_of_sixfold {n D : ℕ} {T : Fin n → Tile} (C : CertifiedTable D T)
    (hn : 2≤n) (p : Fin 1 ↪ (ℤ × ℤ))
    (six : ∀ j, ∃ J : Fin 6 ↪ Fin n, ∀ u, DissectionEdges.atVertex (T (J u)) (p j).1 (p j).2) : 19≤n := by
  have low := sixfold_touching_pair_bound C hn p six
  have subset := Finset.card_le_card (FullMatch.touchingPairs_subset T)
  have budget := FullMatch.pairs_budget C hn
  by_contra small
  have eq : 2*(FullMatch.touchingPairs T).card+2=n := by omega
  have n20 := twenty_le_of_two_unmatched C eq
  omega

/-- The 19-tile sixfold bound applies to arbitrary real side lengths. -/
theorem HasManySixfoldVertices.nineteen_le {n : ℕ} (h : HasManySixfoldVertices n 1) : 19 ≤ n := by
  classical
  obtain ⟨D,S,s,T,outer,shape,cover,apart,per,p,six⟩ := h
  have marks (j : Fin 1) : ∃ J : Fin 6 ↪ Fin n, ∀ u, p j ∈ (T (J u)).extremePoints ℝ := by
    let I := {i : Fin n // p j ∈ (T i).extremePoints ℝ}
    have card : Fintype.card I = 6 := by simpa [I,Nat.card_eq_fintype_card] using six j
    let e : Fin 6 ≃ I := (Fintype.equivFinOfCardEq card).symm
    exact ⟨e.toEmbedding.trans (Function.Embedding.subtype _),fun u => (e u).property⟩
  obtain ⟨J,_⟩ := marks 0
  have enough := Fintype.card_le_of_injective J J.injective
  simp only [Fintype.card_fin] at enough
  have hn : 2≤n := by omega
  obtain ⟨B⟩ := real_marked_table hn outer shape cover apart per p marks
  exact nineteen_le_of_sixfold B.valid hn B.points B.six

end TriLower
