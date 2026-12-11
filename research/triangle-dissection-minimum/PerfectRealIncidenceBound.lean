import RealMarkedLatticeTable
import PerfectLatticeIncidenceBound

open Set OMA.S_oeis_a290653
namespace TriLower

/-- In a nontrivial perfect equilateral dissection with arbitrary real side lengths,
each set of k distinct sixfold vertices satisfies 7k+12 ≤ 2n. -/
theorem perfect_real_sixfold_bound {n k : ℕ} (hn : 2≤n) {L : ℝ} {S : Set Plane}
    {s : Fin n → ℝ} {T : Fin n → Set Plane} (outer : IsEquilateralTriangle L S)
    (shape : ∀ i, IsEquilateralTriangle (s i) (T i)) (cover : (⋃ i,T i)=S)
    (apart : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i≠j → ∀ v : Plane, T j ≠ (fun x => x+v) '' T i) (p : Fin k ↪ Plane)
    (six : ∀ j, ∃ J : Fin 6 ↪ Fin n, ∀ u, p j ∈ (T (J u)).extremePoints ℝ) :
    7*k+12 ≤ 2*n := by
  obtain ⟨B⟩ := real_marked_table hn outer shape cover apart per p six
  exact B.perfect_incidence_bound hn

theorem HasManySixfoldVertices.perfect_incidence_bound {n k : ℕ} (hn : 2≤n)
    (h : HasManySixfoldVertices n k) : 7*k+12 ≤ 2*n := by
  classical
  obtain ⟨D,S,s,T,outer,shape,cover,apart,per,p,six⟩ := h
  apply perfect_real_sixfold_bound hn outer shape cover apart per p
  intro j
  let I := {i : Fin n // p j ∈ (T i).extremePoints ℝ}
  have card : Fintype.card I = 6 := by simpa [I,Nat.card_eq_fintype_card] using six j
  let e : Fin 6 ≃ I := (Fintype.equivFinOfCardEq card).symm
  exact ⟨e.toEmbedding.trans (Function.Embedding.subtype _),fun u => (e u).property⟩

end TriLower
