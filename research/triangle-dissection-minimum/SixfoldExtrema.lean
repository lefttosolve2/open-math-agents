import PairedSixfoldSpectrum
import PerfectSixfoldVertexCount

open OMA.S_oeis_a290653
namespace TriLower

/-- The largest attainable number of marked sixfold vertices at order n.
The value defaults to zero when there is no such dissection. -/
noncomputable def maxSixfold (n : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (HasManySixfoldVertices n) n

theorem le_maxSixfold {n k : ℕ} (hn : 2 ≤ n) (witness : HasManySixfoldVertices n k) :
    k ≤ maxSixfold n := by
  classical
  have estimate := witness.full_edge_bound hn
  exact Nat.le_findGreatest (by omega) witness

theorem maxSixfold_attained {n : ℕ} (hn : 15 ≤ n) :
    HasManySixfoldVertices n (maxSixfold n) := by
  classical
  obtain ⟨B⟩ := empty_marked_table hn
  exact Nat.findGreatest_spec (Nat.zero_le n) B.geometric

theorem maxSixfold_bounds {n : ℕ} (hn : 15 ≤ n) :
    (n-15)/16 ≤ maxSixfold n ∧ 6*maxSixfold n+12 ≤ n :=
  ⟨le_maxSixfold (by omega) (padded_sixfold_density hn),
    (maxSixfold_attained hn).full_edge_bound (by omega)⟩

/-- Allowing arbitrary positive real side lengths gives the same maximum:
every chosen family of sixfold vertices transfers to an integral table. -/
theorem real_marks_le_maxSixfold {n k : ℕ} (hn : 2 ≤ n) {L : ℝ}
    {S : Set Plane} {s : Fin n → ℝ} {T : Fin n → Set Plane}
    (outer : IsEquilateralTriangle L S)
    (shape : ∀ i, IsEquilateralTriangle (s i) (T i))
    (cover : (⋃ i,T i)=S) (apart : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i ≠ j → ∀ v, T j ≠ (fun x => x+v) '' T i)
    (p : Fin k ↪ Plane)
    (six : ∀ j, ∃ J : Fin 6 ↪ Fin n, ∀ a, p j ∈ (T (J a)).extremePoints ℝ) :
    k ≤ maxSixfold n := by
  obtain ⟨B⟩ := real_marked_table hn outer shape cover apart per p six
  exact le_maxSixfold hn B.geometric

theorem HasManySixfoldVertices.table {n k : ℕ} (hn : 2 ≤ n) (h : HasManySixfoldVertices n k) :
    Nonempty (MarkedTable n k) := by
  classical
  obtain ⟨D,S,s,T,outer,shape,cover,apart,per,p,six⟩ := h
  apply real_marked_table hn outer (fun i => shape i) cover apart per p
  intro j
  let I := {i : Fin n // p j ∈ (T i).extremePoints ℝ}
  have card : Fintype.card I = 6 := by simpa [I,Nat.card_eq_fintype_card] using six j
  let e : Fin 6 ≃ I := (Fintype.equivFinOfCardEq card).symm
  exact ⟨e.toEmbedding.trans (Function.Embedding.subtype _),fun a => (e a).property⟩

end TriLower
#print axioms TriLower.maxSixfold_bounds
#print axioms TriLower.real_marks_le_maxSixfold
#print axioms TriLower.HasManySixfoldVertices.table
