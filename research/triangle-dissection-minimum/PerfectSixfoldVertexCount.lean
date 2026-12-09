import FullEdgeIncidenceBound
import JunctionThreeCornerFans
import RealMarkedLatticeTable

open Fig8 Set OMA.S_oeis_a290653 TriLower.LatticeTable TriLower.DissectionEdges TriLower.JunctionValence
namespace TriLower

open JunctionRay

private theorem local_rays {D n : ℕ} {T : Fin n → Tile} {p : Point}
    (f : Fin 2 ↪ Fin 3 × Fin 3) (fans : ∀ i, FanAt T p (f i))
    (inward : ∀ z i,i≠(f z).1 → i≠(f z).2 → boardLevel D i < bary p i) :
    ∃ R : Fin 2 → FanRay T p, Function.Injective (fun i => (R i).labels) ∧ ∀ i,(R i).inward D := by
  classical
  choose u v up down hc hd using fun i => (fans i).2
  let R (i : Fin 2) : FanRay T p :=
    ⟨(f i).1,(f i).2,u i,v i,(fans i).1,up i,down i,hc i,hd i⟩
  exact ⟨R,f.injective,inward⟩

/-- Counting all internal rays, including rays at three-corner fans, bounds the
number of sixfold vertices in every nontrivial certified perfect dissection. -/
theorem sixfold_touching_pair_bound {n D k : ℕ} {T : Fin n → Tile}
    (C : CertifiedTable D T) (hn : 2≤n) (p : Fin k ↪ Point)
    (six : ∀ j, ∃ J : Fin 6 ↪ Fin n, ∀ u, atVertex (T (J u)) (p j).1 (p j).2) :
    3*k+5 ≤ (FullMatch.touchingPairs T).card := by
  classical
  apply touching_pair_bound_of_local_fans C hn p six
  · intro q hq
    obtain ⟨inside,atCorner,⟨t,side⟩⟩ := (mem_junctionPoints C q).mp hq
    obtain ⟨x,y,s⟩ := inside
    have count := (interior_junction_valence C _ _ x y s atCorner ⟨t,side⟩).1
    obtain ⟨f,fan⟩ := two_junction_rays C q t side count
    apply local_rays f fan
    intro z i _ _
    fin_cases i <;> simp [boardLevel,bary] <;> omega
  · intro q side atCorner
    have on : OnOpenSide (⟨0,0,D⟩ : Tile) q.1 q.2 := by
      simp [OnOpenSide,insideLattice,atVertex]
      unfold LatticeBoundary.OpenBoundary at side
      omega
    have pos : 0 < (Finset.univ.filter (fun i => atVertex (T i) q.1 q.2)).card := by
      obtain ⟨i,hi⟩ := atCorner
      exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    obtain ⟨h,_,high,f,fan⟩ := two_boundary_rays C q on pos
    apply local_rays f (fun i => (fan i).1)
    intro z i _ ih
    exact high i (fun e => ih (e.trans (fan z).2.symm))

theorem sixfold_full_edge_bound {n D k : ℕ} {T : Fin n → Tile}
    (C : CertifiedTable D T) (hn : 2≤n) (p : Fin k ↪ Point)
    (six : ∀ j, ∃ J : Fin 6 ↪ Fin n, ∀ u, atVertex (T (J u)) (p j).1 (p j).2) :
    6*k+12 ≤ n := by
  have low := sixfold_touching_pair_bound C hn p six
  have sub := Finset.card_le_card (FullMatch.touchingPairs_subset T)
  have cap := FullMatch.pairs_budget C hn
  omega

/-- Every nontrivial perfect Euclidean dissection into equilateral triangles with
arbitrary real side lengths satisfies 6k+12 ≤ n for any k distinct sixfold vertices. -/
theorem perfect_real_sixfold_vertex_count {n k : ℕ} (hn : 2≤n) {L : ℝ} {S : Set Plane}
    {s : Fin n → ℝ} {T : Fin n → Set Plane} (outer : IsEquilateralTriangle L S)
    (shape : ∀ i, IsEquilateralTriangle (s i) (T i)) (cover : (⋃ i,T i)=S)
    (apart : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i≠j → ∀ v : Plane, T j ≠ (fun x => x+v) '' T i) (p : Fin k ↪ Plane)
    (six : ∀ j, ∃ J : Fin 6 ↪ Fin n, ∀ u, p j ∈ (T (J u)).extremePoints ℝ) :
    6*k+12 ≤ n := by
  obtain ⟨B⟩ := real_marked_table hn outer shape cover apart per p six
  exact sixfold_full_edge_bound B.valid hn B.points B.six

theorem HasManySixfoldVertices.full_edge_bound {n k : ℕ} (hn : 2≤n)
    (h : HasManySixfoldVertices n k) : 6*k+12 ≤ n := by
  classical
  obtain ⟨D,S,s,T,outer,shape,cover,apart,per,p,six⟩ := h
  apply perfect_real_sixfold_vertex_count hn outer shape cover apart per p
  intro j
  let I := {i : Fin n // p j ∈ (T i).extremePoints ℝ}
  have card : Fintype.card I = 6 := by simpa [I,Nat.card_eq_fintype_card] using six j
  let e : Fin 6 ≃ I := (Fintype.equivFinOfCardEq card).symm
  exact ⟨e.toEmbedding.trans (Function.Embedding.subtype _),fun u => (e u).property⟩

end TriLower
