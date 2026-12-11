import SizedSlotRefinement
import ShortSixfoldBoards

open Fig8 TriLower.LatticeTable TriLower.DissectionEdges
namespace TriLower

private theorem marked_abscissa_le {n k : ℕ} (B : MarkedTable n k) (i : Fin k) :
    (B.points i).1 ≤ B.scale := by
  obtain ⟨J,hit⟩ := B.six i
  let q := B.tiles (J 0)
  have h : Bounded B.scale q := B.valid.bounded _
  have v : atVertex q (B.points i).1 (B.points i).2 := hit 0
  have l := min_le_left (0:ℤ) q.d
  have m := le_max_right (0:ℤ) q.d
  have t := le_max_left (0:ℤ) q.d
  unfold Bounded at h
  rcases v with v|v|v <;> omega

private def retainedSix : Fin 6 ↪ Fin 29 := ⟨![5,6,10,14,23,24],by decide⟩

private theorem retained_incident (j : Fin 6) :
    atVertex (ShortCross.table30 ((19 : Fin 30).succAbove (retainedSix j))) 84 108 := by
  revert j
  decide +kernel

/-- Fill the smallest upright tile of the 30-tile board. Its horizontal span is
[77,79] while the sixfold vertex has first coordinate 84. -/
theorem MarkedTable.add_twenty_nine {n k : ℕ} (B : MarkedTable n k) :
    Nonempty (MarkedTable (29+n) (k+1)) := by
  let V := B.scale
  let O := ShortCross.table30
  let s : Fin 30 := 19
  let U (i : Fin n) := tileScale 2 (B.tiles i)
  let T := unitPatch V O s U
  have pos : 0 < (V:ℤ) := by exact_mod_cast B.pos
  have coords : (O s).a=77 ∧ (O s).b=103 ∧ (O s).d=(2:ℕ) := by decide
  obtain ⟨sa,sb,sd⟩ := coords
  let p : ℤ × ℤ := ((V:ℤ)*84,(V:ℤ)*108)
  let f (j : Fin k) : ℤ × ℤ := ((V:ℤ)*77+2*(B.points j).1,(V:ℤ)*103+2*(B.points j).2)
  have dis : p ∉ Set.range f := by
    rintro ⟨j,e⟩
    have x := congrArg Prod.fst e
    change (V:ℤ)*77+2*(B.points j).1=(V:ℤ)*84 at x
    have bound : (B.points j).1 ≤ V := marked_abscissa_le B j
    omega
  have fi : Function.Injective f := by
    intro i j e
    apply B.points.injective
    apply Prod.ext
    · have h := congrArg Prod.fst e
      change (V:ℤ)*77+2*(B.points i).1=(V:ℤ)*77+2*(B.points j).1 at h
      omega
    · have h := congrArg Prod.snd e
      change (V:ℤ)*103+2*(B.points i).2=(V:ℤ)*103+2*(B.points j).2 at h
      omega
  let P : Fin (k+1) ↪ ℤ × ℤ := ⟨Fin.cons p f,Fin.cons_injective_iff.mpr ⟨dis,fi⟩⟩
  have small (j : Fin n) : (U j).d.natAbs < V*2 := by
    have h := B.small j
    simpa [U,tileScale,Int.natAbs_mul,Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left h (by decide : 0<2)
  have cert : CertifiedTable (432*V) T :=
    CertifiedTable.sizedPatch ShortCross.certificate30 (B.valid.scaled (by decide : 0<2)) sd B.pos
      (by decide +kernel) small
  refine ⟨⟨432*V,Nat.mul_pos (by decide) B.pos,T,cert,?_,P,?_,?_⟩⟩
  · rw [Fin.forall_fin_add]
    constructor
    · intro i
      have sizes : ∀ j, (O j).d.natAbs<432 := by decide +kernel
      simpa [T,tileScale,Int.natAbs_mul,Nat.mul_comm] using
        Nat.mul_lt_mul_of_pos_right (sizes (s.succAbove i)) B.pos
    · intro j
      change (unitPatch V O s U (Fin.natAdd 29 j)).d.natAbs < 432*V
      rw [unitPatch_inner]
      have h := small j
      change (U j).d.natAbs < 432*V
      omega
  · intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · change 0 ≤ (V:ℤ)*84
      positivity
    · change 0 ≤ (V:ℤ)*77+2*(B.points i).1
      linarith [B.nonnegative i]
  · intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · refine ⟨retainedSix.trans (Fin.castAddEmb n),?_⟩
      intro h
      change atVertex (unitPatch V O s U (Fin.castAdd n (retainedSix h))) ((V:ℤ)*84) ((V:ℤ)*108)
      rw [unitPatch_outer]
      exact atVertex_scale V (retained_incident h)
    · obtain ⟨J,hit⟩ := B.six i
      refine ⟨J.trans (Fin.natAddEmb 29),?_⟩
      intro h
      change atVertex (unitPatch V O s U (Fin.natAdd 29 (J h)))
        ((V:ℤ)*77+2*(B.points i).1) ((V:ℤ)*103+2*(B.points i).2)
      rw [unitPatch_inner,sa,sb]
      exact atVertex_shift _ _ (atVertex_scale 2 (hit h))

/-- For n ≥ 15, some perfect integral dissection has at least floor((n−1)/29)
distinct sixfold vertices. -/
theorem many_sixfold_vertices_from_thirty {n k : ℕ} (hn : 15 ≤ n) (room : 29*k+1 ≤ n) :
    HasManySixfoldVertices n k := by
  have iter {a : ℕ} (b : Nonempty (MarkedTable a 1)) (j : ℕ) :
      Nonempty (MarkedTable (a+29*j) (j+1)) := by
    induction j with
    | zero => simpa using b
    | succ j ih =>
      obtain ⟨prev⟩ := ih
      exact (show 29+(a+29*j)=a+29*(j+1) by omega) ▸ prev.add_twenty_nine
  cases k with
  | zero =>
    obtain ⟨b⟩ := empty_marked_table hn
    exact b.geometric
  | succ k =>
    have large : 30 ≤ n-29*k := by omega
    obtain ⟨b⟩ := iter (TwoTile.sixfold_board_of_ge_thirty large).one_marked k
    exact (show n-29*k+29*k=n by omega) ▸ b.geometric

theorem many_sixfold_vertices_at_order {n : ℕ} (hn : 15 ≤ n) :
    HasManySixfoldVertices n ((n-1)/29) := many_sixfold_vertices_from_thirty hn (by omega)

end TriLower
#print axioms TriLower.many_sixfold_vertices_at_order
