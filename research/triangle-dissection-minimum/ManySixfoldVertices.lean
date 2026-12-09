import MarkedDissection
import OneMarkedDissection
import MarkedSixfoldSeed
import UnitSlotRefinement

open Fig8 TriLower.LatticeTable TriLower.DissectionEdges TriLower.MarkedSeed

namespace TriLower

/-- Insert the entire marked dissection into the upright unit hole of the fixed
33-tile table. The original sixfold point has first coordinate 40V. Every point
in the inserted table has first coordinate at least 56V. -/
theorem MarkedTable.add_cross {n k : ℕ} (B : MarkedTable n k) :
    Nonempty (MarkedTable (32+n) (k+1)) := by
  let V := B.scale
  let O := NS.table33
  let s : Fin 33 := 31
  let T := unitPatch V O s B.tiles
  have pos : 0 < (V:ℤ) := by exact_mod_cast B.pos
  obtain ⟨sa,sb,sd⟩ := slot_coordinates
  let p : ℤ × ℤ := ((V:ℤ)*40,(V:ℤ)*60)
  let f (j : Fin k) : ℤ × ℤ := ((V:ℤ)*56+(B.points j).1,(V:ℤ)*51+(B.points j).2)
  have dis : p ∉ Set.range f := by
    rintro ⟨j,e⟩
    have x := congrArg Prod.fst e
    change (V:ℤ)*56+(B.points j).1 = (V:ℤ)*40 at x
    linarith [B.nonnegative j]
  have fi : Function.Injective f := by
    intro i j e
    apply B.points.injective
    exact Prod.ext (add_left_cancel (congrArg Prod.fst e)) (add_left_cancel (congrArg Prod.snd e))
  let P : Fin (k+1) ↪ ℤ × ℤ := ⟨Fin.cons p f,Fin.cons_injective_iff.mpr ⟨dis,fi⟩⟩
  have cert : CertifiedTable (195*V) T :=
    CertifiedTable.unitPatch NS.certificate33 B.valid sd B.pos B.small
  refine ⟨⟨195*V,Nat.mul_pos (by decide) B.pos,T,cert,?_,P,?_,?_⟩⟩
  · exact unitPatch_width_lt B.pos (by decide : 1 ≤ 195)
      (fun i => all_widths_lt (s.succAbove i)) B.small
  · intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · change 0 ≤ (V:ℤ)*40
      positivity
    · change 0 ≤ (V:ℤ)*56+(B.points i).1
      linarith [B.nonnegative i]
  · intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · refine ⟨seedSix.trans (Fin.castAddEmb n),?_⟩
      intro h
      change atVertex (unitPatch V O s B.tiles (Fin.castAdd n (seedSix h))) ((V:ℤ)*40) ((V:ℤ)*60)
      rw [unitPatch_outer]
      exact atVertex_scale V (seedSix_vertex h)
    · obtain ⟨J,hit⟩ := B.six i
      refine ⟨J.trans (Fin.natAddEmb 32),?_⟩
      intro h
      change atVertex (unitPatch V O s B.tiles (Fin.natAdd 32 (J h)))
        ((V:ℤ)*56+(B.points i).1) ((V:ℤ)*51+(B.points i).2)
      rw [unitPatch_inner]
      change atVertex (tileShift ((V:ℤ)*(NS.table33 (31:Fin 33)).a)
        ((V:ℤ)*(NS.table33 (31:Fin 33)).b) (B.tiles (J h))) _ _
      rw [sa,sb]
      exact atVertex_shift _ _ (hit h)

/-- Every attainable nontrivial order with at least 32k+1 tiles can carry k
distinct sixfold vertices in one dissection. -/
theorem many_sixfold_vertices {n k : ℕ} (hn : 15 ≤ n) (room : 32*k+1 ≤ n) :
    HasManySixfoldVertices n k := by
  have iter {a : ℕ} (b : Nonempty (MarkedTable a 1)) (j : ℕ) :
      Nonempty (MarkedTable (a+32*j) (j+1)) := by
    induction j with
    | zero => simpa using b
    | succ j ih =>
      obtain ⟨prev⟩ := ih
      have e : 32+(a+32*j) = a+32*(j+1) := by omega
      exact e ▸ prev.add_cross
  cases k with
  | zero =>
    obtain ⟨b⟩ := empty_marked_table hn
    exact b.geometric
  | succ k =>
    have large : 33 ≤ n-32*k := by omega
    obtain ⟨b⟩ := iter (one_marked_table large) k
    exact (show n-32*k+32*k=n by omega) ▸ b.geometric

/-- A linear lower bound for the maximum number of distinct sixfold vertices
attainable at a fixed tile count. -/
theorem many_sixfold_vertices_at_every_order {n : ℕ} (hn : 15 ≤ n) :
    HasManySixfoldVertices n ((n-1)/32) :=
  many_sixfold_vertices hn (by omega)

end TriLower
#print axioms TriLower.many_sixfold_vertices
#print axioms TriLower.many_sixfold_vertices_at_every_order
