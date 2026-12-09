import TwoTileCoverage
import TwoTileArithmetic

open Fig8 TriLower.LatticeTable
namespace TriLower.TwoTile

/-- Reflect the retained tiles about the old apex. Add upright tiles of sides D
and D−t and one downward tile of side D−t. The strict gap keeps all three
signed widths distinct from the retained ones at every iteration. -/
theorem Board.step {D t u : ℕ} {rest : List Tile} (b : Board D t u rest) :
    Board (2*D-t) u D (rightTile D t :: downTile D t :: rest.map (reflect D)) := by
  let H := 2*D-t
  let R := [apexTile H D,rightTile D t,downTile D t]
  let old := apexTile D u :: rest
  let K := old.map (reflect D)
  let work := rows H u D (rightTile D t :: downTile D t :: rest.map (reflect D))
  have perm : (K ++ R).Perm work := by
    simp only [work,K,rows,old,List.map_cons,reflect_apexTile,List.cons_append]
    exact List.perm_append_comm.cons _
  have ht := b.root_pos
  have small := b.gap (apexTile D u) (by simp [rows])
  simp [apexTile] at small
  have ltd : t<D := by omega
  have ltu : u+t < D := by omega
  have oldmem (z) (hz : z ∈ old) : z ∈ rows D t u rest := List.mem_cons_of_mem _ hz
  have rr : ∀ r ∈ R, r.d ≠ 0 ∧ r.d.natAbs ≤ D ∧ Bounded H r := by
    obtain ⟨A,B,C⟩ := step_new_bounds ltd.le
    intro r hr
    simp only [R,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact ⟨by simp [apexTile]; omega,by simp [apexTile],A⟩
    · refine ⟨by dsimp [rightTile]; omega,?_,B⟩
      change ((D:ℤ)-t).natAbs ≤ D
      omega
    · refine ⟨by dsimp [downTile]; omega,?_,C⟩
      change ((t:ℤ)-D).natAbs ≤ D
      omega
  have kk : ∀ k ∈ K, k.d ≠ 0 ∧ k.d.natAbs ≤ D ∧ Bounded H k := by
    intro k hk
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hk
    have m := oldmem z hz
    have bound := b.gap z m
    exact ⟨b.nonzero z m,by change z.d.natAbs ≤ D; omega,reflect_step_bounds ltd.le (b.bounded z m)⟩
  have all (w) (hw : w ∈ work) := (List.mem_append.mp (perm.mem_iff.mpr hw)).elim (kk w) (rr w)
  refine ⟨b.apex_pos,by omega,?_,?_,?_,?_,step_cover b⟩
  · intro w hw
    have v := (all w hw).2.1
    omega
  · exact fun w hw => (all w hw).1
  · exact fun w hw => (all w hw).2.2
  · have AP := List.pairwise_cons.mp b.apart
    have relK : K.Pairwise (fun x y => x.d≠y.d ∧ Separated x y) := pairwise_reflect AP.2
    obtain ⟨A,B,C⟩ := step_new_apart ltd.le
    have relR : R.Pairwise (fun x y => x.d≠y.d ∧ Separated x y) := by
      refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (by simp))
      · intro z hz
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
        rcases hz with rfl | rfl
        · exact ⟨by dsimp [apexTile,rightTile]; omega,A⟩
        · exact ⟨by dsimp [apexTile,downTile]; omega,B⟩
      · intro z hz
        obtain rfl := List.mem_singleton.mp hz
        exact ⟨by dsimp [rightTile,downTile]; omega,C⟩
    have both : (K++R).Pairwise (fun x y => x.d≠y.d ∧ Separated x y) := by
      apply List.pairwise_append.mpr
      refine ⟨relK,relR,?_⟩
      intro k hk r hr
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hk
      have m := oldmem z hz
      have s := b.gap z m
      have bounds := b.bounded z m
      have trap := root_trapezoid bounds (b.nonzero z m) (AP.1 z hz).2
      obtain ⟨a,e,f⟩ := reflect_step_apart ltd.le bounds trap
      simp only [R,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl
      · exact ⟨by dsimp [reflect,apexTile]; omega,a⟩
      · exact ⟨by dsimp [reflect,rightTile]; omega,e⟩
      · exact ⟨by dsimp [reflect,downTile]; omega,f⟩
    exact (perm.pairwise_iff (by intro x y q; exact ⟨q.1.symm,separated_symm q.2⟩)).mp both

theorem Admissible.add_two {n : ℕ} (h : Admissible n) : Admissible (n+2) := by
  obtain ⟨D,t,u,ts,len,b⟩ := h
  exact ⟨2*D-t,u,D,rightTile D t :: downTile D t :: ts.map (reflect D),by simp [← len],b.step⟩

end TriLower.TwoTile
#print axioms TriLower.TwoTile.Admissible.add_two
