import MarkedDissection
import FigureNineConstruction

open Fig8 TriLower.LatticeTable TriLower.DissectionEdges TriLower.TwoTile
namespace TriLower

private theorem from_certificate {D n : ℕ} {T : Fin n → Tile}
    (pos : 0<D) (C : CertifiedTable D T) (w : ∀ i, 3*(T i).d.natAbs<2*D) :
    ∃ B : MarkedTable n 0, ∀ i, 3*(B.tiles i).d.natAbs < 2*B.scale := by
  exact ⟨⟨D,pos,T,C,fun i => by have h := w i; omega,
    ⟨Fin.elim0,fun a => Fin.elim0 a⟩,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,w⟩

private theorem narrow_step {D t u : ℕ} {rest : List Tile} (B : Board D t u rest) :
    ∀ z ∈ rows (2*D-t) u D (rightTile D t :: downTile D t :: rest.map (TwoTile.reflect D)),
      3*z.d.natAbs < 2*(2*D-t) := by
  have root := B.gap (rootTile t) (by simp [rows])
  have apex := B.gap (apexTile D u) (by simp [rows])
  simp only [rootTile,apexTile,Int.natAbs_natCast] at root apex
  intro z hz
  simp only [rows,List.mem_cons,List.mem_map] at hz
  rcases hz with rfl|rfl|rfl|rfl|⟨q,hq,rfl⟩
  · simp [rootTile]; omega
  · simp [apexTile]; omega
  · dsimp [rightTile]; omega
  · dsimp [downTile]; omega
  · have prev := B.gap q (by simp [rows,hq])
    change 3*q.d.natAbs < 2*(2*D-t)
    omega

/-- At every admissible nontrivial order a lattice dissection exists in which
all tile side lengths are strictly less than two thirds of the outer side. -/
theorem narrow_base_table {n : ℕ} (hn : 15≤n) :
    ∃ B : MarkedTable n 0, ∀ i, 3*(B.tiles i).d.natAbs < 2*B.scale := by
  by_cases h : n=15
  · subst n
    apply from_certificate (D:=39) (T:=Fig8.catalogue) (by decide) _ (by decide +kernel)
    exact ⟨by decide,by decide +kernel,by decide,by decide +kernel,Fig8.cover⟩
  by_cases h' : n=16
  · subst n
    apply from_certificate (D:=48) (T:=Fig9.first_catalogue) (by decide) _ (by decide +kernel)
    refine ⟨by decide,by decide +kernel,by decide,by decide +kernel,?_⟩
    intro x y hx hy hs
    have outer : Pt x y ∈ reg 0 0 48 := by simpa [reg] using And.intro hx (And.intro hy hs)
    rw [←Fig9.first_perfect_table.cover] at outer
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp outer
    exact ⟨i,by simpa [Fig9.region,reg,inside] using hi⟩
  have ad (m : ℕ) : Admissible (15+m) := by
    induction m using Nat.twoStepInduction with
    | zero => exact fifteen_admissible
    | one => exact sixteen_admissible
    | more m ih _ => exact ih.add_two
  obtain ⟨D,t,u,rest,len,B⟩ := ad (n-17)
  let S := rows (2*D-t) u D (rightTile D t :: downTile D t :: rest.map (TwoTile.reflect D))
  have count : S.length=n := by simp [S,rows]; omega
  rw [←count]
  have root := B.gap (rootTile t) (by simp [rows])
  simp only [rootTile,Int.natAbs_natCast] at root
  exact from_certificate (by omega : 0<2*D-t) B.step.certified
    (fun i => narrow_step B (S.get i) (List.get_mem S i))

end TriLower
#print axioms TriLower.narrow_base_table
