import MarkedDissection

open Fig8 TriLower.LatticeTable TriLower.DissectionEdges
namespace TriLower.TwoTile

/-- All selected vertices have six incident witnesses among the tiles retained by an enlargement. -/
def MarkedRest (k : ℕ) (rest : List Tile) : Prop :=
  ∃ p : Fin k ↪ ℤ × ℤ, (∀ j, 0≤(p j).1) ∧ ∀ j, ∃ f : Fin 6 → Tile,
    (∀ i, f i ∈ rest) ∧ Function.Injective (fun i => (f i).d) ∧
    ∀ i, atVertex (f i) (p j).1 (p j).2

def MarkedBoard (n k : ℕ) : Prop :=
  ∃ D t u : ℕ, ∃ rest : List Tile, rest.length+2=n ∧ Board D t u rest ∧ MarkedRest k rest

/-- Reflecting the retained witnesses preserves both the distinct marks and their six incidences. -/
theorem MarkedRest.step {k D t : ℕ} {rest : List Tile} (h : MarkedRest k rest) :
    MarkedRest k (rightTile D t :: downTile D t :: rest.map (reflect D)) := by
  obtain ⟨p,pos,marked⟩ := h
  let P (j : Fin k) : ℤ × ℤ := ((p j).1,(D:ℤ)-(p j).1-(p j).2)
  have inj : Function.Injective P := by
    intro a b eq
    have x : (p a).1=(p b).1  := (show (P a).1=(P b).1 from congrArg Prod.fst eq)
    have y : (D:ℤ)-(p a).1-(p a).2=(D:ℤ)-(p b).1-(p b).2 := congrArg Prod.snd eq
    exact p.injective (Prod.ext x (by omega))
  refine ⟨⟨P,inj⟩,pos,?_⟩
  intro j
  obtain ⟨f,mem,fi,corners⟩ := marked j
  refine ⟨fun i => reflect D (f i),?_,fi,fun i => atVertex_reflect D (corners i)⟩
  intro i
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f i,mem i,rfl⟩))

theorem MarkedBoard.add_two {n k : ℕ} (h : MarkedBoard n k) : MarkedBoard (n+2) k := by
  obtain ⟨D,t,u,rest,len,b,marks⟩ := h
  exact ⟨2*D-t,u,D,_,by simp [←len],b.step,marks.step⟩

theorem MarkedBoard.add_even {n k : ℕ} (h : MarkedBoard n k) (z : ℕ) : MarkedBoard (n+2*z) k := by
  induction z with
  | zero => simpa using h
  | succ z ih => simpa [Nat.mul_succ,Nat.add_assoc] using ih.add_two

theorem MarkedBoard.toMarkedTable {n k : ℕ} (h : MarkedBoard n k) : Nonempty (MarkedTable n k) := by
  classical
  obtain ⟨D,t,u,rest,len,b,p,pos,marks⟩ := h
  let L := rows D t u rest
  have dim : L.length=n := by simpa [L,rows] using len
  rw [←dim]
  have hd : 0<D := by have gap := b.gap (rootTile t) (by simp [rows]); omega
  refine ⟨⟨D,hd,L.get,b.certified,?_,p,pos,?_⟩⟩
  · intro i
    have gap := b.gap (L.get i) (List.get_mem L i)
    omega
  · intro j
    obtain ⟨f,member,inj,pt⟩ := marks j
    have mem (i) : f i ∈ L := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (member i))
    choose J eq using fun i => (List.mem_iff_get (l:=L)).mp (mem i)
    have distinct : Function.Injective J := by
      intro i z same
      apply inj
      exact congrArg Tile.d ((eq i).symm.trans ((congrArg L.get same).trans (eq z)))
    exact ⟨⟨J,distinct⟩,fun i => (eq i).symm ▸ pt i⟩

end TriLower.TwoTile
