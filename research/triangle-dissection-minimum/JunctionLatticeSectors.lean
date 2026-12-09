import JunctionRayFibres
import PhysicalLatticeTable

open Fig8 TriLower.LatticeTable TriLower.DissectionEdges
namespace TriLower.JunctionRay

theorem at_corner_iff (q : Tile) (p : Point) :
    atVertex q p.1 p.2 ↔ ∃ i, corner q i=p := by
  constructor
  · rintro (h|h|h)
    · exact ⟨0,Prod.ext h.1.symm h.2.symm⟩
    · exact ⟨1,Prod.ext h.1.symm h.2.symm⟩
    · exact ⟨2,Prod.ext h.1.symm h.2.symm⟩
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp [corner,atVertex]

theorem corner_injective {q : Tile} (non : q.d≠0) : Function.Injective (corner q) := by
  intro i j h
  by_contra ne
  have eq := congrArg (fun p => bary p i) h
  simp only [corner_height,if_true,if_neg ne,add_zero] at eq
  omega

private theorem no_same_sector {u v : Tile} {r : Fin 3} (non : u.d≠0) (nz : v.d≠0)
    (same : (0<u.d) ↔ (0<v.d)) (pos : corner u r=corner v r) (sep : Separated u v) : False := by
  fin_cases r <;> simp [corner] at pos <;> dsimp [Separated] at sep <;> omega

theorem all_lattice_sectors {n D : ℕ} {T : Fin n → Tile} (C : CertifiedTable D T)
    {p : Point} (J : Fin 6 ↪ Fin n) (corners : ∀ a, atVertex (T (J a)) p.1 p.2) :
    ∀ (z : Bool) (r : Fin 3), ∃ i, decide (0 < (T i).d)=z ∧ corner (T i) r=p := by
  classical
  choose label loc using fun i => (at_corner_iff _ _).mp (corners i)
  let f (a : Fin 6) : Bool × Fin 3 := (decide (0<(T (J a)).d),label a)
  have inj : Function.Injective f := by
    intro a b eq
    by_contra ne
    have s : (0<(T (J a)).d) ↔ (0<(T (J b)).d) := by simpa [f] using congrArg Prod.fst eq
    have r : label a=label b := congrArg Prod.snd eq
    exact no_same_sector (C.nonzero _) (C.nonzero _) s
      ((loc a).trans (r ▸ loc b).symm) (C.separated _ _ (J.injective.ne ne))
  have onto := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by simp⟩).surjective
  intro z r
  obtain ⟨a,eq⟩ := onto (z,r)
  have r' : label a=r := congrArg Prod.snd eq
  exact ⟨J a,congrArg Prod.fst eq,r' ▸ loc a⟩

theorem three_lattice_mismatches {n D : ℕ} {T : Fin n → Tile} (C : CertifiedTable D T)
    {p : Point} (J : Fin 6 ↪ Fin n) (corners : ∀ a, atVertex (T (J a)) p.1 p.2)
    (r : Fin 3) : ∃ u v s, r≠s ∧ 0<(T u).d ∧ (T v).d<0 ∧
      (T u).d≠ -(T v).d ∧ corner (T u) r=p ∧ corner (T v) s=p := by
  classical
  choose pick signpt pt using all_lattice_sectors C J corners
  obtain ⟨a,b,ar,br,ab⟩ : ∃ a b : Fin 3, r≠a ∧ r≠b ∧ a≠b := by revert r; decide
  let u := pick true r
  have up : 0 < (T u).d := by simpa [u] using signpt true r
  have down (s : Fin 3) : (T (pick false s)).d<0 := by
    have h := signpt false s
    simp at h
    exact lt_of_le_of_ne h (C.nonzero _)
  have neq : (T (pick false a)).d ≠ (T (pick false b)).d := by
    apply C.unique
    intro eq
    have h : corner (T (pick false b)) a=p := eq ▸ pt false a
    exact ab (corner_injective (C.nonzero _) (h.trans (pt false b).symm))
  by_cases e : (T u).d= -(T (pick false a)).d
  · exact ⟨u,pick false b,b,br,up,down b,by omega,pt true r,pt false b⟩
  · exact ⟨u,pick false a,a,ar,up,down a,e,pt true r,pt false a⟩

end TriLower.JunctionRay
#print axioms TriLower.JunctionRay.three_lattice_mismatches
