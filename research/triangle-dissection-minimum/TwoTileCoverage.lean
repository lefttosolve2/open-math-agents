import TwoTileBoard

open Fig8 OMA.S_oeis_a290653 TriLower.LatticeTable
namespace TriLower.TwoTile

theorem Admissible.perfect {n : ℕ} (h : Admissible n) : HasPerfectDissection n := by
  obtain ⟨D,t,u,rest,len,b⟩ := h
  let L := rows D t u rest
  have dim : L.length = n := by simpa [L,rows] using len
  rw [←dim]
  have hd : 0 < D := by
    have small := b.gap _ (List.mem_cons_self (a:=rootTile t) (l:=apexTile D u :: rest))
    omega
  apply LatticeTable.hasPerfectDissection hd L.get
  · exact fun i => b.nonzero _ (List.get_mem L i)
  · intro i j ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact (b.apart.rel_get_of_lt lt).1
    · exact (b.apart.rel_get_of_lt gt).1.symm
  · exact fun i => b.bounded _ (List.get_mem L i)
  · intro i j ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact (b.apart.rel_get_of_lt lt).2
    · have s := (b.apart.rel_get_of_lt gt).2
      unfold Separated at s ⊢
      tauto
  · intro x y hx hy top
    obtain ⟨z,hz,insideZ⟩ := b.cover x y hx hy top
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hz
    exact ⟨i,hi ▸ insideZ⟩

private theorem inside_flip (D : ℕ) (q : Tile) (x y : ℝ) :
    inside ⟨q.a,(D:ℤ)-q.a-q.b-q.d,q.d⟩ x y ↔ inside q x (D-x-y) := by
  by_cases d : 0 ≤ q.d <;> simp only [inside, d, if_true, if_false, Int.cast_sub, Int.cast_natCast] <;>
    constructor <;> rintro ⟨hx,hy,ht⟩ <;> exact ⟨hx,by linarith,by linarith⟩

/-- In reflected coordinates the three added regions cover y≥D−t, x≥D,
and the small intervening region above x+y=D. The rest lies on the old board. -/
theorem step_cover {D t u : ℕ} {rest : List Tile} (b : Board D t u rest) :
    ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x+y ≤ (2*D-t:ℕ) →
      ∃ z ∈ rows (2*D-t) u D
        (⟨D,0,(D:ℤ)-t⟩ :: ⟨D,(D:ℤ)-t,(t:ℤ)-D⟩ ::
          rest.map (fun q => ⟨q.a,(D:ℤ)-q.a-q.b-q.d,q.d⟩)), inside z x y := by
  have bound := b.gap (rootTile t) (by simp [rows])
  have lt : t < D := by omega
  have le : t ≤ 2*D := by omega
  have leR : (t:ℝ) < D := by exact_mod_cast lt
  have leZ : (t:ℤ) < D := by exact_mod_cast lt
  intro x y hx hy top
  rw [Nat.cast_sub le] at top
  push_cast at top
  by_cases cap : (D:ℝ)-t ≤ y
  · refine ⟨apexTile (2*D-t) D,by simp [rows],?_⟩
    simp only [apexTile,inside,Int.natCast_nonneg,if_true,Int.cast_sub,Int.cast_natCast,
      Nat.cast_sub le,Nat.cast_mul,Nat.cast_ofNat,Int.cast_zero,Int.cast_mul,Int.cast_ofNat]
    exact ⟨hx,by linarith,by linarith⟩
  by_cases far : (D:ℝ) ≤ x
  · refine ⟨⟨D,0,(D:ℤ)-t⟩,by simp [rows],?_⟩
    simp [inside,leZ.le]
    exact ⟨far,hy,by linarith⟩
  by_cases diagonal : (D:ℝ) ≤ x+y
  · refine ⟨⟨D,(D:ℤ)-t,(t:ℤ)-D⟩,by simp [rows],?_⟩
    simp [inside,not_le.mpr leZ]
    exact ⟨by linarith,by linarith,by linarith⟩
  obtain ⟨z,hz,old⟩ := b.cover x (D-x-y) hx (by linarith) (by linarith)
  rcases List.mem_cons.mp hz with root | keep
  · subst z
    have old' := old
    simp [rootTile,inside] at old'
    linarith [old'.2.2]
  · rcases List.mem_cons.mp keep with apex | tail
    · subst z
      refine ⟨rootTile u,by simp [rows],?_⟩
      have fr := (inside_flip D (apexTile D u) x y).mpr old
      simpa [apexTile,rootTile] using fr
    · refine ⟨_,?_,(inside_flip D z x y).mpr old⟩
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨z,tail,rfl⟩))))

end TriLower.TwoTile
