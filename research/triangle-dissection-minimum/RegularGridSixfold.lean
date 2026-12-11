import RegularTriangularGrid
import GridPointCount

/-! Every interior lattice point of the uniform triangular grid is a sixfold vertex. -/

open Fig8 OMA.S_oeis_a290653 TriLower.LatticeTable TriLower.DissectionEdges
namespace TriLower.RegularGrid

abbrev GridPoint (m : ℕ) := {q : Fin m × Fin m // 0 < q.1.val ∧ 0 < q.2.val ∧ q.1.val+q.2.val < m}

noncomputable def point {m : ℕ} : GridPoint m ↪ Plane where
  toFun q := Pt q.val.1.val q.val.2.val
  inj' := by
    intro i j same
    apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
    · exact_mod_cast (show (i.val.1.val:ℝ)=(j.val.1.val:ℝ) by simpa using congrArg U same)
    · exact_mod_cast (show (i.val.2.val:ℝ)=(j.val.2.val:ℝ) by simpa using congrArg V same)

/-- The three upright and three inverted tiles at an interior grid point are distinct. -/
theorem six {m : ℕ} (q : GridPoint m) : ∃ J : Fin 6 ↪ Index m,
    ∀ i, point q ∈ (tileRegion (tile (J i))).extremePoints ℝ := by
  let a := q.val.1.val
  let b := q.val.2.val
  have ha : 0<a := q.property.1
  have hb : 0<b := q.property.2.1
  have hab : a+b < m := q.property.2.2
  let J : Fin 6 → Index m := ![upIndex m a b hab,upIndex m (a-1) b (by omega),
    upIndex m a (b-1) (by omega),downIndex m a b ha hb (by omega),
    downIndex m (a+1) b (by omega) hb (by omega),downIndex m a (b+1) ha (by omega) (by omega)]
  have unique : Function.Injective J := by
    intro i j same
    have x := congrArg (fun w : Index m => w.1.val) same
    have y := congrArg (fun w : Index m => w.2.val) same
    fin_cases i <;> fin_cases j <;> first | rfl | (simp [J,upIndex,downIndex] at x y; omega)
  have hits : ∀ i, atVertex (tile (J i)) a b := by
    intro i
    fin_cases i <;> simp [J,atVertex,Nat.cast_sub (show 1≤a by omega),Nat.cast_sub (show 1≤b by omega)]
  have nz (i : Index m) : (tile i).d≠0 := by unfold tile; split <;> norm_num
  refine ⟨⟨J,unique⟩,?_⟩
  intro j
  change Pt (a:ℝ) (b:ℝ) ∈ (reg (tile (J j)).a (tile (J j)).b (tile (J j)).d).extremePoints ℝ
  simpa only [Int.cast_natCast] using vertex_extreme _ (nz (J j)) a b (hits j)

/-- A side-m equilateral triangle has a dissection into m² unit equilateral triangles
with (m−1)(m−2)/2 distinct points incident to six distinct tile vertices. -/
theorem square_grid_sixfold {m : ℕ} (hm : 0 < m) :
    ∃ T : Fin (m^2) → Set Plane, IsEquilateralTriangle (m:ℝ) (reg 0 0 m) ∧
      (∀ i, IsEquilateralTriangle 1 (T i)) ∧ (⋃ i,T i)=reg 0 0 m ∧
      (∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j))) ∧
      ∃ p : Fin ((m-1)*(m-2)/2) ↪ Plane, ∀ j, ∃ J : Fin 6 ↪ Fin (m^2),
        ∀ u, p j ∈ (T (J u)).extremePoints ℝ := by
  classical
  let e : Index m ≃ Fin (m^2) := Fintype.equivFinOfCardEq (by simp [Index,pow_two])
  let d : GridPoint m ≃ Fin ((m-1)*(m-2)/2) := Fintype.equivFinOfCardEq (gridPoint_count m)
  obtain ⟨outer,shape,cov,dis⟩ := physical hm
  refine ⟨fun j => tileRegion (tile (e.symm j)),outer,fun j => shape _,?_,
    fun i j ne => dis _ _ (e.symm.injective.ne ne),d.symm.toEmbedding.trans point,?_⟩
  · rw [←cov]
    ext z
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨i,hi⟩ => ⟨e.symm i,hi⟩,fun ⟨j,hj⟩ => ⟨e j,by simpa using hj⟩⟩
  · intro j
    obtain ⟨J,meet⟩ := six (d.symm j)
    exact ⟨J.trans e.toEmbedding,fun u => by simpa using meet u⟩

/-- Nine unit triangles and one marked sixfold point attain 2k+7=n. -/
theorem nine_tile_equality :
    ∃ T : Fin 9 → Set Plane, IsEquilateralTriangle 3 (reg 0 0 3) ∧
      (∀ i, IsEquilateralTriangle 1 (T i)) ∧ (⋃ i,T i)=reg 0 0 3 ∧
      (∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j))) ∧
      ∃ p : Fin 1 ↪ Plane, ∀ j, ∃ J : Fin 6 ↪ Fin 9, ∀ u, p j ∈ (T (J u)).extremePoints ℝ :=
  square_grid_sixfold (m:=3) (by decide)

/-- Four unit triangles with the empty marked set attain 2k+4=n. -/
theorem four_tile_equality :
    ∃ T : Fin 4 → Set Plane, IsEquilateralTriangle 2 (reg 0 0 2) ∧
      (∀ i, IsEquilateralTriangle 1 (T i)) ∧ (⋃ i,T i)=reg 0 0 2 ∧
      (∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j))) ∧
      ∃ p : Fin 0 ↪ Plane, ∀ j, ∃ J : Fin 6 ↪ Fin 4, ∀ u, p j ∈ (T (J u)).extremePoints ℝ :=
  square_grid_sixfold (m:=2) (by decide)

end TriLower.RegularGrid
