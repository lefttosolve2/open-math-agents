import FigureEightConstruction

/-!
# The two 16-tile perfect equilateral dissections in Figure 9

Both coordinate tables transcribe Figure 9 of Aleš Drápal and Carlo Hämäläinen,
*An enumeration of equilateral triangle dissections* (arXiv:0910.5199).
The signed widths record orientation in the side-48 triangular lattice.
-/

open OMA.S_oeis_a290653 Fig8
namespace Fig9

noncomputable def region (t : Tile) : Set Plane := reg t.a t.b t.d

/-- A geometric certificate for exactly the regions and lengths of the given table. -/
structure PerfectTable {n : ℕ} (T : Fin n → Tile) : Prop where
  shape : ∀ i, IsEquilateralTriangle ((T i).d.natAbs : ℝ) (region (T i))
  cover : (⋃ i,region (T i)) = reg 0 0 48
  disjoint : ∀ i j, i ≠ j → Disjoint (interior (region (T i))) (interior (region (T j)))
  perfect : ∀ i j, i ≠ j → ∀ v : Plane, region (T j) ≠ (fun x => x+v) '' region (T i)

private def separated (x y : Tile) : Prop :=
  x.a + max 0 x.d ≤ y.a + min 0 y.d ∨ y.a + max 0 y.d ≤ x.a + min 0 x.d ∨
  x.b + max 0 x.d ≤ y.b + min 0 y.d ∨ y.b + max 0 y.d ≤ x.b + min 0 x.d ∨
  x.a+x.b + max 0 x.d ≤ y.a+y.b + min 0 y.d ∨ y.a+y.b + max 0 y.d ≤ x.a+x.b + min 0 x.d

private instance (x y : Tile) : Decidable (separated x y) := by unfold separated; infer_instance

private def bounded (t : Tile) : Prop := 0 ≤ t.a + min 0 t.d ∧ 0 ≤ t.b + min 0 t.d ∧ t.a+t.b+max 0 t.d ≤ 48

private instance (t : Tile) : Decidable (bounded t) := by unfold bounded; infer_instance

private theorem inside_bounds (t : Tile) (hb : bounded t) {x y : ℝ} (h : inside t x y) :
    0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 48 := by
  have realBounds : (0:ℝ) ≤ (t.a:ℝ) + min 0 (t.d:ℝ) ∧ 0 ≤ (t.b:ℝ) + min 0 (t.d:ℝ) ∧
      (t.a:ℝ)+t.b+max 0 (t.d:ℝ) ≤ 48 := by unfold bounded at hb; exact_mod_cast hb
  by_cases hsign : 0 ≤ t.d
  · have hn : (0:ℝ) ≤ t.d := by exact_mod_cast hsign
    simp only [inside,if_pos hsign] at h
    simp only [min_eq_left hn,max_eq_right hn,add_zero] at realBounds
    obtain ⟨_,_,_⟩ := realBounds; obtain ⟨_,_,_⟩ := h
    exact ⟨by linarith,by linarith,by linarith⟩
  · have hn : (t.d:ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hsign)
    simp only [inside,if_neg hsign] at h
    simp only [min_eq_right hn,max_eq_left hn,add_zero] at realBounds
    obtain ⟨_,_,_⟩ := realBounds; obtain ⟨_,_,_⟩ := h
    exact ⟨by linarith,by linarith,by linarith⟩

private theorem region_mem (t : Tile) (p : Plane) : p ∈ region t ↔ inside t (U p) (V p) := by
  simp [region,reg,inside]

private theorem verify_table {n : ℕ} (T : Fin n → Tile)
    (nz : ∀ i, (T i).d ≠ 0) (unique : ∀ i j, i≠j → (T i).d ≠ (T j).d)
    (bounds : ∀ i, bounded (T i)) (sep : ∀ i j, i ≠ j → separated (T i) (T j))
    (covers : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x+y ≤ 48 → ∃ i, inside (T i) x y) : PerfectTable T := by
  constructor
  · intro i
    have hd : ((T i).d : ℝ) ≠ 0 := by exact_mod_cast nz i
    simpa [region] using equilateral (T i).a (T i).b (T i).d hd
  · ext p
    simp only [Set.mem_iUnion,region_mem]
    have outer : p ∈ reg 0 0 48 ↔ 0 ≤ U p ∧ 0 ≤ V p ∧ U p + V p ≤ 48 := by norm_num [reg]
    rw [outer]
    exact ⟨fun ⟨i,h⟩ => inside_bounds (T i) (bounds i) h, fun ⟨hx,hy,hs⟩ => covers _ _ hx hy hs⟩
  · intro i j hij
    apply reg_separated
    have h := sep i j hij
    unfold separated at h
    exact_mod_cast h
  · intro i j hij v
    apply reg_no_translate _ v
    exact_mod_cast unique i j hij

theorem PerfectTable.hasPerfectDissection {n : ℕ} {T : Fin n → Tile} (h : PerfectTable T) :
    HasPerfectDissection n :=
  ⟨48,reg 0 0 48,fun i => (T i).d.natAbs,fun i => region (T i),
    by simpa using equilateral 0 0 48 (by norm_num),h.shape,h.cover,h.disjoint,h.perfect⟩

/-- The first layout in Figure 9, given as lattice origins and signed widths. -/
def first_catalogue : Fin 16 → Tile :=
  ![⟨0, 0, 12⟩,
    ⟨12, 8, -3⟩,
    ⟨0, 28, 20⟩,
    ⟨20, 8, -8⟩,
    ⟨7, 5, 5⟩,
    ⟨20, 28, -20⟩,
    ⟨20, 0, 28⟩,
    ⟨0, 19, 9⟩,
    ⟨12, 0, 8⟩,
    ⟨7, 10, 2⟩,
    ⟨7, 12, -7⟩,
    ⟨12, 5, -5⟩,
    ⟨9, 8, 11⟩,
    ⟨0, 12, 7⟩,
    ⟨9, 10, -2⟩,
    ⟨9, 19, -9⟩]

private theorem first_cover (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 48) :
    ∃ i : Fin 16, inside (first_catalogue i) x y := by
  by_cases hY0 : y ≤ 5
  · by_cases hX0 : x+y ≤ 12
    · exact ⟨0, by change inside ⟨0,0,12⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX1 : x ≤ 12
    · exact ⟨11, by change inside ⟨12,5,-5⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX2 : x+y ≤ 20
    · exact ⟨8, by change inside ⟨12,0,8⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX3 : x ≤ 20
    · exact ⟨3, by change inside ⟨20,8,-8⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    exact ⟨6, by change inside ⟨20,0,28⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
  by_cases hY1 : y ≤ 8
  · by_cases hX0 : x+y ≤ 12
    · exact ⟨0, by change inside ⟨0,0,12⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX1 : x ≤ 7
    · exact ⟨10, by change inside ⟨7,12,-7⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX2 : x+y ≤ 17
    · exact ⟨4, by change inside ⟨7,5,5⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX3 : x ≤ 12
    · exact ⟨1, by change inside ⟨12,8,-3⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX4 : x+y ≤ 20
    · exact ⟨8, by change inside ⟨12,0,8⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX5 : x ≤ 20
    · exact ⟨3, by change inside ⟨20,8,-8⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    exact ⟨6, by change inside ⟨20,0,28⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
  by_cases hY2 : y ≤ 10
  · by_cases hX0 : x+y ≤ 12
    · exact ⟨0, by change inside ⟨0,0,12⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX1 : x ≤ 7
    · exact ⟨10, by change inside ⟨7,12,-7⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX2 : x+y ≤ 17
    · exact ⟨4, by change inside ⟨7,5,5⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX3 : x ≤ 9
    · exact ⟨14, by change inside ⟨9,10,-2⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX4 : x+y ≤ 28
    · exact ⟨12, by change inside ⟨9,8,11⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX5 : x ≤ 20
    · exact ⟨5, by change inside ⟨20,28,-20⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    exact ⟨6, by change inside ⟨20,0,28⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
  by_cases hY3 : y ≤ 12
  · by_cases hX0 : x+y ≤ 12
    · exact ⟨0, by change inside ⟨0,0,12⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX1 : x ≤ 7
    · exact ⟨10, by change inside ⟨7,12,-7⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX2 : x+y ≤ 19
    · exact ⟨9, by change inside ⟨7,10,2⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX3 : x ≤ 9
    · exact ⟨15, by change inside ⟨9,19,-9⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX4 : x+y ≤ 28
    · exact ⟨12, by change inside ⟨9,8,11⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX5 : x ≤ 20
    · exact ⟨5, by change inside ⟨20,28,-20⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    exact ⟨6, by change inside ⟨20,0,28⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
  by_cases hY4 : y ≤ 19
  · by_cases hX0 : x+y ≤ 19
    · exact ⟨13, by change inside ⟨0,12,7⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX1 : x ≤ 9
    · exact ⟨15, by change inside ⟨9,19,-9⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX2 : x+y ≤ 28
    · exact ⟨12, by change inside ⟨9,8,11⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX3 : x ≤ 20
    · exact ⟨5, by change inside ⟨20,28,-20⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    exact ⟨6, by change inside ⟨20,0,28⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
  by_cases hY5 : y ≤ 28
  · by_cases hX0 : x+y ≤ 28
    · exact ⟨7, by change inside ⟨0,19,9⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX1 : x ≤ 20
    · exact ⟨5, by change inside ⟨20,28,-20⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    exact ⟨6, by change inside ⟨20,0,28⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
  exact ⟨2, by change inside ⟨0,28,20⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩

theorem first_perfect_table : PerfectTable first_catalogue :=
  verify_table first_catalogue (by decide) (by decide +kernel) (by decide) (by decide +kernel) first_cover

theorem sixteen_first : HasPerfectDissection 16 := first_perfect_table.hasPerfectDissection

/-- The second layout in Figure 9, given as lattice origins and signed widths. -/
def second_catalogue : Fin 16 → Tile :=
  ![⟨7, 25, 5⟩,
    ⟨20, 28, -8⟩,
    ⟨0, 39, 9⟩,
    ⟨12, 28, -3⟩,
    ⟨20, 0, 28⟩,
    ⟨12, 20, 8⟩,
    ⟨9, 39, -9⟩,
    ⟨9, 28, 11⟩,
    ⟨12, 25, -5⟩,
    ⟨0, 0, 20⟩,
    ⟨0, 20, 12⟩,
    ⟨0, 32, 7⟩,
    ⟨20, 20, -20⟩,
    ⟨7, 30, 2⟩,
    ⟨7, 32, -7⟩,
    ⟨9, 30, -2⟩]

private theorem second_cover (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 48) :
    ∃ i : Fin 16, inside (second_catalogue i) x y := by
  by_cases hY0 : y ≤ 20
  · by_cases hX0 : x+y ≤ 20
    · exact ⟨9, by change inside ⟨0,0,20⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX1 : x ≤ 20
    · exact ⟨12, by change inside ⟨20,20,-20⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    exact ⟨4, by change inside ⟨20,0,28⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
  by_cases hY1 : y ≤ 25
  · by_cases hX0 : x+y ≤ 32
    · exact ⟨10, by change inside ⟨0,20,12⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX1 : x ≤ 12
    · exact ⟨8, by change inside ⟨12,25,-5⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX2 : x+y ≤ 40
    · exact ⟨5, by change inside ⟨12,20,8⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX3 : x ≤ 20
    · exact ⟨1, by change inside ⟨20,28,-8⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    exact ⟨4, by change inside ⟨20,0,28⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
  by_cases hY2 : y ≤ 28
  · by_cases hX0 : x+y ≤ 32
    · exact ⟨10, by change inside ⟨0,20,12⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX1 : x ≤ 7
    · exact ⟨14, by change inside ⟨7,32,-7⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX2 : x+y ≤ 37
    · exact ⟨0, by change inside ⟨7,25,5⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX3 : x ≤ 12
    · exact ⟨3, by change inside ⟨12,28,-3⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX4 : x+y ≤ 40
    · exact ⟨5, by change inside ⟨12,20,8⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX5 : x ≤ 20
    · exact ⟨1, by change inside ⟨20,28,-8⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    exact ⟨4, by change inside ⟨20,0,28⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
  by_cases hY3 : y ≤ 30
  · by_cases hX0 : x+y ≤ 32
    · exact ⟨10, by change inside ⟨0,20,12⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX1 : x ≤ 7
    · exact ⟨14, by change inside ⟨7,32,-7⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX2 : x+y ≤ 37
    · exact ⟨0, by change inside ⟨7,25,5⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX3 : x ≤ 9
    · exact ⟨15, by change inside ⟨9,30,-2⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    exact ⟨7, by change inside ⟨9,28,11⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
  by_cases hY4 : y ≤ 32
  · by_cases hX0 : x+y ≤ 32
    · exact ⟨10, by change inside ⟨0,20,12⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX1 : x ≤ 7
    · exact ⟨14, by change inside ⟨7,32,-7⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX2 : x+y ≤ 39
    · exact ⟨13, by change inside ⟨7,30,2⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX3 : x ≤ 9
    · exact ⟨6, by change inside ⟨9,39,-9⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    exact ⟨7, by change inside ⟨9,28,11⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
  by_cases hY5 : y ≤ 39
  · by_cases hX0 : x+y ≤ 39
    · exact ⟨11, by change inside ⟨0,32,7⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX1 : x ≤ 9
    · exact ⟨6, by change inside ⟨9,39,-9⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    exact ⟨7, by change inside ⟨9,28,11⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
  exact ⟨2, by change inside ⟨0,39,9⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩

theorem second_perfect_table : PerfectTable second_catalogue :=
  verify_table second_catalogue (by decide) (by decide +kernel) (by decide) (by decide +kernel) second_cover

theorem sixteen_second : HasPerfectDissection 16 := second_perfect_table.hasPerfectDissection

private def insideZ (t : Tile) (x y : ℤ) : Prop := if 0 ≤ t.d then
  t.a ≤ x ∧ t.b ≤ y ∧ x+y ≤ t.a+t.b+t.d else x ≤ t.a ∧ y ≤ t.b ∧ t.a+t.b+t.d ≤ x+y

private instance (t : Tile) (x y : ℤ) : Decidable (insideZ t x y) := by
  unfold insideZ
  split <;> infer_instance

private theorem point_mem (t : Tile) (x y : ℤ) : Pt (x:ℝ) (y:ℝ) ∈ region t ↔ insideZ t x y := by
  rw [region_mem]
  simp only [U_Pt,V_Pt]
  by_cases h : 0 ≤ t.d <;> simp only [inside,insideZ,h,if_true,if_false] <;> norm_cast

/-- Tile side lengths incident to at least one of the outer triangle's three corners. -/
def cornerSides {n : ℕ} (T : Fin n → Tile) : Finset ℕ :=
  (Finset.univ.filter fun i => insideZ (T i) 0 0 ∨ insideZ (T i) 48 0 ∨ insideZ (T i) 0 48).image
    fun i => (T i).d.natAbs

theorem cornerSides_geometric {n : ℕ} (T : Fin n → Tile) (s : ℕ) : s ∈ cornerSides T ↔
    ∃ i, (T i).d.natAbs=s ∧
      (Pt 0 0 ∈ region (T i) ∨ Pt 48 0 ∈ region (T i) ∨ Pt 0 48 ∈ region (T i)) := by
  have h (t : Tile) : (Pt 0 0 ∈ region t ∨ Pt 48 0 ∈ region t ∨ Pt 0 48 ∈ region t) ↔
      insideZ t 0 0 ∨ insideZ t 48 0 ∨ insideZ t 0 48 :=
    by simpa only [Int.cast_zero,Int.cast_ofNat] using
      (or_congr (point_mem t 0 0) (or_congr (point_mem t 48 0) (point_mem t 0 48)))
  simp only [cornerSides,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,h,and_comm]

/-- The two layouts are distinguished even without tile labels or a preferred
outer corner: their sets of corner side lengths are different. -/
theorem figure_nine_corner_sides : cornerSides first_catalogue = {12,20,28} ∧
    cornerSides second_catalogue = {9,20,28} := by decide +kernel


end Fig9

#print axioms Fig9.first_perfect_table
#print axioms Fig9.second_perfect_table
#print axioms Fig9.sixteen_first
#print axioms Fig9.sixteen_second
#print axioms Fig9.cornerSides_geometric
#print axioms Fig9.figure_nine_corner_sides
