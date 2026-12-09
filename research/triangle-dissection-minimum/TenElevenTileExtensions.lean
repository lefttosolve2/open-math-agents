import DissectionRefinement
import FigureNineConstruction

/-! Each table has two copies of its smallest tile with the same orientation.
Replacing one of them by any nontrivial perfect dissection leaves a perfect
dissection. The two tables add ten and eleven tiles respectively. -/

open Set Fig8 OMA.S_oeis_a290653
namespace TriLower


private def separated (x y : Tile) : Prop :=
  x.a + max 0 x.d ≤ y.a + min 0 y.d ∨ y.a + max 0 y.d ≤ x.a + min 0 x.d ∨
  x.b + max 0 x.d ≤ y.b + min 0 y.d ∨ y.b + max 0 y.d ≤ x.b + min 0 x.d ∨
  x.a+x.b + max 0 x.d ≤ y.a+y.b + min 0 y.d ∨ y.a+y.b + max 0 y.d ≤ x.a+x.b + min 0 x.d

private instance (x y : Tile) : Decidable (separated x y) := by unfold separated; infer_instance

private def bounded (D : ℕ) (t : Tile) : Prop := 0 ≤ t.a + min 0 t.d ∧ 0 ≤ t.b + min 0 t.d ∧ t.a+t.b+max 0 t.d ≤ D

private instance (D : ℕ) (t : Tile) : Decidable (bounded D t) := by unfold bounded; infer_instance

private theorem inside_bounds {D : ℕ} (t : Tile) (hb : bounded D t) {x y : ℝ} (h : inside t x y) :
    0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ D := by
  have realBounds : (0:ℝ) ≤ (t.a:ℝ) + min 0 (t.d:ℝ) ∧ 0 ≤ (t.b:ℝ) + min 0 (t.d:ℝ) ∧
      (t.a:ℝ)+t.b+max 0 (t.d:ℝ) ≤ D := by unfold bounded at hb; exact_mod_cast hb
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



private theorem extend_table {n m D : ℕ} (pos : 0 < D) (hm : 2 ≤ m) (other : HasPerfectDissection m)
    (T : Fin (n+1) → Tile) (p : Fin (n+1))
    (nz : ∀ i, (T i).d ≠ 0) (least : ∀ i, (T p).d.natAbs ≤ (T i).d.natAbs)
    (distinct : ∀ i j : Fin n, i ≠ j → (T (p.succAbove i)).d ≠ (T (p.succAbove j)).d)
    (bounds : ∀ i, bounded D (T i)) (sep : ∀ i j, i ≠ j → separated (T i) (T j))
    (covers : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x+y ≤ D → ∃ i, inside (T i) x y) :
    HasPerfectDissection (n+m) := by
  apply (real_iff_integer_dissection _).mp
  apply refine_real_at hm ((real_iff_integer_dissection _).mpr other)
    (L:=(D:ℝ)) (S:=reg 0 0 D) (s:=fun i => ((T i).d.natAbs : ℝ))
    (T:=fun i => Fig9.region (T i)) (p:=p)
  · have nzD : (D:ℝ) ≠ 0 := by exact_mod_cast pos.ne'
    simpa using equilateral 0 0 (D:ℝ) nzD
  · intro i
    have hd : ((T i).d : ℝ) ≠ 0 := by exact_mod_cast nz i
    simpa [Fig9.region] using equilateral (T i).a (T i).b (T i).d hd
  · ext point
    have mem (t : Tile) : point ∈ Fig9.region t ↔ inside t (U point) (V point) := by
      simp [Fig9.region,reg,inside]
    simp only [Set.mem_iUnion,mem]
    have out : point ∈ reg 0 0 (D:ℝ) ↔ 0 ≤ U point ∧ 0 ≤ V point ∧ U point+V point ≤ D := by
      simp [reg]
    rw [out]
    exact ⟨fun ⟨i,h⟩ => inside_bounds (T i) (bounds i) h,fun ⟨a,b,c⟩ => covers _ _ a b c⟩
  · intro i j ne
    apply reg_separated
    have h := sep i j ne
    unfold separated at h
    exact_mod_cast h
  · intro i
    exact_mod_cast least i
  · intro i j ne v
    apply reg_no_translate _ v
    exact_mod_cast distinct i j ne


private def tenTable : Fin 11 → Tile :=
  ![⟨0,0,7⟩,
    ⟨7,5,-5⟩,
    ⟨7,0,5⟩,
    ⟨2,7,-2⟩,
    ⟨2,5,2⟩,
    ⟨4,8,-3⟩,
    ⟨4,5,3⟩,
    ⟨0,7,1⟩,
    ⟨1,8,-1⟩,
    ⟨1,7,1⟩,
    ⟨0,8,4⟩]

private theorem ten_cover (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 12) :
    ∃ i : Fin 11, inside (tenTable i) x y := by
  by_cases hY0 : y ≤ 5
  · by_cases hX0 : x+y ≤ 7
    · exact ⟨0, by change inside ⟨0,0,7⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX1 : x ≤ 7
    · exact ⟨1, by change inside ⟨7,5,-5⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    exact ⟨2, by change inside ⟨7,0,5⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
  by_cases hY1 : y ≤ 7
  · by_cases hX0 : x+y ≤ 7
    · exact ⟨0, by change inside ⟨0,0,7⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX1 : x ≤ 2
    · exact ⟨3, by change inside ⟨2,7,-2⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX2 : x+y ≤ 9
    · exact ⟨4, by change inside ⟨2,5,2⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX3 : x ≤ 4
    · exact ⟨5, by change inside ⟨4,8,-3⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    exact ⟨6, by change inside ⟨4,5,3⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
  by_cases hY2 : y ≤ 8
  · by_cases hX0 : x+y ≤ 8
    · exact ⟨7, by change inside ⟨0,7,1⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX1 : x ≤ 1
    · exact ⟨8, by change inside ⟨1,8,-1⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX2 : x+y ≤ 9
    · exact ⟨9, by change inside ⟨1,7,1⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX3 : x ≤ 4
    · exact ⟨5, by change inside ⟨4,8,-3⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    exact ⟨6, by change inside ⟨4,5,3⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
  exact ⟨10, by change inside ⟨0,8,4⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩

theorem add_ten_tiles {m : ℕ} (hm : 2 ≤ m) (h : HasPerfectDissection m) :
    HasPerfectDissection (10+m) :=
  extend_table (D:=12) (by decide) hm h tenTable 7 (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide +kernel) ten_cover

private def elevenTable : Fin 12 → Tile :=
  ![⟨0,0,9⟩,
    ⟨9,7,-7⟩,
    ⟨9,0,7⟩,
    ⟨2,9,-2⟩,
    ⟨2,7,3⟩,
    ⟨5,11,-4⟩,
    ⟨5,7,4⟩,
    ⟨0,9,2⟩,
    ⟨2,10,-1⟩,
    ⟨1,11,-1⟩,
    ⟨1,10,1⟩,
    ⟨0,11,5⟩]

private theorem eleven_cover (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 16) :
    ∃ i : Fin 12, inside (elevenTable i) x y := by
  by_cases hY0 : y ≤ 7
  · by_cases hX0 : x+y ≤ 9
    · exact ⟨0, by change inside ⟨0,0,9⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX1 : x ≤ 9
    · exact ⟨1, by change inside ⟨9,7,-7⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    exact ⟨2, by change inside ⟨9,0,7⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
  by_cases hY1 : y ≤ 9
  · by_cases hX0 : x+y ≤ 9
    · exact ⟨0, by change inside ⟨0,0,9⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX1 : x ≤ 2
    · exact ⟨3, by change inside ⟨2,9,-2⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX2 : x+y ≤ 12
    · exact ⟨4, by change inside ⟨2,7,3⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX3 : x ≤ 5
    · exact ⟨5, by change inside ⟨5,11,-4⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    exact ⟨6, by change inside ⟨5,7,4⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
  by_cases hY2 : y ≤ 10
  · by_cases hX0 : x+y ≤ 11
    · exact ⟨7, by change inside ⟨0,9,2⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX1 : x ≤ 2
    · exact ⟨8, by change inside ⟨2,10,-1⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX2 : x+y ≤ 12
    · exact ⟨4, by change inside ⟨2,7,3⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX3 : x ≤ 5
    · exact ⟨5, by change inside ⟨5,11,-4⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    exact ⟨6, by change inside ⟨5,7,4⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
  by_cases hY3 : y ≤ 11
  · by_cases hX0 : x+y ≤ 11
    · exact ⟨7, by change inside ⟨0,9,2⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX1 : x ≤ 1
    · exact ⟨9, by change inside ⟨1,11,-1⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX2 : x+y ≤ 12
    · exact ⟨10, by change inside ⟨1,10,1⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX3 : x ≤ 5
    · exact ⟨5, by change inside ⟨5,11,-4⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    exact ⟨6, by change inside ⟨5,7,4⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
  exact ⟨11, by change inside ⟨0,11,5⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩

theorem add_eleven_tiles {m : ℕ} (hm : 2 ≤ m) (h : HasPerfectDissection m) :
    HasPerfectDissection (11+m) :=
  extend_table (D:=16) (by decide) hm h elevenTable 8 (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide +kernel) eleven_cover

end TriLower
#print axioms TriLower.add_ten_tiles
#print axioms TriLower.add_eleven_tiles
