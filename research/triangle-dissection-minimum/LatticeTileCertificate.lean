import FigureEightConstruction

/-! Certificates for perfect triangular-lattice dissections of arbitrary positive outer side. -/

open OMA.S_oeis_a290653 Fig8

namespace TriLower.LatticeTable

/-- The extrema on the three lattice axes put the tile inside the outer triangle. -/
def Bounded (D : ℕ) (t : Tile) : Prop :=
  0 ≤ t.a + min 0 t.d ∧ 0 ≤ t.b + min 0 t.d ∧ t.a+t.b+max 0 t.d ≤ D

instance (D : ℕ) (t : Tile) : Decidable (Bounded D t) := by unfold Bounded; infer_instance

/-- A separating lattice line suffices for disjoint interiors. -/
def Separated (x y : Tile) : Prop :=
  x.a + max 0 x.d ≤ y.a + min 0 y.d ∨ y.a + max 0 y.d ≤ x.a + min 0 x.d ∨
  x.b + max 0 x.d ≤ y.b + min 0 y.d ∨ y.b + max 0 y.d ≤ x.b + min 0 x.d ∨
  x.a+x.b + max 0 x.d ≤ y.a+y.b + min 0 y.d ∨ y.a+y.b + max 0 y.d ≤ x.a+x.b + min 0 x.d

instance (x y : Tile) : Decidable (Separated x y) := by unfold Separated; infer_instance

private theorem bound_inside {D : ℕ} {t : Tile} (hb : Bounded D t) {x y : ℝ} (h : inside t x y) :
    0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ D := by
  have bounds : (0:ℝ) ≤ t.a + min 0 (t.d:ℝ) ∧ 0 ≤ t.b + min 0 (t.d:ℝ) ∧
      (t.a:ℝ)+t.b+max 0 (t.d:ℝ) ≤ D := by unfold Bounded at hb; exact_mod_cast hb
  by_cases hs : 0 ≤ t.d
  · have hd : (0:ℝ) ≤ t.d := by exact_mod_cast hs
    simp only [inside, if_pos hs] at h
    simp only [min_eq_left hd, max_eq_right hd, add_zero] at bounds
    obtain ⟨_,_,_⟩ := h; obtain ⟨_,_,_⟩ := bounds
    exact ⟨by linarith,by linarith,by linarith⟩
  · have hd : (t.d : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hs)
    simp only [inside, if_neg hs] at h
    simp only [min_eq_right hd, max_eq_left hd, add_zero] at bounds
    obtain ⟨_,_,_⟩ := h; obtain ⟨_,_,_⟩ := bounds
    exact ⟨by linarith,by linarith,by linarith⟩

/-- A finite signed-width table and a proof that its rows cover the outer triangle
give a geometric perfect dissection with integral tile sides. -/
theorem hasPerfectDissection {n D : ℕ} (hD : 0 < D) (T : Fin n → Tile)
    (nonzero : ∀ i, (T i).d ≠ 0) (unique : ∀ i j, i ≠ j → (T i).d ≠ (T j).d)
    (bounds : ∀ i, Bounded D (T i)) (sep : ∀ i j, i ≠ j → Separated (T i) (T j))
    (covers : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x+y ≤ D → ∃ i, inside (T i) x y) :
    OMA.S_oeis_a290653.HasPerfectDissection n := by
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  let R (t : Tile) := reg t.a t.b t.d
  have mem (t : Tile) (p : Plane) : p ∈ R t ↔ inside t (U p) (V p) := by simp [R, reg, inside]
  refine ⟨D,reg 0 0 D,fun i => (T i).d.natAbs,fun i => R (T i),
    by simpa [abs_of_pos hD'] using equilateral 0 0 D hD'.ne',?_,?_,?_,?_⟩
  · intro i
    have hd : ((T i).d : ℝ) ≠ 0 := by exact_mod_cast nonzero i
    simpa [R] using equilateral (T i).a (T i).b (T i).d hd
  · ext p
    have out : p ∈ reg 0 0 D ↔ 0 ≤ U p ∧ 0 ≤ V p ∧ U p + V p ≤ D := by simp [reg, hD'.le]
    simp only [Set.mem_iUnion, mem, out]
    exact ⟨fun ⟨i,hi⟩ => bound_inside (bounds i) hi, fun ⟨hx,hy,hs⟩ => covers _ _ hx hy hs⟩
  · intro i j hij
    apply reg_separated
    have h := sep i j hij
    unfold Separated at h
    exact_mod_cast h
  · intro i j hij v
    apply reg_no_translate _ v
    exact_mod_cast unique i j hij

end TriLower.LatticeTable
