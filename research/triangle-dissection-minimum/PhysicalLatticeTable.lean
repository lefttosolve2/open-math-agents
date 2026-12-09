import LatticeTileCertificate

/-! Physical regions and their specified lengths for an arbitrary certified lattice table. -/

open Fig8 OMA.S_oeis_a290653
namespace TriLower.LatticeTable

noncomputable def tileRegion (q : Tile) : Set Plane := reg q.a q.b q.d

/-- The geometric certificate conditions on a signed triangular-lattice table. -/
structure CertifiedTable (D : ℕ) {n : ℕ} (T : Fin n → Tile) : Prop where
  nonzero : ∀ i, (T i).d ≠ 0
  unique : ∀ i j, i ≠ j → (T i).d ≠ (T j).d
  bounded : ∀ i, Bounded D (T i)
  separated : ∀ i j, i ≠ j → Separated (T i) (T j)
  cover : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x+y ≤ D → ∃ i, inside (T i) x y

private theorem inside_outer {D : ℕ} {q : Tile} {x y : ℝ} (hb : Bounded D q) (hi : inside q x y) :
    0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ D := by
  have hr : (0:ℝ) ≤ q.a + min 0 (q.d:ℝ) ∧ 0 ≤ q.b + min 0 (q.d:ℝ) ∧
      (q.a:ℝ)+q.b+max 0 (q.d:ℝ) ≤ D := by unfold Bounded at hb; exact_mod_cast hb
  by_cases hs : 0 ≤ q.d
  · have hd : (0:ℝ) ≤ q.d := by exact_mod_cast hs
    simp only [inside,if_pos hs] at hi
    simp only [min_eq_left hd,max_eq_right hd,add_zero] at hr
    obtain ⟨_,_,_⟩ := hr; obtain ⟨_,_,_⟩ := hi
    exact ⟨by linarith,by linarith,by linarith⟩
  · have hd : (q.d:ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hs)
    simp only [inside,if_neg hs] at hi
    simp only [min_eq_right hd,max_eq_left hd,add_zero] at hr
    obtain ⟨_,_,_⟩ := hr; obtain ⟨_,_,_⟩ := hi
    exact ⟨by linarith,by linarith,by linarith⟩

/-- The rows give the precise regions and lengths of a geometric perfect dissection. -/
theorem CertifiedTable.physical {D n : ℕ} {T : Fin n → Tile} (C : CertifiedTable D T) (hD : 0 < D) :
    IsEquilateralTriangle (D:ℝ) (reg 0 0 D) ∧
    (∀ i, IsEquilateralTriangle ((T i).d.natAbs:ℝ) (tileRegion (T i))) ∧
    (⋃ i, tileRegion (T i)) = reg 0 0 D ∧
    (∀ i j, i ≠ j → Disjoint (interior (tileRegion (T i))) (interior (tileRegion (T j)))) ∧
    (∀ i j, i ≠ j → ∀ v : Plane, tileRegion (T j) ≠ (fun x=>x+v) '' tileRegion (T i)) := by
  have hd : 0 < (D:ℝ) := by exact_mod_cast hD
  refine ⟨by simpa [abs_of_pos hd] using equilateral 0 0 D hd.ne',?_,?_,?_,?_⟩
  · intro i
    have nz : ((T i).d:ℝ) ≠ 0 := by exact_mod_cast C.nonzero i
    simpa [tileRegion] using equilateral (T i).a (T i).b (T i).d nz
  · ext p
    have mem (q : Tile) : p ∈ tileRegion q ↔ inside q (U p) (V p) := by simp [tileRegion,reg,inside]
    have out : p ∈ reg 0 0 D ↔ 0 ≤ U p ∧ 0 ≤ V p ∧ U p+V p ≤ D := by simp [reg,hd.le]
    simp only [Set.mem_iUnion,mem,out]
    exact ⟨fun ⟨i,hi⟩ => inside_outer (C.bounded i) hi,fun ⟨hx,hy,hs⟩ => C.cover _ _ hx hy hs⟩
  · intro i j ne
    apply reg_separated
    have d := C.separated i j ne
    unfold Separated at d
    exact_mod_cast d
  · intro i j ne v
    apply reg_no_translate _ v
    exact_mod_cast C.unique i j ne

end TriLower.LatticeTable
