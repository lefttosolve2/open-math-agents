import SizedSlotRefinement

/-! An outer table can have repeated signed widths involving the tile to be removed. -/

open Fig8
namespace TriLower.LatticeTable

structure ShellTable (D : ℕ) {k : ℕ} (T : Fin (k+1) → Tile) (slot : Fin (k+1)) : Prop where
  nonzero : ∀ i,(T i).d≠0
  retained : ∀ i j : Fin k, i≠j → (T (slot.succAbove i)).d ≠ (T (slot.succAbove j)).d
  bounded : ∀ i, Bounded D (T i)
  separated : ∀ i j,i≠j → Separated (T i) (T j)
  cover : ∀ x y : ℝ,0≤x → 0≤y → x+y≤D → ∃ i,inside (T i) x y

private theorem enclosed_slot {q h : Tile} {V c : ℕ} (hp : h.d=c) (insideQ : Bounded (V*c) q) :
    TileEnclosed (tileShift (V*h.a) (V*h.b) q) (tileScale V h) := by
  unfold Bounded at insideQ
  simp [TileEnclosed,tileShift,tileScale,hp] at *
  omega

private theorem fill_cover {D V c k n : ℕ} {T : Fin (k+1) → Tile} {p : Fin (k+1)} {U : Fin n → Tile}
    (C : ShellTable D T p) (I : CertifiedTable (V*c) U) (hp : (T p).d=c) (hV : 0<V) :
    ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x+y ≤ (D*V:ℕ) → ∃ i, inside (unitPatch V T p U i) x y := by
  have vr : (0:ℝ)<V := by exact_mod_cast hV
  intro x y hx hy hxy
  have size : x/V+y/V ≤ D := by rw [←add_div,div_le_iff₀ vr]; simpa using hxy
  have cov := C.cover (x/V) (y/V) (div_nonneg hx vr.le) (div_nonneg hy vr.le) size
  have scaled {q : Tile} (h : inside q (x/V) (y/V)) : inside (tileScale V q) x y := by
    simpa [mul_div_cancel₀ _ vr.ne',mul_div_assoc'] using scale_inside hV h
  rcases (Fin.exists_iff_succAbove p).mp cov with slot | ⟨i,hi⟩
  · have bounds := scaled slot
    simp [tileScale,inside,hp] at bounds
    let a : ℤ := V*(T p).a
    let b : ℤ := V*(T p).b
    have limits : 0 ≤ x-(a:ℝ) ∧ 0 ≤ y-(b:ℝ) ∧ (x-a)+(y-b) ≤ (V*c:ℕ) := by
      dsimp [a,b]; push_cast; obtain ⟨_,_,_⟩ := bounds; exact ⟨by linarith,by linarith,by linarith⟩
    obtain ⟨j,hj⟩ := I.cover _ _ limits.1 limits.2.1 limits.2.2
    refine ⟨Fin.natAdd k j,?_⟩
    rw [unitPatch_inner]
    simpa [a,b] using shift_inside a b hj
  · exact ⟨Fin.castAdd n i,by simpa using scaled hi⟩

/-! All retained rows and inserted rows remain disjoint, and the filled rows cover the hole. -/
theorem ShellTable.filled {D V c k n : ℕ} {T : Fin (k+1) → Tile} {p : Fin (k+1)} {U : Fin n → Tile}
    (C : ShellTable D T p) (I : CertifiedTable (V*c) U) (hp : (T p).d=c) (hV : 0<V)
    (different : ∀ (i : Fin k) (j : Fin n), (tileScale V (T (p.succAbove i))).d ≠ (U j).d) : CertifiedTable (D*V) (LatticeTable.unitPatch V T p U) := by
  let a : ℤ := V*(T p).a
  let b : ℤ := V*(T p).b
  have within (j : Fin n) := enclosed_slot hp (I.bounded j)
  have cross (i : Fin k) (j : Fin n) := (within j).separated_right (scale_separated (C.separated (p.succAbove i) p (Fin.succAbove_ne p i)) hV)
  have gap (i : Fin k) (j : Fin n) : (tileScale V (T (p.succAbove i))).d ≠ (tileShift a b (U j)).d := by
    exact different i j
  refine ⟨?_,?_,?_,?_,fill_cover C I hp hV⟩
  · rw [Fin.forall_fin_add]
    exact ⟨fun i => by simpa [tileScale,hV.ne'] using C.nonzero (p.succAbove i),
      fun j => by simpa [tileShift] using I.nonzero j⟩
  · rw [Fin.forall_fin_add]
    constructor <;> intro i <;> rw [Fin.forall_fin_add] <;> constructor <;> intro j ne
    · simpa [tileScale,hV.ne'] using C.retained i j (fun e => ne (congrArg (Fin.castAdd n) e))
    · simpa [a,b] using gap i j
    · simpa [a,b] using (gap j i).symm
    · have diff : i ≠ j := fun h => ne (congrArg (Fin.natAdd k) h)
      simpa [tileShift] using I.unique i j diff
  · rw [Fin.forall_fin_add]
    exact ⟨fun i => by simpa using scale_bounded (C.bounded (p.succAbove i)) hV,
      fun j => by simpa using (within j).bounded (scale_bounded (C.bounded p) hV)⟩
  · rw [Fin.forall_fin_add]
    constructor <;> intro i <;> rw [Fin.forall_fin_add] <;> constructor <;> intro j ne
    · have diff : p.succAbove i ≠ p.succAbove j := fun e => ne (congrArg (Fin.castAdd n) (Fin.succAbove_right_injective e))
      simpa using scale_separated (C.separated _ _ diff) hV
    · simpa using cross i j
    · simpa using separated_reverse (cross j i)
    · have diff : i ≠ j := fun h => ne (congrArg (Fin.natAdd k) h)
      simpa [a,b] using shift_separated a b (I.separated _ _ diff)

end TriLower.LatticeTable
