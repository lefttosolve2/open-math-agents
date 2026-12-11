import UnitSlotGeometry

/-! Replace an upright unit slot by an arbitrary integral lattice dissection. Scaling
the outer rows by the inner side keeps every output vertex integral. -/

open Fig8
namespace TriLower.LatticeTable

/-- The first block retains all outer indices except p. The second block fills p. -/
def unitPatch {k n : ℕ} (V : ℕ) (T : Fin (k+1) → Tile) (p : Fin (k+1)) (U : Fin n → Tile) :
    Fin (k+n) → Tile := Fin.addCases (fun i => tileScale V (T (p.succAbove i)))
      (fun j => tileShift (V*(T p).a) (V*(T p).b) (U j))

@[simp] theorem unitPatch_outer {k n : ℕ} (V : ℕ) (T : Fin (k+1) → Tile) (p : Fin (k+1))
    (U : Fin n → Tile) (i : Fin k) :
    unitPatch V T p U (Fin.castAdd n i) = tileScale V (T (p.succAbove i)) := by simp [unitPatch]

@[simp] theorem unitPatch_inner {k n : ℕ} (V : ℕ) (T : Fin (k+1) → Tile) (p : Fin (k+1))
    (U : Fin n → Tile) (j : Fin n) :
    unitPatch V T p U (Fin.natAdd k j) = tileShift (V*(T p).a) (V*(T p).b) (U j) := by simp [unitPatch]

theorem unitPatch_width_lt {D V k n : ℕ} {T : Fin (k+1) → Tile} {p : Fin (k+1)} {U : Fin n → Tile}
    (hV : 0<V) (hD : 1≤D) (old : ∀ i, (T (p.succAbove i)).d.natAbs < D)
    (inner : ∀ j, (U j).d.natAbs < V) : ∀ l, (unitPatch V T p U l).d.natAbs < D*V := by
  rw [Fin.forall_fin_add]
  constructor
  · intro i
    simpa [tileScale,Int.natAbs_mul,Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right (old i) hV
  · intro j
    have le : V ≤ D*V := by simpa using Nat.mul_le_mul_right V hD
    simpa [tileShift] using (inner j).trans_le le

private theorem patch_cover {D V k n : ℕ} {T : Fin (k+1) → Tile} {p : Fin (k+1)} {U : Fin n → Tile}
    (C : CertifiedTable D T) (I : CertifiedTable V U) (hp : (T p).d=1) (hV : 0<V) :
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
    have limits : 0 ≤ x-(a:ℝ) ∧ 0 ≤ y-(b:ℝ) ∧ (x-a)+(y-b) ≤ V := by
      dsimp [a,b]; push_cast; obtain ⟨_,_,_⟩ := bounds; exact ⟨by linarith,by linarith,by linarith⟩
    obtain ⟨j,hj⟩ := I.cover _ _ limits.1 limits.2.1 limits.2.2
    refine ⟨Fin.natAdd k j,?_⟩
    rw [unitPatch_inner]
    simpa [a,b] using shift_inside a b hj
  · exact ⟨Fin.castAdd n i,by simpa using scaled hi⟩

/-- Substitution preserves the full certificate, including separation along the three axes
and perfectness. Every inserted tile is shorter than a scaled retained tile. -/
theorem CertifiedTable.unitPatch {D V k n : ℕ} {T : Fin (k+1) → Tile} {p : Fin (k+1)} {U : Fin n → Tile}
    (C : CertifiedTable D T) (I : CertifiedTable V U) (hp : (T p).d=1) (hV : 0<V)
    (small : ∀ i, (U i).d.natAbs < V) : CertifiedTable (D*V) (LatticeTable.unitPatch V T p U) := by
  let a : ℤ := V*(T p).a
  let b : ℤ := V*(T p).b
  have within (j : Fin n) := unit_shift_enclosed hp (I.bounded j)
  have cross (i : Fin k) (j : Fin n) := (within j).separated_right (scale_separated (C.separated (p.succAbove i) p (Fin.succAbove_ne p i)) hV)
  have gap (i : Fin k) (j : Fin n) : (tileScale V (T (p.succAbove i))).d ≠ (tileShift a b (U j)).d := by
    intro e
    have positive : 1 ≤ (T (p.succAbove i)).d.natAbs := by have hz := C.nonzero (p.succAbove i); omega
    have bigger := Nat.mul_le_mul_left V positive
    have equal := congrArg Int.natAbs e
    simp [tileScale,tileShift,Int.natAbs_mul] at equal
    have s := small j
    omega
  refine ⟨?_,?_,?_,?_,patch_cover C I hp hV⟩
  · rw [Fin.forall_fin_add]
    exact ⟨fun i => by simpa [tileScale,hV.ne'] using C.nonzero (p.succAbove i),
      fun j => by simpa [tileShift] using I.nonzero j⟩
  · rw [Fin.forall_fin_add]
    constructor <;> intro i <;> rw [Fin.forall_fin_add] <;> constructor <;> intro j ne
    · have diff : p.succAbove i ≠ p.succAbove j := fun e => ne (congrArg (Fin.castAdd n) (Fin.succAbove_right_injective e))
      simpa [tileScale,hV.ne'] using C.unique _ _ diff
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
