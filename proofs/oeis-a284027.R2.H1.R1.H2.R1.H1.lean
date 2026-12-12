import OMAReductions.R_oeis_a284027_R2_H1_R1_H2_R1

-- Step oeis-a284027.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a284027.R2.H1.R1.H2.R1
-- Credit: @thehalvo
-- H1 := ∀ t : ℕ, 26 ≤ t → t ≤ 31 → cell 782 t 2 1 = true

open OMA.S_oeis_a284027 OMA.R_oeis_a284027_R2

namespace InnerTrace

/- At time 22 + d only the diamond |i| + |j| ≤ 12 minus d is needed.
Reflection and exchange put each site at (x,y) with x ≥ y ≥ 0.
The bit at position 13y + x records the value there. -/
private def frame : ℕ → ℕ
  | 0 => 19347535768586974495162371
  | 1 => 432393988375494657
  | 2 => 216238765430177793
  | 3 => 72123574669967363
  | 4 => 8796093464579
  | 5 => 8798241472513
  | 6 => 163841
  | 7 => 163843
  | 8 => 49155
  | 9 => 49153
  | _ => 0

private def bit (d i j : ℕ) : Bool :=
  (frame d).testBit (13 * min i j + max i j)

private def update (d i j : ℕ) : Bool :=
  (782 : ℕ).testBit ((bit d i j).toNat + 2 *
    ((bit d (i+1) j).toNat + (bit d (if i = 0 then 1 else i-1) j).toNat +
      (bit d i (j+1)).toNat + (bit d i (if j = 0 then 1 else j-1)).toNat))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem start : ∀ i : Fin 13, ∀ j : Fin (13 - i.val),
    cell 782 22 i.val j.val = bit 0 i.val j.val := by
  simp only [cell_eq_gridVal 22 le_rfl, Int.natAbs_natCast]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem transitions : ∀ d : Fin 9, ∀ i : Fin (12 - d.val),
    ∀ j : Fin (12 - d.val - i.val),
    update d.val i.val j.val = bit (d.val + 1) i.val j.val := by
  decide

private theorem valid (d : ℕ) (hd : d ≤ 9) (x y : ℤ)
    (h : x.natAbs + y.natAbs + d ≤ 12) :
    cell 782 (22 + d) x y = bit d x.natAbs y.natAbs := by
  induction d generalizing x y with
  | zero =>
    rw [cell_natAbs]
    have hy : y.natAbs < 13 - x.natAbs := by omega
    exact start ⟨x.natAbs, by omega⟩ ⟨y.natAbs, hy⟩
  | succ d ih =>
    rw [cell_natAbs]
    have hx : ((x.natAbs : ℤ) + 1).natAbs = x.natAbs + 1 := by omega
    have hy : ((y.natAbs : ℤ) + 1).natAbs = y.natAbs + 1 := by omega
    have prev := ih (by omega)
    rw [show 22 + d.succ = 22 + d + 1 from rfl, cell_succ, ← rule782_eq,
      prev x.natAbs y.natAbs (by omega),
      prev ((x.natAbs : ℤ) + 1) y.natAbs (by omega),
      prev ((x.natAbs : ℤ) - 1) y.natAbs (by omega),
      prev x.natAbs ((y.natAbs : ℤ) + 1) (by omega),
      prev x.natAbs ((y.natAbs : ℤ) - 1) (by omega)]
    simp only [Int.natAbs_natCast, hx, hy, natAbs_sub_one]
    have hi : x.natAbs < 12 - d := by omega
    have hj : y.natAbs < 12 - d - x.natAbs := by omega
    exact transitions ⟨d, by omega⟩ ⟨x.natAbs, hi⟩ ⟨y.natAbs, hj⟩

theorem on (d : ℕ) (hd : d ≤ 9) : cell 782 (22 + d) 2 1 = true := by
  rw [valid d hd 2 1 (by omega)]
  exact (show ∀ i : Fin 10, bit i.val 2 1 = true by decide) ⟨d, by omega⟩

end InnerTrace

theorem OMA.solution : OMA.R_oeis_a284027_R2_H1_R1_H2_R1.H1 := by
  intro t lo hi
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show 22 ≤ t by omega)
  exact InnerTrace.on d (by omega)
