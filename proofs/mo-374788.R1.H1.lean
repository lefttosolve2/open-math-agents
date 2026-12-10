import OMAReductions.R_mo_374788_R1

-- Problem: mo-374788.R1.H1 (the finite range in the Ordowski order-lifting question)
-- Credit: @vincentkoc

namespace OrdowskiFinite

/-- The offset is two, so the list covers exactly the integers from 2 to 4000. -/
private def passes (i : ℕ) : Bool :=
  let n := i + 2
  (2 ^ (n - 1) - 1) % n ^ 3 != 0

set_option maxRecDepth 16000 in
private theorem checked_range : (List.range 3999).all passes = true := by
  decide +kernel

theorem cube_not_dvd {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 4000) : ¬ n ^ 3 ∣ 2 ^ (n - 1) - 1 := by
  have mem : n - 2 ∈ List.range 3999 := List.mem_range.mpr (by omega)
  have test := List.all_eq_true.mp checked_range (n - 2) mem
  simp only [passes, Nat.sub_add_cancel lo, bne_iff_ne] at test
  exact fun h => test (Nat.mod_eq_zero_of_dvd h)

end OrdowskiFinite

theorem OMA.solution : OMA.R_mo_374788_R1.H1 := by
  intro p hp _ hle
  exact OrdowskiFinite.cube_not_dvd hp.two_le hle
