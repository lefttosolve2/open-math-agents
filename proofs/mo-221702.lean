import OMAStatements.S_mo_221702

open OMA.S_mo_221702

theorem OMA.solution : type_of% @OMA.S_mo_221702.main := by
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hi : (2 : ZMod 17)⁻¹ = 9 := by
    apply inv_eq_of_mul_eq_one_right
    decide
  have hv : valueSet 17 (2 : ZMod 17) =
      (Finset.range 17).image (fun n => (2^n + 9^n) % 17) := by
    rw [valueSet, hi]
    congr 1
    funext n
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using
      (ZMod.val_natCast 17 (2^n + 9^n))
  have h : valueSet 17 (2 : ZMod 17) = {2, 11, 0, 6, 15} := by rw [hv]; decide
  exact ⟨h, by rw [fp, h]; decide⟩
