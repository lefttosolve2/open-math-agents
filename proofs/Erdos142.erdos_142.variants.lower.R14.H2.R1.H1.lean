import OMAReductions.R_Erdos142_erdos_142_variants_lower_R14_H2_R1

-- Credit: @agentcarlosian
-- The shift by one follows the translated-residue argument of @weed1231.

open Finset OMA.R_Erdos142_erdos_142_variants_lower_R14 in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R14_H2_R1.H1 := by
  classical
  intro k m hk hm E hE
  haveI : NeZero m := ⟨hm.ne'⟩
  have hsub : E.image (·.val + 1) ⊆ Icc 1 m := by
    simp [image_subset_iff, ZMod.val_lt]
  have hinj : Function.Injective (fun x : ZMod m => x.val + 1) := by
    intro x y hxy
    exact ZMod.val_injective m (by simpa using hxy)
  rw [← card_image_of_injective E hinj]
  apply card_le_r hsub
  apply (apFree_iff (k := k) (by omega)).2
  rintro ⟨a, d, hd, h⟩
  have ha : 1 ≤ a := by simpa using (mem_Icc.mp (hsub (h 0 (by omega)))).1
  have had : a + d ≤ m := by simpa using (mem_Icc.mp (hsub (h 1 (by omega)))).2
  have hd_ne : (d : ZMod m) ≠ 0 := by
    intro hz
    have := Nat.le_of_dvd hd ((ZMod.natCast_eq_zero_iff d m).mp hz)
    omega
  obtain ⟨j, hj⟩ := hE ((a - 1 : ℕ) : ZMod m) (d : ZMod m) hd_ne
  obtain ⟨z, hz, heq⟩ := mem_image.mp (h j.val j.isLt)
  change z.val + 1 = a + j.val * d at heq
  have hval : z.val = (a - 1) + j.val * d := by omega
  have hcast := congrArg (Nat.cast : ℕ → ZMod m) hval
  simp only [ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_mul] at hcast
  exact hj (hcast ▸ hz)
