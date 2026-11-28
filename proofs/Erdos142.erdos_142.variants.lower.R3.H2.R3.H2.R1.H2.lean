import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1

/-! Lift `E ⊆ ZMod p` to `S = {val e + 1} ⊆ [1, p]`, a set of the same size. An integer progression
`a, a + d, …` (with `d > 0`, `k ≥ 2`) inside `[1, p]` has `0 < d < p`, so its reduction mod `p` is a
progression of `E` with nonzero difference; hence `S` is `k`-progression free and `|E| = |S| ≤ r k p`
(`apFree_iff`, `card_le_r` from the merged reduction `Erdos142.erdos_142.variants.lower.R3`). -/

open Erdos142 in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1.H2 := by
  intro k p hk hp E hE
  have : NeZero p := ⟨by omega⟩
  classical
  let f : ZMod p → ℕ := fun e => e.val + 1
  have hinj : Set.InjOn f (E : Set (ZMod p)) := by
    intro x _ y _ hxy
    exact ZMod.val_injective p (by simpa [f] using hxy)
  let S : Finset ℕ := E.image f
  have hcard : S.card = E.card := Finset.card_image_of_injOn hinj
  have hS : S ⊆ Finset.Icc 1 p := by
    intro z hz
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hz
    have := ZMod.val_lt e
    simp only [Finset.mem_Icc, f]; omega
  have hfree : (S : Set ℕ).IsAPOfLengthFree k := by
    rw [OMA.R_Erdos142_erdos_142_variants_lower_R3.apFree_iff (by omega)]
    rintro ⟨a, d, hd, hmem⟩
    have hmem' : ∀ i < k, ∃ e ∈ E, e.val + 1 = a + i * d := by
      intro i hi
      obtain ⟨e, he, hfe⟩ := Finset.mem_image.mp (hmem i hi)
      exact ⟨e, he, hfe⟩
    obtain ⟨e0, -, he0⟩ := hmem' 0 (by omega)
    obtain ⟨e1, -, he1⟩ := hmem' (k - 1) (by omega)
    have hv1 := ZMod.val_lt e1
    have ha : 1 ≤ a := by simp at he0; omega
    have hdp : d < p := by
      have : 1 * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
      omega
    apply hE
    refine ⟨((a - 1 : ℕ) : ZMod p), (d : ZMod p), ?_, ?_⟩
    · intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      exact absurd (Nat.le_of_dvd hd h0) (by omega)
    · intro i hi
      obtain ⟨e, he, hfe⟩ := hmem' i hi
      have hval : ((a - 1 + i * d : ℕ) : ZMod p) = e := by
        rw [show a - 1 + i * d = e.val by omega, ZMod.natCast_zmod_val]
      have hx : ((a - 1 : ℕ) : ZMod p) + (i : ZMod p) * (d : ZMod p) = e := by
        rw [← hval]; push_cast; ring
      rw [hx]; exact he
  rw [← hcard]
  exact OMA.R_Erdos142_erdos_142_variants_lower_R3.card_le_r hS hfree
