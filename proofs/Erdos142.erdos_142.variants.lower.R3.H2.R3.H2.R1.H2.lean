import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1

/-! Comparison of the cyclic extremal function with the interval one.
A set E in ZMod p is shifted into the interval 1..p through x maps to x.val + 1.
An integer progression of positive difference inside 1..p has difference below p,
so it reduces to a progression mod p with nonzero difference. -/

namespace OMA.Helpers

open Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R3

theorem e142_cyclic_card_le_interval_r (k p : ℕ) (hk : 2 ≤ k) (hp : 0 < p)
    (E : Finset (ZMod p))
    (hE : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) :
    E.card ≤ r k p := by
  haveI : NeZero p := ⟨by omega⟩
  let shiftVal : ZMod p → ℕ := fun x => x.val + 1
  have hinj : Function.Injective shiftVal := by
    intro x y hxy
    apply ZMod.val_injective p
    have hxy' : x.val + 1 = y.val + 1 := hxy
    omega
  let S : Finset ℕ := E.image shiftVal
  have hS : S ⊆ Finset.Icc 1 p := by
    intro y hy
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
    have hlt := ZMod.val_lt x
    exact Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 x.val, hlt⟩
  have hno : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
    rintro ⟨a, d, hd, hmem⟩
    have hmem' : ∀ i < k, ∃ x ∈ E, x.val + 1 = a + i * d := by
      intro i hi
      obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (hmem i hi)
      exact ⟨x, hx, he⟩
    obtain ⟨x0, -, h0⟩ := hmem' 0 (by omega)
    obtain ⟨x1, -, h1⟩ := hmem' (k - 1) (by omega)
    have hx1 := ZMod.val_lt x1
    rw [Nat.zero_mul, Nat.add_zero] at h0
    have ha : 1 ≤ a := by omega
    have hkd : d ≤ (k - 1) * d := Nat.le_mul_of_pos_left d (by omega)
    have hdp : d < p := by omega
    apply hE
    refine ⟨((a - 1 : ℕ) : ZMod p), (d : ZMod p), ?_, ?_⟩
    · intro h
      rw [ZMod.natCast_eq_zero_iff] at h
      have hle := Nat.le_of_dvd hd h
      omega
    · intro i hi
      obtain ⟨x, hx, he⟩ := hmem' i hi
      have hval : x.val = a - 1 + i * d := by omega
      have hcast : ((x.val : ℕ) : ZMod p) = ((a - 1 + i * d : ℕ) : ZMod p) := by
        rw [hval]
      rw [ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_mul] at hcast
      rw [← hcast]
      exact hx
  have hcard : S.card = E.card := Finset.card_image_of_injective E hinj
  rw [← hcard]
  exact card_le_r hS ((apFree_iff (by omega)).mpr hno)

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1.H2 := by
  intro k p hk hp E hE
  exact OMA.Helpers.e142_cyclic_card_le_interval_r k p hk hp E hE
-- Re-run after the statement or reduction merged upstream.
