import OMAStatements.S_mo_187286

namespace OMA_Helpers

open Polynomial OMA.S_mo_187286

private def threshold (k : ℕ) (o : Option ℤ[X]) : Transducer where
  states := k + 1
  start := ⟨0, Nat.succ_pos k⟩
  step s bit := ⟨min k (2 * s.val + bit.toNat), Nat.lt_succ_of_le (min_le_left _ _)⟩
  output s := if k ≤ s.val then o else none

private theorem le_magnitude (bits : List Bool) (a : ℕ) : a ≤ magnitude a bits := by
  induction bits generalizing a with
  | nil => exact le_rfl
  | cons bit bits ih =>
    exact le_trans (by omega : a ≤ 2 * a + bit.toNat) (ih _)

private theorem threshold_run (k : ℕ) (o : Option ℤ[X]) (bits : List Bool)
    (s : Fin (threshold k o).states) :
    (threshold k o).runFrom s bits =
      (if k ≤ magnitude s.val bits then o else none, bits.length) := by
  induction bits generalizing s with
  | nil => rfl
  | cons bit bits ih =>
    rw [Transducer.runFrom, ih]
    change ((if k ≤ magnitude (min k (2 * s.val + bit.toNat)) bits then o else none),
      bits.length + 1) =
      ((if k ≤ magnitude (2 * s.val + bit.toNat) bits then o else none), bits.length + 1)
    by_cases hk : k ≤ 2 * s.val + bit.toNat
    · rw [min_eq_left hk, if_pos (le_magnitude bits k),
        if_pos (hk.trans (le_magnitude bits _))]
    · rw [min_eq_right (by omega : 2 * s.val + bit.toNat ≤ k)]

end OMA_Helpers

open OMA.S_mo_187286 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_187286.main := by
  classical
  intro f g _
  by_cases hex : ∃ B, ∃ h, BoundedWitness f g B h
  · obtain ⟨h, hh⟩ := Nat.find_spec hex
    refine ⟨threshold (Nat.find hex) (some h), ?_⟩
    intro bits
    rw [threshold_run]
    change bits.length = bits.length ∧
      (∀ h', (if Nat.find hex ≤ magnitude 0 bits then some h else none) = some h' →
        BoundedWitness f g (magnitude 0 bits) h') ∧
      ((if Nat.find hex ≤ magnitude 0 bits then some h else none) = none ↔
        ¬ ∃ h', BoundedWitness f g (magnitude 0 bits) h')
    by_cases hb : Nat.find hex ≤ magnitude 0 bits
    · have hw : BoundedWitness f g (magnitude 0 bits) h :=
        ⟨fun i => (hh.1 i).trans hb, hh.2⟩
      simp [hb, hw, show ∃ h', BoundedWitness f g (magnitude 0 bits) h' from ⟨h, hw⟩]
    · have hn : ¬ ∃ h', BoundedWitness f g (magnitude 0 bits) h' :=
        fun hw => hb (Nat.find_min' hex hw)
      simp [hb, hn]
  · refine ⟨threshold 0 none, ?_⟩
    intro bits
    rw [threshold_run]
    have hn : ¬ ∃ h, BoundedWitness f g (magnitude 0 bits) h :=
      fun hw => hex ⟨_, hw⟩
    simp [hn]
