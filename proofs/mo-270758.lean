import OMAStatements.S_mo_270758
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_270758.main := by
  intro n hn
  have : NeZero n := ⟨by omega⟩
  have hne : (1 : ZMod n) ≠ -1 := fun h => by
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 n).1 (by push_cast; linear_combination h))
    omega
  refine ⟨Finset.card_pair hne, by simp [or_comm], eq_top_iff.2 fun x _ => by
    simpa using AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (show (1 : ZMod n) ∈ ({1, -1} : Finset _) by simp)) x.val, ?_⟩
  rintro B hB ⟨w, hw, hr, hp⟩
  have hc : ∀ i < n - 1, w i = w 0 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have := hw i (by omega)
      have := hw (i + 1) hi
      have := hr i hi
      rw [← ih (by omega)]
      simp at *
      rcases ‹w i = 1 ∨ _› with h | h <;> simp_all
  have h0 : w 0 * w 0 = 1 := by rcases (by simpa using hw 0 (by omega) : w 0 = 1 ∨ w 0 = -1) with h | h <;> simp [h]
  have := Finset.card_le_card_of_injOn (fun j : ℕ => ((j + 1 : ℕ) : ZMod n) * w 0) (s := Finset.range (n - 1)) (t := B)
    (fun j hj => by
      simp at hj
      simpa [Finset.sum_congr rfl fun i (hi : i ∈ Finset.range (j + 1)) => hc i (by simp at hi; omega)] using hp j hj) (fun a ha b hb h => by
      have := congrArg (· * w 0) h
      simp only [mul_assoc, h0, mul_one] at this
      have := congrArg ZMod.val this
      simp at ha hb
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
      omega)
  simp at this
  omega
