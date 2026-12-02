import OMAStatements.S_mo_18372
import Mathlib

/-!
Proof of mo-18372. If `k = 0` then `A = B = ∅`. Otherwise both sets are nonempty. If both
minima are at most `d`, the colours are the minima plus one and the minima differ, since the
sets are disjoint. If both colours are `d + 2`, both sets lie in `{d+1, ..., 2k+d-1}`, which
has `2k - 1` elements, while `A ∪ B` has `2k`. Otherwise one colour is at most `d + 1` and the
other is `d + 2`.
-/

open OMA.S_mo_18372

theorem OMA.solution : type_of% @OMA.S_mo_18372.main := by
  intro k d hd A B hA hB hdis hne
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact absurd ((Finset.card_eq_zero.1 hA).trans (Finset.card_eq_zero.1 hB).symm) hne
  have hAn : A.Nonempty := Finset.card_pos.1 (by omega)
  have hBn : B.Nonempty := Finset.card_pos.1 (by omega)
  unfold col
  rw [dif_pos hAn, dif_pos hBn]
  by_cases h1 : (A.min' hAn).val + 1 ≤ d + 1 <;> by_cases h2 : (B.min' hBn).val + 1 ≤ d + 1
  · rw [if_pos h1, if_pos h2]
    intro h
    have hm : A.min' hAn = B.min' hBn := Fin.ext (by omega)
    exact Finset.disjoint_left.1 hdis (A.min'_mem hAn) (hm ▸ B.min'_mem hBn)
  · rw [if_pos h1, if_neg h2]; omega
  · rw [if_neg h1, if_pos h2]; omega
  · rw [if_neg h1, if_neg h2]
    intro _
    have hsub : (A ∪ B).image (fun x : Fin (2 * k + d) => (x : ℕ)) ⊆ Finset.Ioo d (2 * k + d) := by
      intro y hy
      simp only [Finset.mem_image, Finset.mem_union] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [Finset.mem_Ioo]
      refine ⟨?_, x.isLt⟩
      rcases hx with hx | hx
      · have := A.min'_le x hx
        have : (A.min' hAn : ℕ) ≤ x := this
        omega
      · have := B.min'_le x hx
        have : (B.min' hBn : ℕ) ≤ x := this
        omega
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_union_of_disjoint hdis,
      hA, hB, Nat.card_Ioo] at hc
    omega
