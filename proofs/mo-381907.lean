import OMAStatements.S_mo_381907
import Mathlib

namespace OMA.B381907

theorem sum7 : ∀ a : Fin 4, ∑ i : Fin 4, (if i = a then 1 else 2 : ℕ) = 7 := by
  decide

end OMA.B381907

open OMA.S_mo_381907 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_381907.main := by
  rintro n hn ⟨c, hp, heq⟩
  have hhub : ∀ x : Fin (n + 1), c x = c 0 → x = 0 := by
    intro x hx
    by_contra hne
    exact hp x 0 ⟨hne, Or.inr (Or.inl (by simp))⟩ hx
  have hub : (univ.filter fun v => c v = c 0).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rw [hhub a ha, hhub b hb]
  have hall : ∀ i : Fin 4, (univ.filter fun v => c v = i).card ≤ 2 := by
    intro i
    have := heq i (c 0)
    omega
  have hsum : (univ : Finset (Fin (n + 1))).card =
      ∑ i ∈ (univ : Finset (Fin 4)), (univ.filter fun v => c v = i).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  have hle : ∑ i ∈ (univ : Finset (Fin 4)), (univ.filter fun v => c v = i).card ≤
      ∑ i : Fin 4, (if i = c 0 then 1 else 2 : ℕ) := by
    apply Finset.sum_le_sum
    intro i _
    split_ifs with h
    · rw [h]
      exact hub
    · exact hall i
  rw [OMA.B381907.sum7] at hle
  omega
