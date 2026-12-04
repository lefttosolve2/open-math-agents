import OMAStatements.S_arxiv_2111_01770
import Mathlib

namespace OMA.S_arxiv_2111_01770

theorem rs (j : ℕ) : rightSquare (2 * j + 1) j = if Even j then 1 else 0 := by
  unfold rightSquare
  have h1 : 2 * j + 1 - j = j + 1 := by omega
  rw [h1, Nat.choose_succ_self_right]
  by_cases hj : Even j
  · have ho : Odd (j + 1) := hj.add_one
    rw [if_pos ⟨by omega, ho⟩, if_pos hj]
    obtain ⟨k, rfl⟩ := hj
    push_cast
    rw [show ((k : ZMod 2) + k + 1) = 2 * k + 1 by ring]
    rw [show (2 : ZMod 2) = 0 from rfl]
    simp
  · have ho : ¬ Odd (j + 1) := by
      rintro ⟨k, hk⟩; exact hj ⟨k, by omega⟩
    rw [if_neg (fun h => ho h.2), if_neg hj]

theorem td (j : ℕ) (x : ZMod 2) : towerDifferential j x = (0, if Even j then x else 0) := by
  unfold towerDifferential
  rw [rs]
  by_cases hj : Even j <;> simp [hj]

theorem mainP :
    (∀ j, rightSquare (2 * j + 1) 1 = 0) ∧
    ∀ j : ℕ, 0 < j →
      (∀ c : ZMod 2, (Even j → c = 0) →
        towerGroup j (c, 0) ∧ towerDifferential j c = 0) ∧
      ∀ z : ZMod 2 × ZMod 2, towerGroup j z → towerDifferential j z.1 = 0 →
        ∃! c : ZMod 2, (Even j → c = 0) ∧
          ∃ x : ZMod 2, z = (c, 0) + towerDifferential j x := by
  refine ⟨fun j => ?_, fun j _ => ?_⟩
  · unfold rightSquare
    rw [if_neg]
    rintro ⟨-, h⟩
    rw [show 2 * j + 1 - 1 = 2 * j by omega] at h
    exact (Nat.not_odd_iff_even.2 (even_two_mul j)) h
  · unfold towerGroup
    simp only [td]
    by_cases hj : Even j
    · simp only [hj, not_true_eq_false, false_imp_iff, true_imp_iff, if_true]
      refine ⟨fun c hc => ⟨trivial, by simp [hc]⟩, ?_⟩
      rintro ⟨z1, z2⟩ hz
      simp at hz
      refine ⟨0, ⟨rfl, z2, ?_⟩, fun c hc => hc.1⟩
      simp [hz]
    · simp only [hj, not_false_eq_true, false_imp_iff, true_imp_iff, if_false]
      refine ⟨fun c => ⟨trivial, rfl⟩, ?_⟩
      rintro ⟨z1, z2⟩ hz2 _
      simp only at hz2
      refine ⟨z1, ⟨trivial, 0, ?_⟩, ?_⟩
      · simp [hz2]
      · rintro c ⟨-, x, hx⟩
        simp only [Prod.mk_add_mk, add_zero, Prod.mk.injEq] at hx
        exact hx.1.symm

end OMA.S_arxiv_2111_01770

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_01770.main :=
  OMA.S_arxiv_2111_01770.mainP
