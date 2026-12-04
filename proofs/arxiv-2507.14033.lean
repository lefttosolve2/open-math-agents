import OMAStatements.S_arxiv_2507_14033
import Mathlib

namespace P2507

lemma grade_eq {I J : Type} [PartialOrder I] [PartialOrder J] [Finite I] [Finite J]
    [GradeMinOrder ℕ I] [GradeMinOrder ℕ J] (e : I ≃o J) :
    ∀ n : ℕ, ∀ x : I, grade ℕ x = n → grade ℕ (e x) = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx
    by_cases hmin : IsMin x
    · have h1 : IsMin (grade ℕ x) := hmin.grade ℕ
      have h2 : IsMin (e x) := fun y hy => by
        have := hmin (show e.symm y ≤ x by simpa using e.symm.monotone hy)
        simpa using e.monotone this
      have h3 : IsMin (grade ℕ (e x)) := h2.grade ℕ
      rw [isMin_iff_eq_bot] at h1 h3
      rw [← hx, h1, h3]
    · rw [not_isMin_iff] at hmin
      obtain ⟨y, hy⟩ := hmin
      obtain ⟨z, -, hz⟩ := exists_le_covBy_of_lt hy
      have g1 := Nat.covBy_iff_add_one_eq.mp (hz.grade ℕ)
      have hez : e z ⋖ e x := (apply_covBy_apply_iff e).mpr hz
      have g2 := Nat.covBy_iff_add_one_eq.mp (hez.grade ℕ)
      have := ih (grade ℕ z) (by omega) z rfl
      omega

end P2507

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_14033.main := by
  intro I J _ _ _ _ _ _ _ _ e
  refine ⟨fun x => (P2507.grade_eq e _ x rfl).symm, ?_⟩
  apply Nat.card_congr
  exact
    { toFun := fun x => ⟨e x.1, by rw [← e.map_top]; exact (apply_covBy_apply_iff e).mpr x.2⟩
      invFun := fun y => ⟨e.symm y.1, by
        rw [← e.symm.map_top]; exact (apply_covBy_apply_iff e.symm).mpr y.2⟩
      left_inv := fun x => by simp
      right_inv := fun y => by simp }

