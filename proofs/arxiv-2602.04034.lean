import OMAStatements.S_arxiv_2602_04034
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_04034.main := by
  intro A R B _ _ _ _ ops k hR n
  classical
  rcases hR n with ⟨t, c, g, hmin, hgen⟩
  refine ⟨t, c, g, hmin, ?_⟩
  intro f x
  let δ : (Fin n → A) → (Fin n → A) → R := fun a y => if y = a then 1 else 0
  have hf : ∀ y : Fin n → A, f y = ∑ a : Fin n → A, δ a y • f a := by
    intro y
    simp [δ]
  calc ∑ i : Fin t, c i • f (g i x)
      = ∑ i : Fin t, c i • ∑ a : Fin n → A, δ a (g i x) • f a := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hf (g i x)]
    _ = ∑ i : Fin t, ∑ a : Fin n → A, (c i * δ a (g i x)) • f a := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [smul_smul]
    _ = ∑ a : Fin n → A, ∑ i : Fin t, (c i * δ a (g i x)) • f a := Finset.sum_comm
    _ = ∑ a : Fin n → A, (∑ i : Fin t, c i • δ a (g i x)) • f a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_smul]
        rfl
    _ = ∑ a : Fin n → A, δ a x • f a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hgen (δ a) x]
    _ = f x := (hf x).symm
