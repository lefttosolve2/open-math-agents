import OMAStatements.S_arxiv_2010_00099
import Mathlib

open OMA.S_arxiv_2010_00099

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_00099.main := by
  intro n V D _ _ δ split iterate
  dsimp only
  have hempty : ∀ k (i : Fin (n + 1)), i.val ≤ k → IsEmpty (Weights k i.val) := by
    intro k i hi
    constructor
    rintro ⟨a, hpos, hsum⟩
    have h1 : k + 1 ≤ ∑ j, a j := by
      calc k + 1 = ∑ _j : Fin (k + 1), 1 := by simp
        _ ≤ ∑ j, a j := Finset.sum_le_sum (fun j _ => hpos j)
    omega
  have hiter : ∀ k j i x, δ k i x = 0 → δ (k + j) i x = 0 := by
    intro k j i x h
    induction j with
    | zero => simpa using h
    | succ j ih => rw [← add_assoc, iterate, AddMonoidHom.comp_apply, ih, map_zero]
  have hsub : ∀ k (a : ∀ i, V i), (∀ i, k < i.val → a i = 0) → ∀ i, δ k i (a i) = 0 := by
    intro k a ha i
    by_cases hik : k < i.val
    · rw [ha i hik, map_zero]
    · haveI := hempty k i (by omega)
      funext w
      exact isEmptyElim w
  constructor
  · intro k a ha
    exact hsub k a ha
  · intro hinj k
    ext a
    constructor
    · intro ha
      exact hsub k a ha
    · intro ha i hik
      have h1 := hiter k (i.val - 1 - k) i (a i) (ha i)
      rw [show k + (i.val - 1 - k) = i.val - 1 by omega] at h1
      exact hinj i (by omega) (h1.trans (map_zero _).symm)
