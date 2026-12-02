import OMAStatements.S_arxiv_1910_04459
import Mathlib

open OMA.S_arxiv_1910_04459

namespace OMA.X_arxiv_1910_04459

private def step (k : ℤ) (A B : Multiset ℤ) : Multiset ℤ :=
  (A - B) + (A ∩ B).map (fun x => x + k)

private theorem count_step (k i : ℤ) (A B : Multiset ℤ) :
    (step k A B).count i =
      A.count i - B.count i + min (A.count (i-k)) (B.count (i-k)) := by
  have hmap : ((A ∩ B).map (fun x => x + k)).count i = (A ∩ B).count (i-k) := by
    have h := Multiset.count_map_eq_count' (· + k) (A ∩ B)
      (fun a b h => add_right_cancel h) (i-k)
    simpa only [sub_add_cancel] using h
  simp [step, Multiset.count_sub, Multiset.count_inter, hmap]

private theorem inverse_step (k : ℤ) (A B : Multiset ℤ) :
    step (-k) (step k A B) (step k B A) = A := by
  ext i
  simp only [count_step, sub_neg_eq_add, add_sub_cancel_right]
  rw [min_comm (B.count (i-k)) (A.count (i-k))]
  omega

end OMA.X_arxiv_1910_04459

open OMA.X_arxiv_1910_04459 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_04459.main := by
  intro A B C D
  have hdown (V W : Multiset ℤ) : down V W = step (-1) V W := by
    simp only [down, step, sub_eq_add_neg]
  change (C = step 1 A B ∧ D = step 1 B A) ↔ _
  simp only [hdown]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨(inverse_step 1 A B).symm, (inverse_step 1 B A).symm⟩
  · rintro ⟨rfl, rfl⟩
    simpa only [neg_neg] using
      And.intro (inverse_step (-1) C D).symm (inverse_step (-1) D C).symm
