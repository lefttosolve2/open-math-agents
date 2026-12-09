import OMAStatements.S_arxiv_1910_04459
import Mathlib

open OMA.S_arxiv_1910_04459

lemma OMA.cnt_shift (s : Multiset ℤ) (c n : ℤ) :
    (s.map (fun x => x + c)).count n = s.count (n - c) := by
  have := Multiset.count_map_eq_count' (fun x => x + c) s (add_left_injective c) (n - c)
  simpa using this

lemma OMA.cnt_up (A B : Multiset ℤ) (n : ℤ) :
    (up A B).count n
      = (A.count n - B.count n) + min (A.count (n-1)) (B.count (n-1)) := by
  simp [up, Multiset.count_add, Multiset.count_sub,
    Multiset.count_inter, OMA.cnt_shift]

lemma OMA.cnt_down (A B : Multiset ℤ) (n : ℤ) :
    (down A B).count n
      = (A.count n - B.count n) + min (A.count (n+1)) (B.count (n+1)) := by
  have h := OMA.cnt_shift (A ∩ B) (-1) n
  simp only [sub_neg_eq_add] at h
  simp only [down, Multiset.count_add, Multiset.count_sub,
    Multiset.count_inter]
  rw [show (fun x : ℤ => x - 1) = (fun x => x + -1) by funext x; ring, h, Multiset.count_inter]

lemma OMA.down_up (A B : Multiset ℤ) :
    down (up A B)
      (up B A) = A := by
  ext n
  rw [OMA.cnt_down, OMA.cnt_up, OMA.cnt_up, OMA.cnt_up, OMA.cnt_up]
  simp only [add_sub_cancel_right]
  omega

lemma OMA.up_down (C D : Multiset ℤ) :
    up (down C D)
      (down D C) = C := by
  ext n
  rw [OMA.cnt_up, OMA.cnt_down, OMA.cnt_down, OMA.cnt_down, OMA.cnt_down]
  simp only [sub_add_cancel]
  omega

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_04459.main := by
  intro A B C D
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨(OMA.down_up A B).symm, (OMA.down_up B A).symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨(OMA.up_down C D).symm, (OMA.up_down D C).symm⟩
