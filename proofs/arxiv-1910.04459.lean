import OMAStatements.S_arxiv_1910_04459
import Mathlib

-- Lemma 3.2 of Seung Jin Lee, Crystal structure on King tableaux and semistandard
-- oscillating tableaux (arXiv:1910.04459).
--
-- Both directions are proved pointwise on multiplicities. Writing a = A.count x and
-- b = B.count x, the multiplicity of x in A up B is (a - b) + min (A.count (x-1))
-- (B.count (x-1)), so the two multisets C = A up B and D = B up A carry the same
-- truncated difference at x and the same minimum at x + 1; feeding those into down
-- cancels the difference and recovers a. The reverse direction is the same computation
-- with the shift reversed.

lemma cnt_shift_up (s : Multiset ℤ) (x : ℤ) :
    Multiset.count x (s.map (fun t => t + 1)) = Multiset.count (x - 1) s := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
      rcases eq_or_ne x (a + 1) with e | e
      · subst e
        simp [ih]
      · have h1 : x - 1 ≠ a := by omega
        simp [e, h1, ih]

lemma cnt_shift_down (s : Multiset ℤ) (x : ℤ) :
    Multiset.count x (s.map (fun t => t - 1)) = Multiset.count (x + 1) s := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
      rcases eq_or_ne x (a - 1) with e | e
      · subst e
        simp [ih]
      · have h1 : x + 1 ≠ a := by omega
        simp [e, h1, ih]

theorem down_up_pair (A B : Multiset ℤ) :
    A = OMA.S_arxiv_1910_04459.down (OMA.S_arxiv_1910_04459.up A B)
        (OMA.S_arxiv_1910_04459.up B A) := by
  refine Multiset.ext.mpr fun x => ?_
  simp only [OMA.S_arxiv_1910_04459.down, OMA.S_arxiv_1910_04459.up, Multiset.count_add,
    Multiset.count_sub, Multiset.count_inter, cnt_shift_up, cnt_shift_down,
    Int.add_sub_cancel]
  omega

theorem up_down_pair (C D : Multiset ℤ) :
    C = OMA.S_arxiv_1910_04459.up (OMA.S_arxiv_1910_04459.down C D)
        (OMA.S_arxiv_1910_04459.down D C) := by
  refine Multiset.ext.mpr fun x => ?_
  simp only [OMA.S_arxiv_1910_04459.down, OMA.S_arxiv_1910_04459.up, Multiset.count_add,
    Multiset.count_sub, Multiset.count_inter, cnt_shift_up, cnt_shift_down,
    Int.sub_add_cancel]
  omega

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_04459.main := by
  intro A B C D
  constructor
  · rintro ⟨hC, hD⟩
    subst hC
    subst hD
    exact ⟨down_up_pair A B, down_up_pair B A⟩
  · rintro ⟨hA, hB⟩
    subst hA
    subst hB
    exact ⟨up_down_pair C D, up_down_pair D C⟩
