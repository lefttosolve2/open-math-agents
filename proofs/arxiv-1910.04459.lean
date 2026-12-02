import OMAStatements.S_arxiv_1910_04459

/-!
Proof of Lemma 3.2 of arXiv:1910.04459 by comparing multiplicities: the multiplicity of `n` in
`(A - B) + (A ∩ B).map (· + s)` is `(a n - b n) + min (a (n - s)) (b (n - s))`, and the two
compositions return the original counts by a case split that `omega` settles.
-/

namespace OMA.P_arxiv_1910_04459

open OMA.S_arxiv_1910_04459

/-- The common shape of `up` and `down`. -/
def sh (A B : Multiset ℤ) (s : ℤ) : Multiset ℤ := (A - B) + (A ∩ B).map (fun x => x + s)

lemma count_map_shift (M : Multiset ℤ) (s n : ℤ) :
    Multiset.count n (M.map (fun x => x + s)) = Multiset.count (n - s) M := by
  have h : n = (n - s) + s := by ring
  conv_lhs => rw [h]
  exact Multiset.count_map_eq_count' (fun x => x + s) M (add_left_injective s) (n - s)

lemma count_sh (A B : Multiset ℤ) (s n : ℤ) :
    Multiset.count n (sh A B s) =
      (Multiset.count n A - Multiset.count n B) +
        min (Multiset.count (n - s) A) (Multiset.count (n - s) B) := by
  unfold sh
  rw [Multiset.count_add, Multiset.count_sub, count_map_shift, Multiset.count_inter]

lemma sh_sh (A B : Multiset ℤ) (s : ℤ) : sh (sh A B s) (sh B A s) (-s) = A := by
  ext n
  rw [count_sh, count_sh, count_sh, count_sh, count_sh]
  have e : n - -s - s = n := by ring
  rw [e]
  omega

lemma up_eq (A B : Multiset ℤ) : up A B = sh A B 1 := rfl

lemma down_eq (A B : Multiset ℤ) : down A B = sh A B (-1) := by
  unfold down sh
  congr 2

end OMA.P_arxiv_1910_04459

open OMA.S_arxiv_1910_04459 OMA.P_arxiv_1910_04459 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_04459.main := by
  intro A B C D
  simp only [up_eq, down_eq]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨(sh_sh A B 1).symm, (sh_sh B A 1).symm⟩
  · rintro ⟨rfl, rfl⟩
    have h1 := sh_sh C D (-1)
    have h2 := sh_sh D C (-1)
    rw [neg_neg] at h1 h2
    exact ⟨h1.symm, h2.symm⟩
