import OMAStatements.S_arxiv_2610_19010

/-!
# arxiv-2610.19010, Lemma 5: the normalized rising factorials

`r k 0 = (∏_{i<k} (i + 1)) / k! = 1`. For the difference, write `Π = ∏_{i<k} (x + i + 1)`:
then `∏_{i<k+1} (x + i + 1) = Π (x + k + 1)` and `∏_{i<k+1} ((x - 1) + i + 1) = x Π`, so the
difference is `Π (k + 1) / (k + 1)! = Π / k! = r k x`.
-/

-- Problem: arXiv 2610.19010, Lemma 5 (a sharp discrete Sobolev inequality)
-- Credit: @SulkBash

open OMA.S_arxiv_2610_19010 Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_19010.main := by
  intro k
  constructor
  · unfold r
    have h : ∏ i ∈ range k, ((0 : ℝ) + (i : ℝ) + 1) = (k.factorial : ℝ) := by
      rw [← Finset.prod_range_add_one_eq_factorial]
      push_cast
      refine Finset.prod_congr rfl fun i _ => ?_
      ring
    rw [h, div_self (by exact_mod_cast (Nat.factorial_pos k).ne')]
  · intro x
    unfold r
    set PP := ∏ i ∈ range k, (x + (i : ℝ) + 1) with hPP
    have h1 : ∏ i ∈ range (k + 1), (x + (i : ℝ) + 1) = PP * (x + k + 1) := by
      rw [prod_range_succ]
    have h2 : ∏ i ∈ range (k + 1), (x - 1 + (i : ℝ) + 1) = PP * x := by
      rw [prod_range_succ']
      congr 1
      · rw [hPP]
        refine prod_congr rfl fun i _ => ?_
        push_cast
        ring
      · push_cast; ring
    rw [h1, h2, Nat.factorial_succ]
    have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    push_cast
    field_simp
    ring
