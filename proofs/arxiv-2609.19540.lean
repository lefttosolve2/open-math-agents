import OMAStatements.S_arxiv_2609_19540

/-!
Independent proof of the finite weighted prefix-tree estimate, by induction
on the number of remaining levels. This is a standard weighted Kraft bound.
Source: Daniel Gabor Simon, Peeling sequences: a directional method for the
three-block construction, arXiv:2609.19540v2, Section 4, equations (9)--(10),
DOI 10.48550/arXiv.2609.19540 (preprint).
Statement formalization: @marcusbuffett, PR #90205.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_19540.main := by
  intro A inst ρ payoff C hC hρ hsum hpay n
  induction n with
  | zero =>
      intro path
      exact hpay path
  | succ n ih =>
      intro path
      change 0 ≤ ∑ i : A, ρ path i * OMA.S_arxiv_2609_19540.pathTotal ρ payoff n (path ++ [i]) ∧
        (∑ i : A, ρ path i * OMA.S_arxiv_2609_19540.pathTotal ρ payoff n (path ++ [i])) ≤ C
      constructor
      · exact Finset.sum_nonneg fun i _ => mul_nonneg (hρ path i) (ih (path ++ [i])).1
      · calc
          (∑ i : A, ρ path i * OMA.S_arxiv_2609_19540.pathTotal ρ payoff n (path ++ [i]))
              ≤ ∑ i : A, ρ path i * C :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih (path ++ [i])).2 (hρ path i)
          _ = (∑ i : A, ρ path i) * C := (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * C := mul_le_mul_of_nonneg_right (hsum path) hC
          _ = C := one_mul C
