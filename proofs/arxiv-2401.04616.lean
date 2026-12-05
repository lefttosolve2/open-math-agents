import OMAStatements.S_arxiv_2401_04616
import Mathlib

/-!
After unfolding the definitions, both sides are the same combination of the weights
`weight i`, `weight j` and of the monomials `psi` at the shifts `-3`, `-2`, `-1`, `0`, `1`, so
the identity holds in the commutative group of monomials. The hypothesis on `q` is not needed.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_04616.main := by
  intro I _ G _ q a _ i
  simp only [OMA.S_arxiv_2401_04616.rootMonomial, OMA.S_arxiv_2401_04616.y,
    OMA.S_arxiv_2401_04616.simpleRoot, OMA.S_arxiv_2401_04616.tildePsi,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [show ((-1 : ℤ) - 1 - 1) = -3 by norm_num, show ((-1 : ℤ) - 1 + 1) = -1 by norm_num,
    show ((-1 : ℤ) + 1 - 1) = -1 by norm_num, show ((-1 : ℤ) + 1 + 1) = 1 by norm_num,
    show ((-1 : ℤ) - 1) = -2 by norm_num, show ((-1 : ℤ) + 1) = 0 by norm_num,
    show ((0 : ℤ) - 1) = -1 by norm_num, show ((0 : ℤ) + 1) = 1 by norm_num,
    show ((-3 : ℤ) + 1) = -2 by norm_num]
  abel
