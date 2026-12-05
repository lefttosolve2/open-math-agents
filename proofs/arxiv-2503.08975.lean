import OMAStatements.S_arxiv_2503_08975
import Mathlib

/-!
The three claims are statements about explicit finite sets of natural numbers below 192.
Disjointness, the equality of the complement with the list of the Remark and the cardinality
are all decidable, and the kernel evaluates them directly.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_08975.main := by
  decide +kernel
