import OMAStatements.S_mo_443967
import Mathlib

-- Problem: mo-443967, a homomorphism to an abelian group is trivial on the commutator subgroup
-- Upstream: formal-conjectures statements/mo-443967.lean:0 (declaration OMA.S_mo_443967.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_443967.main := by
  intro G A _ _ χ g hg
  exact MonoidHom.mem_ker.mp (Abelianization.commutator_subset_ker χ hg)
