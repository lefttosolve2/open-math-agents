import OMAStatements.S_mo_336774
import Mathlib
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_336774.main := by
  intro E _ _ U hU h0 hconv hbdd
  have hnhds : U ∈ 𝓝 (0 : E) := hU.mem_nhds h0
  have habs : Absorbent ℝ U := absorbent_nhds_zero hnhds
  have hvb : Bornology.IsVonNBounded ℝ U := (NormedSpace.isVonNBounded_iff ℝ).2 hbdd
  refine ⟨continuous_gauge hconv hnhds, fun x => ⟨gauge_nonneg x, gauge_eq_zero habs hvb⟩,
    fun r x hr => by rw [gauge_smul_of_nonneg hr, smul_eq_mul], fun x y => gauge_add_le hconv habs x y,
    setOfPred_gauge_lt_one_eq_self_of_isOpen hconv h0 hU⟩
