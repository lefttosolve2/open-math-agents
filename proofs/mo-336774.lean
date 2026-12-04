import OMAStatements.S_mo_336774
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_336774.main := by
  intro E _ _ U hopen h0 hc hb
  have hnhds : U ∈ nhds (0 : E) := hopen.mem_nhds h0
  have habs : Absorbent ℝ U := absorbent_nhds_zero hnhds
  have hvb : Bornology.IsVonNBounded ℝ U := NormedSpace.isVonNBounded_of_isBounded ℝ hb
  refine ⟨continuous_gauge hc hnhds, fun x => ⟨gauge_nonneg x, gauge_eq_zero habs hvb⟩,
    fun r x hr => ?_, fun x y => gauge_add_le hc habs x y,
    setOfPred_gauge_lt_one_eq_self_of_isOpen hc h0 hopen⟩
  rw [gauge_smul_of_nonneg hr x, smul_eq_mul]
