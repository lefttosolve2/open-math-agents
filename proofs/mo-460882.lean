import OMAStatements.S_mo_460882
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_460882.main := by
  intro Ω _ μ _ bad hbad
  by_contra hcon
  push_neg at hcon
  have hU : (Set.univ : Set Ω) ⊆ ⋃ i, bad i := fun x _ => Set.mem_iUnion.mpr (hcon x)
  have h1 : μ Set.univ ≤ ∑ i, μ (bad i) :=
    (MeasureTheory.measure_mono hU).trans (MeasureTheory.measure_iUnion_fintype_le μ bad)
  have h2 : ∑ i : Fin 100, μ (bad i) ≤ ∑ i : Fin 100, (9:ENNReal)/1000 := Finset.sum_le_sum fun i _ => hbad i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h2
  rw [MeasureTheory.measure_univ] at h1
  have h3 : (100:ENNReal) * ((9:ENNReal)/1000) < 1 := by
    rw [show ((9:ENNReal)/1000) = ((9/1000 : NNReal) : ENNReal) by rw [ENNReal.coe_div (by norm_num)]; norm_num]
    rw [show (100:ENNReal) = ((100:NNReal):ENNReal) by norm_num, ← ENNReal.coe_mul, ← ENNReal.coe_one, ENNReal.coe_lt_coe]
    norm_num
  exact absurd (h1.trans h2) (not_le.mpr h3)
