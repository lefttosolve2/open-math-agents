import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

namespace OMAE142ProdExp

open scoped BigOperators

theorem expand_nonempty : ∀ (k N : ℕ) [NeZero N] (μ : ℕ → ℝ) (χ : AddChar (ZMod N × ZMod N) ℂ) (ε : ℝ),
    0 < ε → ε < ‖𝔼 z, χ z * ((∏ j : Fin k, ((μ (z.1+(j.val : ZMod N)*z.2).val : ℝ):ℂ))-1)‖ →
    ∃ U : Finset (Fin k), U.Nonempty ∧
      ε/(2:ℝ)^k < ‖𝔼 z, χ z * (∏ j ∈ U, (((μ (z.1+(j.val : ZMod N)*z.2).val : ℝ):ℂ)-1))‖ := by
  intro k N _ μ χ ε hε hlt
  let a : ZMod N × ZMod N → Fin k → ℂ :=
    fun z j => ((μ (z.1 + (j.val : ZMod N) * z.2).val : ℝ) : ℂ)
  let T : Finset (Finset (Fin k)) := Finset.univ.erase ∅
  have hexp : ∀ z : ZMod N × ZMod N,
      (∏ j : Fin k, a z j) - 1 = ∑ U ∈ T, ∏ j ∈ U, (a z j - 1) := by
    intro z
    have h1 : ∏ j : Fin k, a z j = ∏ j ∈ (Finset.univ : Finset (Fin k)), (1 + (a z j - 1)) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      ring
    rw [h1, Finset.prod_one_add]
    have h2 : ∑ U ∈ (Finset.univ : Finset (Fin k)).powerset, ∏ j ∈ U, (a z j - 1) =
        (∏ j ∈ (∅ : Finset (Fin k)), (a z j - 1)) +
        ∑ U ∈ ((Finset.univ : Finset (Fin k)).powerset).erase ∅, ∏ j ∈ U, (a z j - 1) :=
      (Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _)).symm
    have hpow : (Finset.univ : Finset (Fin k)).powerset = Finset.univ := by
      ext U; simp
    rw [h2, hpow, Finset.prod_empty]
    change (1 + ∑ U ∈ T, ∏ j ∈ U, (a z j - 1)) - 1 = _
    ring
  have hsum_eq : (𝔼 z : ZMod N × ZMod N, χ z * ((∏ j : Fin k, a z j) - 1)) =
      ∑ U ∈ T, (𝔼 z : ZMod N × ZMod N, χ z * ∏ j ∈ U, (a z j - 1)) := by
    simp_rw [hexp, Finset.mul_sum]
    exact Finset.expect_sum_comm _ _ _
  have hnorm : ‖𝔼 z : ZMod N × ZMod N, χ z * ((∏ j : Fin k, a z j) - 1)‖ ≤
      ∑ U ∈ T, ‖𝔼 z : ZMod N × ZMod N, χ z * ∏ j ∈ U, (a z j - 1)‖ := by
    rw [hsum_eq]
    exact norm_sum_le _ _
  by_contra hno
  push_neg at hno
  have hbound : ∑ U ∈ T, ‖𝔼 z : ZMod N × ZMod N, χ z * ∏ j ∈ U, (a z j - 1)‖ ≤
      ∑ _U ∈ T, (ε / (2 : ℝ) ^ k) :=
    Finset.sum_le_sum fun U hU => hno U (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hU).1)
  rw [Finset.sum_const, nsmul_eq_mul] at hbound
  have hcard : (T.card : ℝ) < (2 : ℝ) ^ k := by
    have hc : T.card = 2 ^ k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
        Fintype.card_fin]
    have hpos2 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    have hltN : T.card < 2 ^ k := by omega
    exact_mod_cast hltN
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hstrict : (T.card : ℝ) * (ε / (2 : ℝ) ^ k) < ε := by
    calc (T.card : ℝ) * (ε / (2 : ℝ) ^ k)
        < (2 : ℝ) ^ k * (ε / (2 : ℝ) ^ k) := mul_lt_mul_of_pos_right hcard (div_pos hε h2pos)
      _ = ε := mul_div_cancel₀ ε h2pos.ne'
  linarith

end OMAE142ProdExp

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 :=
  OMAE142ProdExp.expand_nonempty
