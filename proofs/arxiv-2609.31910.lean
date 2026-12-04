import OMAStatements.S_arxiv_2609_31910

open Polynomial
open scoped BigOperators

namespace OMA

private theorem valuation_eval_eq_pow_of_coeff_le_one
    {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F Γ) {f : F} (hf : 1 < v f) (P : F[X])
    (hcoeff : ∀ i, v (P.coeff i) ≤ 1) (hlead : v P.leadingCoeff = 1) :
    v (P.eval f) = v f ^ P.natDegree := by
  have heval : P.eval f = ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * f ^ i := by
    simpa only [eval_finsetSum, eval_monomial] using
      congrArg (fun Q : F[X] => Q.eval f) P.as_sum_range
  have hterm : v (P.coeff P.natDegree * f ^ P.natDegree) = v f ^ P.natDegree := by
    rw [v.map_mul, v.map_pow, coeff_natDegree, hlead, one_mul]
  rw [heval, ← hterm]
  apply v.map_sum_eq_of_lt (by simp)
  intro i hi
  have hlt : i < P.natDegree := by
    simpa only [Finset.mem_sdiff, Finset.mem_range, Nat.lt_add_one_iff, Finset.mem_singleton,
      ← lt_iff_le_and_ne] using hi
  rw [hterm, v.map_mul, v.map_pow]
  calc
    v (P.coeff i) * v f ^ i ≤ 1 * v f ^ i :=
      mul_le_mul_of_nonneg_right (hcoeff i) zero_le
    _ = v f ^ i := one_mul _
    _ < v f ^ P.natDegree := pow_lt_pow_right₀ hf hlt

end OMA

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31910.main := by
  intro F Γ _ _ v f hf
  constructor
  · intro G H hG hH hGlead hHlead
    have hne : v f ≠ 0 := (zero_le_one.trans_lt hf).ne'
    rw [v.map_div, valuation_eval_eq_pow_of_coeff_le_one v hf G hG hGlead,
      valuation_eval_eq_pow_of_coeff_le_one v hf H hH hHlead,
      zpow_natCast_sub_natCast₀ hne]
  · intro k _ G hdeg hmem
    have hG : G ≠ 0 := by
      intro h
      simp [h] at hdeg
    have hval : 1 < v (G.aeval f : F) := by
      rw [valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X f hf hG]
      exact one_lt_pow₀ hf hdeg.ne'
    have hle : v (G.aeval f : F) ≤ 1 :=
      Valuation.IsTrivialOn.valuation_algebraMap_le_one v (⟨G.aeval f, hmem⟩ : k)
    exact hval.not_ge hle
