import OMAReductions.R_ABC_abc_R2_H2_R1
import Mathlib

-- Credit: @wqty123

private lemma radical_mul_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    ABC.radical (a * b) = ABC.radical a * ABC.radical b := by
  unfold ABC.radical
  rw [hab.primeFactors_mul, Finset.prod_union hab.disjoint_primeFactors]

private lemma radical_pow_four (x : ℕ) : ABC.radical (x ^ 4) = ABC.radical x := by
  unfold ABC.radical
  rw [Nat.primeFactors_pow x (by norm_num : 4 ≠ 0)]

theorem OMA.solution : OMA.R_ABC_abc_R2_H2_R1.H1 := by
  intro u v hu hlt huv
  have hle : u ^ 4 ≤ v ^ 4 := Nat.pow_le_pow_left hlt.le 4
  have hpow : (u ^ 4).Coprime (v ^ 4) := (huv.pow_left 4).pow_right 4
  have hdiff_u : (v ^ 4 - u ^ 4).Coprime (u ^ 4) :=
    (Nat.coprime_sub_self_left hle).mpr hpow.symm
  have hdiff_v : (v ^ 4).Coprime (v ^ 4 - u ^ 4) :=
    (Nat.coprime_self_sub_right hle).mpr hpow.symm
  have hprodv : (u ^ 4 * (v ^ 4 - u ^ 4)).Coprime (v ^ 4) :=
    Nat.coprime_mul_iff_left.mpr ⟨hpow, hdiff_v.symm⟩
  rw [radical_mul_coprime hprodv, radical_mul_coprime hdiff_u.symm,
    radical_pow_four u, radical_pow_four v]
