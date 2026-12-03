import OMAStatements.S_oeis_a105876
import Mathlib.Tactic

open OMA.S_oeis_a105876
namespace D7Artin105876

lemma minus_four_maximal (k : ℕ) (b : ℤ) (he : b^k = -4) : k ≤ 1 := by
  have hab : b.natAbs^k = 4 := by
    have hh := congrArg Int.natAbs he
    simpa using hh
  have hb : 2 ≤ b.natAbs := by
    by_contra hh
    have hb' : b.natAbs ≤ 1 := by omega
    have hp := Nat.pow_le_pow_left hb' k
    simp only [one_pow, hab] at hp
    omega
  have hk : k < 3 := by
    by_contra hh
    have hk' : 3 ≤ k := by omega
    have hp : 8 ≤ b.natAbs^k := calc
      8 = 2^3 := by norm_num
      _ ≤ b.natAbs^3 := Nat.pow_le_pow_left hb 3
      _ ≤ b.natAbs^k := Nat.pow_le_pow_right (by omega) hk'
    omega
  interval_cases k
  · norm_num at he
  · omega
  · nlinarith [sq_nonneg b]

lemma factor_one : artinFactor 1 = artinConstant := by
  unfold artinFactor artinConstant
  congr 1
  funext q
  rw [if_neg q.property.not_dvd_one]

lemma density : artinDensity 1 (-1) = artinConstant := by
  norm_num [artinDensity, factor_one]

lemma root : ArtinConjecture →
      Asymptotics.IsEquivalent Filter.atTop (fun N : ℕ => (count (-4) N : ℝ))
        (fun N : ℕ => artinConstant * (Nat.primeCounting N : ℝ)) := by
  intro hc
  have hh := hc (-4) 1 (-1) 2
    (by norm_num) (by rintro ⟨b,hb⟩; nlinarith [sq_nonneg b])
    ⟨-4, by norm_num⟩
    (fun k ⟨b,hb⟩ => minus_four_maximal k b hb)
    (isUnit_neg_one.squarefree) (by norm_num)
  simpa only [density] using hh

end D7Artin105876

theorem OMA.solution : type_of% @OMA.S_oeis_a105876.main := D7Artin105876.root
