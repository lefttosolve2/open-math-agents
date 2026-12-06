import OMAStatements.S_arxiv_2312_02100
import Mathlib

/-!
# Proof of arXiv:2312.02100 Lemma 4.6(ii)

In any ring `R` of prime characteristic `p`, if `t, D, B : R` pairwise commute and `D ^ p = D`,
then `(t * D + B) ^ p = t ^ p * D + B ^ p` (Frobenius for commuting elements plus `D ^ p = D`),
and subtracting `t ^ (p - 1) * (t * D + B)` leaves `B ^ p - t ^ (p - 1) * B`.
-/

namespace OMA.Arxiv231202100

private lemma commute_add_pow_char {R : Type*} [Ring R] (p : ℕ) (hp : p.Prime) [CharP R p]
    {x y : R} (hxy : Commute x y) :
    (x + y) ^ p = x ^ p + y ^ p := by
  rw [hxy.add_pow p]
  have hp_pos : 0 < p := hp.pos
  have hsplit : p = (p - 1) + 1 := (Nat.sub_add_cancel hp_pos).symm
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self, pow_zero, mul_one]
  conv_lhs =>
    arg 1
    rw [hsplit]
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero, ← hsplit]
  have hmid : ∑ k ∈ Finset.range (p - 1), x ^ (k + 1) * y ^ (p - (k + 1)) * ↑(p.choose (k + 1)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro k hk
    rw [Finset.mem_range] at hk
    have hk_lt : k + 1 < p := by omega
    have hdvd : p ∣ p.choose (k + 1) := hp.dvd_choose_self (Nat.succ_ne_zero k) hk_lt
    have hcast : ((p.choose (k + 1) : ℕ) : R) = 0 :=
      (CharP.cast_eq_zero_iff R p (p.choose (k + 1))).mpr hdvd
    rw [hcast, mul_zero]
  rw [hmid, zero_add, add_comm]

end OMA.Arxiv231202100

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_02100.main := by
  intro R _ p hp _ t D B htD htB hDB hD
  have hcomm : Commute (t * D) B := htB.mul_left hDB
  have hpow : (t * D + B) ^ p = t ^ p * D + B ^ p := by
    rw [OMA.Arxiv231202100.commute_add_pow_char p hp.out hcomm, htD.mul_pow, hD]
  refine ⟨hpow, ?_⟩
  rw [hpow, mul_add, ← mul_assoc]
  have hp_pow : t ^ (p - 1) * t = t ^ p := by
    conv_rhs => rw [← Nat.sub_add_cancel hp.out.pos]
    rw [pow_succ]
  rw [hp_pow]
  abel
