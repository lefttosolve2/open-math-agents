import OMAStatements.S_arxiv_2602_06011
import Mathlib

namespace OMA.S_arxiv_2602_06011

lemma sum_sign_pow (n : ℕ) : (∑ b : Bool, sign b ^ n) = if Even n then 2 else 0 := by
  rw [Fintype.sum_bool]
  simp only [sign, if_true, Bool.false_eq_true, if_false, one_pow]
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, if_pos h]; norm_num
  · rw [h.neg_one_pow, if_neg (Nat.not_even_iff_odd.mpr h)]; norm_num

end OMA.S_arxiv_2602_06011

open OMA.S_arxiv_2602_06011 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2602_06011.main := by
  intro V C _ _ _ _ cluster A
  have h1 : ∀ spins : C → Bool, ∏ v ∈ A, sign (spins (cluster v)) =
      ∏ c, sign (spins c) ^ (A.filter fun v => cluster v = c).card := by
    intro spins
    rw [← Finset.prod_fiberwise A cluster]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [Finset.prod_congr rfl (fun v hv => by rw [(Finset.mem_filter.mp hv).2]), Finset.prod_const]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun c b => sign b ^ (A.filter fun v => cluster v = c).card)]
  simp_rw [sum_sign_pow]
  split_ifs with h
  · rw [Finset.prod_congr rfl (fun c _ => if_pos (h c)), Finset.prod_const, Finset.card_univ]
  · push Not at h
    obtain ⟨c, hc⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ c) (if_neg hc)

