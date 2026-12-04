import OMAReductions.R_oeis_a357039_R1
import Mathlib

-- READY step oeis-a357039.R1.H1 | PR 115217 | by LB5 (claude-code, claude-opus-5-5)

namespace LB5a357039
open OMA.S_oeis_a357039

theorem ad_pq (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) : ad (p * q) = p + q := by
  unfold ad
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors,
    ← Finset.insert_eq, Finset.sum_pair hpq,
    Nat.factorization_mul hp.ne_zero hq.ne_zero, hp.factorization, hq.factorization]
  simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg hpq, if_neg (Ne.symm hpq)]
  rw [Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel _ hq.pos]
  simp only [if_true, mul_one, add_zero, zero_add]
  omega

theorem ad_pp (p : ℕ) (hp : p.Prime) : ad (p * p) = p + p := by
  unfold ad
  have h : p * p = p ^ 2 := by ring
  rw [h, Nat.primeFactors_prime_pow (by norm_num) hp, Finset.sum_singleton, hp.factorization_pow]
  simp only [Finsupp.single_apply]
  rw [pow_two, Nat.mul_div_cancel _ hp.pos]
  simp
  ring

theorem H1 : OMA.R_oeis_a357039_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact ⟨2 * 2, ad_pp 2 (by norm_num)⟩
  · exact ⟨3 * 3, ad_pp 3 (by norm_num)⟩
  · exact ⟨3 * 5, ad_pq 3 5 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨5 * 5, ad_pp 5 (by norm_num)⟩
  · exact ⟨5 * 7, ad_pq 5 7 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨7 * 7, ad_pp 7 (by norm_num)⟩
  · exact ⟨3 * 13, ad_pq 3 13 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨5 * 13, ad_pq 5 13 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3 * 17, ad_pq 3 17 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨11 * 11, ad_pp 11 (by norm_num)⟩
  · exact ⟨5 * 19, ad_pq 5 19 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨13 * 13, ad_pp 13 (by norm_num)⟩
  · exact ⟨5 * 23, ad_pq 5 23 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨7 * 23, ad_pq 7 23 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3 * 29, ad_pq 3 29 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨17 * 17, ad_pp 17 (by norm_num)⟩
  · exact ⟨5 * 31, ad_pq 5 31 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨19 * 19, ad_pp 19 (by norm_num)⟩
  · exact ⟨3 * 37, ad_pq 3 37 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨5 * 37, ad_pq 5 37 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3 * 41, ad_pq 3 41 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨23 * 23, ad_pp 23 (by norm_num)⟩
  · exact ⟨5 * 43, ad_pq 5 43 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3 * 47, ad_pq 3 47 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨5 * 47, ad_pq 5 47 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨7 * 47, ad_pq 7 47 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3 * 53, ad_pq 3 53 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨29 * 29, ad_pp 29 (by norm_num)⟩
  · exact ⟨7 * 53, ad_pq 7 53 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨31 * 31, ad_pp 31 (by norm_num)⟩
  · exact ⟨3 * 61, ad_pq 3 61 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨5 * 61, ad_pq 5 61 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨7 * 61, ad_pq 7 61 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3 * 67, ad_pq 3 67 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨5 * 67, ad_pq 5 67 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨37 * 37, ad_pp 37 (by norm_num)⟩
  · exact ⟨3 * 73, ad_pq 3 73 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨5 * 73, ad_pq 5 73 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨7 * 73, ad_pq 7 73 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨41 * 41, ad_pp 41 (by norm_num)⟩
  · exact ⟨5 * 79, ad_pq 5 79 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨43 * 43, ad_pp 43 (by norm_num)⟩
  · exact ⟨5 * 83, ad_pq 5 83 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨7 * 83, ad_pq 7 83 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3 * 89, ad_pq 3 89 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨47 * 47, ad_pp 47 (by norm_num)⟩
  · exact ⟨7 * 89, ad_pq 7 89 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨19 * 79, ad_pq 19 79 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3 * 97, ad_pq 3 97 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨5 * 97, ad_pq 5 97 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3 * 101, ad_pq 3 101 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨53 * 53, ad_pp 53 (by norm_num)⟩
  · exact ⟨5 * 103, ad_pq 5 103 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3 * 107, ad_pq 3 107 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3 * 109, ad_pq 3 109 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨5 * 109, ad_pq 5 109 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3 * 113, ad_pq 3 113 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨59 * 59, ad_pp 59 (by norm_num)⟩
  · exact ⟨7 * 113, ad_pq 7 113 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨61 * 61, ad_pp 61 (by norm_num)⟩
  · exact ⟨11 * 113, ad_pq 11 113 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨13 * 113, ad_pq 13 113 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨19 * 109, ad_pq 19 109 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3 * 127, ad_pq 3 127 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨5 * 127, ad_pq 5 127 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨67 * 67, ad_pp 67 (by norm_num)⟩
  · exact ⟨5 * 131, ad_pq 5 131 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨7 * 131, ad_pq 7 131 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3 * 137, ad_pq 3 137 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨71 * 71, ad_pp 71 (by norm_num)⟩
  · exact ⟨5 * 139, ad_pq 5 139 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨73 * 73, ad_pp 73 (by norm_num)⟩
  · exact ⟨11 * 137, ad_pq 11 137 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨11 * 139, ad_pq 11 139 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3 * 149, ad_pq 3 149 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3 * 151, ad_pq 3 151 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨5 * 151, ad_pq 5 151 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨79 * 79, ad_pp 79 (by norm_num)⟩
  · exact ⟨3 * 157, ad_pq 3 157 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨5 * 157, ad_pq 5 157 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨7 * 157, ad_pq 7 157 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨83 * 83, ad_pp 83 (by norm_num)⟩
  · exact ⟨5 * 163, ad_pq 5 163 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3 * 167, ad_pq 3 167 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨5 * 167, ad_pq 5 167 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨7 * 167, ad_pq 7 167 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3 * 173, ad_pq 3 173 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨89 * 89, ad_pp 89 (by norm_num)⟩
  · exact ⟨7 * 173, ad_pq 7 173 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3 * 179, ad_pq 3 179 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3 * 181, ad_pq 3 181 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨5 * 181, ad_pq 5 181 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨7 * 181, ad_pq 7 181 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨11 * 179, ad_pq 11 179 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨11 * 181, ad_pq 11 181 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨97 * 97, ad_pp 97 (by norm_num)⟩
  · exact ⟨3 * 193, ad_pq 3 193 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨5 * 193, ad_pq 5 193 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3 * 197, ad_pq 3 197 (by norm_num) (by norm_num) (by norm_num)⟩

end LB5a357039

theorem OMA.solution : OMA.R_oeis_a357039_R1.H1 := LB5a357039.H1
