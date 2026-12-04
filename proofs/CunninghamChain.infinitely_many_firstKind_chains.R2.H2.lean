import OMAReductions.R_CunninghamChain_infinitely_many_firstKind_chains_R2
import Mathlib.Tactic
-- Step CunninghamChain.infinitely_many_firstKind_chains.R2.H2: hypothesis H2 of reduction CunninghamChain.infinitely_many_firstKind_chains.R2
-- Credit: @ehsanmok
-- If q divides the Fermat number 2^(2^r) + 1 then q is odd and 2 has order exactly 2^(r+1) mod q. If q also
-- divided 2^i + 1, then 2^(2i) = 1 mod q, so 2^(r+1) divides 2 i and 2^r divides i, forcing i = 0, where
-- 2^0 + 1 = 2 is not divisible by the odd prime q.

namespace OMA.ACunninghamH2

theorem neg_one_pow_of_dvd {q m : ℕ} (h : q ∣ 2 ^ m + 1) : (2 : ZMod q) ^ m = -1 := by
  have h0 : ((2 ^ m + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at h0
  exact eq_neg_of_add_eq_zero_left h0

end OMA.ACunninghamH2

open OMA.ACunninghamH2

theorem OMA.solution : OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R2.H2 := by
  intro r q hq hF i hi hqi
  have hodd : Odd (2 ^ (2 ^ r) + 1) := by
    have : Even (2 ^ (2 ^ r)) := (Nat.even_pow.mpr ⟨even_two, (pow_pos (by norm_num : (0:ℕ) < 2) r).ne'⟩)
    exact this.add_one
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hF)
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (2 < q) := ⟨lt_of_le_of_ne hq.two_le (Ne.symm hq2)⟩
  have h1 := neg_one_pow_of_dvd hF
  have h2 := neg_one_pow_of_dvd hqi
  have hne : (-1 : ZMod q) ≠ 1 := ZMod.neg_one_ne_one
  have hord : orderOf (2 : ZMod q) = 2 ^ (r + 1) := by
    apply orderOf_eq_prime_pow
    · rw [h1]; exact hne
    · rw [pow_succ, pow_mul, h1]; norm_num
  have h2i : (2 : ZMod q) ^ (2 * i) = 1 := by
    rw [mul_comm, pow_mul, h2]; norm_num
  have hdvd : 2 ^ (r + 1) ∣ 2 * i := hord ▸ orderOf_dvd_of_pow_eq_one h2i
  have hdvd' : 2 ^ r ∣ i := by
    rw [pow_succ, mul_comm] at hdvd
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hdvd
  have hi0 : i = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' hi
  subst hi0
  rw [pow_zero] at h2
  exact hne h2.symm
