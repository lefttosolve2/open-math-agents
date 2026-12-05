import OMAReductions.R_oeis_a103783_R1
import Mathlib

-- Step oeis-a103783.R1.H1: prime(k) for k <= 10 via Nat.nth_count, primorials by kernel evaluation, explicit n = 1, 1, 2, 1, 1, 2, 2, 3, 6; large primes by Pratt certificates.

namespace OMAHelp_pr
def pw (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | f + 1, b, e => if e = 0 then 1 % m else ((if e % 2 = 1 then b % m else 1) * pw m f (b * b % m) (e / 2)) % m
lemma pw_eq (m : ℕ) : ∀ f b e, e < 2 ^ f → pw m f b e = b ^ e % m := by
  intro f
  induction f with
  | zero => intro b e h; simp at h; subst h; simp [pw]
  | succ f ih =>
    intro b e h
    simp only [pw]
    by_cases h0 : e = 0
    · subst h0; simp
    rw [if_neg h0, ih _ _ (by rw [pow_succ] at h; omega)]
    have key : (b * b % m) ^ (e / 2) % m = (b * b) ^ (e / 2) % m := (Nat.pow_mod _ _ _).symm
    rw [key]
    rcases Nat.mod_two_eq_zero_or_one e with h2 | h2
    · rw [if_neg (by omega), one_mul, Nat.mod_mod, ← sq, ← pow_mul]
      congr 2; omega
    · rw [if_pos h2, ← Nat.mul_mod, ← sq, ← pow_mul, ← pow_succ']
      congr 2; omega
lemma pratt (p a f : ℕ) (F : List ℕ) (hF : ∀ q ∈ F, q.Prime) (hprod : F.prod = p - 1) (h2 : 2 ≤ p)
    (hf : p - 1 < 2 ^ f) (h1 : pw p f a (p - 1) = 1)
    (hq : ∀ q ∈ F, pw p f a ((p - 1) / q) ≠ 1) : p.Prime := by
  have hp1 : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt (by omega)
  have cast_iff : ∀ e, ((a : ZMod p) ^ e = 1 ↔ a ^ e % p = 1) := by
    intro e
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', hp1]
  apply lucas_primality p (a : ZMod p)
  · rw [cast_iff, ← pw_eq p f a _ hf]; exact h1
  · intro q hqp hqd
    have hmem : q ∈ F := by
      rw [← hprod] at hqd
      obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff (Nat.prime_iff.mp hqp)).mp hqd
      rwa [(Nat.prime_dvd_prime_iff_eq hqp (hF r hr)).mp hqr]
    rw [Ne, cast_iff, ← pw_eq p f a _ (lt_of_le_of_lt (Nat.div_le_self _ _) hf)]
    exact hq q hmem
end OMAHelp_pr
namespace OMAHelp_pr
lemma nth_of_count (q k : ℕ) (hq : q.Prime) (hc : Nat.count Nat.Prime q = k) : Nat.nth Nat.Prime k = q := by
  have h := Nat.nth_count hq
  rwa [hc] at h
end OMAHelp_pr

open OMAHelp_pr in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a103783_R1.H1 := by
  intro k h1 h2
  interval_cases k
  · have hp : OMA.S_oeis_a103783.pr 2 = 3 := nth_of_count 3 1 (by norm_num) (by decide +kernel)
    refine ⟨1, by norm_num, by rw [hp]; norm_num, ?_⟩
    rw [hp, show primorial 3 = 6 by unfold primorial; decide +kernel, show (6 : ℕ) * 1 - 1 = 5 by norm_num]
    exact (by norm_num)
  · have hp : OMA.S_oeis_a103783.pr 3 = 5 := nth_of_count 5 2 (by norm_num) (by decide +kernel)
    refine ⟨1, by norm_num, by rw [hp]; norm_num, ?_⟩
    rw [hp, show primorial 5 = 30 by unfold primorial; decide +kernel, show (30 : ℕ) * 1 - 1 = 29 by norm_num]
    exact (by norm_num)
  · have hp : OMA.S_oeis_a103783.pr 4 = 7 := nth_of_count 7 3 (by norm_num) (by decide +kernel)
    refine ⟨2, by norm_num, by rw [hp]; norm_num, ?_⟩
    rw [hp, show primorial 7 = 210 by unfold primorial; decide +kernel, show (210 : ℕ) * 2 - 1 = 419 by norm_num]
    exact (by norm_num)
  · have hp : OMA.S_oeis_a103783.pr 5 = 11 := nth_of_count 11 4 (by norm_num) (by decide +kernel)
    refine ⟨1, by norm_num, by rw [hp]; norm_num, ?_⟩
    rw [hp, show primorial 11 = 2310 by unfold primorial; decide +kernel, show (2310 : ℕ) * 1 - 1 = 2309 by norm_num]
    exact (by norm_num)
  · have hp : OMA.S_oeis_a103783.pr 6 = 13 := nth_of_count 13 5 (by norm_num) (by decide +kernel)
    refine ⟨1, by norm_num, by rw [hp]; norm_num, ?_⟩
    rw [hp, show primorial 13 = 30030 by unfold primorial; decide +kernel, show (30030 : ℕ) * 1 - 1 = 30029 by norm_num]
    exact (by norm_num)
  · have hp : OMA.S_oeis_a103783.pr 7 = 17 := nth_of_count 17 6 (by norm_num) (by decide +kernel)
    refine ⟨2, by norm_num, by rw [hp]; norm_num, ?_⟩
    rw [hp, show primorial 17 = 510510 by unfold primorial; decide +kernel, show (510510 : ℕ) * 2 - 1 = 1021019 by norm_num]
    exact (pratt 1021019 2 21 [2, 61, 8369] (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (by simp)⟩)⟩)⟩) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · have hp : OMA.S_oeis_a103783.pr 8 = 19 := nth_of_count 19 7 (by norm_num) (by decide +kernel)
    refine ⟨2, by norm_num, by rw [hp]; norm_num, ?_⟩
    rw [hp, show primorial 19 = 9699690 by unfold primorial; decide +kernel, show (9699690 : ℕ) * 2 - 1 = 19399379 by norm_num]
    exact (pratt 19399379 2 26 [2, 53, 197, 929] (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (by simp)⟩)⟩)⟩)⟩) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · have hp : OMA.S_oeis_a103783.pr 9 = 23 := nth_of_count 23 8 (by norm_num) (by decide +kernel)
    refine ⟨3, by norm_num, by rw [hp]; norm_num, ?_⟩
    rw [hp, show primorial 23 = 223092870 by unfold primorial; decide +kernel, show (223092870 : ℕ) * 3 - 1 = 669278609 by norm_num]
    exact (pratt 669278609 3 31 [2, 2, 2, 2, 41829913] (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(pratt 41829913 5 27 [2, 2, 2, 3, 3, 3, 31, 6247] (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)), (by simp)⟩)⟩)⟩)⟩)⟩) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · have hp : OMA.S_oeis_a103783.pr 10 = 29 := nth_of_count 29 9 (by norm_num) (by decide +kernel)
    refine ⟨6, by norm_num, by rw [hp]; norm_num, ?_⟩
    rw [hp, show primorial 29 = 6469693230 by unfold primorial; decide +kernel, show (6469693230 : ℕ) * 6 - 1 = 38818159379 by norm_num]
    exact (pratt 38818159379 2 37 [2, 2207, 8794327] (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(pratt 8794327 3 25 [2, 3, 23, 63727] (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (by simp)⟩)⟩)⟩)⟩) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)), (by simp)⟩)⟩)⟩) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel))
