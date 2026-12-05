import OMAReductions.R_oeis_a096469_R1
import Mathlib

-- Step oeis-a096469.R1.H1: explicit witnesses m = 1, 3, 33 (primes 11, 139, 133108935937); the last primality by a Pratt certificate (Lucas test with a kernel-computed modular power).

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

open OMAHelp_pr in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a096469_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · refine ⟨1, le_rfl, ?_⟩
    rw [show OMA.S_oeis_a096469.concatPowers 1 1 = 11 by norm_num [OMA.S_oeis_a096469.concatPowers, List.range_succ, Nat.ofDigits_cons]]
    norm_num
  · refine ⟨3, by norm_num, ?_⟩
    rw [show OMA.S_oeis_a096469.concatPowers 3 2 = 139 by norm_num [OMA.S_oeis_a096469.concatPowers, List.range_succ, Nat.ofDigits_cons]]
    norm_num
  · refine ⟨33, by norm_num, ?_⟩
    rw [show OMA.S_oeis_a096469.concatPowers 33 3 = 133108935937 by norm_num [OMA.S_oeis_a096469.concatPowers, List.range_succ, Nat.ofDigits_cons]]
    exact (pratt 133108935937 5 38 [2, 2, 2, 2, 2, 2, 2, 2, 3, 17, 1049, 9719] (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel))
