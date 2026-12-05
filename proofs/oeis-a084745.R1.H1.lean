import OMAReductions.R_oeis_a084745_R1
import Mathlib

-- Step oeis-a084745.R1.H1: explicit exponents k for n = 2..21 (k = 18 for n = 11, a 19-digit prime); large primes by Pratt certificates (Lucas test with a kernel-computed modular power).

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
theorem OMA.solution : OMA.R_oeis_a084745_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · refine ⟨2, by norm_num, ?_⟩
    rw [show (2 : ℕ) ^ 2 - 2 = 2 by norm_num]
    exact (by norm_num)
  · refine ⟨1, by norm_num, ?_⟩
    rw [show (3 : ℕ) ^ 1 - 1 = 2 by norm_num]
    exact (by norm_num)
  · refine ⟨1, by norm_num, ?_⟩
    rw [show (4 : ℕ) ^ 1 - 1 = 3 by norm_num]
    exact (by norm_num)
  · refine ⟨2, by norm_num, ?_⟩
    rw [show (5 : ℕ) ^ 2 - 2 = 23 by norm_num]
    exact (by norm_num)
  · refine ⟨1, by norm_num, ?_⟩
    rw [show (6 : ℕ) ^ 1 - 1 = 5 by norm_num]
    exact (by norm_num)
  · refine ⟨2, by norm_num, ?_⟩
    rw [show (7 : ℕ) ^ 2 - 2 = 47 by norm_num]
    exact (by norm_num)
  · refine ⟨1, by norm_num, ?_⟩
    rw [show (8 : ℕ) ^ 1 - 1 = 7 by norm_num]
    exact (by norm_num)
  · refine ⟨2, by norm_num, ?_⟩
    rw [show (9 : ℕ) ^ 2 - 2 = 79 by norm_num]
    exact (by norm_num)
  · refine ⟨3, by norm_num, ?_⟩
    rw [show (10 : ℕ) ^ 3 - 3 = 997 by norm_num]
    exact (by norm_num)
  · refine ⟨18, by norm_num, ?_⟩
    rw [show (11 : ℕ) ^ 18 - 18 = 5559917313492231463 by norm_num]
    exact (pratt 5559917313492231463 5 64 [2, 3, 3, 17, 107, 1289653, 131671037] (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(pratt 1289653 2 22 [2, 2, 3, 7, 13, 1181] (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (by simp)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)), (List.forall_mem_cons.2 ⟨(pratt 131671037 2 28 [2, 2, 7, 7, 671791] (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (by simp)⟩)⟩)⟩)⟩)⟩) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)), (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · refine ⟨1, by norm_num, ?_⟩
    rw [show (12 : ℕ) ^ 1 - 1 = 11 by norm_num]
    exact (by norm_num)
  · refine ⟨2, by norm_num, ?_⟩
    rw [show (13 : ℕ) ^ 2 - 2 = 167 by norm_num]
    exact (by norm_num)
  · refine ⟨1, by norm_num, ?_⟩
    rw [show (14 : ℕ) ^ 1 - 1 = 13 by norm_num]
    exact (by norm_num)
  · refine ⟨2, by norm_num, ?_⟩
    rw [show (15 : ℕ) ^ 2 - 2 = 223 by norm_num]
    exact (by norm_num)
  · refine ⟨3, by norm_num, ?_⟩
    rw [show (16 : ℕ) ^ 3 - 3 = 4093 by norm_num]
    exact (by norm_num)
  · refine ⟨6, by norm_num, ?_⟩
    rw [show (17 : ℕ) ^ 6 - 6 = 24137563 by norm_num]
    exact (pratt 24137563 2 26 [2, 3, 19, 83, 2551] (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (by simp)⟩)⟩)⟩)⟩)⟩) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · refine ⟨1, by norm_num, ?_⟩
    rw [show (18 : ℕ) ^ 1 - 1 = 17 by norm_num]
    exact (by norm_num)
  · refine ⟨2, by norm_num, ?_⟩
    rw [show (19 : ℕ) ^ 2 - 2 = 359 by norm_num]
    exact (by norm_num)
  · refine ⟨1, by norm_num, ?_⟩
    rw [show (20 : ℕ) ^ 1 - 1 = 19 by norm_num]
    exact (by norm_num)
  · refine ⟨2, by norm_num, ?_⟩
    rw [show (21 : ℕ) ^ 2 - 2 = 439 by norm_num]
    exact (by norm_num)
