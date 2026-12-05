import OMAReductions.R_oeis_a205649_R1
import Mathlib

-- Step oeis-a205649.R1.H1: the twin pair p = 24159191039 = 45 * 2 ^ 29 - 1, p + 2 has Hamming distance 29; primality by Pratt certificates, distance by a fuel-bounded binary digit function proved equal to Nat.digits.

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
namespace OMAHelp_dig
def dig (b : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, x => if x = 0 then [] else x % b :: dig b f (x / b)
lemma dig_eq (b : ℕ) (hb : 1 < b) : ∀ f x, x < b ^ f → dig b f x = Nat.digits b x := by
  intro f
  induction f with
  | zero =>
    intro x hx
    have : x = 0 := by simpa using hx
    subst this; simp [dig]
  | succ f ih =>
    intro x hx
    by_cases h0 : x = 0
    · subst h0; simp [dig]
    · rw [Nat.digits_def' hb (Nat.pos_of_ne_zero h0)]
      simp only [dig, if_neg h0]
      rw [ih (x / b) (by rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [pow_succ] at hx; exact hx)]
end OMAHelp_dig

open OMAHelp_pr OMAHelp_dig in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a205649_R1.H1 := by
  intro B hB
  refine ⟨24159191039, (pratt 24159191039 7 36 [2, 12079595519] (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(pratt 12079595519 17 35 [2, 43, 140460413] (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(pratt 140460413 2 29 [2, 2, 35115103] (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(pratt 35115103 5 27 [2, 3, 3, 11, 67, 2647] (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (by simp)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)), (by simp)⟩)⟩)⟩) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)), (by simp)⟩)⟩)⟩) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)), (by simp)⟩)⟩) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)), (pratt 24159191041 7 36 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5] (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (List.forall_mem_cons.2 ⟨(by norm_num), (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)), ?_⟩
  have h1 : 24159191039 ^^^ (24159191039 + 2) < 2 ^ 64 := by decide +kernel
  have h2 : 29 ≤ (dig 2 64 (24159191039 ^^^ (24159191039 + 2))).sum := by decide +kernel
  unfold OMA.S_oeis_a205649.hammingDist2
  rw [← dig_eq 2 (by norm_num) 64 _ h1]
  omega
