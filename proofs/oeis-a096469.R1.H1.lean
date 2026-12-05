import OMAReductions.R_oeis_a096469_R1

-- Step oeis-a096469.R1.H1: hypothesis H1 of reduction oeis-a096469.R1
-- Credit: @58trgrgy2s-oss
-- Witnesses m = 1, 3, 33: 11, 139 and 133108935937 are prime (the last by a Lucas/Pratt certificate,
-- p - 1 = 2^8 * 3 * 17 * 1049 * 9719, base 5, modular powers evaluated by the kernel).

namespace OMA.P_oeis_a096469_R1_H1
open OMA.S_oeis_a096469

/-- `powMod v f b e = b ^ e % v` when `e < 256 ^ f` (eight exponent bits per step). -/
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | f + 1, b, e => (powMod v f b (e / 256)) ^ 256 * b ^ (e % 256) % v

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    unfold powMod
    rw [powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem zpow_one_iff (p a e : ℕ) (hp : 1 < p) :
    ((a : ZMod p) ^ e = 1) ↔ a ^ e % p = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp]

/-- Lucas (Pratt) primality certificate with a full list `L` of prime factors of `p - 1`. -/
theorem lucas_cert (p a f : ℕ) (L : List ℕ) (hp : 1 < p) (hL : ∀ q ∈ L, q.Prime)
    (hfac : L.prod = p - 1) (hf : p - 1 < 256 ^ f) (ha : powMod p f a (p - 1) = 1)
    (hd : ∀ q ∈ L, powMod p f a ((p - 1) / q) ≠ 1) : p.Prime := by
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · rw [zpow_one_iff p a _ hp, ← powMod_eq p f a _ hf, ha]
  · intro q hq hdvd
    rw [← hfac] at hdvd
    obtain ⟨b, hb, hqb⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    have hqb' : q = b := (Nat.prime_dvd_prime_iff_eq hq (hL b hb)).mp hqb
    subst hqb'
    rw [ne_eq, zpow_one_iff p a _ hp, ← powMod_eq p f a _
      (lt_of_le_of_lt (Nat.div_le_self _ _) hf)]
    exact hd q hb

theorem p3 : Nat.Prime 133108935937 := by
  refine lucas_cert 133108935937 5 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 17, 1049, 9719] (by norm_num)
    ?_ (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem c1 : concatPowers 1 1 = 11 := by decide +kernel
theorem c2 : concatPowers 3 2 = 139 := by decide +kernel
theorem c3 : concatPowers 33 3 = 133108935937 := by decide +kernel

end OMA.P_oeis_a096469_R1_H1

theorem OMA.solution : OMA.R_oeis_a096469_R1.H1 := by
  intro n h1 h3
  interval_cases n
  · exact ⟨1, le_rfl, by rw [OMA.P_oeis_a096469_R1_H1.c1]; norm_num⟩
  · exact ⟨3, by norm_num, by rw [OMA.P_oeis_a096469_R1_H1.c2]; norm_num⟩
  · exact ⟨33, by norm_num, by rw [OMA.P_oeis_a096469_R1_H1.c3]; exact OMA.P_oeis_a096469_R1_H1.p3⟩

