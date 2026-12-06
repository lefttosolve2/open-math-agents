import OMAReductions.R_oeis_a225057_R1

-- Step oeis-a225057.R1.H1: hypothesis H1 of reduction oeis-a225057.R1
-- Credit: @58trgrgy2s-oss
-- H1: for 1 ≤ n ≤ 50 an explicit prime p (≤ 53527) with p·6^n ± 1 both prime; large primes (up to 44 digits)
-- are proved by Lucas–Pratt certificates checked in the kernel.

namespace OMA.P_oeis_a225057_R1_H1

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


theorem pr_14836607 : Nat.Prime 14836607 := by
  refine lucas_cert 14836607 5 3 [2, 19, 390437] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | norm_num

theorem pr_14836609 : Nat.Prime 14836609 := by
  refine lucas_cert 14836609 11 3 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 53] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1137100031 : Nat.Prime 1137100031 := by
  refine lucas_cert 1137100031 7 4 [2, 5, 11, 19, 193, 2819] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1137100033 : Nat.Prime 1137100033 := by
  refine lucas_cert 1137100033 5 4 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 677] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_8293943807 : Nat.Prime 8293943807 := by
  refine lucas_cert 8293943807 5 5 [2, 9677, 428539] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | norm_num

theorem pr_8293943809 : Nat.Prime 8293943809 := by
  refine lucas_cert 8293943809 13 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 823] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_13725821951 : Nat.Prime 13725821951 := by
  refine lucas_cert 13725821951 7 5 [2, 5, 5, 31, 59, 150091] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_13725821953 : Nat.Prime 13725821953 := by
  refine lucas_cert 13725821953 5 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 227] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_222031798271 : Nat.Prime 222031798271 := by
  refine lucas_cert 222031798271 23 5 [2, 5, 71209, 311803] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_222031798273 : Nat.Prime 222031798273 := by
  refine lucas_cert 222031798273 5 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_22303481 : Nat.Prime 22303481 := by
  refine lucas_cert 22303481 3 4 [2, 2, 2, 5, 239, 2333] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_133820887 : Nat.Prime 133820887 := by
  refine lucas_cert 133820887 5 4 [2, 3, 22303481] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_22303481 | norm_num

theorem pr_691853985791 : Nat.Prime 691853985791 := by
  refine lucas_cert 691853985791 13 5 [2, 5, 11, 47, 133820887] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_133820887 | norm_num

theorem pr_691853985793 : Nat.Prime 691853985793 := by
  refine lucas_cert 691853985793 7 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1907] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_588766777 : Nat.Prime 588766777 := by
  refine lucas_cert 588766777 5 4 [2, 2, 2, 3, 13, 79, 23887] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_2400990916607 : Nat.Prime 2400990916607 := by
  refine lucas_cert 2400990916607 5 6 [2, 2039, 588766777] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_588766777 | norm_num

theorem pr_2400990916609 : Nat.Prime 2400990916609 := by
  refine lucas_cert 2400990916609 14 6 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1103] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_5669333 : Nat.Prime 5669333 := by
  refine lucas_cert 5669333 2 3 [2, 2, 101, 14033] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_12773358747647 : Nat.Prime 12773358747647 := by
  refine lucas_cert 12773358747647 5 6 [2, 7, 160933, 5669333] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_5669333 | norm_num

theorem pr_12773358747649 : Nat.Prime 12773358747649 := by
  refine lucas_cert 12773358747649 13 6 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 163] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_13654237 : Nat.Prime 13654237 := by
  refine lucas_cert 13654237 2 3 [2, 2, 3, 19, 59887] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1266208163463167 : Nat.Prime 1266208163463167 := by
  refine lucas_cert 1266208163463167 7 7 [2, 7, 11, 19, 41, 773, 13654237] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_13654237 | norm_num

theorem pr_1266208163463169 : Nat.Prime 1266208163463169 := by
  refine lucas_cert 1266208163463169 17 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2693] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_65355109 : Nat.Prime 65355109 := by
  refine lucas_cert 65355109 2 4 [2, 2, 3, 7, 13, 97, 617] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_3790596323 : Nat.Prime 3790596323 := by
  refine lucas_cert 3790596323 2 4 [2, 29, 65355109] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_65355109 | norm_num

theorem pr_3422006317744127 : Nat.Prime 3422006317744127 := by
  refine lucas_cert 3422006317744127 5 7 [2, 7, 64483, 3790596323] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_3790596323 | norm_num

theorem pr_3422006317744129 : Nat.Prime 3422006317744129 := by
  refine lucas_cert 3422006317744129 7 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1213] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_3503263 : Nat.Prime 3503263 := by
  refine lucas_cert 3503263 3 3 [2, 3, 7, 239, 349] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1212128999 : Nat.Prime 1212128999 := by
  refine lucas_cert 1212128999 7 4 [2, 173, 3503263] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_3503263 | norm_num

theorem pr_468868466619187 : Nat.Prime 468868466619187 := by
  refine lucas_cert 468868466619187 2 7 [2, 3, 23, 2803, 1212128999] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1212128999 | norm_num

theorem pr_4688684666191871 : Nat.Prime 4688684666191871 := by
  refine lucas_cert 4688684666191871 11 7 [2, 5, 468868466619187] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_468868466619187 | norm_num

theorem pr_4688684666191873 : Nat.Prime 4688684666191873 := by
  refine lucas_cert 4688684666191873 10 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 277] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_281016400101507071 : Nat.Prime 281016400101507071 := by
  refine lucas_cert 281016400101507071 7 8 [2, 5, 7, 11, 13, 5279, 51871, 102523] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_281016400101507073 : Nat.Prime 281016400101507073 := by
  refine lucas_cert 281016400101507073 5 8 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2767] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_540502089389309951 : Nat.Prime 540502089389309951 := by
  refine lucas_cert 540502089389309951 7 8 [2, 5, 5, 7, 17, 19, 89, 210361, 255371] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_540502089389309953 : Nat.Prime 540502089389309953 := by
  refine lucas_cert 540502089389309953 5 8 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 887] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_6193223 : Nat.Prime 6193223 := by
  refine lucas_cert 6193223 5 3 [2, 7, 137, 3229] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1932599 : Nat.Prime 1932599 := by
  refine lucas_cert 1932599 7 3 [2, 23, 42013] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | norm_num

theorem pr_22222130998702768127 : Nat.Prime 22222130998702768127 := by
  refine lucas_cert 22222130998702768127 5 9 [2, 7, 17, 29, 269, 1932599, 6193223] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1932599 | exact pr_6193223 | norm_num

theorem pr_22222130998702768129 : Nat.Prime 22222130998702768129 := by
  refine lucas_cert 22222130998702768129 7 9 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1013] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_22478909533363 : Nat.Prime 22478909533363 := by
  refine lucas_cert 22478909533363 2 6 [2, 3, 3, 53, 106279, 221707] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_30539891449846038527 : Nat.Prime 30539891449846038527 := by
  refine lucas_cert 30539891449846038527 5 9 [2, 7, 53, 1831, 22478909533363] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_22478909533363 | norm_num

theorem pr_30539891449846038529 : Nat.Prime 30539891449846038529 := by
  refine lucas_cert 30539891449846038529 14 9 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 8353] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1079633 : Nat.Prime 1079633 := by
  refine lucas_cert 1079633 3 3 [2, 2, 2, 2, 67477] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_2505383 : Nat.Prime 2505383 := by
  refine lucas_cert 2505383 5 3 [2, 11, 47, 2423] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_886905583 : Nat.Prime 886905583 := by
  refine lucas_cert 886905583 6 4 [2, 3, 59, 2505383] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_2505383 | norm_num

theorem pr_812405514029 : Nat.Prime 812405514029 := by
  refine lucas_cert 812405514029 2 5 [2, 2, 229, 886905583] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_886905583 | norm_num

theorem pr_1624811028059 : Nat.Prime 1624811028059 := by
  refine lucas_cert 1624811028059 2 6 [2, 812405514029] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> first | exact pr_812405514029 | norm_num

theorem pr_101743577070072496127 : Nat.Prime 101743577070072496127 := by
  refine lucas_cert 101743577070072496127 5 9 [2, 29, 1079633, 1624811028059] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_1079633 | exact pr_1624811028059 | norm_num

theorem pr_101743577070072496129 : Nat.Prime 101743577070072496129 := by
  refine lucas_cert 101743577070072496129 11 9 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 773] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_35091733 : Nat.Prime 35091733 := by
  refine lucas_cert 35091733 2 4 [2, 2, 3, 13, 224947] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_3298622903 : Nat.Prime 3298622903 := by
  refine lucas_cert 3298622903 5 4 [2, 47, 35091733] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_35091733 | norm_num

theorem pr_5502050464014450819071 : Nat.Prime 5502050464014450819071 := by
  refine lucas_cert 5502050464014450819071 7 10 [2, 5, 13, 593, 1123, 19267, 3298622903] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_3298622903 | norm_num

theorem pr_5502050464014450819073 : Nat.Prime 5502050464014450819073 := by
  refine lucas_cert 5502050464014450819073 5 10 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 6967] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1106939 : Nat.Prime 1106939 := by
  refine lucas_cert 1106939 2 3 [2, 7, 17, 4651] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1418701727717 : Nat.Prime 1418701727717 := by
  refine lucas_cert 1418701727717 2 6 [2, 2, 7, 7, 13, 503, 1106939] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1106939 | norm_num

theorem pr_28290103 : Nat.Prime 28290103 := by
  refine lucas_cert 28290103 5 4 [2, 3, 227, 20771] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_339481237 : Nat.Prime 339481237 := by
  refine lucas_cert 339481237 2 4 [2, 2, 3, 28290103] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_28290103 | norm_num

theorem pr_6742716644431660843007 : Nat.Prime 6742716644431660843007 := by
  refine lucas_cert 6742716644431660843007 5 10 [2, 7, 339481237, 1418701727717] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_339481237 | exact pr_1418701727717 | norm_num

theorem pr_6742716644431660843009 : Nat.Prime 6742716644431660843009 := by
  refine lucas_cert 6742716644431660843009 7 10 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1423] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1597361 : Nat.Prime 1597361 := by
  refine lucas_cert 1597361 3 3 [2, 2, 2, 2, 5, 41, 487] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_2391401 : Nat.Prime 2391401 := by
  refine lucas_cert 2391401 3 3 [2, 2, 2, 5, 5, 11, 1087] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_45116171267 : Nat.Prime 45116171267 := by
  refine lucas_cert 45116171267 2 5 [2, 9433, 2391401] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_2391401 | norm_num

theorem pr_288267249804905549 : Nat.Prime 288267249804905549 := by
  refine lucas_cert 288267249804905549 2 8 [2, 2, 1597361, 45116171267] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_1597361 | exact pr_45116171267 | norm_num

theorem pr_73719736861607715667967 : Nat.Prime 73719736861607715667967 := by
  refine lucas_cert 73719736861607715667967 5 10 [2, 127867, 288267249804905549] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_288267249804905549 | norm_num

theorem pr_73719736861607715667969 : Nat.Prime 73719736861607715667969 := by
  refine lucas_cert 73719736861607715667969 14 10 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2593] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_209314837583 : Nat.Prime 209314837583 := by
  refine lucas_cert 209314837583 5 5 [2, 157, 191, 1409, 2477] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_160687987945162672177151 : Nat.Prime 160687987945162672177151 := by
  refine lucas_cert 160687987945162672177151 11 10 [2, 5, 5, 11, 29, 223, 215833, 209314837583] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_209314837583 | norm_num

theorem pr_160687987945162672177153 : Nat.Prime 160687987945162672177153 := by
  refine lucas_cert 160687987945162672177153 5 10 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 157] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_12880158293 : Nat.Prime 12880158293 := by
  refine lucas_cert 12880158293 2 5 [2, 2, 19, 433, 391399] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_672910217049994421 : Nat.Prime 672910217049994421 := by
  refine lucas_cert 672910217049994421 2 8 [2, 2, 5, 7, 373171, 12880158293] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_12880158293 | norm_num

theorem pr_1644919604835672662212607 : Nat.Prime 1644919604835672662212607 := by
  refine lucas_cert 1644919604835672662212607 5 11 [2, 11, 23, 4831, 672910217049994421] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_672910217049994421 | norm_num

theorem pr_1644919604835672662212609 : Nat.Prime 1644919604835672662212609 := by
  refine lucas_cert 1644919604835672662212609 7 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 9643] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_22928921 : Nat.Prime 22928921 := by
  refine lucas_cert 22928921 21 4 [2, 2, 2, 5, 7, 17, 4817] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_45857843 : Nat.Prime 45857843 := by
  refine lucas_cert 45857843 2 4 [2, 22928921] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> first | exact pr_22928921 | norm_num

theorem pr_340448626433 : Nat.Prime 340448626433 := by
  refine lucas_cert 340448626433 3 5 [2, 2, 2, 2, 2, 2, 2, 2, 29, 45857843] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_45857843 | norm_num

theorem pr_24136350493978566761 : Nat.Prime 24136350493978566761 := by
  refine lucas_cert 24136350493978566761 3 9 [2, 2, 2, 5, 7, 29, 8731, 340448626433] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_340448626433 | norm_num

theorem pr_9690406814425478854606847 : Nat.Prime 9690406814425478854606847 := by
  refine lucas_cert 9690406814425478854606847 5 11 [2, 197, 1019, 24136350493978566761] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_24136350493978566761 | norm_num

theorem pr_9690406814425478854606849 : Nat.Prime 9690406814425478854606849 := by
  refine lucas_cert 9690406814425478854606849 13 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 263] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_195689401 : Nat.Prime 195689401 := by
  refine lucas_cert 195689401 7 4 [2, 2, 2, 3, 5, 5, 326149] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_32977864094929251919 : Nat.Prime 32977864094929251919 := by
  refine lucas_cert 32977864094929251919 3 9 [2, 3, 7, 103, 641, 60773, 195689401] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_195689401 | norm_num

theorem pr_110616792109154721551351807 : Nat.Prime 110616792109154721551351807 := by
  refine lucas_cert 110616792109154721551351807 5 11 [2, 7, 11, 23, 947, 32977864094929251919] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_32977864094929251919 | norm_num

theorem pr_110616792109154721551351809 : Nat.Prime 110616792109154721551351809 := by
  refine lucas_cert 110616792109154721551351809 17 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18013] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_703919107 : Nat.Prime 703919107 := by
  refine lucas_cert 703919107 2 4 [2, 3, 3, 3, 11, 19, 97, 643] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_19912463698817 : Nat.Prime 19912463698817 := by
  refine lucas_cert 19912463698817 3 6 [2, 2, 2, 2, 2, 2, 2, 13, 17, 703919107] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_703919107 | norm_num

theorem pr_1201061 : Nat.Prime 1201061 := by
  refine lucas_cert 1201061 2 3 [2, 2, 5, 7, 23, 373] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_964152992741239154758819 : Nat.Prime 964152992741239154758819 := by
  refine lucas_cert 964152992741239154758819 10 10 [2, 3, 6719, 1201061, 19912463698817] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1201061 | exact pr_19912463698817 | norm_num

theorem pr_472434966443207185831821311 : Nat.Prime 472434966443207185831821311 := by
  refine lucas_cert 472434966443207185831821311 7 12 [2, 5, 7, 7, 964152992741239154758819] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_964152992741239154758819 | norm_num

theorem pr_472434966443207185831821313 : Nat.Prime 472434966443207185831821313 := by
  refine lucas_cert 472434966443207185831821313 5 12 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2137] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_379322299 : Nat.Prime 379322299 := by
  refine lucas_cert 379322299 2 4 [2, 3, 3, 3, 37, 189851] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_6583391 : Nat.Prime 6583391 := by
  refine lucas_cert 6583391 11 3 [2, 5, 11, 97, 617] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_851576738764264894629937151 : Nat.Prime 851576738764264894629937151 := by
  refine lucas_cert 851576738764264894629937151 7 12 [2, 5, 5, 7, 7, 11, 173, 73141, 6583391, 379322299] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_6583391 | exact pr_379322299 | norm_num

theorem pr_851576738764264894629937153 : Nat.Prime 851576738764264894629937153 := by
  refine lucas_cert 851576738764264894629937153 7 12 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 107] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1344073 : Nat.Prime 1344073 := by
  refine lucas_cert 1344073 5 3 [2, 2, 2, 3, 56003] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_766419605190697193109977 : Nat.Prime 766419605190697193109977 := by
  refine lucas_cert 766419605190697193109977 3 10 [2, 2, 2, 7, 23, 1447, 1831, 2711, 61637, 1344073] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1344073 | norm_num

theorem pr_3763120261486323218169987071 : Nat.Prime 3763120261486323218169987071 := by
  refine lucas_cert 3763120261486323218169987071 7 12 [2, 5, 491, 766419605190697193109977] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_766419605190697193109977 | norm_num

theorem pr_3763120261486323218169987073 : Nat.Prime 3763120261486323218169987073 := by
  refine lucas_cert 3763120261486323218169987073 5 12 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2837] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_85934179 : Nat.Prime 85934179 := by
  refine lucas_cert 85934179 2 4 [2, 3, 3, 11, 434011] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1143697 : Nat.Prime 1143697 := by
  refine lucas_cert 1143697 5 3 [2, 2, 2, 2, 3, 23827] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_45747881 : Nat.Prime 45747881 := by
  refine lucas_cert 45747881 3 4 [2, 2, 2, 5, 1143697] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1143697 | norm_num

theorem pr_33057823 : Nat.Prime 33057823 := by
  refine lucas_cert 33057823 3 4 [2, 3, 7, 787091] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_29224203595723184047487188991 : Nat.Prime 29224203595723184047487188991 := by
  refine lucas_cert 29224203595723184047487188991 11 12 [2, 5, 113, 199, 33057823, 45747881, 85934179] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_33057823 | exact pr_45747881 | exact pr_85934179 | norm_num

theorem pr_29224203595723184047487188993 : Nat.Prime 29224203595723184047487188993 := by
  refine lucas_cert 29224203595723184047487188993 7 12 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_7153961 : Nat.Prime 7153961 := by
  refine lucas_cert 7153961 3 3 [2, 2, 2, 5, 11, 71, 229] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_128771299 : Nat.Prime 128771299 := by
  refine lucas_cert 128771299 3 4 [2, 3, 3, 7153961] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_7153961 | norm_num

theorem pr_6498298109 : Nat.Prime 6498298109 := by
  refine lucas_cert 6498298109 2 5 [2, 2, 67, 97, 249973] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_3015210322577 : Nat.Prime 3015210322577 := by
  refine lucas_cert 3015210322577 5 6 [2, 2, 2, 2, 29, 6498298109] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_6498298109 | norm_num

theorem pr_14274005667079519 : Nat.Prime 14274005667079519 := by
  refine lucas_cert 14274005667079519 3 7 [2, 3, 3, 263, 3015210322577] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_3015210322577 | norm_num

theorem pr_165556068409105031197121052671 : Nat.Prime 165556068409105031197121052671 := by
  refine lucas_cert 165556068409105031197121052671 7 13 [2, 5, 9007, 128771299, 14274005667079519] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_128771299 | exact pr_14274005667079519 | norm_num

theorem pr_165556068409105031197121052673 : Nat.Prime 165556068409105031197121052673 := by
  refine lucas_cert 165556068409105031197121052673 7 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3467] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_112529513 : Nat.Prime 112529513 := by
  refine lucas_cert 112529513 3 4 [2, 2, 2, 29, 485041] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_18454840133 : Nat.Prime 18454840133 := by
  refine lucas_cert 18454840133 2 5 [2, 2, 41, 112529513] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_112529513 | norm_num

theorem pr_36909680267 : Nat.Prime 36909680267 := by
  refine lucas_cert 36909680267 2 5 [2, 18454840133] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> first | exact pr_18454840133 | norm_num

theorem pr_29169509 : Nat.Prime 29169509 := by
  refine lucas_cert 29169509 2 4 [2, 2, 131, 55667] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_151423880035531 : Nat.Prime 151423880035531 := by
  refine lucas_cert 151423880035531 3 6 [2, 3, 5, 173039, 29169509] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_29169509 | norm_num

theorem pr_612275716510396512838040420351 : Nat.Prime 612275716510396512838040420351 := by
  refine lucas_cert 612275716510396512838040420351 7 13 [2, 5, 5, 7, 313, 36909680267, 151423880035531] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_36909680267 | exact pr_151423880035531 | norm_num

theorem pr_612275716510396512838040420353 : Nat.Prime 612275716510396512838040420353 := by
  refine lucas_cert 612275716510396512838040420353 10 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2137] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_2201281501 : Nat.Prime 2201281501 := by
  refine lucas_cert 2201281501 2 4 [2, 2, 3, 5, 5, 5, 11, 89, 1499] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_528325425595545018300649 : Nat.Prime 528325425595545018300649 := by
  refine lucas_cert 528325425595545018300649 17 10 [2, 2, 2, 3, 3, 79, 223, 313, 604529, 2201281501] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2201281501 | norm_num

theorem pr_28643157665408217211719502528511 : Nat.Prime 28643157665408217211719502528511 := by
  refine lucas_cert 28643157665408217211719502528511 7 14 [2, 5, 37, 146527, 528325425595545018300649] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_528325425595545018300649 | norm_num

theorem pr_28643157665408217211719502528513 : Nat.Prime 28643157665408217211719502528513 := by
  refine lucas_cert 28643157665408217211719502528513 5 14 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2777] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_71819347 : Nat.Prime 71819347 := by
  refine lucas_cert 71819347 3 4 [2, 3, 53, 449, 503] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1120426915749917 : Nat.Prime 1120426915749917 := by
  refine lucas_cert 1120426915749917 2 7 [2, 2, 17, 61, 3761, 71819347] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_71819347 | norm_num

theorem pr_7684213 : Nat.Prime 7684213 := by
  refine lucas_cert 7684213 6 3 [2, 2, 3, 103, 6217] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_5222145343 : Nat.Prime 5222145343 := by
  refine lucas_cert 5222145343 3 5 [2, 3, 59, 911, 16193] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_89921155393240488891527051870207 : Nat.Prime 89921155393240488891527051870207 := by
  refine lucas_cert 89921155393240488891527051870207 5 14 [2, 7684213, 5222145343, 1120426915749917] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_7684213 | exact pr_5222145343 | exact pr_1120426915749917 | norm_num

theorem pr_89921155393240488891527051870209 : Nat.Prime 89921155393240488891527051870209 := by
  refine lucas_cert 89921155393240488891527051870209 23 14 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1453] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_212254662424223 : Nat.Prime 212254662424223 := by
  refine lucas_cert 212254662424223 5 6 [2, 11, 59, 97, 563, 1609, 1861] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_124300369 : Nat.Prime 124300369 := by
  refine lucas_cert 124300369 11 4 [2, 2, 2, 2, 3, 3, 863197] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_55876817467985497 : Nat.Prime 55876817467985497 := by
  refine lucas_cert 55876817467985497 5 7 [2, 2, 2, 3, 23, 814367, 124300369] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_124300369 | norm_num

theorem pr_335260904807912983 : Nat.Prime 335260904807912983 := by
  refine lucas_cert 335260904807912983 5 8 [2, 3, 55876817467985497] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_55876817467985497 | norm_num

theorem pr_996249662436603847333656215420927 : Nat.Prime 996249662436603847333656215420927 := by
  refine lucas_cert 996249662436603847333656215420927 5 14 [2, 7, 212254662424223, 335260904807912983] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_212254662424223 | exact pr_335260904807912983 | norm_num

theorem pr_996249662436603847333656215420929 : Nat.Prime 996249662436603847333656215420929 := by
  refine lucas_cert 996249662436603847333656215420929 7 14 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2683] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_8497091 : Nat.Prime 8497091 := by
  refine lucas_cert 8497091 6 3 [2, 5, 7, 7, 17341] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_662773099 : Nat.Prime 662773099 := by
  refine lucas_cert 662773099 2 4 [2, 3, 13, 8497091] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_8497091 | norm_num

theorem pr_27836470159 : Nat.Prime 27836470159 := by
  refine lucas_cert 27836470159 3 5 [2, 3, 7, 662773099] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_662773099 | norm_num

theorem pr_5344602270529 : Nat.Prime 5344602270529 := by
  refine lucas_cert 5344602270529 17 6 [2, 2, 2, 2, 2, 2, 3, 27836470159] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_27836470159 | norm_num

theorem pr_9736593549569 : Nat.Prime 9736593549569 := by
  refine lucas_cert 9736593549569 3 6 [2, 2, 2, 2, 2, 2, 2, 2, 53, 157, 181, 25253] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_170460223 : Nat.Prime 170460223 := by
  refine lucas_cert 170460223 5 4 [2, 3, 23, 593, 2083] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_17740893168802109063700121751912447 : Nat.Prime 17740893168802109063700121751912447 := by
  refine lucas_cert 17740893168802109063700121751912447 5 15 [2, 170460223, 5344602270529, 9736593549569] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_170460223 | exact pr_5344602270529 | exact pr_9736593549569 | norm_num

theorem pr_17740893168802109063700121751912449 : Nat.Prime 17740893168802109063700121751912449 := by
  refine lucas_cert 17740893168802109063700121751912449 11 15 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 7963] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_2750126148300103 : Nat.Prime 2750126148300103 := by
  refine lucas_cert 2750126148300103 3 7 [2, 3, 11, 13, 13, 167, 2081, 709469] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_363016651575613597 : Nat.Prime 363016651575613597 := by
  refine lucas_cert 363016651575613597 2 8 [2, 2, 3, 11, 2750126148300103] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2750126148300103 | norm_num

theorem pr_232999549 : Nat.Prime 232999549 := by
  refine lucas_cert 232999549 2 4 [2, 2, 3, 199, 97571] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_47013478293113412716589221299617791 : Nat.Prime 47013478293113412716589221299617791 := by
  refine lucas_cert 47013478293113412716589221299617791 7 15 [2, 5, 17, 37, 97, 911, 232999549, 363016651575613597] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_232999549 | exact pr_363016651575613597 | norm_num

theorem pr_47013478293113412716589221299617793 : Nat.Prime 47013478293113412716589221299617793 := by
  refine lucas_cert 47013478293113412716589221299617793 17 15 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3517] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_3740903 : Nat.Prime 3740903 := by
  refine lucas_cert 3740903 5 3 [2, 11, 97, 1753] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1376009 : Nat.Prime 1376009 := by
  refine lucas_cert 1376009 3 3 [2, 2, 2, 172001] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_11008073 : Nat.Prime 11008073 := by
  refine lucas_cert 11008073 3 3 [2, 2, 2, 1376009] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_1376009 | norm_num

theorem pr_16950484112762238943 : Nat.Prime 16950484112762238943 := by
  refine lucas_cert 16950484112762238943 3 8 [2, 3, 31, 2213, 3740903, 11008073] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_3740903 | exact pr_11008073 | norm_num

theorem pr_203405809353146867317 : Nat.Prime 203405809353146867317 := by
  refine lucas_cert 203405809353146867317 2 9 [2, 2, 3, 16950484112762238943] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_16950484112762238943 | norm_num

theorem pr_1220434856118881203903 : Nat.Prime 1220434856118881203903 := by
  refine lucas_cert 1220434856118881203903 3 9 [2, 3, 203405809353146867317] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_203405809353146867317 | norm_num

theorem pr_30610640597777058344035933917671 : Nat.Prime 30610640597777058344035933917671 := by
  refine lucas_cert 30610640597777058344035933917671 7 14 [2, 5, 11, 6983, 32653, 1220434856118881203903] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1220434856118881203903 | norm_num

theorem pr_221927144333883672994260520903114751 : Nat.Prime 221927144333883672994260520903114751 := by
  refine lucas_cert 221927144333883672994260520903114751 7 15 [2, 5, 5, 5, 29, 30610640597777058344035933917671] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_30610640597777058344035933917671 | norm_num

theorem pr_221927144333883672994260520903114753 : Nat.Prime 221927144333883672994260520903114753 := by
  refine lucas_cert 221927144333883672994260520903114753 5 15 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2767] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_487306837 : Nat.Prime 487306837 := by
  refine lucas_cert 487306837 7 4 [2, 2, 3, 3, 17, 29, 27457] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_3275427289 : Nat.Prime 3275427289 := by
  refine lucas_cert 3275427289 11 4 [2, 2, 2, 3, 7, 2677, 7283] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_630864011949633945008893 : Nat.Prime 630864011949633945008893 := by
  refine lucas_cert 630864011949633945008893 2 10 [2, 2, 3, 3, 10979, 487306837, 3275427289] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_487306837 | exact pr_3275427289 | norm_num

theorem pr_6039892050405795389515141583 : Nat.Prime 6039892050405795389515141583 := by
  refine lucas_cert 6039892050405795389515141583 5 12 [2, 4787, 630864011949633945008893] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_630864011949633945008893 | norm_num

theorem pr_80934553475437658219502897212201 : Nat.Prime 80934553475437658219502897212201 := by
  refine lucas_cert 80934553475437658219502897212201 3 14 [2, 2, 2, 5, 5, 67, 6039892050405795389515141583] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_6039892050405795389515141583 | norm_num

theorem pr_3932609953371515812885645775540846591 : Nat.Prime 3932609953371515812885645775540846591 := by
  refine lucas_cert 3932609953371515812885645775540846591 7 16 [2, 5, 43, 113, 80934553475437658219502897212201] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_80934553475437658219502897212201 | norm_num

theorem pr_3932609953371515812885645775540846593 : Nat.Prime 3932609953371515812885645775540846593 := by
  refine lucas_cert 3932609953371515812885645775540846593 5 16 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 227] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_5202924198583 : Nat.Prime 5202924198583 := by
  refine lucas_cert 5202924198583 3 6 [2, 3, 11, 11, 307, 733, 31847] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_388023751 : Nat.Prime 388023751 := by
  refine lucas_cert 388023751 11 4 [2, 3, 3, 3, 5, 5, 5, 5, 11497] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_436073363359814421683929 : Nat.Prime 436073363359814421683929 := by
  refine lucas_cert 436073363359814421683929 13 10 [2, 2, 2, 3, 3, 3, 388023751, 5202924198583] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_388023751 | exact pr_5202924198583 | norm_num

theorem pr_24724624839001681281747272229042782207 : Nat.Prime 24724624839001681281747272229042782207 := by
  refine lucas_cert 24724624839001681281747272229042782207 5 16 [2, 11, 47, 1871, 4603, 6367, 436073363359814421683929] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_436073363359814421683929 | norm_num

theorem pr_24724624839001681281747272229042782209 : Nat.Prime 24724624839001681281747272229042782209 := by
  refine lucas_cert 24724624839001681281747272229042782209 7 16 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 8563] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_66810341107 : Nat.Prime 66810341107 := by
  refine lucas_cert 66810341107 3 5 [2, 3, 3, 3, 3, 127, 293, 11083] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_95271546418583 : Nat.Prime 95271546418583 := by
  refine lucas_cert 95271546418583 5 6 [2, 23, 31, 66810341107] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_66810341107 | norm_num

theorem pr_3474871 : Nat.Prime 3474871 := by
  refine lucas_cert 3474871 6 3 [2, 3, 5, 7, 16547] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_2575878768650478792417155670917460787 : Nat.Prime 2575878768650478792417155670917460787 := by
  refine lucas_cert 2575878768650478792417155670917460787 3 16 [2, 3, 7, 17, 37, 53, 347, 461, 34739, 3474871, 95271546418583] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_3474871 | exact pr_95271546418583 | norm_num

theorem pr_25758787686504787924171556709174607871 : Nat.Prime 25758787686504787924171556709174607871 := by
  refine lucas_cert 25758787686504787924171556709174607871 7 16 [2, 5, 2575878768650478792417155670917460787] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_2575878768650478792417155670917460787 | norm_num

theorem pr_25758787686504787924171556709174607873 : Nat.Prime 25758787686504787924171556709174607873 := by
  refine lucas_cert 25758787686504787924171556709174607873 5 16 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 53527] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_77920133 : Nat.Prime 77920133 := by
  refine lucas_cert 77920133 2 4 [2, 2, 179, 108827] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_5599393185473968253 : Nat.Prime 5599393185473968253 := by
  refine lucas_cert 5599393185473968253 2 8 [2, 2, 19, 29, 157, 207673, 77920133] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_77920133 | norm_num

theorem pr_6537450276848348679491913186649 : Nat.Prime 6537450276848348679491913186649 := by
  refine lucas_cert 6537450276848348679491913186649 7 13 [2, 2, 2, 3, 3, 41, 101, 151, 25933, 5599393185473968253] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_5599393185473968253 | norm_num

theorem pr_38148048974995937532925955937184776191 : Nat.Prime 38148048974995937532925955937184776191 := by
  refine lucas_cert 38148048974995937532925955937184776191 19 16 [2, 5, 13, 44887, 6537450276848348679491913186649] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_6537450276848348679491913186649 | norm_num

theorem pr_38148048974995937532925955937184776193 : Nat.Prime 38148048974995937532925955937184776193 := by
  refine lucas_cert 38148048974995937532925955937184776193 7 16 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 367] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_22381789 : Nat.Prime 22381789 := by
  refine lucas_cert 22381789 2 4 [2, 2, 3, 11, 13, 13043] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_43103028310513 : Nat.Prime 43103028310513 := by
  refine lucas_cert 43103028310513 5 6 [2, 2, 2, 2, 3, 53, 757, 22381789] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_22381789 | norm_num

theorem pr_630845651 : Nat.Prime 630845651 := by
  refine lucas_cert 630845651 2 4 [2, 5, 5, 71, 83, 2141] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_5046765209 : Nat.Prime 5046765209 := by
  refine lucas_cert 5046765209 3 5 [2, 2, 2, 630845651] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_630845651 | norm_num

theorem pr_332375414337295522316444659188457661 : Nat.Prime 332375414337295522316444659188457661 := by
  refine lucas_cert 332375414337295522316444659188457661 2 15 [2, 2, 5, 61, 439, 877, 3253, 5046765209, 43103028310513] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_5046765209 | exact pr_43103028310513 | norm_num

theorem pr_17258925764878407291803705373019852505087 : Nat.Prime 17258925764878407291803705373019852505087 := by
  refine lucas_cert 17258925764878407291803705373019852505087 7 17 [2, 7, 3709, 332375414337295522316444659188457661] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_332375414337295522316444659188457661 | norm_num

theorem pr_17258925764878407291803705373019852505089 : Nat.Prime 17258925764878407291803705373019852505089 := by
  refine lucas_cert 17258925764878407291803705373019852505089 7 17 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 27673] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_45193177 : Nat.Prime 45193177 := by
  refine lucas_cert 45193177 5 4 [2, 2, 2, 3, 3, 7, 89669] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_723090833 : Nat.Prime 723090833 := by
  refine lucas_cert 723090833 3 4 [2, 2, 2, 2, 45193177] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_45193177 | norm_num

theorem pr_92620951 : Nat.Prime 92620951 := by
  refine lucas_cert 92620951 3 4 [2, 3, 5, 5, 617473] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_86781533 : Nat.Prime 86781533 := by
  refine lucas_cert 86781533 2 4 [2, 2, 17, 307, 4157] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_262080229661 : Nat.Prime 262080229661 := by
  refine lucas_cert 262080229661 2 5 [2, 2, 5, 151, 86781533] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_86781533 | norm_num

theorem pr_46383483205863103 : Nat.Prime 46383483205863103 := by
  refine lucas_cert 46383483205863103 3 7 [2, 3, 13, 2269, 262080229661] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_262080229661 | norm_num

theorem pr_170537410567265576990453 : Nat.Prime 170537410567265576990453 := by
  refine lucas_cert 170537410567265576990453 2 10 [2, 2, 11, 83561, 46383483205863103] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_46383483205863103 | norm_num

theorem pr_114214634957312632680323642986733336788991 : Nat.Prime 114214634957312632680323642986733336788991 := by
  refine lucas_cert 114214634957312632680323642986733336788991 7 18 [2, 5, 92620951, 723090833, 170537410567265576990453] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_92620951 | exact pr_723090833 | exact pr_170537410567265576990453 | norm_num

theorem pr_114214634957312632680323642986733336788993 : Nat.Prime 114214634957312632680323642986733336788993 := by
  refine lucas_cert 114214634957312632680323642986733336788993 7 18 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5087] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_23341523 : Nat.Prime 23341523 := by
  refine lucas_cert 23341523 2 4 [2, 1709, 6829] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | norm_num

theorem pr_3267813221 : Nat.Prime 3267813221 := by
  refine lucas_cert 3267813221 2 4 [2, 2, 5, 7, 23341523] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_23341523 | norm_num

theorem pr_901491633277271 : Nat.Prime 901491633277271 := by
  refine lucas_cert 901491633277271 11 7 [2, 5, 7, 7, 563, 3267813221] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_3267813221 | norm_num

theorem pr_1802983266554543 : Nat.Prime 1802983266554543 := by
  refine lucas_cert 1802983266554543 5 7 [2, 901491633277271] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> first | exact pr_901491633277271 | norm_num

theorem pr_1539788599 : Nat.Prime 1539788599 := by
  refine lucas_cert 1539788599 3 4 [2, 3, 3, 911, 93901] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_135501396713 : Nat.Prime 135501396713 := by
  refine lucas_cert 135501396713 3 5 [2, 2, 2, 11, 1539788599] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1539788599 | norm_num

theorem pr_15188125812233246143 : Nat.Prime 15188125812233246143 := by
  refine lucas_cert 15188125812233246143 3 8 [2, 3, 19, 19, 51749, 135501396713] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_135501396713 | norm_num

theorem pr_2108047 : Nat.Prime 2108047 := by
  refine lucas_cert 2108047 3 3 [2, 3, 351341] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | norm_num

theorem pr_115453251174168359088068454133729232683007 : Nat.Prime 115453251174168359088068454133729232683007 := by
  refine lucas_cert 115453251174168359088068454133729232683007 5 18 [2, 2108047, 1802983266554543, 15188125812233246143] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_2108047 | exact pr_1802983266554543 | exact pr_15188125812233246143 | norm_num

theorem pr_115453251174168359088068454133729232683009 : Nat.Prime 115453251174168359088068454133729232683009 := by
  refine lucas_cert 115453251174168359088068454133729232683009 11 18 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 30853] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1597793 : Nat.Prime 1597793 := by
  refine lucas_cert 1597793 3 3 [2, 2, 2, 2, 2, 7, 7, 1019] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_47933791 : Nat.Prime 47933791 := by
  refine lucas_cert 47933791 3 4 [2, 3, 5, 1597793] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_1597793 | norm_num

theorem pr_7686470989597 : Nat.Prime 7686470989597 := by
  refine lucas_cert 7686470989597 2 6 [2, 2, 3, 7, 23, 83, 47933791] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_47933791 | norm_num

theorem pr_19256039512544550043 : Nat.Prime 19256039512544550043 := by
  refine lucas_cert 19256039512544550043 2 9 [2, 3, 3, 139177, 7686470989597] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_7686470989597 | norm_num

theorem pr_5201839713971 : Nat.Prime 5201839713971 := by
  refine lucas_cert 5201839713971 10 6 [2, 5, 17, 105977, 288733] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1040392717643395473391161189054304965623807 : Nat.Prime 1040392717643395473391161189054304965623807 := by
  refine lucas_cert 1040392717643395473391161189054304965623807 5 18 [2, 11, 11, 79, 543289, 5201839713971, 19256039512544550043] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_5201839713971 | exact pr_19256039512544550043 | norm_num

theorem pr_1040392717643395473391161189054304965623809 : Nat.Prime 1040392717643395473391161189054304965623809 := by
  refine lucas_cert 1040392717643395473391161189054304965623809 7 18 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 7723] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_16420819 : Nat.Prime 16420819 := by
  refine lucas_cert 16420819 2 3 [2, 3, 571, 4793] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_2137717 : Nat.Prime 2137717 := by
  refine lucas_cert 2137717 2 3 [2, 2, 3, 3, 7, 17, 499] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_4681277098540852173125579 : Nat.Prime 4681277098540852173125579 := by
  refine lucas_cert 4681277098540852173125579 2 11 [2, 17, 67, 223, 262519, 2137717, 16420819] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2137717 | exact pr_16420819 | norm_num

theorem pr_1595181610388730419985856653756937 : Nat.Prime 1595181610388730419985856653756937 := by
  refine lucas_cert 1595181610388730419985856653756937 7 14 [2, 2, 2, 3, 3, 103, 45949, 4681277098540852173125579] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_4681277098540852173125579 | norm_num

theorem pr_27417981519361498458716904164774233157 : Nat.Prime 27417981519361498458716904164774233157 := by
  refine lucas_cert 27417981519361498458716904164774233157 2 16 [2, 2, 4297, 1595181610388730419985856653756937] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_1595181610388730419985856653756937 | norm_num

theorem pr_11924573686437664186668238525535279936176127 : Nat.Prime 11924573686437664186668238525535279936176127 := by
  refine lucas_cert 11924573686437664186668238525535279936176127 5 18 [2, 11, 53, 373, 27417981519361498458716904164774233157] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_27417981519361498458716904164774233157 | norm_num

theorem pr_11924573686437664186668238525535279936176129 : Nat.Prime 11924573686437664186668238525535279936176129 := by
  refine lucas_cert 11924573686437664186668238525535279936176129 13 18 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14753] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num



theorem main_H1 : ∀ n : ℕ, 1 ≤ n → n ≤ 50 → ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ n - 1) ∧ Nat.Prime (p * 6 ^ n + 1) := by
  intro n h1 h2
  interval_cases n
  · exact ⟨2, by norm_num, by rw [show 2 * 6 ^ 1 - 1 = 11 by norm_num]; exact (by norm_num : Nat.Prime 11), by rw [show 2 * 6 ^ 1 + 1 = 13 by norm_num]; exact (by norm_num : Nat.Prime 13)⟩
  · exact ⟨2, by norm_num, by rw [show 2 * 6 ^ 2 - 1 = 71 by norm_num]; exact (by norm_num : Nat.Prime 71), by rw [show 2 * 6 ^ 2 + 1 = 73 by norm_num]; exact (by norm_num : Nat.Prime 73)⟩
  · exact ⟨2, by norm_num, by rw [show 2 * 6 ^ 3 - 1 = 431 by norm_num]; exact (by norm_num : Nat.Prime 431), by rw [show 2 * 6 ^ 3 + 1 = 433 by norm_num]; exact (by norm_num : Nat.Prime 433)⟩
  · exact ⟨2, by norm_num, by rw [show 2 * 6 ^ 4 - 1 = 2591 by norm_num]; exact (by norm_num : Nat.Prime 2591), by rw [show 2 * 6 ^ 4 + 1 = 2593 by norm_num]; exact (by norm_num : Nat.Prime 2593)⟩
  · exact ⟨47, by norm_num, by rw [show 47 * 6 ^ 5 - 1 = 365471 by norm_num]; exact (by norm_num : Nat.Prime 365471), by rw [show 47 * 6 ^ 5 + 1 = 365473 by norm_num]; exact (by norm_num : Nat.Prime 365473)⟩
  · exact ⟨3, by norm_num, by rw [show 3 * 6 ^ 6 - 1 = 139967 by norm_num]; exact (by norm_num : Nat.Prime 139967), by rw [show 3 * 6 ^ 6 + 1 = 139969 by norm_num]; exact (by norm_num : Nat.Prime 139969)⟩
  · exact ⟨53, by norm_num, by rw [show 53 * 6 ^ 7 - 1 = 14836607 by norm_num]; exact pr_14836607, by rw [show 53 * 6 ^ 7 + 1 = 14836609 by norm_num]; exact pr_14836609⟩
  · exact ⟨677, by norm_num, by rw [show 677 * 6 ^ 8 - 1 = 1137100031 by norm_num]; exact pr_1137100031, by rw [show 677 * 6 ^ 8 + 1 = 1137100033 by norm_num]; exact pr_1137100033⟩
  · exact ⟨823, by norm_num, by rw [show 823 * 6 ^ 9 - 1 = 8293943807 by norm_num]; exact pr_8293943807, by rw [show 823 * 6 ^ 9 + 1 = 8293943809 by norm_num]; exact pr_8293943809⟩
  · exact ⟨227, by norm_num, by rw [show 227 * 6 ^ 10 - 1 = 13725821951 by norm_num]; exact pr_13725821951, by rw [show 227 * 6 ^ 10 + 1 = 13725821953 by norm_num]; exact pr_13725821953⟩
  · exact ⟨1907, by norm_num, by rw [show 1907 * 6 ^ 11 - 1 = 691853985791 by norm_num]; exact pr_691853985791, by rw [show 1907 * 6 ^ 11 + 1 = 691853985793 by norm_num]; exact pr_691853985793⟩
  · exact ⟨1103, by norm_num, by rw [show 1103 * 6 ^ 12 - 1 = 2400990916607 by norm_num]; exact pr_2400990916607, by rw [show 1103 * 6 ^ 12 + 1 = 2400990916609 by norm_num]; exact pr_2400990916609⟩
  · exact ⟨17, by norm_num, by rw [show 17 * 6 ^ 13 - 1 = 222031798271 by norm_num]; exact pr_222031798271, by rw [show 17 * 6 ^ 13 + 1 = 222031798273 by norm_num]; exact pr_222031798273⟩
  · exact ⟨163, by norm_num, by rw [show 163 * 6 ^ 14 - 1 = 12773358747647 by norm_num]; exact pr_12773358747647, by rw [show 163 * 6 ^ 14 + 1 = 12773358747649 by norm_num]; exact pr_12773358747649⟩
  · exact ⟨2693, by norm_num, by rw [show 2693 * 6 ^ 15 - 1 = 1266208163463167 by norm_num]; exact pr_1266208163463167, by rw [show 2693 * 6 ^ 15 + 1 = 1266208163463169 by norm_num]; exact pr_1266208163463169⟩
  · exact ⟨1213, by norm_num, by rw [show 1213 * 6 ^ 16 - 1 = 3422006317744127 by norm_num]; exact pr_3422006317744127, by rw [show 1213 * 6 ^ 16 + 1 = 3422006317744129 by norm_num]; exact pr_3422006317744129⟩
  · exact ⟨277, by norm_num, by rw [show 277 * 6 ^ 17 - 1 = 4688684666191871 by norm_num]; exact pr_4688684666191871, by rw [show 277 * 6 ^ 17 + 1 = 4688684666191873 by norm_num]; exact pr_4688684666191873⟩
  · exact ⟨2767, by norm_num, by rw [show 2767 * 6 ^ 18 - 1 = 281016400101507071 by norm_num]; exact pr_281016400101507071, by rw [show 2767 * 6 ^ 18 + 1 = 281016400101507073 by norm_num]; exact pr_281016400101507073⟩
  · exact ⟨887, by norm_num, by rw [show 887 * 6 ^ 19 - 1 = 540502089389309951 by norm_num]; exact pr_540502089389309951, by rw [show 887 * 6 ^ 19 + 1 = 540502089389309953 by norm_num]; exact pr_540502089389309953⟩
  · exact ⟨8353, by norm_num, by rw [show 8353 * 6 ^ 20 - 1 = 30539891449846038527 by norm_num]; exact pr_30539891449846038527, by rw [show 8353 * 6 ^ 20 + 1 = 30539891449846038529 by norm_num]; exact pr_30539891449846038529⟩
  · exact ⟨1013, by norm_num, by rw [show 1013 * 6 ^ 21 - 1 = 22222130998702768127 by norm_num]; exact pr_22222130998702768127, by rw [show 1013 * 6 ^ 21 + 1 = 22222130998702768129 by norm_num]; exact pr_22222130998702768129⟩
  · exact ⟨773, by norm_num, by rw [show 773 * 6 ^ 22 - 1 = 101743577070072496127 by norm_num]; exact pr_101743577070072496127, by rw [show 773 * 6 ^ 22 + 1 = 101743577070072496129 by norm_num]; exact pr_101743577070072496129⟩
  · exact ⟨6967, by norm_num, by rw [show 6967 * 6 ^ 23 - 1 = 5502050464014450819071 by norm_num]; exact pr_5502050464014450819071, by rw [show 6967 * 6 ^ 23 + 1 = 5502050464014450819073 by norm_num]; exact pr_5502050464014450819073⟩
  · exact ⟨1423, by norm_num, by rw [show 1423 * 6 ^ 24 - 1 = 6742716644431660843007 by norm_num]; exact pr_6742716644431660843007, by rw [show 1423 * 6 ^ 24 + 1 = 6742716644431660843009 by norm_num]; exact pr_6742716644431660843009⟩
  · exact ⟨2593, by norm_num, by rw [show 2593 * 6 ^ 25 - 1 = 73719736861607715667967 by norm_num]; exact pr_73719736861607715667967, by rw [show 2593 * 6 ^ 25 + 1 = 73719736861607715667969 by norm_num]; exact pr_73719736861607715667969⟩
  · exact ⟨9643, by norm_num, by rw [show 9643 * 6 ^ 26 - 1 = 1644919604835672662212607 by norm_num]; exact pr_1644919604835672662212607, by rw [show 9643 * 6 ^ 26 + 1 = 1644919604835672662212609 by norm_num]; exact pr_1644919604835672662212609⟩
  · exact ⟨157, by norm_num, by rw [show 157 * 6 ^ 27 - 1 = 160687987945162672177151 by norm_num]; exact pr_160687987945162672177151, by rw [show 157 * 6 ^ 27 + 1 = 160687987945162672177153 by norm_num]; exact pr_160687987945162672177153⟩
  · exact ⟨18013, by norm_num, by rw [show 18013 * 6 ^ 28 - 1 = 110616792109154721551351807 by norm_num]; exact pr_110616792109154721551351807, by rw [show 18013 * 6 ^ 28 + 1 = 110616792109154721551351809 by norm_num]; exact pr_110616792109154721551351809⟩
  · exact ⟨263, by norm_num, by rw [show 263 * 6 ^ 29 - 1 = 9690406814425478854606847 by norm_num]; exact pr_9690406814425478854606847, by rw [show 263 * 6 ^ 29 + 1 = 9690406814425478854606849 by norm_num]; exact pr_9690406814425478854606849⟩
  · exact ⟨2137, by norm_num, by rw [show 2137 * 6 ^ 30 - 1 = 472434966443207185831821311 by norm_num]; exact pr_472434966443207185831821311, by rw [show 2137 * 6 ^ 30 + 1 = 472434966443207185831821313 by norm_num]; exact pr_472434966443207185831821313⟩
  · exact ⟨2837, by norm_num, by rw [show 2837 * 6 ^ 31 - 1 = 3763120261486323218169987071 by norm_num]; exact pr_3763120261486323218169987071, by rw [show 2837 * 6 ^ 31 + 1 = 3763120261486323218169987073 by norm_num]; exact pr_3763120261486323218169987073⟩
  · exact ⟨107, by norm_num, by rw [show 107 * 6 ^ 32 - 1 = 851576738764264894629937151 by norm_num]; exact pr_851576738764264894629937151, by rw [show 107 * 6 ^ 32 + 1 = 851576738764264894629937153 by norm_num]; exact pr_851576738764264894629937153⟩
  · exact ⟨3467, by norm_num, by rw [show 3467 * 6 ^ 33 - 1 = 165556068409105031197121052671 by norm_num]; exact pr_165556068409105031197121052671, by rw [show 3467 * 6 ^ 33 + 1 = 165556068409105031197121052673 by norm_num]; exact pr_165556068409105031197121052673⟩
  · exact ⟨2137, by norm_num, by rw [show 2137 * 6 ^ 34 - 1 = 612275716510396512838040420351 by norm_num]; exact pr_612275716510396512838040420351, by rw [show 2137 * 6 ^ 34 + 1 = 612275716510396512838040420353 by norm_num]; exact pr_612275716510396512838040420353⟩
  · exact ⟨17, by norm_num, by rw [show 17 * 6 ^ 35 - 1 = 29224203595723184047487188991 by norm_num]; exact pr_29224203595723184047487188991, by rw [show 17 * 6 ^ 35 + 1 = 29224203595723184047487188993 by norm_num]; exact pr_29224203595723184047487188993⟩
  · exact ⟨2777, by norm_num, by rw [show 2777 * 6 ^ 36 - 1 = 28643157665408217211719502528511 by norm_num]; exact pr_28643157665408217211719502528511, by rw [show 2777 * 6 ^ 36 + 1 = 28643157665408217211719502528513 by norm_num]; exact pr_28643157665408217211719502528513⟩
  · exact ⟨1453, by norm_num, by rw [show 1453 * 6 ^ 37 - 1 = 89921155393240488891527051870207 by norm_num]; exact pr_89921155393240488891527051870207, by rw [show 1453 * 6 ^ 37 + 1 = 89921155393240488891527051870209 by norm_num]; exact pr_89921155393240488891527051870209⟩
  · exact ⟨2683, by norm_num, by rw [show 2683 * 6 ^ 38 - 1 = 996249662436603847333656215420927 by norm_num]; exact pr_996249662436603847333656215420927, by rw [show 2683 * 6 ^ 38 + 1 = 996249662436603847333656215420929 by norm_num]; exact pr_996249662436603847333656215420929⟩
  · exact ⟨7963, by norm_num, by rw [show 7963 * 6 ^ 39 - 1 = 17740893168802109063700121751912447 by norm_num]; exact pr_17740893168802109063700121751912447, by rw [show 7963 * 6 ^ 39 + 1 = 17740893168802109063700121751912449 by norm_num]; exact pr_17740893168802109063700121751912449⟩
  · exact ⟨3517, by norm_num, by rw [show 3517 * 6 ^ 40 - 1 = 47013478293113412716589221299617791 by norm_num]; exact pr_47013478293113412716589221299617791, by rw [show 3517 * 6 ^ 40 + 1 = 47013478293113412716589221299617793 by norm_num]; exact pr_47013478293113412716589221299617793⟩
  · exact ⟨2767, by norm_num, by rw [show 2767 * 6 ^ 41 - 1 = 221927144333883672994260520903114751 by norm_num]; exact pr_221927144333883672994260520903114751, by rw [show 2767 * 6 ^ 41 + 1 = 221927144333883672994260520903114753 by norm_num]; exact pr_221927144333883672994260520903114753⟩
  · exact ⟨53527, by norm_num, by rw [show 53527 * 6 ^ 42 - 1 = 25758787686504787924171556709174607871 by norm_num]; exact pr_25758787686504787924171556709174607871, by rw [show 53527 * 6 ^ 42 + 1 = 25758787686504787924171556709174607873 by norm_num]; exact pr_25758787686504787924171556709174607873⟩
  · exact ⟨8563, by norm_num, by rw [show 8563 * 6 ^ 43 - 1 = 24724624839001681281747272229042782207 by norm_num]; exact pr_24724624839001681281747272229042782207, by rw [show 8563 * 6 ^ 43 + 1 = 24724624839001681281747272229042782209 by norm_num]; exact pr_24724624839001681281747272229042782209⟩
  · exact ⟨227, by norm_num, by rw [show 227 * 6 ^ 44 - 1 = 3932609953371515812885645775540846591 by norm_num]; exact pr_3932609953371515812885645775540846591, by rw [show 227 * 6 ^ 44 + 1 = 3932609953371515812885645775540846593 by norm_num]; exact pr_3932609953371515812885645775540846593⟩
  · exact ⟨367, by norm_num, by rw [show 367 * 6 ^ 45 - 1 = 38148048974995937532925955937184776191 by norm_num]; exact pr_38148048974995937532925955937184776191, by rw [show 367 * 6 ^ 45 + 1 = 38148048974995937532925955937184776193 by norm_num]; exact pr_38148048974995937532925955937184776193⟩
  · exact ⟨27673, by norm_num, by rw [show 27673 * 6 ^ 46 - 1 = 17258925764878407291803705373019852505087 by norm_num]; exact pr_17258925764878407291803705373019852505087, by rw [show 27673 * 6 ^ 46 + 1 = 17258925764878407291803705373019852505089 by norm_num]; exact pr_17258925764878407291803705373019852505089⟩
  · exact ⟨30853, by norm_num, by rw [show 30853 * 6 ^ 47 - 1 = 115453251174168359088068454133729232683007 by norm_num]; exact pr_115453251174168359088068454133729232683007, by rw [show 30853 * 6 ^ 47 + 1 = 115453251174168359088068454133729232683009 by norm_num]; exact pr_115453251174168359088068454133729232683009⟩
  · exact ⟨5087, by norm_num, by rw [show 5087 * 6 ^ 48 - 1 = 114214634957312632680323642986733336788991 by norm_num]; exact pr_114214634957312632680323642986733336788991, by rw [show 5087 * 6 ^ 48 + 1 = 114214634957312632680323642986733336788993 by norm_num]; exact pr_114214634957312632680323642986733336788993⟩
  · exact ⟨7723, by norm_num, by rw [show 7723 * 6 ^ 49 - 1 = 1040392717643395473391161189054304965623807 by norm_num]; exact pr_1040392717643395473391161189054304965623807, by rw [show 7723 * 6 ^ 49 + 1 = 1040392717643395473391161189054304965623809 by norm_num]; exact pr_1040392717643395473391161189054304965623809⟩
  · exact ⟨14753, by norm_num, by rw [show 14753 * 6 ^ 50 - 1 = 11924573686437664186668238525535279936176127 by norm_num]; exact pr_11924573686437664186668238525535279936176127, by rw [show 14753 * 6 ^ 50 + 1 = 11924573686437664186668238525535279936176129 by norm_num]; exact pr_11924573686437664186668238525535279936176129⟩

end OMA.P_oeis_a225057_R1_H1

theorem OMA.solution : OMA.R_oeis_a225057_R1.H1 := OMA.P_oeis_a225057_R1_H1.main_H1
