import OMAReductions.R_OeisA219023_conjecture_4_R1_H2_R1

namespace OMA.A219023Certificate

/-! A bounded search supplies explicit primes. Lucas certificates
verify the larger primes in Lean. -/

private def powMod (a m : ℕ) : ℕ → ℕ :=
  Nat.binaryRec (1 % m) fun b _ r =>
    let square := r * r % m
    if b then square * a % m else square

private theorem powMod_eq (a m e : ℕ) : powMod a m e = a ^ e % m := by
  induction e using Nat.binaryRec' with
  | zero => simp [powMod]
  | bit b n hb ih =>
    unfold powMod at ih ⊢
    rw [Nat.binaryRec_eq b n (Or.inr hb), ih]
    cases b
    · simp only [Nat.bit_false, Bool.false_eq_true, if_false]
      rw [Nat.mul_comm 2 n, pow_mul, pow_two]
      exact (Nat.mul_mod _ _ _).symm
    · simp only [Nat.bit_true, if_true]
      rw [Nat.mul_comm 2 n, pow_succ, pow_mul, pow_two]
      rw [← Nat.mul_mod (a ^ n) (a ^ n) m, Nat.mod_mul_mod]

private theorem powMod_eq_one_iff {a m e : ℕ} (hm : 1 < m) :
    powMod a m e = 1 ↔ (a : ZMod m) ^ e = 1 := by
  rw [powMod_eq, ← Nat.cast_pow]
  simpa only [Nat.cast_one, Nat.mod_eq_of_lt hm] using
    (ZMod.natCast_eq_natCast_iff' (a ^ e) 1 m).symm

private structure Certificate where
  prime : ℕ
  generator : ℕ
  factors : List ℕ

private def check (c : Certificate) (verified : List ℕ) : Bool :=
  decide (1 < c.prime) && decide (c.factors.prod = c.prime - 1) &&
    (c.factors.all (fun q => verified.contains q)) &&
    decide (powMod c.generator c.prime (c.prime - 1) = 1) &&
    c.factors.all (fun q => decide (powMod c.generator c.prime ((c.prime - 1) / q) ≠ 1))

private theorem check_sound {verified : List ℕ} (hv : ∀ p ∈ verified, Nat.Prime p)
    {c : Certificate} (h : check c verified = true) : c.prime.Prime := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_eq_mem] at h
  obtain ⟨⟨⟨⟨hp, hprod⟩, hknown⟩, hg⟩, horder⟩ := h
  apply lucas_primality c.prime (c.generator : ZMod c.prime) ((powMod_eq_one_iff hp).mp hg)
  intro q hq hd
  rw [← hprod] at hd
  have hqmem := mem_list_primes_of_dvd_prod hq.prime
    (fun r hr => (hv r (hknown r hr)).prime) hd
  exact fun heq => horder q hqmem ((powMod_eq_one_iff hp).mpr heq)

private theorem prime10079 : Nat.Prime 10079 := by
  apply check_sound (c := ⟨10079, 11, [2, 5039]⟩) (verified := [2, 5039])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime10253 : Nat.Prime 10253 := by
  apply check_sound (c := ⟨10253, 2, [2, 2, 11, 233]⟩) (verified := [2, 11, 233])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime10313 : Nat.Prime 10313 := by
  apply check_sound (c := ⟨10313, 3, [2, 2, 2, 1289]⟩) (verified := [2, 1289])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime10331 : Nat.Prime 10331 := by
  apply check_sound (c := ⟨10331, 2, [2, 5, 1033]⟩) (verified := [2, 5, 1033])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime10691 : Nat.Prime 10691 := by
  apply check_sound (c := ⟨10691, 2, [2, 5, 1069]⟩) (verified := [2, 5, 1069])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime13469 : Nat.Prime 13469 := by
  apply check_sound (c := ⟨13469, 2, [2, 2, 7, 13, 37]⟩) (verified := [2, 7, 13, 37])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime15361 : Nat.Prime 15361 := by
  apply check_sound (c := ⟨15361, 7, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5]⟩) (verified := [2, 3, 5])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime15373 : Nat.Prime 15373 := by
  apply check_sound (c := ⟨15373, 2, [2, 2, 3, 3, 7, 61]⟩) (verified := [2, 3, 7, 61])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime15731 : Nat.Prime 15731 := by
  apply check_sound (c := ⟨15731, 2, [2, 5, 11, 11, 13]⟩) (verified := [2, 5, 11, 13])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime16001 : Nat.Prime 16001 := by
  apply check_sound (c := ⟨16001, 3, [2, 2, 2, 2, 2, 2, 2, 5, 5, 5]⟩) (verified := [2, 5])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime16061 : Nat.Prime 16061 := by
  apply check_sound (c := ⟨16061, 12, [2, 2, 5, 11, 73]⟩) (verified := [2, 5, 11, 73])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime16097 : Nat.Prime 16097 := by
  apply check_sound (c := ⟨16097, 3, [2, 2, 2, 2, 2, 503]⟩) (verified := [2, 503])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime17939 : Nat.Prime 17939 := by
  apply check_sound (c := ⟨17939, 2, [2, 8969]⟩) (verified := [2, 8969])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime18181 : Nat.Prime 18181 := by
  apply check_sound (c := ⟨18181, 2, [2, 2, 3, 3, 5, 101]⟩) (verified := [2, 3, 5, 101])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime18217 : Nat.Prime 18217 := by
  apply check_sound (c := ⟨18217, 7, [2, 2, 2, 3, 3, 11, 23]⟩) (verified := [2, 3, 11, 23])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime18521 : Nat.Prime 18521 := by
  apply check_sound (c := ⟨18521, 3, [2, 2, 2, 5, 463]⟩) (verified := [2, 5, 463])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime19501 : Nat.Prime 19501 := by
  apply check_sound (c := ⟨19501, 2, [2, 2, 3, 5, 5, 5, 13]⟩) (verified := [2, 3, 5, 13])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime20021 : Nat.Prime 20021 := by
  apply check_sound (c := ⟨20021, 3, [2, 2, 5, 7, 11, 13]⟩) (verified := [2, 5, 7, 11, 13])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime20029 : Nat.Prime 20029 := by
  apply check_sound (c := ⟨20029, 2, [2, 2, 3, 1669]⟩) (verified := [2, 3, 1669])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime20051 : Nat.Prime 20051 := by
  apply check_sound (c := ⟨20051, 2, [2, 5, 5, 401]⟩) (verified := [2, 5, 401])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime20063 : Nat.Prime 20063 := by
  apply check_sound (c := ⟨20063, 5, [2, 7, 1433]⟩) (verified := [2, 7, 1433])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime20089 : Nat.Prime 20089 := by
  apply check_sound (c := ⟨20089, 7, [2, 2, 2, 3, 3, 3, 3, 31]⟩) (verified := [2, 3, 31])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime20107 : Nat.Prime 20107 := by
  apply check_sound (c := ⟨20107, 2, [2, 3, 3, 1117]⟩) (verified := [2, 3, 1117])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime20129 : Nat.Prime 20129 := by
  apply check_sound (c := ⟨20129, 3, [2, 2, 2, 2, 2, 17, 37]⟩) (verified := [2, 17, 37])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime20149 : Nat.Prime 20149 := by
  apply check_sound (c := ⟨20149, 2, [2, 2, 3, 23, 73]⟩) (verified := [2, 3, 23, 73])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime20177 : Nat.Prime 20177 := by
  apply check_sound (c := ⟨20177, 3, [2, 2, 2, 2, 13, 97]⟩) (verified := [2, 13, 97])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime20233 : Nat.Prime 20233 := by
  apply check_sound (c := ⟨20233, 5, [2, 2, 2, 3, 3, 281]⟩) (verified := [2, 3, 281])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime20323 : Nat.Prime 20323 := by
  apply check_sound (c := ⟨20323, 2, [2, 3, 3, 1129]⟩) (verified := [2, 3, 1129])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime20333 : Nat.Prime 20333 := by
  apply check_sound (c := ⟨20333, 3, [2, 2, 13, 17, 23]⟩) (verified := [2, 13, 17, 23])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime20347 : Nat.Prime 20347 := by
  apply check_sound (c := ⟨20347, 3, [2, 3, 3391]⟩) (verified := [2, 3, 3391])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime20357 : Nat.Prime 20357 := by
  apply check_sound (c := ⟨20357, 2, [2, 2, 7, 727]⟩) (verified := [2, 7, 727])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime20479 : Nat.Prime 20479 := by
  apply check_sound (c := ⟨20479, 3, [2, 3, 3413]⟩) (verified := [2, 3, 3413])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime20507 : Nat.Prime 20507 := by
  apply check_sound (c := ⟨20507, 2, [2, 10253]⟩) (verified := [2, 10253])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime10253
  · decide +kernel

private theorem prime20509 : Nat.Prime 20509 := by
  apply check_sound (c := ⟨20509, 2, [2, 2, 3, 1709]⟩) (verified := [2, 3, 1709])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime20551 : Nat.Prime 20551 := by
  apply check_sound (c := ⟨20551, 3, [2, 3, 5, 5, 137]⟩) (verified := [2, 3, 5, 137])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime20627 : Nat.Prime 20627 := by
  apply check_sound (c := ⟨20627, 2, [2, 10313]⟩) (verified := [2, 10313])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime10313
  · decide +kernel

private theorem prime20641 : Nat.Prime 20641 := by
  apply check_sound (c := ⟨20641, 7, [2, 2, 2, 2, 2, 3, 5, 43]⟩) (verified := [2, 3, 5, 43])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime20663 : Nat.Prime 20663 := by
  apply check_sound (c := ⟨20663, 5, [2, 10331]⟩) (verified := [2, 10331])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime10331
  · decide +kernel

private theorem prime20759 : Nat.Prime 20759 := by
  apply check_sound (c := ⟨20759, 7, [2, 97, 107]⟩) (verified := [2, 97, 107])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime20771 : Nat.Prime 20771 := by
  apply check_sound (c := ⟨20771, 2, [2, 5, 31, 67]⟩) (verified := [2, 5, 31, 67])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime20849 : Nat.Prime 20849 := by
  apply check_sound (c := ⟨20849, 3, [2, 2, 2, 2, 1303]⟩) (verified := [2, 1303])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime20857 : Nat.Prime 20857 := by
  apply check_sound (c := ⟨20857, 10, [2, 2, 2, 3, 11, 79]⟩) (verified := [2, 3, 11, 79])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime21193 : Nat.Prime 21193 := by
  apply check_sound (c := ⟨21193, 11, [2, 2, 2, 3, 883]⟩) (verified := [2, 3, 883])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime21211 : Nat.Prime 21211 := by
  apply check_sound (c := ⟨21211, 2, [2, 3, 5, 7, 101]⟩) (verified := [2, 3, 5, 7, 101])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime22271 : Nat.Prime 22271 := by
  apply check_sound (c := ⟨22271, 7, [2, 5, 17, 131]⟩) (verified := [2, 5, 17, 131])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime22697 : Nat.Prime 22697 := by
  apply check_sound (c := ⟨22697, 3, [2, 2, 2, 2837]⟩) (verified := [2, 2837])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime23117 : Nat.Prime 23117 := by
  apply check_sound (c := ⟨23117, 2, [2, 2, 5779]⟩) (verified := [2, 5779])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime24763 : Nat.Prime 24763 := by
  apply check_sound (c := ⟨24763, 2, [2, 3, 4127]⟩) (verified := [2, 3, 4127])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime27197 : Nat.Prime 27197 := by
  apply check_sound (c := ⟨27197, 2, [2, 2, 13, 523]⟩) (verified := [2, 13, 523])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime31397 : Nat.Prime 31397 := by
  apply check_sound (c := ⟨31397, 2, [2, 2, 47, 167]⟩) (verified := [2, 47, 167])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime34147 : Nat.Prime 34147 := by
  apply check_sound (c := ⟨34147, 3, [2, 3, 3, 7, 271]⟩) (verified := [2, 3, 7, 271])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime35879 : Nat.Prime 35879 := by
  apply check_sound (c := ⟨35879, 7, [2, 17939]⟩) (verified := [2, 17939])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime17939
  · decide +kernel

private theorem prime37423 : Nat.Prime 37423 := by
  apply check_sound (c := ⟨37423, 6, [2, 3, 3, 3, 3, 3, 7, 11]⟩) (verified := [2, 3, 7, 11])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime38851 : Nat.Prime 38851 := by
  apply check_sound (c := ⟨38851, 3, [2, 3, 5, 5, 7, 37]⟩) (verified := [2, 3, 5, 7, 37])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime44771 : Nat.Prime 44771 := by
  apply check_sound (c := ⟨44771, 6, [2, 5, 11, 11, 37]⟩) (verified := [2, 5, 11, 37])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime61493 : Nat.Prime 61493 := by
  apply check_sound (c := ⟨61493, 2, [2, 2, 15373]⟩) (verified := [2, 15373])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime15373
  · decide +kernel

private theorem prime141041 : Nat.Prime 141041 := by
  apply check_sound (c := ⟨141041, 3, [2, 2, 2, 2, 5, 41, 43]⟩) (verified := [2, 5, 41, 43])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime212507 : Nat.Prime 212507 := by
  apply check_sound (c := ⟨212507, 2, [2, 7, 43, 353]⟩) (verified := [2, 7, 43, 353])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime288773 : Nat.Prime 288773 := by
  apply check_sound (c := ⟨288773, 2, [2, 2, 11, 6563]⟩) (verified := [2, 11, 6563])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime309013 : Nat.Prime 309013 := by
  apply check_sound (c := ⟨309013, 2, [2, 2, 3, 11, 2341]⟩) (verified := [2, 3, 11, 2341])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime326863 : Nat.Prime 326863 := by
  apply check_sound (c := ⟨326863, 11, [2, 3, 3, 3, 6053]⟩) (verified := [2, 3, 6053])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime381791 : Nat.Prime 381791 := by
  apply check_sound (c := ⟨381791, 7, [2, 5, 73, 523]⟩) (verified := [2, 5, 73, 523])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime439559 : Nat.Prime 439559 := by
  apply check_sound (c := ⟨439559, 7, [2, 7, 31397]⟩) (verified := [2, 7, 31397])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime31397
  · decide +kernel

private theorem prime463889 : Nat.Prime 463889 := by
  apply check_sound (c := ⟨463889, 3, [2, 2, 2, 2, 79, 367]⟩) (verified := [2, 79, 367])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime474043 : Nat.Prime 474043 := by
  apply check_sound (c := ⟨474043, 5, [2, 3, 41, 41, 47]⟩) (verified := [2, 3, 41, 47])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime476713 : Nat.Prime 476713 := by
  apply check_sound (c := ⟨476713, 5, [2, 2, 2, 3, 3, 3, 2207]⟩) (verified := [2, 3, 2207])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime483719 : Nat.Prime 483719 := by
  apply check_sound (c := ⟨483719, 11, [2, 17, 41, 347]⟩) (verified := [2, 17, 41, 347])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime510077 : Nat.Prime 510077 := by
  apply check_sound (c := ⟨510077, 2, [2, 2, 7, 18217]⟩) (verified := [2, 7, 18217])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime18217
  · decide +kernel

private theorem prime539839 : Nat.Prime 539839 := by
  apply check_sound (c := ⟨539839, 3, [2, 3, 3, 3, 13, 769]⟩) (verified := [2, 3, 13, 769])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime846247 : Nat.Prime 846247 := by
  apply check_sound (c := ⟨846247, 3, [2, 3, 141041]⟩) (verified := [2, 3, 141041])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime141041
  · decide +kernel

private theorem prime927779 : Nat.Prime 927779 := by
  apply check_sound (c := ⟨927779, 2, [2, 463889]⟩) (verified := [2, 463889])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime463889
  · decide +kernel

private theorem prime957991 : Nat.Prime 957991 := by
  apply check_sound (c := ⟨957991, 6, [2, 3, 5, 11, 2903]⟩) (verified := [2, 3, 5, 11, 2903])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime980587 : Nat.Prime 980587 := by
  apply check_sound (c := ⟨980587, 2, [2, 3, 3, 3, 3, 6053]⟩) (verified := [2, 3, 6053])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime1336133 : Nat.Prime 1336133 := by
  apply check_sound (c := ⟨1336133, 2, [2, 2, 7, 7, 17, 401]⟩) (verified := [2, 7, 17, 401])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime1363403 : Nat.Prime 1363403 := by
  apply check_sound (c := ⟨1363403, 2, [2, 19, 35879]⟩) (verified := [2, 19, 35879])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime35879
  · decide +kernel

private theorem prime1373839 : Nat.Prime 1373839 := by
  apply check_sound (c := ⟨1373839, 3, [2, 3, 17, 13469]⟩) (verified := [2, 3, 17, 13469])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime13469
  · decide +kernel

private theorem prime2906381 : Nat.Prime 2906381 := by
  apply check_sound (c := ⟨2906381, 3, [2, 2, 5, 29, 5011]⟩) (verified := [2, 5, 29, 5011])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime3342667 : Nat.Prime 3342667 := by
  apply check_sound (c := ⟨3342667, 2, [2, 3, 149, 3739]⟩) (verified := [2, 3, 149, 3739])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime7416313 : Nat.Prime 7416313 := by
  apply check_sound (c := ⟨7416313, 5, [2, 2, 2, 3, 309013]⟩) (verified := [2, 3, 309013])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime309013
  · decide +kernel

private theorem prime7692301 : Nat.Prime 7692301 := by
  apply check_sound (c := ⟨7692301, 13, [2, 2, 3, 3, 3, 5, 5, 7, 11, 37]⟩) (verified := [2, 3, 5, 7, 11, 37])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime11113343 : Nat.Prime 11113343 := by
  apply check_sound (c := ⟨11113343, 10, [2, 17, 326863]⟩) (verified := [2, 17, 326863])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime326863
  · decide +kernel

private theorem prime11118893 : Nat.Prime 11118893 := by
  apply check_sound (c := ⟨11118893, 2, [2, 2, 863, 3221]⟩) (verified := [2, 863, 3221])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime11143351 : Nat.Prime 11143351 := by
  apply check_sound (c := ⟨11143351, 3, [2, 3, 3, 5, 5, 24763]⟩) (verified := [2, 3, 5, 24763])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime24763
  · decide +kernel

private theorem prime28594337 : Nat.Prime 28594337 := by
  apply check_sound (c := ⟨28594337, 3, [2, 2, 2, 2, 2, 23, 38851]⟩) (verified := [2, 23, 38851])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime38851
  · decide +kernel

private theorem prime33343523 : Nat.Prime 33343523 := by
  apply check_sound (c := ⟨33343523, 2, [2, 613, 27197]⟩) (verified := [2, 613, 27197])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime27197
  · decide +kernel

private theorem prime33426671 : Nat.Prime 33426671 := by
  apply check_sound (c := ⟨33426671, 11, [2, 5, 3342667]⟩) (verified := [2, 5, 3342667])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime3342667
  · decide +kernel

private theorem prime40083991 : Nat.Prime 40083991 := by
  apply check_sound (c := ⟨40083991, 6, [2, 3, 5, 1336133]⟩) (verified := [2, 3, 5, 1336133])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime1336133
  · decide +kernel

private theorem prime66733223 : Nat.Prime 66733223 := by
  apply check_sound (c := ⟨66733223, 5, [2, 3121, 10691]⟩) (verified := [2, 3121, 10691])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime10691
  · decide +kernel

private theorem prime66833357 : Nat.Prime 66833357 := by
  apply check_sound (c := ⟨66833357, 2, [2, 2, 919, 18181]⟩) (verified := [2, 919, 18181])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime18181
  · decide +kernel

private theorem prime399999653 : Nat.Prime 399999653 := by
  apply check_sound (c := ⟨399999653, 2, [2, 2, 13, 7692301]⟩) (verified := [2, 13, 7692301])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime7692301
  · decide +kernel

private theorem prime400037731 : Nat.Prime 400037731 := by
  apply check_sound (c := ⟨400037731, 7, [2, 3, 5, 3413, 3907]⟩) (verified := [2, 3, 5, 3413, 3907])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime400079497 : Nat.Prime 400079497 := by
  apply check_sound (c := ⟨400079497, 5, [2, 2, 2, 3, 17, 980587]⟩) (verified := [2, 3, 17, 980587])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime980587
  · decide +kernel

private theorem prime400080349 : Nat.Prime 400080349 := by
  apply check_sound (c := ⟨400080349, 2, [2, 2, 3, 3, 11113343]⟩) (verified := [2, 3, 11113343])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime11113343
  · decide +kernel

private theorem prime400119991 : Nat.Prime 400119991 := by
  apply check_sound (c := ⟨400119991, 3, [2, 3, 5, 17, 79, 9931]⟩) (verified := [2, 3, 5, 17, 79, 9931])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime400122277 : Nat.Prime 400122277 := by
  apply check_sound (c := ⟨400122277, 2, [2, 2, 3, 33343523]⟩) (verified := [2, 3, 33343523])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime33343523
  · decide +kernel

private theorem prime400159843 : Nat.Prime 400159843 := by
  apply check_sound (c := ⟨400159843, 12, [2, 3, 23, 31, 89, 1051]⟩) (verified := [2, 3, 23, 31, 89, 1051])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime400160521 : Nat.Prime 400160521 := by
  apply check_sound (c := ⟨400160521, 13, [2, 2, 2, 3, 3, 3, 5, 19, 19501]⟩) (verified := [2, 3, 5, 19, 19501])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime19501
  · decide +kernel

private theorem prime400199923 : Nat.Prime 400199923 := by
  apply check_sound (c := ⟨400199923, 5, [2, 3, 3, 251, 283, 313]⟩) (verified := [2, 3, 251, 283, 313])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime400200041 : Nat.Prime 400200041 := by
  apply check_sound (c := ⟨400200041, 3, [2, 2, 2, 5, 19, 109, 4831]⟩) (verified := [2, 5, 19, 109, 4831])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime400239379 : Nat.Prime 400239379 := by
  apply check_sound (c := ⟨400239379, 2, [2, 3, 3, 7, 11, 288773]⟩) (verified := [2, 3, 7, 11, 288773])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime288773
  · decide +kernel

private theorem prime400240207 : Nat.Prime 400240207 := by
  apply check_sound (c := ⟨400240207, 17, [2, 3, 3, 19, 53, 71, 311]⟩) (verified := [2, 3, 19, 53, 71, 311])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime400276939 : Nat.Prime 400276939 := by
  apply check_sound (c := ⟨400276939, 2, [2, 3, 43, 101, 15361]⟩) (verified := [2, 3, 43, 101, 15361])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime15361
  · decide +kernel

private theorem prime400280149 : Nat.Prime 400280149 := by
  apply check_sound (c := ⟨400280149, 2, [2, 2, 3, 3, 11118893]⟩) (verified := [2, 3, 11118893])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime11118893
  · decide +kernel

private theorem prime400319431 : Nat.Prime 400319431 := by
  apply check_sound (c := ⟨400319431, 3, [2, 3, 5, 7, 31, 61493]⟩) (verified := [2, 3, 5, 7, 31, 61493])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime61493
  · decide +kernel

private theorem prime400320719 : Nat.Prime 400320719 := by
  apply check_sound (c := ⟨400320719, 7, [2, 7, 28594337]⟩) (verified := [2, 7, 28594337])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime28594337
  · decide +kernel

private theorem prime400359961 : Nat.Prime 400359961 := by
  apply check_sound (c := ⟨400359961, 29, [2, 2, 2, 3, 3, 5, 7, 11, 11, 13, 101]⟩) (verified := [2, 3, 5, 7, 11, 13, 101])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime400363189 : Nat.Prime 400363189 := by
  apply check_sound (c := ⟨400363189, 6, [2, 2, 3, 157, 212507]⟩) (verified := [2, 3, 157, 212507])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime212507
  · decide +kernel

private theorem prime400399339 : Nat.Prime 400399339 := by
  apply check_sound (c := ⟨400399339, 7, [2, 3, 66733223]⟩) (verified := [2, 3, 66733223])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime66733223
  · decide +kernel

private theorem prime400400731 : Nat.Prime 400400731 := by
  apply check_sound (c := ⟨400400731, 2, [2, 3, 3, 5, 277, 16061]⟩) (verified := [2, 3, 5, 277, 16061])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime16061
  · decide +kernel

private theorem prime400438921 : Nat.Prime 400438921 := by
  apply check_sound (c := ⟨400438921, 31, [2, 2, 2, 3, 5, 7, 476713]⟩) (verified := [2, 3, 5, 7, 476713])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime476713
  · decide +kernel

private theorem prime400440239 : Nat.Prime 400440239 := by
  apply check_sound (c := ⟨400440239, 17, [2, 11, 19, 957991]⟩) (verified := [2, 11, 19, 957991])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime957991
  · decide +kernel

private theorem prime400479799 : Nat.Prime 400479799 := by
  apply check_sound (c := ⟨400479799, 6, [2, 3, 4243, 15731]⟩) (verified := [2, 3, 4243, 15731])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime15731
  · decide +kernel

private theorem prime400480903 : Nat.Prime 400480903 := by
  apply check_sound (c := ⟨400480903, 5, [2, 3, 3, 3, 7416313]⟩) (verified := [2, 3, 7416313])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime7416313
  · decide +kernel

private theorem prime400519333 : Nat.Prime 400519333 := by
  apply check_sound (c := ⟨400519333, 2, [2, 2, 3, 3, 23, 483719]⟩) (verified := [2, 3, 23, 483719])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime483719
  · decide +kernel

private theorem prime400521367 : Nat.Prime 400521367 := by
  apply check_sound (c := ⟨400521367, 3, [2, 3, 3, 7, 71, 44771]⟩) (verified := [2, 3, 7, 71, 44771])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime44771
  · decide +kernel

private theorem prime400559017 : Nat.Prime 400559017 := by
  apply check_sound (c := ⟨400559017, 5, [2, 2, 2, 3, 11, 13, 127, 919]⟩) (verified := [2, 3, 11, 13, 127, 919])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime400560539 : Nat.Prime 400560539 := by
  apply check_sound (c := ⟨400560539, 2, [2, 7, 53, 539839]⟩) (verified := [2, 7, 53, 539839])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime539839
  · decide +kernel

private theorem prime400599613 : Nat.Prime 400599613 := by
  apply check_sound (c := ⟨400599613, 2, [2, 2, 3, 3, 7, 47, 149, 227]⟩) (verified := [2, 3, 7, 47, 149, 227])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime400601059 : Nat.Prime 400601059 := by
  apply check_sound (c := ⟨400601059, 2, [2, 3, 11, 13, 139, 3359]⟩) (verified := [2, 3, 11, 13, 139, 3359])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime400640221 : Nat.Prime 400640221 := by
  apply check_sound (c := ⟨400640221, 2, [2, 2, 3, 3, 5, 23, 29, 47, 71]⟩) (verified := [2, 3, 5, 23, 29, 47, 71])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime400641433 : Nat.Prime 400641433 := by
  apply check_sound (c := ⟨400641433, 7, [2, 2, 2, 3, 821, 20333]⟩) (verified := [2, 3, 821, 20333])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime20333
  · decide +kernel

private theorem prime400679449 : Nat.Prime 400679449 := by
  apply check_sound (c := ⟨400679449, 17, [2, 2, 2, 3, 13, 19, 257, 263]⟩) (verified := [2, 3, 13, 19, 257, 263])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime400680899 : Nat.Prime 400680899 := by
  apply check_sound (c := ⟨400680899, 2, [2, 5867, 34147]⟩) (verified := [2, 5867, 34147])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime34147
  · decide +kernel

private theorem prime400720193 : Nat.Prime 400720193 := by
  apply check_sound (c := ⟨400720193, 3, [2, 2, 2, 2, 2, 2, 17, 97, 3797]⟩) (verified := [2, 17, 97, 3797])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime400720357 : Nat.Prime 400720357 := by
  apply check_sound (c := ⟨400720357, 2, [2, 2, 3, 3, 601, 18521]⟩) (verified := [2, 3, 601, 18521])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime18521
  · decide +kernel

private theorem prime400760317 : Nat.Prime 400760317 := by
  apply check_sound (c := ⟨400760317, 2, [2, 2, 3, 3, 11, 359, 2819]⟩) (verified := [2, 3, 11, 359, 2819])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime400761199 : Nat.Prime 400761199 := by
  apply check_sound (c := ⟨400761199, 3, [2, 3, 3, 47, 47, 10079]⟩) (verified := [2, 3, 47, 10079])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime10079
  · decide +kernel

private theorem prime400800331 : Nat.Prime 400800331 := by
  apply check_sound (c := ⟨400800331, 3, [2, 3, 3, 5, 7, 17, 37423]⟩) (verified := [2, 3, 5, 7, 17, 37423])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime37423
  · decide +kernel

private theorem prime400800529 : Nat.Prime 400800529 := by
  apply check_sound (c := ⟨400800529, 7, [2, 2, 2, 2, 3, 3, 3, 927779]⟩) (verified := [2, 3, 927779])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime927779
  · decide +kernel

private theorem prime400839911 : Nat.Prime 400839911 := by
  apply check_sound (c := ⟨400839911, 17, [2, 5, 40083991]⟩) (verified := [2, 5, 40083991])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime40083991
  · decide +kernel

private theorem prime400840483 : Nat.Prime 400840483 := by
  apply check_sound (c := ⟨400840483, 2, [2, 3, 7, 7, 1363403]⟩) (verified := [2, 3, 7, 1363403])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime1363403
  · decide +kernel

private theorem prime400877809 : Nat.Prime 400877809 := by
  apply check_sound (c := ⟨400877809, 11, [2, 2, 2, 2, 3, 19, 439559]⟩) (verified := [2, 3, 19, 439559])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime439559
  · decide +kernel

private theorem prime400880551 : Nat.Prime 400880551 := by
  apply check_sound (c := ⟨400880551, 6, [2, 3, 5, 5, 7, 381791]⟩) (verified := [2, 3, 5, 7, 381791])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime381791
  · decide +kernel

private theorem prime400920523 : Nat.Prime 400920523 := by
  apply check_sound (c := ⟨400920523, 2, [2, 3, 131, 510077]⟩) (verified := [2, 3, 131, 510077])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime510077
  · decide +kernel

private theorem prime400921057 : Nat.Prime 400921057 := by
  apply check_sound (c := ⟨400921057, 5, [2, 2, 2, 2, 2, 3, 3, 3, 29, 16001]⟩) (verified := [2, 3, 29, 16001])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime16001
  · decide +kernel

private theorem prime400960121 : Nat.Prime 400960121 := by
  apply check_sound (c := ⟨400960121, 3, [2, 2, 2, 5, 11, 11, 37, 2239]⟩) (verified := [2, 5, 11, 37, 2239])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime400963249 : Nat.Prime 400963249 := by
  apply check_sound (c := ⟨400963249, 13, [2, 2, 2, 2, 3, 3, 7, 61, 6521]⟩) (verified := [2, 3, 7, 61, 6521])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime401000143 : Nat.Prime 401000143 := by
  apply check_sound (c := ⟨401000143, 3, [2, 3, 66833357]⟩) (verified := [2, 3, 66833357])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime66833357
  · decide +kernel

private theorem prime401000629 : Nat.Prime 401000629 := by
  apply check_sound (c := ⟨401000629, 2, [2, 2, 3, 7, 43, 67, 1657]⟩) (verified := [2, 3, 7, 43, 67, 1657])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime401040379 : Nat.Prime 401040379 := by
  apply check_sound (c := ⟨401040379, 2, [2, 3, 3, 47, 474043]⟩) (verified := [2, 3, 47, 474043])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime474043
  · decide +kernel

private theorem prime401041129 : Nat.Prime 401041129 := by
  apply check_sound (c := ⟨401041129, 7, [2, 2, 2, 3, 3371, 4957]⟩) (verified := [2, 3, 3371, 4957])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime401080579 : Nat.Prime 401080579 := by
  apply check_sound (c := ⟨401080579, 10, [2, 3, 23, 2906381]⟩) (verified := [2, 3, 23, 2906381])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime2906381
  · decide +kernel

private theorem prime401081209 : Nat.Prime 401081209 := by
  apply check_sound (c := ⟨401081209, 34, [2, 2, 2, 3, 11, 719, 2113]⟩) (verified := [2, 3, 11, 719, 2113])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime401120053 : Nat.Prime 401120053 := by
  apply check_sound (c := ⟨401120053, 2, [2, 2, 3, 33426671]⟩) (verified := [2, 3, 33426671])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime33426671
  · decide +kernel

private theorem prime401121079 : Nat.Prime 401121079 := by
  apply check_sound (c := ⟨401121079, 3, [2, 3, 79, 846247]⟩) (verified := [2, 3, 79, 846247])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime846247
  · decide +kernel

private theorem prime401160637 : Nat.Prime 401160637 := by
  apply check_sound (c := ⟨401160637, 5, [2, 2, 3, 3, 11143351]⟩) (verified := [2, 3, 11143351])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime11143351
  · decide +kernel

private theorem prime401160989 : Nat.Prime 401160989 := by
  apply check_sound (c := ⟨401160989, 2, [2, 2, 73, 1373839]⟩) (verified := [2, 73, 1373839])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime1373839
  · decide +kernel

private theorem prime401201629 : Nat.Prime 401201629 := by
  apply check_sound (c := ⟨401201629, 2, [2, 2, 3, 31, 67, 16097]⟩) (verified := [2, 3, 31, 67, 16097])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime16097
  · decide +kernel

private theorem prime401241163 : Nat.Prime 401241163 := by
  apply check_sound (c := ⟨401241163, 5, [2, 3, 7, 47, 181, 1123]⟩) (verified := [2, 3, 7, 47, 181, 1123])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

theorem bounded : OMA.R_OeisA219023_conjecture_4_R1_H2_R1.H1 := by
  intro n hlo hhi
  interval_cases n
  · exact ⟨20347, prime20347, by decide, by decide, prime399999653, prime400080349⟩
  · exact ⟨22271, prime22271, by decide, by decide, prime400037731, prime400122277⟩
  · exact ⟨20509, prime20509, by decide, by decide, prime400079497, prime400160521⟩
  · exact ⟨20021, prime20021, by decide, by decide, prime400119991, prime400200041⟩
  · exact ⟨20177, prime20177, by decide, by decide, prime400159843, prime400240207⟩
  · exact ⟨20107, prime20107, by decide, by decide, prime400199923, prime400280149⟩
  · exact ⟨20663, prime20663, by decide, by decide, prime400239379, prime400320719⟩
  · exact ⟨23117, prime23117, by decide, by decide, prime400276939, prime400363189⟩
  · exact ⟨20641, prime20641, by decide, by decide, prime400319431, prime400400731⟩
  · exact ⟨20129, prime20129, by decide, by decide, prime400359961, prime400440239⟩
  · exact ⟨20771, prime20771, by decide, by decide, prime400399339, prime400480903⟩
  · exact ⟨21211, prime21211, by decide, by decide, prime400438921, prime400521367⟩
  · exact ⟨20357, prime20357, by decide, by decide, prime400479799, prime400560539⟩
  · exact ⟨20849, prime20849, by decide, by decide, prime400519333, prime400601059⟩
  · exact ⟨21193, prime21193, by decide, by decide, prime400559017, prime400641433⟩
  · exact ⟨20627, prime20627, by decide, by decide, prime400599613, prime400680899⟩
  · exact ⟨20051, prime20051, by decide, by decide, prime400640221, prime400720357⟩
  · exact ⟨20857, prime20857, by decide, by decide, prime400679449, prime400761199⟩
  · exact ⟨20149, prime20149, by decide, by decide, prime400720193, prime400800529⟩
  · exact ⟨20063, prime20063, by decide, by decide, prime400760317, prime400840483⟩
  · exact ⟨20089, prime20089, by decide, by decide, prime400800331, prime400880551⟩
  · exact ⟨20551, prime20551, by decide, by decide, prime400839911, prime400921057⟩
  · exact ⟨22697, prime22697, by decide, by decide, prime400877809, prime400963249⟩
  · exact ⟨20029, prime20029, by decide, by decide, prime400920523, prime401000629⟩
  · exact ⟨20479, prime20479, by decide, by decide, prime400960121, prime401041129⟩
  · exact ⟨20507, prime20507, by decide, by decide, prime401000143, prime401081209⟩
  · exact ⟨20323, prime20323, by decide, by decide, prime401040379, prime401121079⟩
  · exact ⟨20177, prime20177, by decide, by decide, prime401080579, prime401160989⟩
  · exact ⟨20759, prime20759, by decide, by decide, prime401120053, prime401201629⟩
  · exact ⟨20233, prime20233, by decide, by decide, prime401160637, prime401241163⟩

end OMA.A219023Certificate

theorem OMA.solution : OMA.R_OeisA219023_conjecture_4_R1_H2_R1.H1 := OMA.A219023Certificate.bounded
