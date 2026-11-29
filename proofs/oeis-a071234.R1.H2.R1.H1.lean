import OMAReductions.R_oeis_a071234_R1_H2_R1

namespace OMA.A071234Certificate

open OMA.S_oeis_a071234

/-! For each admissible index, an explicit prime begins and ends with the
required digits. Large primes use Lucas certificates. -/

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

private theorem prime10477 : Nat.Prime 10477 := by
  apply check_sound (c := ⟨10477, 2, [2, 2, 3, 3, 3, 97]⟩) (verified := [2, 3, 97])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime10513 : Nat.Prime 10513 := by
  apply check_sound (c := ⟨10513, 7, [2, 2, 2, 2, 3, 3, 73]⟩) (verified := [2, 3, 73])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime11071 : Nat.Prime 11071 := by
  apply check_sound (c := ⟨11071, 3, [2, 3, 3, 3, 5, 41]⟩) (verified := [2, 3, 5, 41])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime11113 : Nat.Prime 11113 := by
  apply check_sound (c := ⟨11113, 13, [2, 2, 2, 3, 463]⟩) (verified := [2, 3, 463])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime11447 : Nat.Prime 11447 := by
  apply check_sound (c := ⟨11447, 5, [2, 59, 97]⟩) (verified := [2, 59, 97])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime11549 : Nat.Prime 11549 := by
  apply check_sound (c := ⟨11549, 2, [2, 2, 2887]⟩) (verified := [2, 2887])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime11689 : Nat.Prime 11689 := by
  apply check_sound (c := ⟨11689, 7, [2, 2, 2, 3, 487]⟩) (verified := [2, 3, 487])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime12379 : Nat.Prime 12379 := by
  apply check_sound (c := ⟨12379, 2, [2, 3, 2063]⟩) (verified := [2, 3, 2063])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime13109 : Nat.Prime 13109 := by
  apply check_sound (c := ⟨13109, 2, [2, 2, 29, 113]⟩) (verified := [2, 29, 113])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime13267 : Nat.Prime 13267 := by
  apply check_sound (c := ⟨13267, 3, [2, 3, 3, 11, 67]⟩) (verified := [2, 3, 11, 67])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime13859 : Nat.Prime 13859 := by
  apply check_sound (c := ⟨13859, 2, [2, 13, 13, 41]⟩) (verified := [2, 13, 41])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime14557 : Nat.Prime 14557 := by
  apply check_sound (c := ⟨14557, 2, [2, 2, 3, 1213]⟩) (verified := [2, 3, 1213])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime14593 : Nat.Prime 14593 := by
  apply check_sound (c := ⟨14593, 5, [2, 2, 2, 2, 2, 2, 2, 2, 3, 19]⟩) (verified := [2, 3, 19])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime15101 : Nat.Prime 15101 := by
  apply check_sound (c := ⟨15101, 2, [2, 2, 5, 5, 151]⟩) (verified := [2, 5, 151])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime15439 : Nat.Prime 15439 := by
  apply check_sound (c := ⟨15439, 3, [2, 3, 31, 83]⟩) (verified := [2, 3, 31, 83])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime16349 : Nat.Prime 16349 := by
  apply check_sound (c := ⟨16349, 2, [2, 2, 61, 67]⟩) (verified := [2, 61, 67])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime16763 : Nat.Prime 16763 := by
  apply check_sound (c := ⟨16763, 2, [2, 17, 17, 29]⟩) (verified := [2, 17, 29])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime17011 : Nat.Prime 17011 := by
  apply check_sound (c := ⟨17011, 2, [2, 3, 3, 3, 3, 3, 5, 7]⟩) (verified := [2, 3, 5, 7])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime17737 : Nat.Prime 17737 := by
  apply check_sound (c := ⟨17737, 7, [2, 2, 2, 3, 739]⟩) (verified := [2, 3, 739])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime17923 : Nat.Prime 17923 := by
  apply check_sound (c := ⟨17923, 2, [2, 3, 29, 103]⟩) (verified := [2, 3, 29, 103])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime18269 : Nat.Prime 18269 := by
  apply check_sound (c := ⟨18269, 2, [2, 2, 4567]⟩) (verified := [2, 4567])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime19961 : Nat.Prime 19961 := by
  apply check_sound (c := ⟨19961, 6, [2, 2, 2, 5, 499]⟩) (verified := [2, 5, 499])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime20719 : Nat.Prime 20719 := by
  apply check_sound (c := ⟨20719, 3, [2, 3, 3, 1151]⟩) (verified := [2, 3, 1151])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime21121 : Nat.Prime 21121 := by
  apply check_sound (c := ⟨21121, 19, [2, 2, 2, 2, 2, 2, 2, 3, 5, 11]⟩) (verified := [2, 3, 5, 11])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime21283 : Nat.Prime 21283 := by
  apply check_sound (c := ⟨21283, 11, [2, 3, 3547]⟩) (verified := [2, 3, 3547])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime21569 : Nat.Prime 21569 := by
  apply check_sound (c := ⟨21569, 3, [2, 2, 2, 2, 2, 2, 337]⟩) (verified := [2, 337])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime22279 : Nat.Prime 22279 := by
  apply check_sound (c := ⟨22279, 3, [2, 3, 47, 79]⟩) (verified := [2, 3, 47, 79])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime23099 : Nat.Prime 23099 := by
  apply check_sound (c := ⟨23099, 2, [2, 11549]⟩) (verified := [2, 11549])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime11549
  · decide +kernel

private theorem prime23887 : Nat.Prime 23887 := by
  apply check_sound (c := ⟨23887, 3, [2, 3, 3, 1327]⟩) (verified := [2, 3, 1327])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime26293 : Nat.Prime 26293 := by
  apply check_sound (c := ⟨26293, 6, [2, 2, 3, 7, 313]⟩) (verified := [2, 3, 7, 313])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime27127 : Nat.Prime 27127 := by
  apply check_sound (c := ⟨27127, 3, [2, 3, 3, 11, 137]⟩) (verified := [2, 3, 11, 137])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime27773 : Nat.Prime 27773 := by
  apply check_sound (c := ⟨27773, 2, [2, 2, 53, 131]⟩) (verified := [2, 53, 131])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime28549 : Nat.Prime 28549 := by
  apply check_sound (c := ⟨28549, 2, [2, 2, 3, 3, 13, 61]⟩) (verified := [2, 3, 13, 61])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime30103 : Nat.Prime 30103 := by
  apply check_sound (c := ⟨30103, 3, [2, 3, 29, 173]⟩) (verified := [2, 3, 29, 173])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime30203 : Nat.Prime 30203 := by
  apply check_sound (c := ⟨30203, 2, [2, 15101]⟩) (verified := [2, 15101])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime15101
  · decide +kernel

private theorem prime30319 : Nat.Prime 30319 := by
  apply check_sound (c := ⟨30319, 3, [2, 3, 31, 163]⟩) (verified := [2, 3, 31, 163])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime30871 : Nat.Prime 30871 := by
  apply check_sound (c := ⟨30871, 3, [2, 3, 3, 5, 7, 7, 7]⟩) (verified := [2, 3, 5, 7])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime31177 : Nat.Prime 31177 := by
  apply check_sound (c := ⟨31177, 7, [2, 2, 2, 3, 3, 433]⟩) (verified := [2, 3, 433])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime32531 : Nat.Prime 32531 := by
  apply check_sound (c := ⟨32531, 2, [2, 5, 3253]⟩) (verified := [2, 5, 3253])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime33149 : Nat.Prime 33149 := by
  apply check_sound (c := ⟨33149, 2, [2, 2, 8287]⟩) (verified := [2, 8287])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime33533 : Nat.Prime 33533 := by
  apply check_sound (c := ⟨33533, 2, [2, 2, 83, 101]⟩) (verified := [2, 83, 101])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime37087 : Nat.Prime 37087 := by
  apply check_sound (c := ⟨37087, 3, [2, 3, 7, 883]⟩) (verified := [2, 3, 7, 883])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime38113 : Nat.Prime 38113 := by
  apply check_sound (c := ⟨38113, 7, [2, 2, 2, 2, 2, 3, 397]⟩) (verified := [2, 3, 397])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime39139 : Nat.Prime 39139 := by
  apply check_sound (c := ⟨39139, 7, [2, 3, 11, 593]⟩) (verified := [2, 3, 11, 593])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime39791 : Nat.Prime 39791 := by
  apply check_sound (c := ⟨39791, 11, [2, 5, 23, 173]⟩) (verified := [2, 5, 23, 173])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime40387 : Nat.Prime 40387 := by
  apply check_sound (c := ⟨40387, 2, [2, 3, 53, 127]⟩) (verified := [2, 3, 53, 127])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime45691 : Nat.Prime 45691 := by
  apply check_sound (c := ⟨45691, 7, [2, 3, 5, 1523]⟩) (verified := [2, 3, 5, 1523])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime46199 : Nat.Prime 46199 := by
  apply check_sound (c := ⟨46199, 17, [2, 23099]⟩) (verified := [2, 23099])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime23099
  · decide +kernel

private theorem prime49307 : Nat.Prime 49307 := by
  apply check_sound (c := ⟨49307, 2, [2, 89, 277]⟩) (verified := [2, 89, 277])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime49549 : Nat.Prime 49549 := by
  apply check_sound (c := ⟨49549, 6, [2, 2, 3, 4129]⟩) (verified := [2, 3, 4129])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime51151 : Nat.Prime 51151 := by
  apply check_sound (c := ⟨51151, 3, [2, 3, 5, 5, 11, 31]⟩) (verified := [2, 3, 5, 11, 31])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime51659 : Nat.Prime 51659 := by
  apply check_sound (c := ⟨51659, 2, [2, 23, 1123]⟩) (verified := [2, 23, 1123])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime52609 : Nat.Prime 52609 := by
  apply check_sound (c := ⟨52609, 11, [2, 2, 2, 2, 2, 2, 2, 3, 137]⟩) (verified := [2, 3, 137])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime53623 : Nat.Prime 53623 := by
  apply check_sound (c := ⟨53623, 3, [2, 3, 3, 3, 3, 331]⟩) (verified := [2, 3, 331])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime54941 : Nat.Prime 54941 := by
  apply check_sound (c := ⟨54941, 2, [2, 2, 5, 41, 67]⟩) (verified := [2, 5, 41, 67])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime55547 : Nat.Prime 55547 := by
  apply check_sound (c := ⟨55547, 2, [2, 27773]⟩) (verified := [2, 27773])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime27773
  · decide +kernel

private theorem prime57457 : Nat.Prime 57457 := by
  apply check_sound (c := ⟨57457, 5, [2, 2, 2, 2, 3, 3, 3, 7, 19]⟩) (verified := [2, 3, 7, 19])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime57689 : Nat.Prime 57689 := by
  apply check_sound (c := ⟨57689, 3, [2, 2, 2, 7211]⟩) (verified := [2, 7211])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime58417 : Nat.Prime 58417 := by
  apply check_sound (c := ⟨58417, 5, [2, 2, 2, 2, 3, 1217]⟩) (verified := [2, 3, 1217])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime60961 : Nat.Prime 60961 := by
  apply check_sound (c := ⟨60961, 7, [2, 2, 2, 2, 2, 3, 5, 127]⟩) (verified := [2, 3, 5, 127])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime63463 : Nat.Prime 63463 := by
  apply check_sound (c := ⟨63463, 5, [2, 3, 7, 1511]⟩) (verified := [2, 3, 7, 1511])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime64661 : Nat.Prime 64661 := by
  apply check_sound (c := ⟨64661, 2, [2, 2, 5, 53, 61]⟩) (verified := [2, 5, 53, 61])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime68683 : Nat.Prime 68683 := by
  apply check_sound (c := ⟨68683, 2, [2, 3, 11447]⟩) (verified := [2, 3, 11447])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime11447
  · decide +kernel

private theorem prime68729 : Nat.Prime 68729 := by
  apply check_sound (c := ⟨68729, 3, [2, 2, 2, 11, 11, 71]⟩) (verified := [2, 11, 71])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime70607 : Nat.Prime 70607 := by
  apply check_sound (c := ⟨70607, 5, [2, 43, 821]⟩) (verified := [2, 43, 821])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime72161 : Nat.Prime 72161 := by
  apply check_sound (c := ⟨72161, 6, [2, 2, 2, 2, 2, 5, 11, 41]⟩) (verified := [2, 5, 11, 41])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime75979 : Nat.Prime 75979 := by
  apply check_sound (c := ⟨75979, 2, [2, 3, 3, 3, 3, 7, 67]⟩) (verified := [2, 3, 7, 67])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime77141 : Nat.Prime 77141 := by
  apply check_sound (c := ⟨77141, 3, [2, 2, 5, 7, 19, 29]⟩) (verified := [2, 5, 7, 19, 29])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime77377 : Nat.Prime 77377 := by
  apply check_sound (c := ⟨77377, 5, [2, 2, 2, 2, 2, 2, 3, 13, 31]⟩) (verified := [2, 3, 13, 31])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime81181 : Nat.Prime 81181 := by
  apply check_sound (c := ⟨81181, 6, [2, 2, 3, 3, 5, 11, 41]⟩) (verified := [2, 3, 5, 11, 41])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime85027 : Nat.Prime 85027 := by
  apply check_sound (c := ⟨85027, 2, [2, 3, 37, 383]⟩) (verified := [2, 3, 37, 383])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime85133 : Nat.Prime 85133 := by
  apply check_sound (c := ⟨85133, 2, [2, 2, 21283]⟩) (verified := [2, 21283])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime21283
  · decide +kernel

private theorem prime87187 : Nat.Prime 87187 := by
  apply check_sound (c := ⟨87187, 3, [2, 3, 11, 1321]⟩) (verified := [2, 3, 11, 1321])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime87679 : Nat.Prime 87679 := by
  apply check_sound (c := ⟨87679, 3, [2, 3, 3, 4871]⟩) (verified := [2, 3, 4871])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime88327 : Nat.Prime 88327 := by
  apply check_sound (c := ⟨88327, 5, [2, 3, 3, 7, 701]⟩) (verified := [2, 3, 7, 701])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime88741 : Nat.Prime 88741 := by
  apply check_sound (c := ⟨88741, 2, [2, 2, 3, 3, 5, 17, 29]⟩) (verified := [2, 3, 5, 17, 29])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime91291 : Nat.Prime 91291 := by
  apply check_sound (c := ⟨91291, 2, [2, 3, 5, 17, 179]⟩) (verified := [2, 3, 5, 17, 179])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime93493 : Nat.Prime 93493 := by
  apply check_sound (c := ⟨93493, 2, [2, 2, 3, 3, 7, 7, 53]⟩) (verified := [2, 3, 7, 53])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime95881 : Nat.Prime 95881 := by
  apply check_sound (c := ⟨95881, 13, [2, 2, 2, 3, 5, 17, 47]⟩) (verified := [2, 3, 5, 17, 47])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime97151 : Nat.Prime 97151 := by
  apply check_sound (c := ⟨97151, 13, [2, 5, 5, 29, 67]⟩) (verified := [2, 5, 29, 67])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime100393 : Nat.Prime 100393 := by
  apply check_sound (c := ⟨100393, 5, [2, 2, 2, 3, 47, 89]⟩) (verified := [2, 3, 47, 89])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime105173 : Nat.Prime 105173 := by
  apply check_sound (c := ⟨105173, 2, [2, 2, 26293]⟩) (verified := [2, 26293])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime26293
  · decide +kernel

private theorem prime110711 : Nat.Prime 110711 := by
  apply check_sound (c := ⟨110711, 17, [2, 5, 11071]⟩) (verified := [2, 5, 11071])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime11071
  · decide +kernel

private theorem prime124577 : Nat.Prime 124577 := by
  apply check_sound (c := ⟨124577, 3, [2, 2, 2, 2, 2, 17, 229]⟩) (verified := [2, 17, 229])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime130513 : Nat.Prime 130513 := by
  apply check_sound (c := ⟨130513, 5, [2, 2, 2, 2, 3, 2719]⟩) (verified := [2, 3, 2719])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime133321 : Nat.Prime 133321 := by
  apply check_sound (c := ⟨133321, 28, [2, 2, 2, 3, 5, 11, 101]⟩) (verified := [2, 3, 5, 11, 101])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime150929 : Nat.Prime 150929 := by
  apply check_sound (c := ⟨150929, 3, [2, 2, 2, 2, 9433]⟩) (verified := [2, 9433])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime157049 : Nat.Prime 157049 := by
  apply check_sound (c := ⟨157049, 3, [2, 2, 2, 67, 293]⟩) (verified := [2, 67, 293])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime162451 : Nat.Prime 162451 := by
  apply check_sound (c := ⟨162451, 10, [2, 3, 3, 5, 5, 19, 19]⟩) (verified := [2, 3, 5, 19])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime170267 : Nat.Prime 170267 := by
  apply check_sound (c := ⟨170267, 2, [2, 85133]⟩) (verified := [2, 85133])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime85133
  · decide +kernel

private theorem prime170767 : Nat.Prime 170767 := by
  apply check_sound (c := ⟨170767, 3, [2, 3, 3, 53, 179]⟩) (verified := [2, 3, 53, 179])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime183283 : Nat.Prime 183283 := by
  apply check_sound (c := ⟨183283, 2, [2, 3, 11, 2777]⟩) (verified := [2, 3, 11, 2777])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime184489 : Nat.Prime 184489 := by
  apply check_sound (c := ⟨184489, 13, [2, 2, 2, 3, 7687]⟩) (verified := [2, 3, 7687])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime188107 : Nat.Prime 188107 := by
  apply check_sound (c := ⟨188107, 3, [2, 3, 107, 293]⟩) (verified := [2, 3, 107, 293])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime213481 : Nat.Prime 213481 := by
  apply check_sound (c := ⟨213481, 13, [2, 2, 2, 3, 3, 5, 593]⟩) (verified := [2, 3, 5, 593])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime233669 : Nat.Prime 233669 := by
  apply check_sound (c := ⟨233669, 2, [2, 2, 58417]⟩) (verified := [2, 58417])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime58417
  · decide +kernel

private theorem prime254831 : Nat.Prime 254831 := by
  apply check_sound (c := ⟨254831, 11, [2, 5, 17, 1499]⟩) (verified := [2, 5, 17, 1499])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime265193 : Nat.Prime 265193 := by
  apply check_sound (c := ⟨265193, 3, [2, 2, 2, 33149]⟩) (verified := [2, 33149])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime33149
  · decide +kernel

private theorem prime270527 : Nat.Prime 270527 := by
  apply check_sound (c := ⟨270527, 5, [2, 23, 5881]⟩) (verified := [2, 23, 5881])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime276599 : Nat.Prime 276599 := by
  apply check_sound (c := ⟨276599, 7, [2, 7, 23, 859]⟩) (verified := [2, 7, 23, 859])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime289291 : Nat.Prime 289291 := by
  apply check_sound (c := ⟨289291, 2, [2, 3, 5, 9643]⟩) (verified := [2, 3, 5, 9643])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime297263 : Nat.Prime 297263 := by
  apply check_sound (c := ⟨297263, 5, [2, 7, 17, 1249]⟩) (verified := [2, 7, 17, 1249])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime331973 : Nat.Prime 331973 := by
  apply check_sound (c := ⟨331973, 2, [2, 2, 149, 557]⟩) (verified := [2, 149, 557])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime333283 : Nat.Prime 333283 := by
  apply check_sound (c := ⟨333283, 11, [2, 3, 55547]⟩) (verified := [2, 3, 55547])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime55547
  · decide +kernel

private theorem prime335089 : Nat.Prime 335089 := by
  apply check_sound (c := ⟨335089, 14, [2, 2, 2, 2, 3, 3, 13, 179]⟩) (verified := [2, 3, 13, 179])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime338867 : Nat.Prime 338867 := by
  apply check_sound (c := ⟨338867, 2, [2, 11, 73, 211]⟩) (verified := [2, 11, 73, 211])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime370537 : Nat.Prime 370537 := by
  apply check_sound (c := ⟨370537, 7, [2, 2, 2, 3, 15439]⟩) (verified := [2, 3, 15439])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime15439
  · decide +kernel

private theorem prime377371 : Nat.Prime 377371 := by
  apply check_sound (c := ⟨377371, 2, [2, 3, 3, 5, 7, 599]⟩) (verified := [2, 3, 5, 7, 599])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime388253 : Nat.Prime 388253 := by
  apply check_sound (c := ⟨388253, 2, [2, 2, 29, 3347]⟩) (verified := [2, 29, 3347])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime411041 : Nat.Prime 411041 := by
  apply check_sound (c := ⟨411041, 6, [2, 2, 2, 2, 2, 5, 7, 367]⟩) (verified := [2, 5, 7, 367])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime418811 : Nat.Prime 418811 := by
  apply check_sound (c := ⟨418811, 2, [2, 5, 7, 31, 193]⟩) (verified := [2, 5, 7, 31, 193])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime432043 : Nat.Prime 432043 := by
  apply check_sound (c := ⟨432043, 3, [2, 3, 13, 29, 191]⟩) (verified := [2, 3, 13, 29, 191])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime444461 : Nat.Prime 444461 := by
  apply check_sound (c := ⟨444461, 2, [2, 2, 5, 71, 313]⟩) (verified := [2, 5, 71, 313])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime495749 : Nat.Prime 495749 := by
  apply check_sound (c := ⟨495749, 2, [2, 2, 11, 19, 593]⟩) (verified := [2, 11, 19, 593])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime533053 : Nat.Prime 533053 := by
  apply check_sound (c := ⟨533053, 6, [2, 2, 3, 3, 13, 17, 67]⟩) (verified := [2, 3, 13, 17, 67])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime665233 : Nat.Prime 665233 := by
  apply check_sound (c := ⟨665233, 5, [2, 2, 2, 2, 3, 13859]⟩) (verified := [2, 3, 13859])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime13859
  · decide +kernel

private theorem prime692269 : Nat.Prime 692269 := by
  apply check_sound (c := ⟨692269, 2, [2, 2, 3, 57689]⟩) (verified := [2, 3, 57689])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime57689
  · decide +kernel

private theorem prime705737 : Nat.Prime 705737 := by
  apply check_sound (c := ⟨705737, 3, [2, 2, 2, 19, 4643]⟩) (verified := [2, 19, 4643])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime724447 : Nat.Prime 724447 := by
  apply check_sound (c := ⟨724447, 3, [2, 3, 3, 167, 241]⟩) (verified := [2, 3, 167, 241])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime737573 : Nat.Prime 737573 := by
  apply check_sound (c := ⟨737573, 2, [2, 2, 11, 16763]⟩) (verified := [2, 11, 16763])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime16763
  · decide +kernel

private theorem prime771877 : Nat.Prime 771877 := by
  apply check_sound (c := ⟨771877, 5, [2, 2, 3, 3, 3, 7, 1021]⟩) (verified := [2, 3, 7, 1021])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime777911 : Nat.Prime 777911 := by
  apply check_sound (c := ⟨777911, 7, [2, 5, 7, 11113]⟩) (verified := [2, 5, 7, 11113])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime11113
  · decide +kernel

private theorem prime824749 : Nat.Prime 824749 := by
  apply check_sound (c := ⟨824749, 6, [2, 2, 3, 68729]⟩) (verified := [2, 3, 68729])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime68729
  · decide +kernel

private theorem prime831583 : Nat.Prime 831583 := by
  apply check_sound (c := ⟨831583, 5, [2, 3, 3, 46199]⟩) (verified := [2, 3, 46199])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime46199
  · decide +kernel

private theorem prime967843 : Nat.Prime 967843 := by
  apply check_sound (c := ⟨967843, 22, [2, 3, 3, 3, 17923]⟩) (verified := [2, 3, 17923])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime17923
  · decide +kernel

private theorem prime991499 : Nat.Prime 991499 := by
  apply check_sound (c := ⟨991499, 2, [2, 495749]⟩) (verified := [2, 495749])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime495749
  · decide +kernel

private theorem prime1019351 : Nat.Prime 1019351 := by
  apply check_sound (c := ⟨1019351, 7, [2, 5, 5, 19, 29, 37]⟩) (verified := [2, 5, 19, 29, 37])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime1112611 : Nat.Prime 1112611 := by
  apply check_sound (c := ⟨1112611, 11, [2, 3, 5, 37087]⟩) (verified := [2, 3, 5, 37087])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime37087
  · decide +kernel

private theorem prime1114111 : Nat.Prime 1114111 := by
  apply check_sound (c := ⟨1114111, 3, [2, 3, 3, 5, 12379]⟩) (verified := [2, 3, 5, 12379])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime12379
  · decide +kernel

private theorem prime1171117 : Nat.Prime 1171117 := by
  apply check_sound (c := ⟨1171117, 2, [2, 2, 3, 3, 32531]⟩) (verified := [2, 3, 32531])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime32531
  · decide +kernel

private theorem prime1191119 : Nat.Prime 1191119 := by
  apply check_sound (c := ⟨1191119, 13, [2, 389, 1531]⟩) (verified := [2, 389, 1531])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime1212121 : Nat.Prime 1212121 := by
  apply check_sound (c := ⟨1212121, 23, [2, 2, 2, 3, 3, 5, 7, 13, 37]⟩) (verified := [2, 3, 5, 7, 13, 37])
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

private theorem prime1294129 : Nat.Prime 1294129 := by
  apply check_sound (c := ⟨1294129, 13, [2, 2, 2, 2, 3, 3, 11, 19, 43]⟩) (verified := [2, 3, 11, 19, 43])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime1333133 : Nat.Prime 1333133 := by
  apply check_sound (c := ⟨1333133, 2, [2, 2, 333283]⟩) (verified := [2, 333283])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime333283
  · decide +kernel

private theorem prime1343341 : Nat.Prime 1343341 := by
  apply check_sound (c := ⟨1343341, 6, [2, 2, 3, 3, 5, 17, 439]⟩) (verified := [2, 3, 5, 17, 439])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime1345301 : Nat.Prime 1345301 := by
  apply check_sound (c := ⟨1345301, 2, [2, 2, 5, 5, 11, 1223]⟩) (verified := [2, 5, 11, 1223])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime1411141 : Nat.Prime 1411141 := by
  apply check_sound (c := ⟨1411141, 2, [2, 2, 3, 5, 29, 811]⟩) (verified := [2, 3, 5, 29, 811])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime1412141 : Nat.Prime 1412141 := by
  apply check_sound (c := ⟨1412141, 2, [2, 2, 5, 70607]⟩) (verified := [2, 5, 70607])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime70607
  · decide +kernel

private theorem prime1434143 : Nat.Prime 1434143 := by
  apply check_sound (c := ⟨1434143, 5, [2, 23, 31177]⟩) (verified := [2, 23, 31177])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime31177
  · decide +kernel

private theorem prime1475147 : Nat.Prime 1475147 := by
  apply check_sound (c := ⟨1475147, 2, [2, 737573]⟩) (verified := [2, 737573])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime737573
  · decide +kernel

private theorem prime1534153 : Nat.Prime 1534153 := by
  apply check_sound (c := ⟨1534153, 7, [2, 2, 2, 3, 97, 659]⟩) (verified := [2, 3, 97, 659])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime1591159 : Nat.Prime 1591159 := by
  apply check_sound (c := ⟨1591159, 3, [2, 3, 265193]⟩) (verified := [2, 3, 265193])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime265193
  · decide +kernel

private theorem prime1593409 : Nat.Prime 1593409 := by
  apply check_sound (c := ⟨1593409, 19, [2, 2, 2, 2, 2, 2, 3, 43, 193]⟩) (verified := [2, 3, 43, 193])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime1596659 : Nat.Prime 1596659 := by
  apply check_sound (c := ⟨1596659, 2, [2, 7, 59, 1933]⟩) (verified := [2, 7, 59, 1933])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime1611161 : Nat.Prime 1611161 := by
  apply check_sound (c := ⟨1611161, 3, [2, 2, 2, 5, 47, 857]⟩) (verified := [2, 5, 47, 857])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime1673167 : Nat.Prime 1673167 := by
  apply check_sound (c := ⟨1673167, 3, [2, 3, 11, 101, 251]⟩) (verified := [2, 3, 11, 101, 251])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime1693169 : Nat.Prime 1693169 := by
  apply check_sound (c := ⟨1693169, 3, [2, 2, 2, 2, 23, 43, 107]⟩) (verified := [2, 23, 43, 107])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime1712171 : Nat.Prime 1712171 := by
  apply check_sound (c := ⟨1712171, 6, [2, 5, 131, 1307]⟩) (verified := [2, 5, 131, 1307])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime1771177 : Nat.Prime 1771177 := by
  apply check_sound (c := ⟨1771177, 13, [2, 2, 2, 3, 11, 6709]⟩) (verified := [2, 3, 11, 6709])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime1832183 : Nat.Prime 1832183 := by
  apply check_sound (c := ⟨1832183, 10, [2, 11, 11, 67, 113]⟩) (verified := [2, 11, 67, 113])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime1876187 : Nat.Prime 1876187 := by
  apply check_sound (c := ⟨1876187, 2, [2, 13, 72161]⟩) (verified := [2, 13, 72161])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime72161
  · decide +kernel

private theorem prime1891189 : Nat.Prime 1891189 := by
  apply check_sound (c := ⟨1891189, 7, [2, 2, 3, 3, 3, 3, 13, 449]⟩) (verified := [2, 3, 13, 449])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime1973197 : Nat.Prime 1973197 := by
  apply check_sound (c := ⟨1973197, 2, [2, 2, 3, 3, 59, 929]⟩) (verified := [2, 3, 59, 929])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime2011201 : Nat.Prime 2011201 := by
  apply check_sound (c := ⟨2011201, 7, [2, 2, 2, 2, 2, 2, 3, 5, 5, 419]⟩) (verified := [2, 3, 5, 419])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime2033203 : Nat.Prime 2033203 := by
  apply check_sound (c := ⟨2033203, 2, [2, 3, 338867]⟩) (verified := [2, 3, 338867])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime338867
  · decide +kernel

private theorem prime2038703 : Nat.Prime 2038703 := by
  apply check_sound (c := ⟨2038703, 5, [2, 1019351]⟩) (verified := [2, 1019351])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime1019351
  · decide +kernel

private theorem prime2072207 : Nat.Prime 2072207 := by
  apply check_sound (c := ⟨2072207, 5, [2, 71, 14593]⟩) (verified := [2, 71, 14593])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime14593
  · decide +kernel

private theorem prime2096209 : Nat.Prime 2096209 := by
  apply check_sound (c := ⟨2096209, 14, [2, 2, 2, 2, 3, 3, 14557]⟩) (verified := [2, 3, 14557])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime14557
  · decide +kernel

private theorem prime2104021 : Nat.Prime 2104021 := by
  apply check_sound (c := ⟨2104021, 6, [2, 2, 3, 3, 5, 11689]⟩) (verified := [2, 3, 5, 11689])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime11689
  · decide +kernel

private theorem prime2132213 : Nat.Prime 2132213 := by
  apply check_sound (c := ⟨2132213, 2, [2, 2, 533053]⟩) (verified := [2, 533053])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime533053
  · decide +kernel

private theorem prime2179217 : Nat.Prime 2179217 := by
  apply check_sound (c := ⟨2179217, 3, [2, 2, 2, 2, 13, 10477]⟩) (verified := [2, 13, 10477])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime10477
  · decide +kernel

private theorem prime2214221 : Nat.Prime 2214221 := by
  apply check_sound (c := ⟨2214221, 3, [2, 2, 5, 110711]⟩) (verified := [2, 5, 110711])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime110711
  · decide +kernel

private theorem prime2307523 : Nat.Prime 2307523 := by
  apply check_sound (c := ⟨2307523, 12, [2, 3, 7, 54941]⟩) (verified := [2, 3, 7, 54941])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime54941
  · decide +kernel

private theorem prime2314231 : Nat.Prime 2314231 := by
  apply check_sound (c := ⟨2314231, 30, [2, 3, 5, 77141]⟩) (verified := [2, 3, 5, 77141])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime77141
  · decide +kernel

private theorem prime2375237 : Nat.Prime 2375237 := by
  apply check_sound (c := ⟨2375237, 2, [2, 2, 163, 3643]⟩) (verified := [2, 163, 3643])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime2416241 : Nat.Prime 2416241 := by
  apply check_sound (c := ⟨2416241, 3, [2, 2, 2, 2, 5, 30203]⟩) (verified := [2, 5, 30203])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime30203
  · decide +kernel

private theorem prime2433493 : Nat.Prime 2433493 := by
  apply check_sound (c := ⟨2433493, 2, [2, 2, 3, 3, 23, 2939]⟩) (verified := [2, 3, 23, 2939])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime2435243 : Nat.Prime 2435243 := by
  apply check_sound (c := ⟨2435243, 2, [2, 61, 19961]⟩) (verified := [2, 61, 19961])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime19961
  · decide +kernel

private theorem prime2475247 : Nat.Prime 2475247 := by
  apply check_sound (c := ⟨2475247, 3, [2, 3, 97, 4253]⟩) (verified := [2, 3, 97, 4253])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime2495249 : Nat.Prime 2495249 := by
  apply check_sound (c := ⟨2495249, 3, [2, 2, 2, 2, 7, 22279]⟩) (verified := [2, 7, 22279])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime22279
  · decide +kernel

private theorem prime2592259 : Nat.Prime 2592259 := by
  apply check_sound (c := ⟨2592259, 2, [2, 3, 432043]⟩) (verified := [2, 3, 432043])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime432043
  · decide +kernel

private theorem prime2617261 : Nat.Prime 2617261 := by
  apply check_sound (c := ⟨2617261, 2, [2, 2, 3, 5, 181, 241]⟩) (verified := [2, 3, 5, 181, 241])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime2674267 : Nat.Prime 2674267 := by
  apply check_sound (c := ⟨2674267, 2, [2, 3, 7, 41, 1553]⟩) (verified := [2, 3, 7, 41, 1553])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime2732273 : Nat.Prime 2732273 := by
  apply check_sound (c := ⟨2732273, 3, [2, 2, 2, 2, 170767]⟩) (verified := [2, 170767])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime170767
  · decide +kernel

private theorem prime2795279 : Nat.Prime 2795279 := by
  apply check_sound (c := ⟨2795279, 7, [2, 47, 131, 227]⟩) (verified := [2, 47, 131, 227])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime2796779 : Nat.Prime 2796779 := by
  apply check_sound (c := ⟨2796779, 2, [2, 239, 5851]⟩) (verified := [2, 239, 5851])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime2871287 : Nat.Prime 2871287 := by
  apply check_sound (c := ⟨2871287, 5, [2, 11, 130513]⟩) (verified := [2, 11, 130513])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime130513
  · decide +kernel

private theorem prime2892289 : Nat.Prime 2892289 := by
  apply check_sound (c := ⟨2892289, 17, [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 269]⟩) (verified := [2, 3, 7, 269])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime2897789 : Nat.Prime 2897789 := by
  apply check_sound (c := ⟨2897789, 2, [2, 2, 724447]⟩) (verified := [2, 724447])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime724447
  · decide +kernel

private theorem prime2911291 : Nat.Prime 2911291 := by
  apply check_sound (c := ⟨2911291, 11, [2, 3, 5, 53, 1831]⟩) (verified := [2, 3, 5, 53, 1831])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime2974297 : Nat.Prime 2974297 := by
  apply check_sound (c := ⟨2974297, 5, [2, 2, 2, 3, 13, 9533]⟩) (verified := [2, 3, 13, 9533])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime2991299 : Nat.Prime 2991299 := by
  apply check_sound (c := ⟨2991299, 2, [2, 271, 5519]⟩) (verified := [2, 271, 5519])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime3015301 : Nat.Prime 3015301 := by
  apply check_sound (c := ⟨3015301, 6, [2, 2, 3, 5, 5, 19, 23, 23]⟩) (verified := [2, 3, 5, 19, 23])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime3094309 : Nat.Prime 3094309 := by
  apply check_sound (c := ⟨3094309, 2, [2, 2, 3, 3, 3, 7, 4093]⟩) (verified := [2, 3, 7, 4093])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime3193319 : Nat.Prime 3193319 := by
  apply check_sound (c := ⟨3193319, 17, [2, 1596659]⟩) (verified := [2, 1596659])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime1596659
  · decide +kernel

private theorem prime3217321 : Nat.Prime 3217321 := by
  apply check_sound (c := ⟨3217321, 19, [2, 2, 2, 3, 3, 3, 3, 3, 5, 331]⟩) (verified := [2, 3, 5, 331])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime3233323 : Nat.Prime 3233323 := by
  apply check_sound (c := ⟨3233323, 2, [2, 3, 3, 263, 683]⟩) (verified := [2, 3, 263, 683])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime3272327 : Nat.Prime 3272327 := by
  apply check_sound (c := ⟨3272327, 5, [2, 53, 30871]⟩) (verified := [2, 53, 30871])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime30871
  · decide +kernel

private theorem prime3331333 : Nat.Prime 3331333 := by
  apply check_sound (c := ⟨3331333, 2, [2, 2, 3, 3, 37, 41, 61]⟩) (verified := [2, 3, 37, 41, 61])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime3417341 : Nat.Prime 3417341 := by
  apply check_sound (c := ⟨3417341, 3, [2, 2, 5, 17, 19, 23, 23]⟩) (verified := [2, 5, 17, 19, 23])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime3439343 : Nat.Prime 3439343 := by
  apply check_sound (c := ⟨3439343, 5, [2, 19, 29, 3121]⟩) (verified := [2, 19, 29, 3121])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime3471493 : Nat.Prime 3471493 := by
  apply check_sound (c := ⟨3471493, 2, [2, 2, 3, 289291]⟩) (verified := [2, 3, 289291])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime289291
  · decide +kernel

private theorem prime3512351 : Nat.Prime 3512351 := by
  apply check_sound (c := ⟨3512351, 13, [2, 5, 5, 199, 353]⟩) (verified := [2, 5, 199, 353])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime3572357 : Nat.Prime 3572357 := by
  apply check_sound (c := ⟨3572357, 2, [2, 2, 233, 3833]⟩) (verified := [2, 233, 3833])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime3613361 : Nat.Prime 3613361 := by
  apply check_sound (c := ⟨3613361, 3, [2, 2, 2, 2, 5, 31, 31, 47]⟩) (verified := [2, 5, 31, 47])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime3635363 : Nat.Prime 3635363 := by
  apply check_sound (c := ⟨3635363, 2, [2, 547, 3323]⟩) (verified := [2, 547, 3323])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime3711371 : Nat.Prime 3711371 := by
  apply check_sound (c := ⟨3711371, 2, [2, 5, 13, 28549]⟩) (verified := [2, 5, 13, 28549])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime28549
  · decide +kernel

private theorem prime3771377 : Nat.Prime 3771377 := by
  apply check_sound (c := ⟨3771377, 3, [2, 2, 2, 2, 7, 151, 223]⟩) (verified := [2, 7, 151, 223])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime3796379 : Nat.Prime 3796379 := by
  apply check_sound (c := ⟨3796379, 2, [2, 47, 40387]⟩) (verified := [2, 47, 40387])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime40387
  · decide +kernel

private theorem prime3812381 : Nat.Prime 3812381 := by
  apply check_sound (c := ⟨3812381, 2, [2, 2, 5, 11, 13, 31, 43]⟩) (verified := [2, 5, 11, 13, 31, 43])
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

private theorem prime3872387 : Nat.Prime 3872387 := by
  apply check_sound (c := ⟨3872387, 2, [2, 7, 276599]⟩) (verified := [2, 7, 276599])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime276599
  · decide +kernel

private theorem prime3913391 : Nat.Prime 3913391 := by
  apply check_sound (c := ⟨3913391, 11, [2, 5, 13, 30103]⟩) (verified := [2, 5, 13, 30103])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime30103
  · decide +kernel

private theorem prime3931393 : Nat.Prime 3931393 := by
  apply check_sound (c := ⟨3931393, 5, [2, 2, 2, 2, 2, 2, 2, 2, 3, 5119]⟩) (verified := [2, 3, 5119])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime3991399 : Nat.Prime 3991399 := by
  apply check_sound (c := ⟨3991399, 3, [2, 3, 665233]⟩) (verified := [2, 3, 665233])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime665233
  · decide +kernel

private theorem prime4032403 : Nat.Prime 4032403 := by
  apply check_sound (c := ⟨4032403, 2, [2, 3, 11, 107, 571]⟩) (verified := [2, 3, 11, 107, 571])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime4077407 : Nat.Prime 4077407 := by
  apply check_sound (c := ⟨4077407, 5, [2, 2038703]⟩) (verified := [2, 2038703])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime2038703
  · decide +kernel

private theorem prime4133413 : Nat.Prime 4133413 := by
  apply check_sound (c := ⟨4133413, 2, [2, 2, 3, 3, 19, 6043]⟩) (verified := [2, 3, 19, 6043])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime4172417 : Nat.Prime 4172417 := by
  apply check_sound (c := ⟨4172417, 3, [2, 2, 2, 2, 2, 2, 2, 37, 881]⟩) (verified := [2, 37, 881])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime4234423 : Nat.Prime 4234423 := by
  apply check_sound (c := ⟨4234423, 3, [2, 3, 705737]⟩) (verified := [2, 3, 705737])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime705737
  · decide +kernel

private theorem prime4273427 : Nat.Prime 4273427 := by
  apply check_sound (c := ⟨4273427, 2, [2, 17, 37, 43, 79]⟩) (verified := [2, 17, 37, 43, 79])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime4297429 : Nat.Prime 4297429 := by
  apply check_sound (c := ⟨4297429, 6, [2, 2, 3, 3, 3, 39791]⟩) (verified := [2, 3, 39791])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime39791
  · decide +kernel

private theorem prime4379437 : Nat.Prime 4379437 := by
  apply check_sound (c := ⟨4379437, 5, [2, 2, 3, 3, 239, 509]⟩) (verified := [2, 3, 239, 509])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime4415441 : Nat.Prime 4415441 := by
  apply check_sound (c := ⟨4415441, 6, [2, 2, 2, 2, 5, 97, 569]⟩) (verified := [2, 5, 97, 569])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime4475447 : Nat.Prime 4475447 := by
  apply check_sound (c := ⟨4475447, 5, [2, 37, 197, 307]⟩) (verified := [2, 37, 197, 307])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime4512451 : Nat.Prime 4512451 := by
  apply check_sound (c := ⟨4512451, 11, [2, 3, 5, 5, 67, 449]⟩) (verified := [2, 3, 5, 67, 449])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime4532453 : Nat.Prime 4532453 := by
  apply check_sound (c := ⟨4532453, 2, [2, 2, 257, 4409]⟩) (verified := [2, 257, 4409])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime4591459 : Nat.Prime 4591459 := by
  apply check_sound (c := ⟨4591459, 2, [2, 3, 3, 3, 85027]⟩) (verified := [2, 3, 85027])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime85027
  · decide +kernel

private theorem prime4692469 : Nat.Prime 4692469 := by
  apply check_sound (c := ⟨4692469, 2, [2, 2, 3, 11, 19, 1871]⟩) (verified := [2, 3, 11, 19, 1871])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime4711471 : Nat.Prime 4711471 := by
  apply check_sound (c := ⟨4711471, 6, [2, 3, 5, 157049]⟩) (verified := [2, 3, 5, 157049])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime157049
  · decide +kernel

private theorem prime4733473 : Nat.Prime 4733473 := by
  apply check_sound (c := ⟨4733473, 5, [2, 2, 2, 2, 2, 3, 49307]⟩) (verified := [2, 3, 49307])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime49307
  · decide +kernel

private theorem prime4774477 : Nat.Prime 4774477 := by
  apply check_sound (c := ⟨4774477, 2, [2, 2, 3, 7, 113, 503]⟩) (verified := [2, 3, 7, 113, 503])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime4812481 : Nat.Prime 4812481 := by
  apply check_sound (c := ⟨4812481, 13, [2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 557]⟩) (verified := [2, 3, 5, 557])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime4832483 : Nat.Prime 4832483 := by
  apply check_sound (c := ⟨4832483, 2, [2, 2416241]⟩) (verified := [2, 2416241])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime2416241
  · decide +kernel

private theorem prime4891489 : Nat.Prime 4891489 := by
  apply check_sound (c := ⟨4891489, 13, [2, 2, 2, 2, 2, 3, 7, 29, 251]⟩) (verified := [2, 3, 7, 29, 251])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime4932493 : Nat.Prime 4932493 := by
  apply check_sound (c := ⟨4932493, 2, [2, 2, 3, 411041]⟩) (verified := [2, 3, 411041])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime411041
  · decide +kernel

private theorem prime4976497 : Nat.Prime 4976497 := by
  apply check_sound (c := ⟨4976497, 13, [2, 2, 2, 2, 3, 3, 7, 4937]⟩) (verified := [2, 3, 7, 4937])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime5014501 : Nat.Prime 5014501 := by
  apply check_sound (c := ⟨5014501, 6, [2, 2, 3, 5, 5, 5, 3343]⟩) (verified := [2, 3, 5, 3343])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime5077507 : Nat.Prime 5077507 := by
  apply check_sound (c := ⟨5077507, 2, [2, 3, 7, 53, 2281]⟩) (verified := [2, 3, 7, 53, 2281])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime5112511 : Nat.Prime 5112511 := by
  apply check_sound (c := ⟨5112511, 6, [2, 3, 5, 13, 13109]⟩) (verified := [2, 3, 5, 13, 13109])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime13109
  · decide +kernel

private theorem prime5132513 : Nat.Prime 5132513 := by
  apply check_sound (c := ⟨5132513, 6, [2, 2, 2, 2, 2, 7, 11, 2083]⟩) (verified := [2, 7, 11, 2083])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime5175517 : Nat.Prime 5175517 := by
  apply check_sound (c := ⟨5175517, 2, [2, 2, 3, 331, 1303]⟩) (verified := [2, 3, 331, 1303])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime5192519 : Nat.Prime 5192519 := by
  apply check_sound (c := ⟨5192519, 13, [2, 541, 4799]⟩) (verified := [2, 541, 4799])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime5277527 : Nat.Prime 5277527 := by
  apply check_sound (c := ⟨5277527, 5, [2, 251, 10513]⟩) (verified := [2, 251, 10513])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime10513
  · decide +kernel

private theorem prime5295529 : Nat.Prime 5295529 := by
  apply check_sound (c := ⟨5295529, 11, [2, 2, 2, 3, 3, 7, 7, 19, 79]⟩) (verified := [2, 3, 7, 19, 79])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime5318531 : Nat.Prime 5318531 := by
  apply check_sound (c := ⟨5318531, 2, [2, 5, 7, 75979]⟩) (verified := [2, 5, 7, 75979])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime75979
  · decide +kernel

private theorem prime5333533 : Nat.Prime 5333533 := by
  apply check_sound (c := ⟨5333533, 11, [2, 2, 3, 444461]⟩) (verified := [2, 3, 444461])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime444461
  · decide +kernel

private theorem prime5372537 : Nat.Prime 5372537 := by
  apply check_sound (c := ⟨5372537, 3, [2, 2, 2, 13, 51659]⟩) (verified := [2, 13, 51659])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime51659
  · decide +kernel

private theorem prime5391539 : Nat.Prime 5391539 := by
  apply check_sound (c := ⟨5391539, 2, [2, 59, 45691]⟩) (verified := [2, 59, 45691])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime45691
  · decide +kernel

private theorem prime5435543 : Nat.Prime 5435543 := by
  apply check_sound (c := ⟨5435543, 5, [2, 7, 388253]⟩) (verified := [2, 7, 388253])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime388253
  · decide +kernel

private theorem prime5494549 : Nat.Prime 5494549 := by
  apply check_sound (c := ⟨5494549, 2, [2, 2, 3, 71, 6449]⟩) (verified := [2, 3, 71, 6449])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime5513551 : Nat.Prime 5513551 := by
  apply check_sound (c := ⟨5513551, 3, [2, 3, 5, 5, 7, 59, 89]⟩) (verified := [2, 3, 5, 7, 59, 89])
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

private theorem prime5533553 : Nat.Prime 5533553 := by
  apply check_sound (c := ⟨5533553, 3, [2, 2, 2, 2, 317, 1091]⟩) (verified := [2, 317, 1091])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime5593559 : Nat.Prime 5593559 := by
  apply check_sound (c := ⟨5593559, 11, [2, 2796779]⟩) (verified := [2, 2796779])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime2796779
  · decide +kernel

private theorem prime5731573 : Nat.Prime 5731573 := by
  apply check_sound (c := ⟨5731573, 2, [2, 2, 3, 7, 11, 6203]⟩) (verified := [2, 3, 7, 11, 6203])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime5795579 : Nat.Prime 5795579 := by
  apply check_sound (c := ⟨5795579, 2, [2, 2897789]⟩) (verified := [2, 2897789])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime2897789
  · decide +kernel

private theorem prime5816581 : Nat.Prime 5816581 := by
  apply check_sound (c := ⟨5816581, 2, [2, 2, 3, 5, 7, 11, 1259]⟩) (verified := [2, 3, 5, 7, 11, 1259])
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

private theorem prime5832583 : Nat.Prime 5832583 := by
  apply check_sound (c := ⟨5832583, 6, [2, 3, 7, 19, 7309]⟩) (verified := [2, 3, 7, 19, 7309])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime5914591 : Nat.Prime 5914591 := by
  apply check_sound (c := ⟨5914591, 6, [2, 3, 5, 11, 17923]⟩) (verified := [2, 3, 5, 11, 17923])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime17923
  · decide +kernel

private theorem prime5975597 : Nat.Prime 5975597 := by
  apply check_sound (c := ⟨5975597, 2, [2, 2, 11, 67, 2027]⟩) (verified := [2, 11, 67, 2027])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime6031603 : Nat.Prime 6031603 := by
  apply check_sound (c := ⟨6031603, 2, [2, 3, 3, 335089]⟩) (verified := [2, 3, 335089])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime335089
  · decide +kernel

private theorem prime6092609 : Nat.Prime 6092609 := by
  apply check_sound (c := ⟨6092609, 3, [2, 2, 2, 2, 2, 2, 23, 4139]⟩) (verified := [2, 23, 4139])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime6119611 : Nat.Prime 6119611 := by
  apply check_sound (c := ⟨6119611, 26, [2, 3, 5, 7, 7, 23, 181]⟩) (verified := [2, 3, 5, 7, 23, 181])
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

private theorem prime6212621 : Nat.Prime 6212621 := by
  apply check_sound (c := ⟨6212621, 3, [2, 2, 5, 19, 16349]⟩) (verified := [2, 5, 19, 16349])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime16349
  · decide +kernel

private theorem prime6231623 : Nat.Prime 6231623 := by
  apply check_sound (c := ⟨6231623, 5, [2, 17, 183283]⟩) (verified := [2, 17, 183283])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime183283
  · decide +kernel

private theorem prime6272627 : Nat.Prime 6272627 := by
  apply check_sound (c := ⟨6272627, 2, [2, 17, 184489]⟩) (verified := [2, 17, 184489])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime184489
  · decide +kernel

private theorem prime6337633 : Nat.Prime 6337633 := by
  apply check_sound (c := ⟨6337633, 10, [2, 2, 2, 2, 2, 3, 7, 9431]⟩) (verified := [2, 3, 7, 9431])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime6373637 : Nat.Prime 6373637 := by
  apply check_sound (c := ⟨6373637, 2, [2, 2, 1593409]⟩) (verified := [2, 1593409])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime1593409
  · decide +kernel

private theorem prime6395639 : Nat.Prime 6395639 := by
  apply check_sound (c := ⟨6395639, 19, [2, 17, 188107]⟩) (verified := [2, 17, 188107])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime188107
  · decide +kernel

private theorem prime6518651 : Nat.Prime 6518651 := by
  apply check_sound (c := ⟨6518651, 10, [2, 5, 5, 17, 7669]⟩) (verified := [2, 5, 17, 7669])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime6571657 : Nat.Prime 6571657 := by
  apply check_sound (c := ⟨6571657, 10, [2, 2, 2, 3, 3, 7, 13, 17, 59]⟩) (verified := [2, 3, 7, 13, 17, 59])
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

private theorem prime6631663 : Nat.Prime 6631663 := by
  apply check_sound (c := ⟨6631663, 3, [2, 3, 29, 38113]⟩) (verified := [2, 3, 29, 38113])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime38113
  · decide +kernel

private theorem prime6675667 : Nat.Prime 6675667 := by
  apply check_sound (c := ⟨6675667, 2, [2, 3, 1112611]⟩) (verified := [2, 3, 1112611])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime1112611
  · decide +kernel

private theorem prime6692669 : Nat.Prime 6692669 := by
  apply check_sound (c := ⟨6692669, 2, [2, 2, 1673167]⟩) (verified := [2, 1673167])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime1673167
  · decide +kernel

private theorem prime6711671 : Nat.Prime 6711671 := by
  apply check_sound (c := ⟨6711671, 7, [2, 5, 7, 95881]⟩) (verified := [2, 5, 7, 95881])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime95881
  · decide +kernel

private theorem prime6792679 : Nat.Prime 6792679 := by
  apply check_sound (c := ⟨6792679, 6, [2, 3, 3, 377371]⟩) (verified := [2, 3, 377371])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime377371
  · decide +kernel

private theorem prime6811681 : Nat.Prime 6811681 := by
  apply check_sound (c := ⟨6811681, 11, [2, 2, 2, 2, 2, 3, 5, 23, 617]⟩) (verified := [2, 3, 5, 23, 617])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime6874687 : Nat.Prime 6874687 := by
  apply check_sound (c := ⟨6874687, 3, [2, 3, 3, 3, 7, 13, 1399]⟩) (verified := [2, 3, 7, 13, 1399])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime6897689 : Nat.Prime 6897689 := by
  apply check_sound (c := ⟨6897689, 3, [2, 2, 2, 7, 37, 3329]⟩) (verified := [2, 7, 37, 3329])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime6932693 : Nat.Prime 6932693 := by
  apply check_sound (c := ⟨6932693, 2, [2, 2, 13, 133321]⟩) (verified := [2, 13, 133321])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime133321
  · decide +kernel

private theorem prime6975697 : Nat.Prime 6975697 := by
  apply check_sound (c := ⟨6975697, 10, [2, 2, 2, 2, 3, 7, 13, 1597]⟩) (verified := [2, 3, 7, 13, 1597])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime7033703 : Nat.Prime 7033703 := by
  apply check_sound (c := ⟨7033703, 10, [2, 13, 270527]⟩) (verified := [2, 13, 270527])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime270527
  · decide +kernel

private theorem prime7073707 : Nat.Prime 7073707 := by
  apply check_sound (c := ⟨7073707, 2, [2, 3, 659, 1789]⟩) (verified := [2, 3, 659, 1789])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime7112711 : Nat.Prime 7112711 := by
  apply check_sound (c := ⟨7112711, 7, [2, 5, 11, 64661]⟩) (verified := [2, 5, 11, 64661])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime64661
  · decide +kernel

private theorem prime7177717 : Nat.Prime 7177717 := by
  apply check_sound (c := ⟨7177717, 6, [2, 2, 3, 3, 7, 7, 13, 313]⟩) (verified := [2, 3, 7, 13, 313])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime7212721 : Nat.Prime 7212721 := by
  apply check_sound (c := ⟨7212721, 7, [2, 2, 2, 2, 3, 5, 41, 733]⟩) (verified := [2, 3, 5, 41, 733])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime7234723 : Nat.Prime 7234723 := by
  apply check_sound (c := ⟨7234723, 3, [2, 3, 3, 11, 61, 599]⟩) (verified := [2, 3, 11, 61, 599])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime7292729 : Nat.Prime 7292729 := by
  apply check_sound (c := ⟨7292729, 3, [2, 2, 2, 17, 53623]⟩) (verified := [2, 17, 53623])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime53623
  · decide +kernel

private theorem prime7314731 : Nat.Prime 7314731 := by
  apply check_sound (c := ⟨7314731, 2, [2, 5, 43, 17011]⟩) (verified := [2, 5, 43, 17011])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime17011
  · decide +kernel

private theorem prime7414741 : Nat.Prime 7414741 := by
  apply check_sound (c := ⟨7414741, 10, [2, 2, 3, 3, 3, 3, 5, 23, 199]⟩) (verified := [2, 3, 5, 23, 199])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime7472747 : Nat.Prime 7472747 := by
  apply check_sound (c := ⟨7472747, 2, [2, 23, 162451]⟩) (verified := [2, 23, 162451])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime162451
  · decide +kernel

private theorem prime7491749 : Nat.Prime 7491749 := by
  apply check_sound (c := ⟨7491749, 2, [2, 2, 11, 170267]⟩) (verified := [2, 11, 170267])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime170267
  · decide +kernel

private theorem prime7531753 : Nat.Prime 7531753 := by
  apply check_sound (c := ⟨7531753, 5, [2, 2, 2, 3, 19, 83, 199]⟩) (verified := [2, 3, 19, 83, 199])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime7592759 : Nat.Prime 7592759 := by
  apply check_sound (c := ⟨7592759, 11, [2, 3796379]⟩) (verified := [2, 3796379])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime3796379
  · decide +kernel

private theorem prime7674767 : Nat.Prime 7674767 := by
  apply check_sound (c := ⟨7674767, 5, [2, 11, 131, 2663]⟩) (verified := [2, 11, 131, 2663])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime7718771 : Nat.Prime 7718771 := by
  apply check_sound (c := ⟨7718771, 2, [2, 5, 771877]⟩) (verified := [2, 5, 771877])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime771877
  · decide +kernel

private theorem prime7772777 : Nat.Prime 7772777 := by
  apply check_sound (c := ⟨7772777, 3, [2, 2, 2, 11, 88327]⟩) (verified := [2, 11, 88327])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime88327
  · decide +kernel

private theorem prime7813781 : Nat.Prime 7813781 := by
  apply check_sound (c := ⟨7813781, 2, [2, 2, 5, 13, 41, 733]⟩) (verified := [2, 5, 13, 41, 733])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime7831783 : Nat.Prime 7831783 := by
  apply check_sound (c := ⟨7831783, 6, [2, 3, 3, 3, 7, 20719]⟩) (verified := [2, 3, 7, 20719])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime20719
  · decide +kernel

private theorem prime7892789 : Nat.Prime 7892789 := by
  apply check_sound (c := ⟨7892789, 2, [2, 2, 1973197]⟩) (verified := [2, 1973197])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime1973197
  · decide +kernel

private theorem prime8012801 : Nat.Prime 8012801 := by
  apply check_sound (c := ⟨8012801, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 313]⟩) (verified := [2, 5, 313])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime8039803 : Nat.Prime 8039803 := by
  apply check_sound (c := ⟨8039803, 3, [2, 3, 101, 13267]⟩) (verified := [2, 3, 101, 13267])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime13267
  · decide +kernel

private theorem prime8071807 : Nat.Prime 8071807 := by
  apply check_sound (c := ⟨8071807, 3, [2, 3, 1345301]⟩) (verified := [2, 3, 1345301])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime1345301
  · decide +kernel

private theorem prime8134813 : Nat.Prime 8134813 := by
  apply check_sound (c := ⟨8134813, 2, [2, 2, 3, 3, 7, 19, 1699]⟩) (verified := [2, 3, 7, 19, 1699])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime8179817 : Nat.Prime 8179817 := by
  apply check_sound (c := ⟨8179817, 3, [2, 2, 2, 83, 97, 127]⟩) (verified := [2, 83, 97, 127])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime8191819 : Nat.Prime 8191819 := by
  apply check_sound (c := ⟨8191819, 3, [2, 3, 3, 23, 47, 421]⟩) (verified := [2, 3, 23, 47, 421])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime8315831 : Nat.Prime 8315831 := by
  apply check_sound (c := ⟨8315831, 19, [2, 5, 831583]⟩) (verified := [2, 5, 831583])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime831583
  · decide +kernel

private theorem prime8374837 : Nat.Prime 8374837 := by
  apply check_sound (c := ⟨8374837, 2, [2, 2, 3, 31, 47, 479]⟩) (verified := [2, 3, 31, 47, 479])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime8413841 : Nat.Prime 8413841 := by
  apply check_sound (c := ⟨8413841, 3, [2, 2, 2, 2, 5, 105173]⟩) (verified := [2, 5, 105173])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime105173
  · decide +kernel

private theorem prime8432843 : Nat.Prime 8432843 := by
  apply check_sound (c := ⟨8432843, 5, [2, 11, 587, 653]⟩) (verified := [2, 11, 587, 653])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime8472847 : Nat.Prime 8472847 := by
  apply check_sound (c := ⟨8472847, 3, [2, 3, 1412141]⟩) (verified := [2, 3, 1412141])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime1412141
  · decide +kernel

private theorem prime8492849 : Nat.Prime 8492849 := by
  apply check_sound (c := ⟨8492849, 3, [2, 2, 2, 2, 7, 13, 19, 307]⟩) (verified := [2, 7, 13, 19, 307])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime8612861 : Nat.Prime 8612861 := by
  apply check_sound (c := ⟨8612861, 2, [2, 2, 5, 37, 103, 113]⟩) (verified := [2, 5, 37, 103, 113])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime8674867 : Nat.Prime 8674867 := by
  apply check_sound (c := ⟨8674867, 5, [2, 3, 3, 103, 4679]⟩) (verified := [2, 3, 103, 4679])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime8694869 : Nat.Prime 8694869 := by
  apply check_sound (c := ⟨8694869, 2, [2, 2, 7, 13, 23887]⟩) (verified := [2, 7, 13, 23887])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime23887
  · decide +kernel

private theorem prime8731873 : Nat.Prime 8731873 := by
  apply check_sound (c := ⟨8731873, 7, [2, 2, 2, 2, 2, 3, 3, 30319]⟩) (verified := [2, 3, 30319])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime30319
  · decide +kernel

private theorem prime8892889 : Nat.Prime 8892889 := by
  apply check_sound (c := ⟨8892889, 7, [2, 2, 2, 3, 370537]⟩) (verified := [2, 3, 370537])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime370537
  · decide +kernel

private theorem prime8917891 : Nat.Prime 8917891 := by
  apply check_sound (c := ⟨8917891, 3, [2, 3, 5, 297263]⟩) (verified := [2, 3, 5, 297263])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime297263
  · decide +kernel

private theorem prime8937893 : Nat.Prime 8937893 := by
  apply check_sound (c := ⟨8937893, 2, [2, 2, 23, 97151]⟩) (verified := [2, 23, 97151])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime97151
  · decide +kernel

private theorem prime8994899 : Nat.Prime 8994899 := by
  apply check_sound (c := ⟨8994899, 2, [2, 11, 11, 11, 31, 109]⟩) (verified := [2, 11, 31, 109])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime9016901 : Nat.Prime 9016901 := by
  apply check_sound (c := ⟨9016901, 3, [2, 2, 5, 5, 37, 2437]⟩) (verified := [2, 5, 37, 2437])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime9031903 : Nat.Prime 9031903 := by
  apply check_sound (c := ⟨9031903, 5, [2, 3, 11, 281, 487]⟩) (verified := [2, 3, 11, 281, 487])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime9091909 : Nat.Prime 9091909 := by
  apply check_sound (c := ⟨9091909, 2, [2, 2, 3, 3, 7, 109, 331]⟩) (verified := [2, 3, 7, 109, 331])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime9135913 : Nat.Prime 9135913 := by
  apply check_sound (c := ⟨9135913, 15, [2, 2, 2, 3, 191, 1993]⟩) (verified := [2, 3, 191, 1993])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime9173917 : Nat.Prime 9173917 := by
  apply check_sound (c := ⟨9173917, 2, [2, 2, 3, 3, 254831]⟩) (verified := [2, 3, 254831])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime254831
  · decide +kernel

private theorem prime9233923 : Nat.Prime 9233923 := by
  apply check_sound (c := ⟨9233923, 2, [2, 3, 419, 3673]⟩) (verified := [2, 3, 419, 3673])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime9272927 : Nat.Prime 9272927 := by
  apply check_sound (c := ⟨9272927, 11, [2, 13, 83, 4297]⟩) (verified := [2, 13, 83, 4297])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime9334933 : Nat.Prime 9334933 := by
  apply check_sound (c := ⟨9334933, 2, [2, 2, 3, 777911]⟩) (verified := [2, 3, 777911])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime777911
  · decide +kernel

private theorem prime9397939 : Nat.Prime 9397939 := by
  apply check_sound (c := ⟨9397939, 10, [2, 3, 11, 23, 41, 151]⟩) (verified := [2, 3, 11, 23, 41, 151])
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

private theorem prime9436943 : Nat.Prime 9436943 := by
  apply check_sound (c := ⟨9436943, 5, [2, 47, 100393]⟩) (verified := [2, 47, 100393])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime100393
  · decide +kernel

private theorem prime9492949 : Nat.Prime 9492949 := by
  apply check_sound (c := ⟨9492949, 6, [2, 2, 3, 3, 167, 1579]⟩) (verified := [2, 3, 167, 1579])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime9517951 : Nat.Prime 9517951 := by
  apply check_sound (c := ⟨9517951, 3, [2, 3, 3, 5, 5, 13, 1627]⟩) (verified := [2, 3, 5, 13, 1627])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime9572957 : Nat.Prime 9572957 := by
  apply check_sound (c := ⟨9572957, 2, [2, 2, 131, 18269]⟩) (verified := [2, 131, 18269])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime18269
  · decide +kernel

private theorem prime9612961 : Nat.Prime 9612961 := by
  apply check_sound (c := ⟨9612961, 11, [2, 2, 2, 2, 2, 3, 5, 7, 2861]⟩) (verified := [2, 3, 5, 7, 2861])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime9632963 : Nat.Prime 9632963 := by
  apply check_sound (c := ⟨9632963, 2, [2, 19, 53, 4783]⟩) (verified := [2, 19, 53, 4783])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime9733973 : Nat.Prime 9733973 := by
  apply check_sound (c := ⟨9733973, 2, [2, 2, 2433493]⟩) (verified := [2, 2433493])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime2433493
  · decide +kernel

private theorem prime9795979 : Nat.Prime 9795979 := by
  apply check_sound (c := ⟨9795979, 2, [2, 3, 3, 3, 3, 17, 3557]⟩) (verified := [2, 3, 17, 3557])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime9811981 : Nat.Prime 9811981 := by
  apply check_sound (c := ⟨9811981, 2, [2, 2, 3, 3, 5, 19, 19, 151]⟩) (verified := [2, 3, 5, 19, 151])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime9896989 : Nat.Prime 9896989 := by
  apply check_sound (c := ⟨9896989, 6, [2, 2, 3, 824749]⟩) (verified := [2, 3, 824749])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime824749
  · decide +kernel

private theorem prime9938993 : Nat.Prime 9938993 := by
  apply check_sound (c := ⟨9938993, 3, [2, 2, 2, 2, 7, 88741]⟩) (verified := [2, 7, 88741])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime88741
  · decide +kernel

private theorem prime12314123 : Nat.Prime 12314123 := by
  apply check_sound (c := ⟨12314123, 2, [2, 101, 60961]⟩) (verified := [2, 101, 60961])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime60961
  · decide +kernel

private theorem prime21910219 : Nat.Prime 21910219 := by
  apply check_sound (c := ⟨21910219, 2, [2, 3, 11, 331973]⟩) (verified := [2, 3, 11, 331973])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime331973
  · decide +kernel

private theorem prime25312253 : Nat.Prime 25312253 := by
  apply check_sound (c := ⟨25312253, 2, [2, 2, 7, 17, 41, 1297]⟩) (verified := [2, 7, 17, 41, 1297])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime30314303 : Nat.Prime 30314303 := by
  apply check_sound (c := ⟨30314303, 5, [2, 71, 213481]⟩) (verified := [2, 71, 213481])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime213481
  · decide +kernel

private theorem prime32913329 : Nat.Prime 32913329 := by
  apply check_sound (c := ⟨32913329, 3, [2, 2, 2, 2, 7, 71, 4139]⟩) (verified := [2, 7, 71, 4139])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime33910339 : Nat.Prime 33910339 := by
  apply check_sound (c := ⟨33910339, 3, [2, 3, 7, 11, 29, 2531]⟩) (verified := [2, 3, 7, 11, 29, 2531])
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

private theorem prime36920369 : Nat.Prime 36920369 := by
  apply check_sound (c := ⟨36920369, 3, [2, 2, 2, 2, 2307523]⟩) (verified := [2, 2307523])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime2307523
  · decide +kernel

private theorem prime41110411 : Nat.Prime 41110411 := by
  apply check_sound (c := ⟨41110411, 2, [2, 3, 5, 11, 124577]⟩) (verified := [2, 3, 5, 11, 124577])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime124577
  · decide +kernel

private theorem prime56114561 : Nat.Prime 56114561 := by
  apply check_sound (c := ⟨56114561, 3, [2, 2, 2, 2, 2, 2, 2, 5, 87679]⟩) (verified := [2, 5, 87679])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime87679
  · decide +kernel

private theorem prime56710567 : Nat.Prime 56710567 := by
  apply check_sound (c := ⟨56710567, 3, [2, 3, 3, 11, 37, 7741]⟩) (verified := [2, 3, 11, 37, 7741])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime58912589 : Nat.Prime 58912589 := by
  apply check_sound (c := ⟨58912589, 2, [2, 2, 7, 2104021]⟩) (verified := [2, 7, 2104021])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime2104021
  · decide +kernel

private theorem prime62913629 : Nat.Prime 62913629 := by
  apply check_sound (c := ⟨62913629, 2, [2, 2, 229, 68683]⟩) (verified := [2, 229, 68683])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime68683
  · decide +kernel

private theorem prime64912649 : Nat.Prime 64912649 := by
  apply check_sound (c := ⟨64912649, 3, [2, 2, 2, 2027, 4003]⟩) (verified := [2, 2027, 4003])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime69926699 : Nat.Prime 69926699 := by
  apply check_sound (c := ⟨69926699, 2, [2, 1621, 21569]⟩) (verified := [2, 1621, 21569])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime21569
  · decide +kernel

private theorem prime71321713 : Nat.Prime 71321713 := by
  apply check_sound (c := ⟨71321713, 5, [2, 2, 2, 2, 3, 7, 11, 23, 839]⟩) (verified := [2, 3, 7, 11, 23, 839])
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

private theorem prime73710737 : Nat.Prime 73710737 := by
  apply check_sound (c := ⟨73710737, 3, [2, 2, 2, 2, 11, 418811]⟩) (verified := [2, 11, 418811])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime418811
  · decide +kernel

private theorem prime76312763 : Nat.Prime 76312763 := by
  apply check_sound (c := ⟨76312763, 2, [2, 17, 17, 31, 4259]⟩) (verified := [2, 17, 31, 4259])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime77913779 : Nat.Prime 77913779 := by
  apply check_sound (c := ⟨77913779, 2, [2, 29, 1343341]⟩) (verified := [2, 29, 1343341])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime1343341
  · decide +kernel

private theorem prime79118791 : Nat.Prime 79118791 := by
  apply check_sound (c := ⟨79118791, 3, [2, 3, 5, 293, 9001]⟩) (verified := [2, 3, 5, 293, 9001])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime79315793 : Nat.Prime 79315793 := by
  apply check_sound (c := ⟨79315793, 3, [2, 2, 2, 2, 1231, 4027]⟩) (verified := [2, 1231, 4027])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime79914799 : Nat.Prime 79914799 := by
  apply check_sound (c := ⟨79914799, 6, [2, 3, 3, 19, 233669]⟩) (verified := [2, 3, 19, 233669])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime233669
  · decide +kernel

private theorem prime83315833 : Nat.Prime 83315833 := by
  apply check_sound (c := ⟨83315833, 5, [2, 2, 2, 3, 3471493]⟩) (verified := [2, 3, 3471493])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime3471493
  · decide +kernel

private theorem prime85112851 : Nat.Prime 85112851 := by
  apply check_sound (c := ⟨85112851, 2, [2, 3, 5, 5, 647, 877]⟩) (verified := [2, 3, 5, 647, 877])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime87123871 : Nat.Prime 87123871 := by
  apply check_sound (c := ⟨87123871, 3, [2, 3, 3, 3, 5, 223, 1447]⟩) (verified := [2, 3, 5, 223, 1447])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime87925879 : Nat.Prime 87925879 := by
  apply check_sound (c := ⟨87925879, 3, [2, 3, 3, 3, 269, 6053]⟩) (verified := [2, 3, 269, 6053])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime89717897 : Nat.Prime 89717897 := by
  apply check_sound (c := ⟨89717897, 3, [2, 2, 2, 37, 101, 3001]⟩) (verified := [2, 37, 101, 3001])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime92114921 : Nat.Prime 92114921 := by
  apply check_sound (c := ⟨92114921, 3, [2, 2, 2, 5, 907, 2539]⟩) (verified := [2, 5, 907, 2539])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime93117931 : Nat.Prime 93117931 := by
  apply check_sound (c := ⟨93117931, 10, [2, 3, 5, 59, 52609]⟩) (verified := [2, 3, 5, 59, 52609])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime52609
  · decide +kernel

private theorem prime95910959 : Nat.Prime 95910959 := by
  apply check_sound (c := ⟨95910959, 7, [2, 11, 13, 491, 683]⟩) (verified := [2, 11, 13, 491, 683])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime96914969 : Nat.Prime 96914969 := by
  apply check_sound (c := ⟨96914969, 3, [2, 2, 2, 683, 17737]⟩) (verified := [2, 683, 17737])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime17737
  · decide +kernel

private theorem prime98719987 : Nat.Prime 98719987 := by
  apply check_sound (c := ⟨98719987, 2, [2, 3, 17, 967843]⟩) (verified := [2, 3, 17, 967843])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime967843
  · decide +kernel

private theorem prime99914999 : Nat.Prime 99914999 := by
  apply check_sound (c := ⟨99914999, 7, [2, 331, 150929]⟩) (verified := [2, 331, 150929])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime150929
  · decide +kernel

private theorem prime100111001 : Nat.Prime 100111001 := by
  apply check_sound (c := ⟨100111001, 3, [2, 2, 2, 5, 5, 5, 11, 19, 479]⟩) (verified := [2, 5, 11, 19, 479])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem block3 (n : ℕ) (hl : 3 ≤ n) (hu : n ≤ 26) (hne : n % 5 ≠ 2) :
    ∃ p : ℕ, p.Prime ∧ BeginsAndEndsWith p (2*n+1) := by
  interval_cases n
  · exact ⟨7, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨919, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨11, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨13, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨17, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨19, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨21121, prime21121, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨23, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨27127, prime27127, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨29, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨31, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨33533, prime33533, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨37, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨39139, prime39139, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨41, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨43, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨47, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨49549, prime49549, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨51151, prime51151, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨53, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩

private theorem block27 (n : ℕ) (hl : 27 ≤ n) (hu : n ≤ 50) (hne : n % 5 ≠ 2) :
    ∃ p : ℕ, p.Prime ∧ BeginsAndEndsWith p (2*n+1) := by
  interval_cases n
  · exact (hne (by decide)).elim
  · exact ⟨57457, prime57457, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨59, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨61, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨63463, prime63463, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨67, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨692269, prime692269, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨71, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨73, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨77377, prime77377, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨79, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨81181, prime81181, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨83, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨87187, prime87187, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨89, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨91291, prime91291, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨93493, prime93493, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨97, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨991499, prime991499, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨101, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩

private theorem block51 (n : ℕ) (hl : 51 ≤ n) (hu : n ≤ 74) (hne : n % 5 ≠ 2) :
    ∃ p : ℕ, p.Prime ∧ BeginsAndEndsWith p (2*n+1) := by
  interval_cases n
  · exact ⟨103, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨107, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨109, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨1114111, prime1114111, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨113, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨1171117, prime1171117, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨1191119, prime1191119, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨1212121, prime1212121, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨12314123, prime12314123, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨127, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨1294129, prime1294129, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨131, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨1333133, prime1333133, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨137, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨139, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨1411141, prime1411141, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨1434143, prime1434143, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨1475147, prime1475147, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨149, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩

private theorem block75 (n : ℕ) (hl : 75 ≤ n) (hu : n ≤ 98) (hne : n % 5 ≠ 2) :
    ∃ p : ℕ, p.Prime ∧ BeginsAndEndsWith p (2*n+1) := by
  interval_cases n
  · exact ⟨151, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨1534153, prime1534153, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨157, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨1591159, prime1591159, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨1611161, prime1611161, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨163, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨167, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨1693169, prime1693169, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨1712171, prime1712171, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨173, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨1771177, prime1771177, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨179, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨181, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨1832183, prime1832183, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨1876187, prime1876187, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨1891189, prime1891189, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨191, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨193, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨197, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩

private theorem block99 (n : ℕ) (hl : 99 ≤ n) (hu : n ≤ 122) (hne : n % 5 ≠ 2) :
    ∃ p : ℕ, p.Prime ∧ BeginsAndEndsWith p (2*n+1) := by
  interval_cases n
  · exact ⟨199, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨2011201, prime2011201, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨2033203, prime2033203, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨2072207, prime2072207, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨2096209, prime2096209, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨211, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨2132213, prime2132213, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨2179217, prime2179217, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨21910219, prime21910219, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨2214221, prime2214221, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨223, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨227, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨229, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨2314231, prime2314231, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨233, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨2375237, prime2375237, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨239, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨241, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨2435243, prime2435243, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim

private theorem block123 (n : ℕ) (hl : 123 ≤ n) (hu : n ≤ 146) (hne : n % 5 ≠ 2) :
    ∃ p : ℕ, p.Prime ∧ BeginsAndEndsWith p (2*n+1) := by
  interval_cases n
  · exact ⟨2475247, prime2475247, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨2495249, prime2495249, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨251, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨25312253, prime25312253, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨257, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨2592259, prime2592259, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨2617261, prime2617261, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨263, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨2674267, prime2674267, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨269, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨271, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨2732273, prime2732273, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨277, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨2795279, prime2795279, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨281, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨283, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨2871287, prime2871287, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨2892289, prime2892289, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨2911291, prime2911291, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨293, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩

private theorem block147 (n : ℕ) (hl : 147 ≤ n) (hu : n ≤ 170) (hne : n % 5 ≠ 2) :
    ∃ p : ℕ, p.Prime ∧ BeginsAndEndsWith p (2*n+1) := by
  interval_cases n
  · exact (hne (by decide)).elim
  · exact ⟨2974297, prime2974297, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨2991299, prime2991299, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨3015301, prime3015301, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨30314303, prime30314303, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨307, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨3094309, prime3094309, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨311, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨313, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨317, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨3193319, prime3193319, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨3217321, prime3217321, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨3233323, prime3233323, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨3272327, prime3272327, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨32913329, prime32913329, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨331, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨3331333, prime3331333, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨337, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨33910339, prime33910339, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨3417341, prime3417341, by unfold BeginsAndEndsWith; decide +kernel⟩

private theorem block171 (n : ℕ) (hl : 171 ≤ n) (hu : n ≤ 194) (hne : n % 5 ≠ 2) :
    ∃ p : ℕ, p.Prime ∧ BeginsAndEndsWith p (2*n+1) := by
  interval_cases n
  · exact ⟨3439343, prime3439343, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨347, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨349, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨3512351, prime3512351, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨353, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨3572357, prime3572357, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨359, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨3613361, prime3613361, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨3635363, prime3635363, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨367, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨36920369, prime36920369, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨3711371, prime3711371, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨373, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨3771377, prime3771377, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨379, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨3812381, prime3812381, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨383, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨3872387, prime3872387, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨389, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩

private theorem block195 (n : ℕ) (hl : 195 ≤ n) (hu : n ≤ 218) (hne : n % 5 ≠ 2) :
    ∃ p : ℕ, p.Prime ∧ BeginsAndEndsWith p (2*n+1) := by
  interval_cases n
  · exact ⟨3913391, prime3913391, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨3931393, prime3931393, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨397, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨3991399, prime3991399, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨401, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨4032403, prime4032403, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨4077407, prime4077407, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨409, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨41110411, prime41110411, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨4133413, prime4133413, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨4172417, prime4172417, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨419, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨421, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨4234423, prime4234423, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨4273427, prime4273427, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨4297429, prime4297429, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨431, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨433, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨4379437, prime4379437, by unfold BeginsAndEndsWith; decide +kernel⟩

private theorem block219 (n : ℕ) (hl : 219 ≤ n) (hu : n ≤ 242) (hne : n % 5 ≠ 2) :
    ∃ p : ℕ, p.Prime ∧ BeginsAndEndsWith p (2*n+1) := by
  interval_cases n
  · exact ⟨439, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨4415441, prime4415441, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨443, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨4475447, prime4475447, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨449, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨4512451, prime4512451, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨4532453, prime4532453, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨457, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨4591459, prime4591459, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨461, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨463, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨467, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨4692469, prime4692469, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨4711471, prime4711471, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨4733473, prime4733473, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨4774477, prime4774477, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨479, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨4812481, prime4812481, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨4832483, prime4832483, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim

private theorem block243 (n : ℕ) (hl : 243 ≤ n) (hu : n ≤ 266) (hne : n % 5 ≠ 2) :
    ∃ p : ℕ, p.Prime ∧ BeginsAndEndsWith p (2*n+1) := by
  interval_cases n
  · exact ⟨487, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨4891489, prime4891489, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨491, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨4932493, prime4932493, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨4976497, prime4976497, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨499, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨5014501, prime5014501, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨503, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨5077507, prime5077507, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨509, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨5112511, prime5112511, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨5132513, prime5132513, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨5175517, prime5175517, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨5192519, prime5192519, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨521, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨523, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨5277527, prime5277527, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨5295529, prime5295529, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨5318531, prime5318531, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨5333533, prime5333533, by unfold BeginsAndEndsWith; decide +kernel⟩

private theorem block267 (n : ℕ) (hl : 267 ≤ n) (hu : n ≤ 290) (hne : n % 5 ≠ 2) :
    ∃ p : ℕ, p.Prime ∧ BeginsAndEndsWith p (2*n+1) := by
  interval_cases n
  · exact (hne (by decide)).elim
  · exact ⟨5372537, prime5372537, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨5391539, prime5391539, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨541, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨5435543, prime5435543, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨547, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨5494549, prime5494549, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨5513551, prime5513551, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨5533553, prime5533553, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨557, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨5593559, prime5593559, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨56114561, prime56114561, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨563, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨56710567, prime56710567, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨569, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨571, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨5731573, prime5731573, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨577, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨5795579, prime5795579, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨5816581, prime5816581, by unfold BeginsAndEndsWith; decide +kernel⟩

private theorem block291 (n : ℕ) (hl : 291 ≤ n) (hu : n ≤ 314) (hne : n % 5 ≠ 2) :
    ∃ p : ℕ, p.Prime ∧ BeginsAndEndsWith p (2*n+1) := by
  interval_cases n
  · exact ⟨5832583, prime5832583, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨587, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨58912589, prime58912589, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨5914591, prime5914591, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨593, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨5975597, prime5975597, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨599, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨601, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨6031603, prime6031603, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨607, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨6092609, prime6092609, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨6119611, prime6119611, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨613, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨617, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨619, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨6212621, prime6212621, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨6231623, prime6231623, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨6272627, prime6272627, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨62913629, prime62913629, by unfold BeginsAndEndsWith; decide +kernel⟩

private theorem block315 (n : ℕ) (hl : 315 ≤ n) (hu : n ≤ 338) (hne : n % 5 ≠ 2) :
    ∃ p : ℕ, p.Prime ∧ BeginsAndEndsWith p (2*n+1) := by
  interval_cases n
  · exact ⟨631, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨6337633, prime6337633, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨6373637, prime6373637, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨6395639, prime6395639, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨641, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨643, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨647, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨64912649, prime64912649, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨6518651, prime6518651, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨653, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨6571657, prime6571657, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨659, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨661, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨6631663, prime6631663, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨6675667, prime6675667, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨6692669, prime6692669, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨6711671, prime6711671, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨673, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨677, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩

private theorem block339 (n : ℕ) (hl : 339 ≤ n) (hu : n ≤ 362) (hne : n % 5 ≠ 2) :
    ∃ p : ℕ, p.Prime ∧ BeginsAndEndsWith p (2*n+1) := by
  interval_cases n
  · exact ⟨6792679, prime6792679, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨6811681, prime6811681, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨683, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨6874687, prime6874687, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨6897689, prime6897689, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨691, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨6932693, prime6932693, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨6975697, prime6975697, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨69926699, prime69926699, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨701, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨7033703, prime7033703, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨7073707, prime7073707, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨709, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨7112711, prime7112711, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨71321713, prime71321713, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨7177717, prime7177717, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨719, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨7212721, prime7212721, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨7234723, prime7234723, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim

private theorem block363 (n : ℕ) (hl : 363 ≤ n) (hu : n ≤ 386) (hne : n % 5 ≠ 2) :
    ∃ p : ℕ, p.Prime ∧ BeginsAndEndsWith p (2*n+1) := by
  interval_cases n
  · exact ⟨727, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨7292729, prime7292729, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨7314731, prime7314731, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨733, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨73710737, prime73710737, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨739, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨7414741, prime7414741, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨743, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨7472747, prime7472747, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨7491749, prime7491749, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨751, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨7531753, prime7531753, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨757, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨7592759, prime7592759, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨761, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨76312763, prime76312763, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨7674767, prime7674767, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨769, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨7718771, prime7718771, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨773, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩

private theorem block387 (n : ℕ) (hl : 387 ≤ n) (hu : n ≤ 410) (hne : n % 5 ≠ 2) :
    ∃ p : ℕ, p.Prime ∧ BeginsAndEndsWith p (2*n+1) := by
  interval_cases n
  · exact (hne (by decide)).elim
  · exact ⟨7772777, prime7772777, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨77913779, prime77913779, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨7813781, prime7813781, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨7831783, prime7831783, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨787, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨7892789, prime7892789, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨79118791, prime79118791, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨79315793, prime79315793, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨797, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨79914799, prime79914799, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨8012801, prime8012801, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨8039803, prime8039803, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨8071807, prime8071807, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨809, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨811, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨8134813, prime8134813, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨8179817, prime8179817, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨8191819, prime8191819, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨821, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩

private theorem block411 (n : ℕ) (hl : 411 ≤ n) (hu : n ≤ 434) (hne : n % 5 ≠ 2) :
    ∃ p : ℕ, p.Prime ∧ BeginsAndEndsWith p (2*n+1) := by
  interval_cases n
  · exact ⟨823, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨827, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨829, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨8315831, prime8315831, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨83315833, prime83315833, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨8374837, prime8374837, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨839, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨8413841, prime8413841, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨8432843, prime8432843, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨8472847, prime8472847, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨8492849, prime8492849, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨85112851, prime85112851, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨853, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨857, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨859, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨8612861, prime8612861, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨863, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨8674867, prime8674867, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨8694869, prime8694869, by unfold BeginsAndEndsWith; decide +kernel⟩

private theorem block435 (n : ℕ) (hl : 435 ≤ n) (hu : n ≤ 458) (hne : n % 5 ≠ 2) :
    ∃ p : ℕ, p.Prime ∧ BeginsAndEndsWith p (2*n+1) := by
  interval_cases n
  · exact ⟨87123871, prime87123871, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨8731873, prime8731873, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨877, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨87925879, prime87925879, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨881, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨883, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨887, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨8892889, prime8892889, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨8917891, prime8917891, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨8937893, prime8937893, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨89717897, prime89717897, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨8994899, prime8994899, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨9016901, prime9016901, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨9031903, prime9031903, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨907, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨9091909, prime9091909, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨911, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨9135913, prime9135913, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨9173917, prime9173917, by unfold BeginsAndEndsWith; decide +kernel⟩

private theorem block459 (n : ℕ) (hl : 459 ≤ n) (hu : n ≤ 482) (hne : n % 5 ≠ 2) :
    ∃ p : ℕ, p.Prime ∧ BeginsAndEndsWith p (2*n+1) := by
  interval_cases n
  · exact ⟨919, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨92114921, prime92114921, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨9233923, prime9233923, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨9272927, prime9272927, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨929, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨93117931, prime93117931, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨9334933, prime9334933, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨937, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨9397939, prime9397939, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨941, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨9436943, prime9436943, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨947, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨9492949, prime9492949, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨9517951, prime9517951, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨953, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨9572957, prime9572957, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨95910959, prime95910959, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨9612961, prime9612961, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨9632963, prime9632963, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim

private theorem block483 (n : ℕ) (hl : 483 ≤ n) (hu : n ≤ 500) (hne : n % 5 ≠ 2) :
    ∃ p : ℕ, p.Prime ∧ BeginsAndEndsWith p (2*n+1) := by
  interval_cases n
  · exact ⟨967, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨96914969, prime96914969, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨971, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨9733973, prime9733973, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨977, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨9795979, prime9795979, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨9811981, prime9811981, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨983, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨98719987, prime98719987, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨9896989, prime9896989, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨991, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨9938993, prime9938993, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact (hne (by decide)).elim
  · exact ⟨997, by norm_num, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨99914999, prime99914999, by unfold BeginsAndEndsWith; decide +kernel⟩
  · exact ⟨100111001, prime100111001, by unfold BeginsAndEndsWith; decide +kernel⟩

theorem bounded : OMA.R_oeis_a071234_R1_H2_R1.H1 := by
  intro n hn hne hmax
  obtain h3 | h27 | h51 | h75 | h99 | h123 | h147 | h171 | h195 | h219 | h243 | h267 | h291 | h315 | h339 | h363 | h387 | h411 | h435 | h459 | h483 :
    (3 ≤ n ∧ n ≤ 26) ∨ (27 ≤ n ∧ n ≤ 50) ∨ (51 ≤ n ∧ n ≤ 74) ∨ (75 ≤ n ∧ n ≤ 98) ∨ (99 ≤ n ∧ n ≤ 122) ∨ (123 ≤ n ∧ n ≤ 146) ∨ (147 ≤ n ∧ n ≤ 170) ∨ (171 ≤ n ∧ n ≤ 194) ∨ (195 ≤ n ∧ n ≤ 218) ∨ (219 ≤ n ∧ n ≤ 242) ∨ (243 ≤ n ∧ n ≤ 266) ∨ (267 ≤ n ∧ n ≤ 290) ∨ (291 ≤ n ∧ n ≤ 314) ∨ (315 ≤ n ∧ n ≤ 338) ∨ (339 ≤ n ∧ n ≤ 362) ∨ (363 ≤ n ∧ n ≤ 386) ∨ (387 ≤ n ∧ n ≤ 410) ∨ (411 ≤ n ∧ n ≤ 434) ∨ (435 ≤ n ∧ n ≤ 458) ∨ (459 ≤ n ∧ n ≤ 482) ∨ (483 ≤ n ∧ n ≤ 500) := by omega
  · exact block3 n h3.1 h3.2 hne
  · exact block27 n h27.1 h27.2 hne
  · exact block51 n h51.1 h51.2 hne
  · exact block75 n h75.1 h75.2 hne
  · exact block99 n h99.1 h99.2 hne
  · exact block123 n h123.1 h123.2 hne
  · exact block147 n h147.1 h147.2 hne
  · exact block171 n h171.1 h171.2 hne
  · exact block195 n h195.1 h195.2 hne
  · exact block219 n h219.1 h219.2 hne
  · exact block243 n h243.1 h243.2 hne
  · exact block267 n h267.1 h267.2 hne
  · exact block291 n h291.1 h291.2 hne
  · exact block315 n h315.1 h315.2 hne
  · exact block339 n h339.1 h339.2 hne
  · exact block363 n h363.1 h363.2 hne
  · exact block387 n h387.1 h387.2 hne
  · exact block411 n h411.1 h411.2 hne
  · exact block435 n h435.1 h435.2 hne
  · exact block459 n h459.1 h459.2 hne
  · exact block483 n h483.1 h483.2 hne

end OMA.A071234Certificate

theorem OMA.solution : OMA.R_oeis_a071234_R1_H2_R1.H1 := OMA.A071234Certificate.bounded
