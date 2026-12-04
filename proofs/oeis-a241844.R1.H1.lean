import OMAReductions.R_oeis_a241844_R1

open OMA.S_oeis_a241844

-- Lucas primality certificates. The list checker follows the implementation
-- in the merged OeisA245211 reduction-step proof.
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

private def checkAll : List Certificate → List ℕ → Bool
  | [], _ => true
  | c :: cs, verified => check c verified && checkAll cs (c.prime :: verified)

private theorem checkAll_sound (cs : List Certificate) (verified : List ℕ)
    (hv : ∀ p ∈ verified, Nat.Prime p) (h : checkAll cs verified = true) :
    ∀ p ∈ cs.map Certificate.prime, Nat.Prime p := by
  induction cs generalizing verified with
  | nil => simp
  | cons c cs ih =>
    change (check c verified && checkAll cs (c.prime :: verified)) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hc, hs⟩ := h
    have hp := check_sound hv hc
    intro p hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact hp
    · refine ih (c.prime :: verified) (fun r hr => ?_) hs p hmem
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hp
      · exact hv r hr

private def known_0 : List ℕ := []
private theorem known_0_sound : ∀ q ∈ known_0, Nat.Prime q := by simp [known_0]

private def group_1 : List Certificate := [
  ⟨2, 1, []⟩,
  ⟨3, 2, [2]⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨29, 2, [2, 2, 7]⟩]
private def known_1 := group_1.map Certificate.prime ++ known_0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_1_checked : checkAll group_1 known_0 = true := by decide +kernel

private theorem known_1_sound : ∀ q ∈ known_1, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_0_sound group_1_checked q h
  · exact known_0_sound q h

private def group_2 : List Certificate := [
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨41, 6, [2, 2, 2, 5]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨47, 5, [2, 23]⟩,
  ⟨53, 2, [2, 2, 13]⟩,
  ⟨59, 2, [2, 29]⟩,
  ⟨61, 2, [2, 2, 3, 5]⟩,
  ⟨67, 2, [2, 3, 11]⟩,
  ⟨71, 7, [2, 5, 7]⟩]
private def known_2 := group_2.map Certificate.prime ++ known_1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_2_checked : checkAll group_2 known_1 = true := by decide +kernel

private theorem known_2_sound : ∀ q ∈ known_2, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_1_sound group_2_checked q h
  · exact known_1_sound q h

private def group_3 : List Certificate := [
  ⟨73, 5, [2, 2, 2, 3, 3]⟩,
  ⟨79, 3, [2, 3, 13]⟩,
  ⟨83, 2, [2, 41]⟩,
  ⟨89, 3, [2, 2, 2, 11]⟩,
  ⟨97, 5, [2, 2, 2, 2, 2, 3]⟩,
  ⟨101, 2, [2, 2, 5, 5]⟩,
  ⟨103, 5, [2, 3, 17]⟩,
  ⟨109, 6, [2, 2, 3, 3, 3]⟩,
  ⟨113, 3, [2, 2, 2, 2, 7]⟩,
  ⟨127, 3, [2, 3, 3, 7]⟩]
private def known_3 := group_3.map Certificate.prime ++ known_2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_3_checked : checkAll group_3 known_2 = true := by decide +kernel

private theorem known_3_sound : ∀ q ∈ known_3, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_2_sound group_3_checked q h
  · exact known_2_sound q h

private def group_4 : List Certificate := [
  ⟨131, 2, [2, 5, 13]⟩,
  ⟨137, 3, [2, 2, 2, 17]⟩,
  ⟨151, 6, [2, 3, 5, 5]⟩,
  ⟨163, 2, [2, 3, 3, 3, 3]⟩,
  ⟨167, 5, [2, 83]⟩,
  ⟨173, 2, [2, 2, 43]⟩,
  ⟨179, 2, [2, 89]⟩,
  ⟨191, 19, [2, 5, 19]⟩,
  ⟨197, 2, [2, 2, 7, 7]⟩,
  ⟨199, 3, [2, 3, 3, 11]⟩]
private def known_4 := group_4.map Certificate.prime ++ known_3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_4_checked : checkAll group_4 known_3 = true := by decide +kernel

private theorem known_4_sound : ∀ q ∈ known_4, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_3_sound group_4_checked q h
  · exact known_3_sound q h

private def group_5 : List Certificate := [
  ⟨211, 2, [2, 3, 5, 7]⟩,
  ⟨223, 3, [2, 3, 37]⟩,
  ⟨229, 6, [2, 2, 3, 19]⟩,
  ⟨239, 7, [2, 7, 17]⟩,
  ⟨241, 7, [2, 2, 2, 2, 3, 5]⟩,
  ⟨251, 6, [2, 5, 5, 5]⟩,
  ⟨269, 2, [2, 2, 67]⟩,
  ⟨271, 6, [2, 3, 3, 3, 5]⟩,
  ⟨277, 5, [2, 2, 3, 23]⟩,
  ⟨281, 3, [2, 2, 2, 5, 7]⟩]
private def known_5 := group_5.map Certificate.prime ++ known_4

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_5_checked : checkAll group_5 known_4 = true := by decide +kernel

private theorem known_5_sound : ∀ q ∈ known_5, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_4_sound group_5_checked q h
  · exact known_4_sound q h

private def group_6 : List Certificate := [
  ⟨283, 3, [2, 3, 47]⟩,
  ⟨307, 5, [2, 3, 3, 17]⟩,
  ⟨313, 10, [2, 2, 2, 3, 13]⟩,
  ⟨317, 2, [2, 2, 79]⟩,
  ⟨331, 3, [2, 3, 5, 11]⟩,
  ⟨337, 10, [2, 2, 2, 2, 3, 7]⟩,
  ⟨347, 2, [2, 173]⟩,
  ⟨359, 7, [2, 179]⟩,
  ⟨397, 5, [2, 2, 3, 3, 11]⟩,
  ⟨401, 3, [2, 2, 2, 2, 5, 5]⟩]
private def known_6 := group_6.map Certificate.prime ++ known_5

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_6_checked : checkAll group_6 known_5 = true := by decide +kernel

private theorem known_6_sound : ∀ q ∈ known_6, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_5_sound group_6_checked q h
  · exact known_5_sound q h

private def group_7 : List Certificate := [
  ⟨409, 21, [2, 2, 2, 3, 17]⟩,
  ⟨421, 2, [2, 2, 3, 5, 7]⟩,
  ⟨431, 7, [2, 5, 43]⟩,
  ⟨433, 5, [2, 2, 2, 2, 3, 3, 3]⟩,
  ⟨479, 13, [2, 239]⟩,
  ⟨487, 3, [2, 3, 3, 3, 3, 3]⟩,
  ⟨503, 5, [2, 251]⟩,
  ⟨523, 2, [2, 3, 3, 29]⟩,
  ⟨563, 2, [2, 281]⟩,
  ⟨569, 3, [2, 2, 2, 71]⟩]
private def known_7 := group_7.map Certificate.prime ++ known_6

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_7_checked : checkAll group_7 known_6 = true := by decide +kernel

private theorem known_7_sound : ∀ q ∈ known_7, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_6_sound group_7_checked q h
  · exact known_6_sound q h

private def group_8 : List Certificate := [
  ⟨599, 7, [2, 13, 23]⟩,
  ⟨601, 7, [2, 2, 2, 3, 5, 5]⟩,
  ⟨613, 2, [2, 2, 3, 3, 17]⟩,
  ⟨617, 3, [2, 2, 2, 7, 11]⟩,
  ⟨619, 2, [2, 3, 103]⟩,
  ⟨631, 3, [2, 3, 3, 5, 7]⟩,
  ⟨647, 5, [2, 17, 19]⟩,
  ⟨653, 2, [2, 2, 163]⟩,
  ⟨739, 3, [2, 3, 3, 41]⟩,
  ⟨757, 2, [2, 2, 3, 3, 3, 7]⟩]
private def known_8 := group_8.map Certificate.prime ++ known_7

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_8_checked : checkAll group_8 known_7 = true := by decide +kernel

private theorem known_8_sound : ∀ q ∈ known_8, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_7_sound group_8_checked q h
  · exact known_7_sound q h

private def group_9 : List Certificate := [
  ⟨787, 2, [2, 3, 131]⟩,
  ⟨809, 3, [2, 2, 2, 101]⟩,
  ⟨821, 2, [2, 2, 5, 41]⟩,
  ⟨853, 2, [2, 2, 3, 71]⟩,
  ⟨941, 2, [2, 2, 5, 47]⟩,
  ⟨953, 3, [2, 2, 2, 7, 17]⟩,
  ⟨977, 3, [2, 2, 2, 2, 61]⟩,
  ⟨997, 7, [2, 2, 3, 83]⟩,
  ⟨1109, 2, [2, 2, 277]⟩,
  ⟨1117, 2, [2, 2, 3, 3, 31]⟩]
private def known_9 := group_9.map Certificate.prime ++ known_8

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_9_checked : checkAll group_9 known_8 = true := by decide +kernel

private theorem known_9_sound : ∀ q ∈ known_9, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_8_sound group_9_checked q h
  · exact known_8_sound q h

private def group_10 : List Certificate := [
  ⟨1123, 2, [2, 3, 11, 17]⟩,
  ⟨1249, 7, [2, 2, 2, 2, 2, 3, 13]⟩,
  ⟨1259, 2, [2, 17, 37]⟩,
  ⟨1277, 2, [2, 2, 11, 29]⟩,
  ⟨1289, 6, [2, 2, 2, 7, 23]⟩,
  ⟨1307, 2, [2, 653]⟩,
  ⟨1511, 11, [2, 5, 151]⟩,
  ⟨1549, 2, [2, 2, 3, 3, 43]⟩,
  ⟨1559, 19, [2, 19, 41]⟩,
  ⟨1627, 3, [2, 3, 271]⟩]
private def known_10 := group_10.map Certificate.prime ++ known_9

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_10_checked : checkAll group_10 known_9 = true := by decide +kernel

private theorem known_10_sound : ∀ q ∈ known_10, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_9_sound group_10_checked q h
  · exact known_9_sound q h

private def group_11 : List Certificate := [
  ⟨1637, 2, [2, 2, 409]⟩,
  ⟨1657, 11, [2, 2, 2, 3, 3, 23]⟩,
  ⟨1667, 2, [2, 7, 7, 17]⟩,
  ⟨1699, 3, [2, 3, 283]⟩,
  ⟨1777, 5, [2, 2, 2, 2, 3, 37]⟩,
  ⟨1801, 11, [2, 2, 2, 3, 3, 5, 5]⟩,
  ⟨1907, 2, [2, 953]⟩,
  ⟨1949, 2, [2, 2, 487]⟩,
  ⟨2011, 3, [2, 3, 5, 67]⟩,
  ⟨2111, 7, [2, 5, 211]⟩]
private def known_11 := group_11.map Certificate.prime ++ known_10

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_11_checked : checkAll group_11 known_10 = true := by decide +kernel

private theorem known_11_sound : ∀ q ∈ known_11, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_10_sound group_11_checked q h
  · exact known_10_sound q h

private def group_12 : List Certificate := [
  ⟨2273, 3, [2, 2, 2, 2, 2, 71]⟩,
  ⟨2287, 19, [2, 3, 3, 127]⟩,
  ⟨2371, 2, [2, 3, 5, 79]⟩,
  ⟨2383, 5, [2, 3, 397]⟩,
  ⟨2689, 19, [2, 2, 2, 2, 2, 2, 2, 3, 7]⟩,
  ⟨2917, 5, [2, 2, 3, 3, 3, 3, 3, 3]⟩,
  ⟨3019, 2, [2, 3, 503]⟩,
  ⟨3119, 7, [2, 1559]⟩,
  ⟨3253, 2, [2, 2, 3, 271]⟩,
  ⟨3359, 11, [2, 23, 73]⟩]
private def known_12 := group_12.map Certificate.prime ++ known_11

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_12_checked : checkAll group_12 known_11 = true := by decide +kernel

private theorem known_12_sound : ∀ q ∈ known_12, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_11_sound group_12_checked q h
  · exact known_11_sound q h

private def group_13 : List Certificate := [
  ⟨3691, 2, [2, 3, 3, 5, 41]⟩,
  ⟨3761, 3, [2, 2, 2, 2, 5, 47]⟩,
  ⟨3833, 3, [2, 2, 2, 479]⟩,
  ⟨3989, 2, [2, 2, 997]⟩,
  ⟨4211, 6, [2, 5, 421]⟩,
  ⟨4243, 2, [2, 3, 7, 101]⟩,
  ⟨4273, 5, [2, 2, 2, 2, 3, 89]⟩,
  ⟨4409, 3, [2, 2, 2, 19, 29]⟩,
  ⟨4591, 11, [2, 3, 3, 3, 5, 17]⟩,
  ⟨4729, 17, [2, 2, 2, 3, 197]⟩]
private def known_13 := group_13.map Certificate.prime ++ known_12

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_13_checked : checkAll group_13 known_12 = true := by decide +kernel

private theorem known_13_sound : ∀ q ∈ known_13, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_12_sound group_13_checked q h
  · exact known_12_sound q h

private def group_14 : List Certificate := [
  ⟨5051, 2, [2, 5, 5, 101]⟩,
  ⟨5119, 3, [2, 3, 853]⟩,
  ⟨5821, 6, [2, 2, 3, 5, 97]⟩,
  ⟨6197, 2, [2, 2, 1549]⟩,
  ⟨6343, 3, [2, 3, 7, 151]⟩,
  ⟨6701, 2, [2, 2, 5, 5, 67]⟩,
  ⟨6719, 11, [2, 3359]⟩,
  ⟨6841, 22, [2, 2, 2, 3, 3, 5, 19]⟩,
  ⟨6883, 2, [2, 3, 31, 37]⟩,
  ⟨6971, 2, [2, 5, 17, 41]⟩]
private def known_14 := group_14.map Certificate.prime ++ known_13

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_14_checked : checkAll group_14 known_13 = true := by decide +kernel

private theorem known_14_sound : ∀ q ∈ known_14, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_13_sound group_14_checked q h
  · exact known_13_sound q h

private def group_15 : List Certificate := [
  ⟨7109, 2, [2, 2, 1777]⟩,
  ⟨7499, 2, [2, 23, 163]⟩,
  ⟨7523, 2, [2, 3761]⟩,
  ⟨7529, 3, [2, 2, 2, 941]⟩,
  ⟨7583, 5, [2, 17, 223]⟩,
  ⟨8161, 7, [2, 2, 2, 2, 2, 3, 5, 17]⟩,
  ⟨8423, 5, [2, 4211]⟩,
  ⟨8819, 2, [2, 4409]⟩,
  ⟨8821, 2, [2, 2, 3, 3, 5, 7, 7]⟩,
  ⟨9059, 2, [2, 7, 647]⟩]
private def known_15 := group_15.map Certificate.prime ++ known_14

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_15_checked : checkAll group_15 known_14 = true := by decide +kernel

private theorem known_15_sound : ∀ q ∈ known_15, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_14_sound group_15_checked q h
  · exact known_14_sound q h

private def group_16 : List Certificate := [
  ⟨9067, 3, [2, 3, 1511]⟩,
  ⟨9461, 3, [2, 2, 5, 11, 43]⟩,
  ⟨10247, 5, [2, 47, 109]⟩,
  ⟨10657, 7, [2, 2, 2, 2, 2, 3, 3, 37]⟩,
  ⟨11093, 2, [2, 2, 47, 59]⟩,
  ⟨13337, 3, [2, 2, 2, 1667]⟩,
  ⟨13537, 7, [2, 2, 2, 2, 2, 3, 3, 47]⟩,
  ⟨13691, 2, [2, 5, 37, 37]⟩,
  ⟨16843, 2, [2, 3, 7, 401]⟩,
  ⟨17317, 2, [2, 2, 3, 3, 13, 37]⟩]
private def known_16 := group_16.map Certificate.prime ++ known_15

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_16_checked : checkAll group_16 known_15 = true := by decide +kernel

private theorem known_16_sound : ∀ q ∈ known_16, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_15_sound group_16_checked q h
  · exact known_15_sound q h

private def group_17 : List Certificate := [
  ⟨20023, 3, [2, 3, 47, 71]⟩,
  ⟨20921, 3, [2, 2, 2, 5, 523]⟩,
  ⟨22303, 6, [2, 3, 3, 3, 7, 59]⟩,
  ⟨23773, 5, [2, 2, 3, 7, 283]⟩,
  ⟨24413, 2, [2, 2, 17, 359]⟩,
  ⟨24841, 14, [2, 2, 2, 3, 3, 3, 5, 23]⟩,
  ⟨25373, 2, [2, 2, 6343]⟩,
  ⟨25601, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5]⟩,
  ⟨25999, 7, [2, 3, 7, 619]⟩,
  ⟨26293, 6, [2, 2, 3, 7, 313]⟩]
private def known_17 := group_17.map Certificate.prime ++ known_16

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_17_checked : checkAll group_17 known_16 = true := by decide +kernel

private theorem known_17_sound : ∀ q ∈ known_17, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_16_sound group_17_checked q h
  · exact known_16_sound q h

private def group_18 : List Certificate := [
  ⟨26317, 6, [2, 2, 3, 3, 17, 43]⟩,
  ⟨27061, 2, [2, 2, 3, 5, 11, 41]⟩,
  ⟨27277, 6, [2, 2, 3, 2273]⟩,
  ⟨27631, 6, [2, 3, 3, 5, 307]⟩,
  ⟨29287, 5, [2, 3, 3, 1627]⟩,
  ⟨29917, 2, [2, 2, 3, 3, 3, 277]⟩,
  ⟨31481, 6, [2, 2, 2, 5, 787]⟩,
  ⟨37811, 6, [2, 5, 19, 199]⟩,
  ⟨40483, 2, [2, 3, 3, 13, 173]⟩,
  ⟨41299, 2, [2, 3, 6883]⟩]
private def known_18 := group_18.map Certificate.prime ++ known_17

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_18_checked : checkAll group_18 known_17 = true := by decide +kernel

private theorem known_18_sound : ∀ q ∈ known_18, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_17_sound group_18_checked q h
  · exact known_17_sound q h

private def group_19 : List Certificate := [
  ⟨44389, 2, [2, 2, 3, 3, 3, 3, 137]⟩,
  ⟨52511, 7, [2, 5, 59, 89]⟩,
  ⟨62081, 6, [2, 2, 2, 2, 2, 2, 2, 5, 97]⟩,
  ⟨66221, 2, [2, 2, 5, 7, 11, 43]⟩,
  ⟨66541, 6, [2, 2, 3, 5, 1109]⟩,
  ⟨75997, 2, [2, 2, 3, 3, 2111]⟩,
  ⟨78167, 5, [2, 11, 11, 17, 19]⟩,
  ⟨84533, 2, [2, 2, 7, 3019]⟩,
  ⟨85121, 6, [2, 2, 2, 2, 2, 2, 2, 5, 7, 19]⟩,
  ⟨87011, 2, [2, 5, 7, 11, 113]⟩]
private def known_19 := group_19.map Certificate.prime ++ known_18

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_19_checked : checkAll group_19 known_18 = true := by decide +kernel

private theorem known_19_sound : ∀ q ∈ known_19, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_18_sound group_19_checked q h
  · exact known_18_sound q h

private def group_20 : List Certificate := [
  ⟨89051, 2, [2, 5, 5, 13, 137]⟩,
  ⟨103997, 2, [2, 2, 25999]⟩,
  ⟨104537, 3, [2, 2, 2, 73, 179]⟩,
  ⟨104711, 43, [2, 5, 37, 283]⟩,
  ⟨104779, 3, [2, 3, 3, 5821]⟩,
  ⟨104987, 2, [2, 7, 7499]⟩,
  ⟨104999, 11, [2, 47, 1117]⟩,
  ⟨105173, 2, [2, 2, 26293]⟩,
  ⟨105269, 2, [2, 2, 26317]⟩,
  ⟨105323, 2, [2, 7, 7523]⟩]
private def known_20 := group_20.map Certificate.prime ++ known_19

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_20_checked : checkAll group_20 known_19 = true := by decide +kernel

private theorem known_20_sound : ∀ q ∈ known_20, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_19_sound group_20_checked q h
  · exact known_19_sound q h

private def group_21 : List Certificate := [
  ⟨105563, 2, [2, 47, 1123]⟩,
  ⟨105829, 2, [2, 2, 3, 8819]⟩,
  ⟨106213, 2, [2, 2, 3, 53, 167]⟩,
  ⟨106417, 7, [2, 2, 2, 2, 3, 3, 739]⟩,
  ⟨118801, 17, [2, 2, 2, 2, 3, 3, 3, 5, 5, 11]⟩,
  ⟨125527, 5, [2, 3, 20921]⟩,
  ⟨137201, 3, [2, 2, 2, 2, 5, 5, 7, 7, 7]⟩,
  ⟨168269, 2, [2, 2, 23, 31, 59]⟩,
  ⟨169067, 2, [2, 84533]⟩,
  ⟨169831, 7, [2, 3, 3, 3, 5, 17, 37]⟩]
private def known_21 := group_21.map Certificate.prime ++ known_20

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_21_checked : checkAll group_21 known_20 = true := by decide +kernel

private theorem known_21_sound : ∀ q ∈ known_21, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_20_sound group_21_checked q h
  · exact known_20_sound q h

private def group_22 : List Certificate := [
  ⟨170243, 2, [2, 85121]⟩,
  ⟨170299, 2, [2, 3, 3, 9461]⟩,
  ⟨272053, 5, [2, 2, 3, 3, 3, 11, 229]⟩,
  ⟨272621, 2, [2, 2, 5, 43, 317]⟩,
  ⟨272771, 2, [2, 5, 27277]⟩,
  ⟨272879, 17, [2, 19, 43, 167]⟩,
  ⟨272989, 7, [2, 2, 3, 3, 7583]⟩,
  ⟨273269, 2, [2, 2, 53, 1289]⟩,
  ⟨273313, 7, [2, 2, 2, 2, 2, 3, 3, 13, 73]⟩,
  ⟨273473, 3, [2, 2, 2, 2, 2, 2, 4273]⟩]
private def known_22 := group_22.map Certificate.prime ++ known_21

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_22_checked : checkAll group_22 known_21 = true := by decide +kernel

private theorem known_22_sound : ∀ q ∈ known_22, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_21_sound group_22_checked q h
  · exact known_21_sound q h

private def group_23 : List Certificate := [
  ⟨273641, 3, [2, 2, 2, 5, 6841]⟩,
  ⟨273821, 2, [2, 2, 5, 13691]⟩,
  ⟨274223, 5, [2, 13, 53, 199]⟩,
  ⟨274283, 2, [2, 29, 4729]⟩,
  ⟨274403, 2, [2, 137201]⟩,
  ⟨375407, 5, [2, 23, 8161]⟩,
  ⟨440497, 20, [2, 2, 2, 2, 3, 3, 7, 19, 23]⟩,
  ⟨440507, 2, [2, 11, 20023]⟩,
  ⟨440651, 6, [2, 5, 5, 7, 1259]⟩,
  ⟨442097, 3, [2, 2, 2, 2, 27631]⟩]
private def known_23 := group_23.map Certificate.prime ++ known_22

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_23_checked : checkAll group_23 known_22 = true := by decide +kernel

private theorem known_23_sound : ∀ q ∈ known_23, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_22_sound group_23_checked q h
  · exact known_22_sound q h

private def group_24 : List Certificate := [
  ⟨487303, 3, [2, 3, 241, 337]⟩,
  ⟨532669, 13, [2, 2, 3, 44389]⟩,
  ⟨710987, 2, [2, 433, 821]⟩,
  ⟨711133, 2, [2, 2, 3, 19, 3119]⟩,
  ⟨711749, 2, [2, 2, 61, 2917]⟩,
  ⟨712409, 3, [2, 2, 2, 89051]⟩,
  ⟨712807, 3, [2, 3, 118801]⟩,
  ⟨712939, 2, [2, 3, 31, 3833]⟩,
  ⟨713191, 3, [2, 3, 5, 23773]⟩,
  ⟨1112941, 2, [2, 2, 3, 3, 3, 3, 3, 5, 229]⟩]
private def known_24 := group_24.map Certificate.prime ++ known_23

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_24_checked : checkAll group_24 known_23 = true := by decide +kernel

private theorem known_24_sound : ∀ q ∈ known_24, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_23_sound group_24_checked q h
  · exact known_23_sound q h

private def group_25 : List Certificate := [
  ⟨1150957, 2, [2, 2, 3, 3, 3, 10657]⟩,
  ⟨1151629, 2, [2, 2, 3, 19, 5051]⟩,
  ⟨1151659, 2, [2, 3, 3, 3, 3, 7109]⟩,
  ⟨1409753, 3, [2, 2, 2, 313, 563]⟩,
  ⟨1528823, 5, [2, 29, 43, 613]⟩,
  ⟨1800709, 10, [2, 2, 3, 7, 13, 17, 97]⟩,
  ⟨1862219, 2, [2, 23, 40483]⟩,
  ⟨2117041, 7, [2, 2, 2, 2, 3, 5, 8821]⟩,
  ⟨2607403, 3, [2, 3, 7, 62081]⟩,
  ⟨2782193, 3, [2, 2, 2, 2, 7, 24841]⟩]
private def known_25 := group_25.map Certificate.prime ++ known_24

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_25_checked : checkAll group_25 known_24 = true := by decide +kernel

private theorem known_25_sound : ∀ q ∈ known_25, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_24_sound group_25_checked q h
  · exact known_24_sound q h

private def group_26 : List Certificate := [
  ⟨3011167, 3, [2, 3, 3, 131, 1277]⟩,
  ⟨3011251, 3, [2, 3, 5, 5, 5, 5, 11, 73]⟩,
  ⟨3011857, 10, [2, 2, 2, 2, 3, 17, 3691]⟩,
  ⟨3012619, 7, [2, 3, 7, 7, 10247]⟩,
  ⟨3012649, 7, [2, 2, 2, 3, 125527]⟩,
  ⟨3012901, 2, [2, 2, 3, 5, 5, 11, 11, 83]⟩,
  ⟨3013159, 13, [2, 3, 29, 17317]⟩,
  ⟨3312761, 6, [2, 2, 2, 5, 11, 7529]⟩,
  ⟨3845033, 3, [2, 2, 2, 239, 2011]⟩,
  ⟨4462867, 2, [2, 3, 3, 37, 6701]⟩]
private def known_26 := group_26.map Certificate.prime ++ known_25

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_26_checked : checkAll group_26 known_25 = true := by decide +kernel

private theorem known_26_sound : ∀ q ∈ known_26, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_25_sound group_26_checked q h
  · exact known_25_sound q h

private def group_27 : List Certificate := [
  ⟨4871617, 5, [2, 2, 2, 2, 2, 2, 3, 25373]⟩,
  ⟨4872583, 3, [2, 3, 3, 3, 11, 13, 631]⟩,
  ⟨4872617, 3, [2, 2, 2, 7, 87011]⟩,
  ⟨4872733, 2, [2, 2, 3, 239, 1699]⟩,
  ⟨4873031, 11, [2, 5, 487303]⟩,
  ⟨4873283, 2, [2, 59, 41299]⟩,
  ⟨4873321, 7, [2, 2, 2, 3, 3, 5, 13537]⟩,
  ⟨4873639, 3, [2, 3, 7, 7, 11, 11, 137]⟩,
  ⟨5159023, 6, [2, 3, 11, 78167]⟩,
  ⟨5291393, 3, [2, 2, 2, 2, 2, 2, 2, 67, 617]⟩]
private def known_27 := group_27.map Certificate.prime ++ known_26

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_27_checked : checkAll group_27 known_26 = true := by decide +kernel

private theorem known_27_sound : ∀ q ∈ known_27, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_26_sound group_27_checked q h
  · exact known_26_sound q h

private def group_28 : List Certificate := [
  ⟨5564387, 2, [2, 2782193]⟩,
  ⟨5564563, 5, [2, 3, 31, 29917]⟩,
  ⟨7882841, 3, [2, 2, 2, 5, 7, 47, 599]⟩,
  ⟨11105377, 5, [2, 2, 2, 2, 2, 3, 29, 3989]⟩,
  ⟨12352979, 2, [2, 11, 23, 24413]⟩,
  ⟨12752423, 5, [2, 757, 8423]⟩,
  ⟨12753751, 3, [2, 3, 5, 5, 5, 5, 19, 179]⟩,
  ⟨12754153, 7, [2, 2, 2, 3, 3, 3, 137, 431]⟩,
  ⟨12754459, 2, [2, 3, 3, 167, 4243]⟩,
  ⟨20634161, 3, [2, 2, 2, 2, 5, 37, 6971]⟩]
private def known_28 := group_28.map Certificate.prime ++ known_27

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_28_checked : checkAll group_28 known_27 = true := by decide +kernel

private theorem known_28_sound : ∀ q ∈ known_28, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_27_sound group_28_checked q h
  · exact known_27_sound q h

private def group_29 : List Certificate := [
  ⟨20634407, 5, [2, 13, 31, 25601]⟩,
  ⟨20636093, 2, [2, 2, 5159023]⟩,
  ⟨24705959, 11, [2, 12352979]⟩,
  ⟨26139989, 2, [2, 2, 7, 479, 1949]⟩,
  ⟨33385753, 5, [2, 2, 2, 3, 3, 101, 4591]⟩,
  ⟨33386323, 2, [2, 3, 5564387]⟩,
  ⟨33387181, 2, [2, 2, 3, 5, 19, 29287]⟩,
  ⟨33387379, 2, [2, 3, 5564563]⟩,
  ⟨33388093, 5, [2, 2, 3, 3, 3, 19, 53, 307]⟩,
  ⟨33388231, 3, [2, 3, 5, 1112941]⟩]
private def known_29 := group_29.map Certificate.prime ++ known_28

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_29_checked : checkAll group_29 known_28 = true := by decide +kernel

private theorem known_29_sound : ∀ q ∈ known_29, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_28_sound group_29_checked q h
  · exact known_28_sound q h

private def group_30 : List Certificate := [
  ⟨54020761, 13, [2, 2, 2, 3, 5, 67, 6719]⟩,
  ⟨54021271, 3, [2, 3, 5, 1800709]⟩,
  ⟨54021397, 2, [2, 2, 3, 11, 13, 31481]⟩,
  ⟨78259273, 5, [2, 2, 2, 3, 7, 7, 13, 5119]⟩,
  ⟨87404687, 5, [2, 31, 1409753]⟩,
  ⟨87405881, 3, [2, 2, 2, 5, 241, 9067]⟩,
  ⟨96932503, 5, [2, 3, 3, 199, 27061]⟩,
  ⟨141424951, 3, [2, 3, 5, 5, 569, 1657]⟩,
  ⟨141425243, 5, [2, 7, 59, 131, 1307]⟩,
  ⟨211476953, 3, [2, 2, 2, 2383, 11093]⟩]
private def known_30 := group_30.map Certificate.prime ++ known_29

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_30_checked : checkAll group_30 known_29 = true := by decide +kernel

private theorem known_30_sound : ∀ q ∈ known_30, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_29_sound group_30_checked q h
  · exact known_29_sound q h

private def group_31 : List Certificate := [
  ⟨228828781, 2, [2, 2, 3, 3, 3, 5, 19, 22303]⟩,
  ⟨228829033, 7, [2, 2, 2, 3, 3, 977, 3253]⟩,
  ⟨370251227, 2, [2, 71, 2607403]⟩,
  ⟨422953631, 7, [2, 5, 11, 3845033]⟩,
  ⟨599075921, 6, [2, 2, 2, 2, 5, 17, 440497]⟩,
  ⟨969325031, 11, [2, 5, 96932503]⟩,
  ⟨1568398549, 2, [2, 2, 3, 19, 131, 52511]⟩,
  ⟨1568399341, 10, [2, 2, 3, 5, 26139989]⟩,
  ⟨2537721787, 2, [2, 3, 422953631]⟩,
  ⟨2537723077, 2, [2, 2, 3, 7, 17, 47, 37811]⟩]
private def known_31 := group_31.map Certificate.prime ++ known_30

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_31_checked : checkAll group_31 known_30 = true := by decide +kernel

private theorem known_31_sound : ∀ q ∈ known_31, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_30_sound group_31_checked q h
  · exact known_30_sound q h

private def group_32 : List Certificate := [
  ⟨2537723437, 6, [2, 2, 3, 211476953]⟩,
  ⟨4106120969, 3, [2, 2, 2, 97, 5291393]⟩,
  ⟨5914756577, 3, [2, 2, 2, 2, 2, 347, 532669]⟩,
  ⟨14132571923, 2, [2, 7, 2689, 375407]⟩,
  ⟨28265143847, 5, [2, 14132571923]⟩,
  ⟨36359004299, 2, [2, 1637, 11105377]⟩,
  ⟨45537551911, 3, [2, 3, 3, 5, 239, 2117041]⟩,
  ⟨135062124193, 5, [2, 2, 2, 2, 2, 3, 3, 3, 3, 277, 313, 601]⟩,
  ⟨505019159237, 2, [2, 2, 269, 307, 1528823]⟩,
  ⟨902016826573, 2, [2, 2, 3, 16843, 4462867]⟩]
private def known_32 := group_32.map Certificate.prime ++ known_31

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_32_checked : checkAll group_32 known_31 = true := by decide +kernel

private theorem known_32_sound : ∀ q ∈ known_32, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_31_sound group_32_checked q h
  · exact known_31_sound q h

private def group_33 : List Certificate := [
  ⟨1800975892129, 26, [2, 2, 2, 2, 2, 3, 7, 809, 3312761]⟩,
  ⟨2139295486729, 19, [2, 2, 2, 3, 17, 67, 78259273]⟩,
  ⟨32417566058323, 2, [2, 3, 3, 1800975892129]⟩,
  ⟨88295088040469, 2, [2, 2, 29, 43, 1249, 2287, 6197]⟩,
  ⟨148789288586761, 29, [2, 2, 2, 3, 5, 1801, 9059, 75997]⟩,
  ⟨10595410564856281, 7, [2, 2, 2, 3, 5, 88295088040469]⟩,
  ⟨16580777964738331, 7, [2, 3, 5, 7, 7, 1907, 5914756577]⟩,
  ⟨24610209897703303, 3, [2, 3, 3, 53, 191, 135062124193]⟩,
  ⟨580696784543859649, 11, [2, 2, 2, 2, 2, 2, 3, 7, 479, 902016826573]⟩,
  ⟨16860207025497409477, 5, [2, 2, 3, 7, 19, 71, 148789288586761]⟩]
private def known_33 := group_33.map Certificate.prime ++ known_32

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_33_checked : checkAll group_33 known_32 = true := by decide +kernel

private theorem known_33_sound : ∀ q ∈ known_33, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_32_sound group_33_checked q h
  · exact known_32_sound q h

private def group_34 : List Certificate := [
  ⟨792070839848372255033, 3, [2, 2, 2, 229, 13337, 32417566058323]⟩,
  ⟨14213134522220588581591, 3, [2, 3, 3, 3, 3, 5, 23, 31, 24610209897703303]⟩,
  ⟨60862431605602331545123, 2, [2, 3, 23, 67, 397, 16580777964738331]⟩,
  ⟨718296273585620791300146377, 3, [2, 2, 2, 7, 7, 7, 24705959, 10595410564856281]⟩,
  ⟨211556752854385743383003075047566523005919716545143554721844130148679940547579, 2, [2, 3, 331, 2371, 28265143847, 36359004299, 60862431605602331545123, 718296273585620791300146377]⟩]
private def known_34 := group_34.map Certificate.prime ++ known_33

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_34_checked : checkAll group_34 known_33 = true := by decide +kernel

private theorem known_34_sound : ∀ q ∈ known_34, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_33_sound group_34_checked q h
  · exact known_33_sound q h

private def eligible (x : ℕ) : Bool :=
  if x ≤ 255 then decide x.Prime
  else if x ≤ 65535 then decide (x.gcd (Nat.factorial 255) = 1)
  else known_34.contains x

private theorem eligible_sound {x : ℕ} (h : eligible x = true) : x.Prime := by
  unfold eligible at h
  split at h
  · exact of_decide_eq_true h
  · rename_i hx
    split at h
    · rename_i ht
      have hg := of_decide_eq_true h
      refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
      intro m hm hsmall hd
      have hs : x.sqrt < 256 := Nat.sqrt_lt.mpr (by omega)
      have hf : m ∣ Nat.factorial 255 := Nat.dvd_factorial (by omega) (by omega)
      have he := Nat.dvd_gcd hd hf
      rw [hg, Nat.dvd_one] at he
      omega
    · exact known_34_sound x (by simpa only [List.contains_eq_mem, decide_eq_true_eq] using h)

-- Evaluate the Lucas recurrence with an accumulator pair.
private def advance : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | i+1, a, b => advance i b (a+b)

private theorem advance_eq (i k : ℕ) : advance i (L k) (L (k+1)) = L (k+i) := by
  induction i generalizing k with
  | zero => simp [advance]
  | succ i ih =>
    change advance i (L (k+1)) (L (k+2)) = _
    rw [ih]
    congr 1
    omega

private def valid (n k : ℕ) : Bool :=
  decide (0 < k ∧ k < n) && eligible (advance k 2 1 + (n-k))

private def block (start data : ℕ) : Prop :=
  ∀ i : Fin 50, 1 < start + i.val + 1 →
    valid (start + i.val + 1) (data / 512 ^ i.val % 512) = true

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_0 : block 0 22780557510118386340998914727965618415711253183738423076834984090827108238730611441483061598062098939437189754338935765796787893568000 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_1 : block 50 11490029900838252269063734360179580054160361731576480603923824636182535693643186694256486223394399558422442468302778782553712535798791 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_2 : block 100 11367989576881633370428993502607366993113928318178936406663708639253834123313436886181469848940835414915283536625237856424507522417665 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_3 : block 150 45438554312690507109550151691600549143527286196380793015467472536263968174785102504916783639498148783813228490728135396471908833693697 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_4 : block 200 11434576761379753220883284456459145803818590186147804514125815540576491255448487273930828502587435874780840689879112967612396475256839 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_5 : block 250 51172565675067918348553724876727285714495433848224561627468685333563802671448784937274339764086103866063683139237419865550701372382721 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_6 : block 300 22724844178452146219885312953689224292382084423484312693372304914415535095660174983537254787494889452649061236190910978549061868334085 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_7 : block 350 11434576506955835975566104157408700806242794272604920864250804775709117838992797873747997870714038132445872457042508802897499862074375 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_8 : block 400 56795409845357225733125321370113412625869666781452683470487189016613659668302967381630778434274531695020676987121191910654548959828993 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_9 : block 450 22724844347848385676158338436402760478124269634560411582890970110977753395675400201187599113275812078857808941553654675947567809564677 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_10 : block 500 51183655887799940465500130443859613897244975332993223508237113718104883225340236703714226308235366510411543597226422853800751446361095 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_11 : block 550 11367989365343723355079601709602478207153049190509288184002813807810065851518895907222172398823830453769798496049409112525715236983301 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_12 : block 600 22780470864191413409238835493243485052340183517946616765130013968736838352993873266989116622805118189648869171124252842684409421500417 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_13 : block 650 11478939434260736252175041724827617199892323810637814235539667482184571161020309172072030395800511893774367651487430922343446216967175 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_14 : block 700 11423486082685902266596046749346299951208862268386275264731227076822485230837760868664878683526384127711145711281456416645867094938113 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_15 : block 750 45494180998428805964451090039484266634826123108139830387887411327311703084440905571482563850978533159724407145948789513908920670496769 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_16 : block 800 23057694681025571745857397606676721443420537023727558159911083588855925535080646395401736781476726860006296776588628834516048517808135 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_17 : block 850 51172565463530008345539115967902559528375897966901239621479959461408049391740074685888777036924779075504312449984617462539338266182661 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_18 : block 900 22791561542966928332369159897744357444593898553780116136701574181402660724557117288180845375497955285853403297763403009170299931070469 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_19 : block 950 45505379984616184161307270346898466723226125909168809295855509311163889901780356092891850113003207778370990900779727205531415551935501 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_20 : block 1000 11367989365343724933630892156750011751374751382899010056395595581279842425243690875439529077194378913010939134586157730270717987262982 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_21 : block 1050 22847123244259271216494887124781701958310005640081969701917070773113947679304339154005379608599148762829518335027199824715644242235393 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_22 : block 1100 11434576676764591107643429371343567286926181657467235525653375162689536105283910713773838374249887247833679465734719973527918186071047 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_23 : block 1150 11556574653971641584288291756856031927543852457119410770787352480179154972980588479014835406771190174390887878658060612244423850591233 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_24 : block 1200 45438554524393682377969744590264075819158058828671372097863216271377476030594000349718208617665582199654194101244144214884964671168001 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_25 : block 1250 11434576506955835971887788549648349465741386428965120801643320034016555630333731182452748413304195071498533485784633245178543281016843 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_26 : block 1300 79564876634721106773562657919928468592165858218623131358100882905912538678905131620876514398759466122436889635132731350717964191269889 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_27 : block 1350 45438554524393682377962529867458753753800946096293626574833286534774321097255439095528244581451251151674309642984879140391833931099143 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_28 : block 1400 11434576506955835972487822427902379349763639070409314530458089144397146306007674408145554148825126550978021817535866154292325389705223 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_29 : block 1450 51116982523336836647909955550822163968686578366625140904439021000247852879972418563611100714841848330195255050251859259595060433650689 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_30 : block 1500 22724844347847739480779674486106742247949913161109953415051276147003976777187348897083193088961562491469693592276116026934988849290759 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_31 : block 1550 11434576506955835975580533603082163120873789460892299544146475064738618464978385021970276797451335205847141427241811272394742989849612 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_32 : block 1600 85387439457872775622233327654975068688247477405441219192329214753543723447260583426847680644234703609009667647500448565402258440983041 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_33 : block 1650 85187547047606831717701067702429770568624263746953100369829458867597382531998541211584933999425461715542849140420083555541842033647109 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_34 : block 1700 22902425007768435850288385931011799206843272659332066393435534449772241399085003016477191865339731668244014222053670133366045166276615 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_35 : block 1750 11423486506588042263200677209262825676656411599108070895321463587801292055015238775322432600945653227721743772348406196790862157186078 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_36 : block 1800 45494267644356101677451942406792009096918441684720882362703905560240791781265026934905091873955143473946539038613629058656793770606593 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_37 : block 1850 11478939689428340205195383148742628412849679268379763813057222107764972174205222802427038217978695006955864035610404206409922189210631 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_38 : block 1900 11367989788419543383318174191854643322098134980145638201653979637650405990253606228263430867276697094402254948071036524662626169396225 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_39 : block 1950 22724844178452146217414270371297388878861848306814310069697771128114073103764652930129019040048203725021901654711703509709552513457665 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_40 : block 2000 22835881104923454038474045622200253043945815285563543030079546623615578263446868641461554623037541210924937878257720336033254012617740 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_41 : block 2050 56795410056898201854988891795957618859668771350282575196772969023363638807947944138005263943712756654786499506207002691781792631096326 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_42 : block 2100 22780601002891763980677213358282915329074805032875164856782788694899431081160552048354591586994014395272046933077924366842350803357702 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_43 : block 2150 22791518389894183434049898022361743775113242654636047915865259892346902477243124060492933411630363532192956357492978160840645617648651 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_44 : block 2200 11478939477477270520874209205130627810819730055148043209087628944570991325024495927891733235148905886194130122679554551148041986114565 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_45 : block 2250 45494180998429128738905213893088144649943423325238357636683256919090516929872147013593979064851717223375228807653061688561845119232001 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_46 : block 2300 11434576506955835971872156650217406831776553027594948338484524114177466490065606240629042575404267387429023077387330049271647660412959 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_47 : block 2350 51116982311797961758702664229659732472069837403651418722996191098197640842667120988596041273792329921348670810572382677956667735284737 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_48 : block 2400 193211039929818619455217617515912159557189769499330791006799847904198753299047973815203413017889144250481147729575464498047102476881927 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_49 : block 2450 22791670020268887619806672523088512588969198016832408756559490213427460818346414486906487625051992948953892580830068653592552284626951 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_50 : block 2500 11367989576881633683175212339496606829151743110176495212593662192051610932632018854971360863988487551695745620776772496213402108298251 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_51 : block 2550 56862126956439836565907637527364144138042910415668539388756323345411174748702515911081178898882953747860076122993122392186302359146497 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_52 : block 2600 45505228354240511633083547621085631673148657649654336263836641672922896501690599603747703003127689550230078291073532440747403908489227 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_53 : block 2650 51116982100259896344310664591050489440878063924000548986785451499886780507869030490627660800509550024251440665718637881295950885163525 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_54 : block 2700 22724844347847740113688816709255346669677480194520761382126926911800789077687977661952222116085102484482628070340112634354109289598981 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_55 : block 2750 11490029900838252270311871980770919672201327684887120596810835117037543188811593617214912426593812920337572961895390023689236176438283 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_56 : block 2800 11423487312497900519970880566568882467863164597599694210456965126313275018777139400059489935413788484068758632473130202364150899016705 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_57 : block 2850 22847014936849344628952295983908274824144437903700436158692488206503154454522930854772325028064740370469206678397049011242353954659841 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_58 : block 2900 22791561715337112379286931941114404936606792758622879050790422408242180504366595363051248891569777277366312929551396578057508098409483 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_59 : block 2950 11367989365343723357556668335675666672734081096770693779902750436626245892144112874288972095738968082129406587523273957341228582568965 := by
  unfold block
  decide +kernel

private def packed : ℕ → ℕ
  | 0 => 22780557510118386340998914727965618415711253183738423076834984090827108238730611441483061598062098939437189754338935765796787893568000
  | 1 => 11490029900838252269063734360179580054160361731576480603923824636182535693643186694256486223394399558422442468302778782553712535798791
  | 2 => 11367989576881633370428993502607366993113928318178936406663708639253834123313436886181469848940835414915283536625237856424507522417665
  | 3 => 45438554312690507109550151691600549143527286196380793015467472536263968174785102504916783639498148783813228490728135396471908833693697
  | 4 => 11434576761379753220883284456459145803818590186147804514125815540576491255448487273930828502587435874780840689879112967612396475256839
  | 5 => 51172565675067918348553724876727285714495433848224561627468685333563802671448784937274339764086103866063683139237419865550701372382721
  | 6 => 22724844178452146219885312953689224292382084423484312693372304914415535095660174983537254787494889452649061236190910978549061868334085
  | 7 => 11434576506955835975566104157408700806242794272604920864250804775709117838992797873747997870714038132445872457042508802897499862074375
  | 8 => 56795409845357225733125321370113412625869666781452683470487189016613659668302967381630778434274531695020676987121191910654548959828993
  | 9 => 22724844347848385676158338436402760478124269634560411582890970110977753395675400201187599113275812078857808941553654675947567809564677
  | 10 => 51183655887799940465500130443859613897244975332993223508237113718104883225340236703714226308235366510411543597226422853800751446361095
  | 11 => 11367989365343723355079601709602478207153049190509288184002813807810065851518895907222172398823830453769798496049409112525715236983301
  | 12 => 22780470864191413409238835493243485052340183517946616765130013968736838352993873266989116622805118189648869171124252842684409421500417
  | 13 => 11478939434260736252175041724827617199892323810637814235539667482184571161020309172072030395800511893774367651487430922343446216967175
  | 14 => 11423486082685902266596046749346299951208862268386275264731227076822485230837760868664878683526384127711145711281456416645867094938113
  | 15 => 45494180998428805964451090039484266634826123108139830387887411327311703084440905571482563850978533159724407145948789513908920670496769
  | 16 => 23057694681025571745857397606676721443420537023727558159911083588855925535080646395401736781476726860006296776588628834516048517808135
  | 17 => 51172565463530008345539115967902559528375897966901239621479959461408049391740074685888777036924779075504312449984617462539338266182661
  | 18 => 22791561542966928332369159897744357444593898553780116136701574181402660724557117288180845375497955285853403297763403009170299931070469
  | 19 => 45505379984616184161307270346898466723226125909168809295855509311163889901780356092891850113003207778370990900779727205531415551935501
  | 20 => 11367989365343724933630892156750011751374751382899010056395595581279842425243690875439529077194378913010939134586157730270717987262982
  | 21 => 22847123244259271216494887124781701958310005640081969701917070773113947679304339154005379608599148762829518335027199824715644242235393
  | 22 => 11434576676764591107643429371343567286926181657467235525653375162689536105283910713773838374249887247833679465734719973527918186071047
  | 23 => 11556574653971641584288291756856031927543852457119410770787352480179154972980588479014835406771190174390887878658060612244423850591233
  | 24 => 45438554524393682377969744590264075819158058828671372097863216271377476030594000349718208617665582199654194101244144214884964671168001
  | 25 => 11434576506955835971887788549648349465741386428965120801643320034016555630333731182452748413304195071498533485784633245178543281016843
  | 26 => 79564876634721106773562657919928468592165858218623131358100882905912538678905131620876514398759466122436889635132731350717964191269889
  | 27 => 45438554524393682377962529867458753753800946096293626574833286534774321097255439095528244581451251151674309642984879140391833931099143
  | 28 => 11434576506955835972487822427902379349763639070409314530458089144397146306007674408145554148825126550978021817535866154292325389705223
  | 29 => 51116982523336836647909955550822163968686578366625140904439021000247852879972418563611100714841848330195255050251859259595060433650689
  | 30 => 22724844347847739480779674486106742247949913161109953415051276147003976777187348897083193088961562491469693592276116026934988849290759
  | 31 => 11434576506955835975580533603082163120873789460892299544146475064738618464978385021970276797451335205847141427241811272394742989849612
  | 32 => 85387439457872775622233327654975068688247477405441219192329214753543723447260583426847680644234703609009667647500448565402258440983041
  | 33 => 85187547047606831717701067702429770568624263746953100369829458867597382531998541211584933999425461715542849140420083555541842033647109
  | 34 => 22902425007768435850288385931011799206843272659332066393435534449772241399085003016477191865339731668244014222053670133366045166276615
  | 35 => 11423486506588042263200677209262825676656411599108070895321463587801292055015238775322432600945653227721743772348406196790862157186078
  | 36 => 45494267644356101677451942406792009096918441684720882362703905560240791781265026934905091873955143473946539038613629058656793770606593
  | 37 => 11478939689428340205195383148742628412849679268379763813057222107764972174205222802427038217978695006955864035610404206409922189210631
  | 38 => 11367989788419543383318174191854643322098134980145638201653979637650405990253606228263430867276697094402254948071036524662626169396225
  | 39 => 22724844178452146217414270371297388878861848306814310069697771128114073103764652930129019040048203725021901654711703509709552513457665
  | 40 => 22835881104923454038474045622200253043945815285563543030079546623615578263446868641461554623037541210924937878257720336033254012617740
  | 41 => 56795410056898201854988891795957618859668771350282575196772969023363638807947944138005263943712756654786499506207002691781792631096326
  | 42 => 22780601002891763980677213358282915329074805032875164856782788694899431081160552048354591586994014395272046933077924366842350803357702
  | 43 => 22791518389894183434049898022361743775113242654636047915865259892346902477243124060492933411630363532192956357492978160840645617648651
  | 44 => 11478939477477270520874209205130627810819730055148043209087628944570991325024495927891733235148905886194130122679554551148041986114565
  | 45 => 45494180998429128738905213893088144649943423325238357636683256919090516929872147013593979064851717223375228807653061688561845119232001
  | 46 => 11434576506955835971872156650217406831776553027594948338484524114177466490065606240629042575404267387429023077387330049271647660412959
  | 47 => 51116982311797961758702664229659732472069837403651418722996191098197640842667120988596041273792329921348670810572382677956667735284737
  | 48 => 193211039929818619455217617515912159557189769499330791006799847904198753299047973815203413017889144250481147729575464498047102476881927
  | 49 => 22791670020268887619806672523088512588969198016832408756559490213427460818346414486906487625051992948953892580830068653592552284626951
  | 50 => 11367989576881633683175212339496606829151743110176495212593662192051610932632018854971360863988487551695745620776772496213402108298251
  | 51 => 56862126956439836565907637527364144138042910415668539388756323345411174748702515911081178898882953747860076122993122392186302359146497
  | 52 => 45505228354240511633083547621085631673148657649654336263836641672922896501690599603747703003127689550230078291073532440747403908489227
  | 53 => 51116982100259896344310664591050489440878063924000548986785451499886780507869030490627660800509550024251440665718637881295950885163525
  | 54 => 22724844347847740113688816709255346669677480194520761382126926911800789077687977661952222116085102484482628070340112634354109289598981
  | 55 => 11490029900838252270311871980770919672201327684887120596810835117037543188811593617214912426593812920337572961895390023689236176438283
  | 56 => 11423487312497900519970880566568882467863164597599694210456965126313275018777139400059489935413788484068758632473130202364150899016705
  | 57 => 22847014936849344628952295983908274824144437903700436158692488206503154454522930854772325028064740370469206678397049011242353954659841
  | 58 => 22791561715337112379286931941114404936606792758622879050790422408242180504366595363051248891569777277366312929551396578057508098409483
  | 59 => 11367989365343723357556668335675666672734081096770693779902750436626245892144112874288972095738968082129406587523273957341228582568965
  | _ => 0

private theorem blocks (j : Fin 60) : block (50 * j.val) (packed j.val) := by
  fin_cases j
  · exact block_0
  · exact block_1
  · exact block_2
  · exact block_3
  · exact block_4
  · exact block_5
  · exact block_6
  · exact block_7
  · exact block_8
  · exact block_9
  · exact block_10
  · exact block_11
  · exact block_12
  · exact block_13
  · exact block_14
  · exact block_15
  · exact block_16
  · exact block_17
  · exact block_18
  · exact block_19
  · exact block_20
  · exact block_21
  · exact block_22
  · exact block_23
  · exact block_24
  · exact block_25
  · exact block_26
  · exact block_27
  · exact block_28
  · exact block_29
  · exact block_30
  · exact block_31
  · exact block_32
  · exact block_33
  · exact block_34
  · exact block_35
  · exact block_36
  · exact block_37
  · exact block_38
  · exact block_39
  · exact block_40
  · exact block_41
  · exact block_42
  · exact block_43
  · exact block_44
  · exact block_45
  · exact block_46
  · exact block_47
  · exact block_48
  · exact block_49
  · exact block_50
  · exact block_51
  · exact block_52
  · exact block_53
  · exact block_54
  · exact block_55
  · exact block_56
  · exact block_57
  · exact block_58
  · exact block_59

private theorem represented (n k : ℕ) (h : valid n k = true) : 0 < a n := by
  obtain ⟨⟨hk, hkn⟩, hp⟩ := (show (0 < k ∧ k < n) ∧ eligible (advance k 2 1 + (n-k)) = true by
    simpa only [valid, Bool.and_eq_true, decide_eq_true_eq] using h)
  have hl : advance k 2 1 = L k := by simpa only [Nat.zero_add, L] using advance_eq k 0
  rw [hl] at hp
  unfold a
  apply (Set.ncard_pos ((Set.finite_Iio n).subset (fun x hx => hx.2.1))).2
  exact ⟨k, hk, hkn, eligible_sound hp⟩

theorem OMA.solution : OMA.R_oeis_a241844_R1.H1 := by
  intro n hn ht
  let j : Fin 60 := ⟨(n - 1) / 50, by omega⟩
  let i : Fin 50 := ⟨(n - 1) % 50, Nat.mod_lt _ (by decide)⟩
  have e : 50 * j.val + i.val + 1 = n := by dsimp [i, j]; omega
  have h := blocks j i
  rw [e] at h
  exact represented n _ (h hn)
