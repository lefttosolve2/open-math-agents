import OMAReductions.R_oeis_a361301_R1

/- Each input has one nine-bit witness r. A mask identifies the 26 certified
   primitive practical numbers, and a bounded primality test checks the complementary summand.

   The small-divisor gap argument is adapted from the merged proof
   proofs/oeis-a373646.R1.H1.lean, Apache-2.0. -/

namespace PrimitivePracticalPrefix

open OMA.S_oeis_a361301

-- Divisors are listed in descending order. Inserting d into a representable
-- subset of the tail gives the second interval starting at d.
private def complete : List ℕ → Bool
  | [] => true
  | d :: ds => decide (d ∉ ds ∧ d ≤ ds.sum + 1) && complete ds

private theorem represents (ds : List ℕ) (hc : complete ds = true) (k : ℕ) (hk : k ≤ ds.sum) :
    ∃ s ⊆ ds.toFinset, ∑ d ∈ s, d = k := by
  induction ds generalizing k with
  | nil =>
    have : k = 0 := by simpa using hk
    subst k
    exact ⟨∅, by simp, by simp⟩
  | cons d ds ih =>
    obtain ⟨⟨hf, hd⟩, ht⟩ : (d ∉ ds ∧ d ≤ ds.sum + 1) ∧ complete ds = true := by
      simpa only [complete, Bool.and_eq_true, decide_eq_true_eq] using hc
    rw [List.sum_cons] at hk
    rw [List.toFinset_cons]
    by_cases h : k ≤ ds.sum
    · obtain ⟨s, hs, he⟩ := ih ht k h
      exact ⟨s, hs.trans (Finset.subset_insert _ _), he⟩
    · obtain ⟨s, hs, he⟩ := ih ht (k - d) (by omega)
      have fresh : d ∉ s := fun hm ↦ hf (List.mem_toFinset.mp (hs hm))
      refine ⟨insert d s, Finset.insert_subset_insert _ hs, ?_⟩
      rw [Finset.sum_insert fresh, he]
      omega

private theorem practicalOfDivisors (n : ℕ) (ds : List ℕ) (hn : 0 < n)
    (hc : complete ds = true) (hdiv : ∀ d ∈ ds, d ∣ n) (hsize : n ≤ ds.sum) : IsPractical n := by
  refine ⟨hn, fun k _ hk ↦ ?_⟩
  obtain ⟨s, hs, hsum⟩ := represents ds hc k (hk.trans hsize)
  exact ⟨s, fun d hd ↦ Nat.mem_divisors.mpr ⟨hdiv d (List.mem_toFinset.mp (hs hd)), hn.ne'⟩, hsum⟩

private def smallDivisors (n k : ℕ) : Finset ℕ :=
  (Finset.range (k + 1)).filter (fun d ↦ d ∣ n)

private theorem gap (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hlt : (∑ d ∈ smallDivisors n k, d) < k) : ¬ IsPractical n := by
  rintro ⟨_, h⟩
  obtain ⟨s, hs, he⟩ := h k hk hkn
  have sub : s ⊆ smallDivisors n k := by
    intro d hd
    have hdk : d ≤ k := he ▸ Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (Nat.mem_divisors.mp (hs hd)).1⟩
  have hle := Finset.sum_le_sum_of_subset (f := id) sub
  exact (not_lt_of_ge (he ▸ hle)) hlt

private theorem primitiveOfGap (n k : ℕ) (hn : n < 23 ^ 2) (h : IsPractical n)
    (test : ∀ p : Fin 23, p.val.Prime → p.val ^ 2 ∣ n →
      1 ≤ k ∧ k ≤ n / p.val ∧ (∑ d ∈ smallDivisors (n / p.val) k, d) < k) :
    IsPrimitivePractical n := by
  refine ⟨h, fun p hp hd ↦ ?_⟩
  have hsq := Nat.le_of_dvd h.1 hd
  have hp23 : p < 23 := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh 2
    omega
  obtain ⟨hk, hkn, hl⟩ := test ⟨p, hp23⟩ hp hd
  exact gap _ k hk hkn hl


private theorem primitive2 : IsPrimitivePractical 2 := by
  apply primitiveOfGap 2 1 (by decide)
  · apply practicalOfDivisors 2 [2, 1] <;> decide
  · decide

private theorem primitive6 : IsPrimitivePractical 6 := by
  apply primitiveOfGap 6 1 (by decide)
  · apply practicalOfDivisors 6 [3, 2, 1] <;> decide
  · decide

private theorem primitive364 : IsPrimitivePractical 364 := by
  apply primitiveOfGap 364 4 (by decide)
  · apply practicalOfDivisors 364 [182, 91, 52, 28, 26, 14, 13, 7, 4, 2, 1] <;> decide
  · decide

private theorem primitive260 : IsPrimitivePractical 260 := by
  apply primitiveOfGap 260 4 (by decide)
  · apply practicalOfDivisors 260 [130, 65, 52, 26, 20, 13, 10, 5, 4, 2, 1] <;> decide
  · decide

private theorem primitive88 : IsPrimitivePractical 88 := by
  apply primitiveOfGap 88 8 (by decide)
  · apply practicalOfDivisors 88 [44, 22, 11, 8, 4, 2, 1] <;> decide
  · decide

private theorem primitive390 : IsPrimitivePractical 390 := by
  apply primitiveOfGap 390 1 (by decide)
  · apply practicalOfDivisors 390 [130, 78, 65, 39, 30, 26, 15, 13, 10, 6, 5, 3, 2, 1] <;> decide
  · decide

private theorem primitive42 : IsPrimitivePractical 42 := by
  apply primitiveOfGap 42 1 (by decide)
  · apply practicalOfDivisors 42 [21, 14, 7, 6, 3, 2, 1] <;> decide
  · decide

private theorem primitive476 : IsPrimitivePractical 476 := by
  apply primitiveOfGap 476 4 (by decide)
  · apply practicalOfDivisors 476 [238, 119, 68, 34, 28, 17, 14, 7, 4, 2, 1] <;> decide
  · decide

private theorem primitive460 : IsPrimitivePractical 460 := by
  apply primitiveOfGap 460 4 (by decide)
  · apply practicalOfDivisors 460 [230, 115, 92, 46, 23, 20, 10, 5, 4, 2, 1] <;> decide
  · decide

private theorem primitive228 : IsPrimitivePractical 228 := by
  apply primitiveOfGap 228 13 (by decide)
  · apply practicalOfDivisors 228 [114, 76, 57, 38, 19, 12, 6, 4, 3, 2, 1] <;> decide
  · decide

private theorem primitive304 : IsPrimitivePractical 304 := by
  apply primitiveOfGap 304 16 (by decide)
  · apply practicalOfDivisors 304 [152, 76, 38, 19, 16, 8, 4, 2, 1] <;> decide
  · decide

private theorem primitive20 : IsPrimitivePractical 20 := by
  apply primitiveOfGap 20 4 (by decide)
  · apply practicalOfDivisors 20 [10, 5, 4, 2, 1] <;> decide
  · decide

private theorem primitive276 : IsPrimitivePractical 276 := by
  apply primitiveOfGap 276 13 (by decide)
  · apply practicalOfDivisors 276 [138, 92, 69, 46, 23, 12, 6, 4, 3, 2, 1] <;> decide
  · decide

private theorem primitive496 : IsPrimitivePractical 496 := by
  apply primitiveOfGap 496 16 (by decide)
  · apply practicalOfDivisors 496 [248, 124, 62, 31, 16, 8, 4, 2, 1] <;> decide
  · decide

private theorem primitive272 : IsPrimitivePractical 272 := by
  apply primitiveOfGap 272 16 (by decide)
  · apply practicalOfDivisors 272 [136, 68, 34, 17, 16, 8, 4, 2, 1] <;> decide
  · decide

private theorem primitive30 : IsPrimitivePractical 30 := by
  apply primitiveOfGap 30 1 (by decide)
  · apply practicalOfDivisors 30 [15, 10, 6, 5, 3, 2, 1] <;> decide
  · decide

private theorem primitive308 : IsPrimitivePractical 308 := by
  apply primitiveOfGap 308 4 (by decide)
  · apply practicalOfDivisors 308 [154, 77, 44, 28, 22, 14, 11, 7, 4, 2, 1] <;> decide
  · decide

private theorem primitive104 : IsPrimitivePractical 104 := by
  apply primitiveOfGap 104 8 (by decide)
  · apply practicalOfDivisors 104 [52, 26, 13, 8, 4, 2, 1] <;> decide
  · decide

private theorem primitive220 : IsPrimitivePractical 220 := by
  apply primitiveOfGap 220 4 (by decide)
  · apply practicalOfDivisors 220 [110, 55, 44, 22, 20, 11, 10, 5, 4, 2, 1] <;> decide
  · decide

private theorem primitive306 : IsPrimitivePractical 306 := by
  apply primitiveOfGap 306 13 (by decide)
  · apply practicalOfDivisors 306 [153, 102, 51, 34, 18, 17, 9, 6, 3, 2, 1] <;> decide
  · decide

private theorem primitive380 : IsPrimitivePractical 380 := by
  apply primitiveOfGap 380 4 (by decide)
  · apply practicalOfDivisors 380 [190, 95, 76, 38, 20, 19, 10, 5, 4, 2, 1] <;> decide
  · decide

private theorem primitive28 : IsPrimitivePractical 28 := by
  apply primitiveOfGap 28 4 (by decide)
  · apply practicalOfDivisors 28 [14, 7, 4, 2, 1] <;> decide
  · decide

private theorem primitive78 : IsPrimitivePractical 78 := by
  apply primitiveOfGap 78 1 (by decide)
  · apply practicalOfDivisors 78 [39, 26, 13, 6, 3, 2, 1] <;> decide
  · decide

private theorem primitive204 : IsPrimitivePractical 204 := by
  apply primitiveOfGap 204 13 (by decide)
  · apply practicalOfDivisors 204 [102, 68, 51, 34, 17, 12, 6, 4, 3, 2, 1] <;> decide
  · decide

private theorem primitive368 : IsPrimitivePractical 368 := by
  apply primitiveOfGap 368 16 (by decide)
  · apply practicalOfDivisors 368 [184, 92, 46, 23, 16, 8, 4, 2, 1] <;> decide
  · decide

private theorem primitive1 : IsPrimitivePractical 1 := by
  apply primitiveOfGap 1 1 (by decide)
  · apply practicalOfDivisors 1 [1] <;> decide
  · decide

private def candidates : List ℕ := [2, 6, 364, 260, 88, 390, 42, 476, 460, 228, 304, 20, 276, 496, 272, 30, 308, 104, 220, 306, 380, 28, 78, 204, 368, 1]

private theorem ofMem (r : ℕ) (hr : r ∈ candidates) : IsPrimitivePractical r := by
  simp only [candidates, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact primitive2
  · exact primitive6
  · exact primitive364
  · exact primitive260
  · exact primitive88
  · exact primitive390
  · exact primitive42
  · exact primitive476
  · exact primitive460
  · exact primitive228
  · exact primitive304
  · exact primitive20
  · exact primitive276
  · exact primitive496
  · exact primitive272
  · exact primitive30
  · exact primitive308
  · exact primitive104
  · exact primitive220
  · exact primitive306
  · exact primitive380
  · exact primitive28
  · exact primitive78
  · exact primitive204
  · exact primitive368
  · exact primitive1

-- A single bit test recognizes a certified candidate below 512.
private def mask : ℕ := 0x10000100010000000000000000040100110000000000000150000001100100000001010001000000000000000000000000100010040000000040050100046

private theorem maskSound : ∀ i : Fin 512, mask.testBit i.val = true → i.val ∈ candidates := by
  decide +kernel

-- The least common multiple of the integers from 1 to 142.
private def factorBound : ℕ :=
  33312720618553145840562713089120360606823375590405920630576000

private theorem dividesBound : ∀ d : Fin 143, 0 < d.val → d.val ∣ factorBound := by decide +kernel

private def smallPrimeTest (p : ℕ) : Bool :=
  if p ≤ 142 then decide p.Prime
  else decide (p ≤ 20001 ∧ Nat.gcd p factorBound = 1)

private theorem primeOfTest {p : ℕ} (h : smallPrimeTest p = true) : p.Prime := by
  unfold smallPrimeTest at h
  split at h
  · exact of_decide_eq_true h
  · rename_i hb
    obtain ⟨hm, hg⟩ := of_decide_eq_true h
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, fun d hd hds hdp ↦ ?_⟩
    have hs : Nat.sqrt p ≤ 142 :=
      (Nat.sqrt_le_sqrt hm).trans (by norm_num : Nat.sqrt 20001 ≤ 142)
    have hdb := dividesBound ⟨d, by omega⟩ (show 0 < d by omega)
    have hdg := Nat.dvd_gcd hdp hdb
    rw [hg, Nat.dvd_one] at hdg
    omega


private def Covered (a b : ℕ) : Prop :=
  ∀ n, a ≤ n → n < b →
    ∃ r p : ℕ, IsPrimitivePractical r ∧ p.Prime ∧ 2 * n + 1 = r + p

private theorem combine {a b c : ℕ} (hl : Covered a b) (hr : Covered b c) : Covered a c := by
  intro n ha hc
  by_cases hb : n < b
  · exact hl n ha hb
  · exact hr n (by omega) hc

-- One nine-bit field per input gives its primitive practical summand.
private def field (packed i : ℕ) := (packed >>> (9 * i)) % 512


private def validRow (a packed i : ℕ) : Bool :=
  let r := field packed i
  let m := 2 * (a + i) + 1
  mask.testBit r && decide (r ≤ m) && smallPrimeTest (m - r)

private def validRows (a packed : ℕ) : ℕ → Bool
  | 0 => true
  | i + 1 => validRow a packed i && validRows a packed i

private theorem rowOfValid {a packed len i : ℕ}
    (h : validRows a packed len = true) (hi : i < len) : validRow a packed i = true := by
  induction len with
  | zero => omega
  | succ len ih =>
    obtain ⟨hl, hr⟩ : validRow a packed len = true ∧ validRows a packed len = true := by
      simpa only [validRows, Bool.and_eq_true] using h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact ih hr hi
    · exact hl

private theorem block (a packed len : ℕ) (h : validRows a packed len = true) :
    Covered a (a + len) := by
  intro n ha hb
  have hh := rowOfValid (i := n - a) h (by omega)
  have he : a + (n - a) = n := by omega
  simp only [validRow, he, Bool.and_eq_true, decide_eq_true_eq] at hh
  have hbnd : field packed (n - a) < 512 := Nat.mod_lt _ (by decide)
  have hm : field packed (n - a) ∈ candidates := maskSound ⟨_, hbnd⟩ hh.1.1
  exact ⟨_, _, ofMem _ hm, primeOfTest hh.2, by omega⟩

-- Each word encodes twenty consecutive witnesses, least significant first.
private def validGroup (a : ℕ) : List ℕ → Bool
  | [] => true
  | w :: ws => validRows a w 20 && validGroup (a + 20) ws

private theorem group (a : ℕ) (ws : List ℕ) (h : validGroup a ws = true) :
    Covered a (a + 20 * ws.length) := by
  induction ws generalizing a with
  | nil =>
    intro n ha hb
    simp at hb
    omega
  | cons w ws ih =>
    obtain ⟨hw, hws⟩ : validRows a w 20 = true ∧ validGroup (a + 20) ws = true := by
      simpa only [validGroup, Bool.and_eq_true] using h
    have ht := combine (block a w 20 hw) (ih (a + 20) hws)
    simpa only [List.length_cons, Nat.mul_succ, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using ht

private theorem block0 : Covered 1 201 :=
  group 1
    [0xf0080c06010080c14010180402030080406010080401,
     0x10180c02010a804060300804060a0080c14010180402,
     0x15018b00203008040601008b0020f018b00203050042a,
     0x2c0080c0601008b05803018040203160045801050b014,
     0x10080c0201160b0060300804062c0080c58011600406,
     0x1018b002030080458010a85458031600414151a00c06,
     0x2c0080c06010080d0401018b0020316004580a0180c02,
     0x820080c02011600504154120806820085504030180402,
     0x101a08020300805302c019c802030a805042c4105406,
     0xb600a0806b60080d6c015b00406b60080d6c015b00d04]
    (by decide +kernel)

private theorem block1 : Covered 201 401 :=
  group 201
    [0x10180c02015b02806030080458b601b0c028201ad802,
     0x161ad82a035b004060100ad8028201ad802035b0056c,
     0xb61620806b60080c58015b00504035b0056c014100d04,
     0xb600ad96c031600406b600a0986b6770556c030180402,
     0x101ad802035b0056cee01b0c02030180402034100406,
     0xb64100d6c01618b16c030180402c30080c58010180c02,
     0xb600ad802c35b20806030080406b60080c58010180402,
     0x1162d806b600a08062c00ad904035b00504031600406,
     0xb60080d14014100d6c015b00406b60080d6c014100d6c,
     0x8200ad96c036180586b65b20806e600ad8028201ad802]
    (by decide +kernel)

private theorem block2 : Covered 401 601 :=
  group 401
    [0x116208060300804060100ad9cc030180402c35b1c806,
     0xc300a0858b60a80d6c0101804022c00a096c2c4100d6c,
     0x14100c58015b00504b641208582c0a80d04010180402,
     0x8201ad802035b004062c00ad8028201ad802155b00c2a,
     0xe60080d6c016180d040101ad80203160056c0161ad96c,
     0x10180c020161a0806030080406b60085402c35b2d806,
     0x82163b806b60080c06010085458030180402c35b00d86,
     0xb600a0806820080d6c01018b00203008056c01410b16c,
     0xb60180c02015b0b104154120858b601ad802031600406,
     0x8201a0802035b00406b6008b104035b00504034100586]
    (by decide +kernel)

private theorem block3 : Covered 601 801 :=
  group 601
    [0xb60080c06010080d6c0101ad802b600a0858ee018b002,
     0x100b0d6c825b209860377004588201b0c02c35b2d806,
     0x1162d9dc035b004060100ad802030180402037700406,
     0xb6772096c82410556c1561ad82a2c5b00d6c010180c02,
     0x161ad96c0a1620806b600b0c06b60080c5801018b002,
     0x101b980203008056c014130c14ee01ad8022c1600d6c,
     0xb67300c2a010a8b16c03450040603008056c014100ddc,
     0x2c4100d6c011620986030500406820080c02010180402,
     0x101ad802c30080c5801410b104035b0042a035b0042a,
     0xb600a296cb66180d6c016180504031600458014100d04]
    (by decide +kernel)

private theorem block4 : Covered 801 1001 :=
  group 801
    [0xb6008b1340316004060300804060a0080c020101bb802,
     0xc361bb80603008056c0101ad802ee5b2d82ac35b22006,
     0x724130c0682008b1040301804022c00a096c82412d96c,
     0x1018b002031600406b600a0806b600a616c030180402,
     0x1561ad80603008056c01018b002ee0aad9048a7700d6c,
     0x2c4100d6c014100d04015b0b104035b0056c8201a6402,
     0x10080c020116004062c00a09ccb63900d6c015b2d904,
     0xc301ad802031600406ee00b0c588201b98022c5b00c06,
     0xb64100c0601008b16c8a5b3980603008056c82411c96c,
     0x100b0c02035b00586035b00406b600ad96c82162d9dc]
    (by decide +kernel)

private theorem block5 : Covered 1001 1201 :=
  group 1001
    [0x1162080603008056cee01ad802030a80586034100406,
     0x2c733b806b60080c58015b2d806b600b0ce4824100d04,
     0x820180c02015b02904037700458b60180c02010180402,
     0x82018b002b65b00c060100ad80203018040215410556c,
     0x2c163b96c82412296c030a805862c5b208582c01ad802,
     0x100ad96c825b0b006b600b0c062c0080d6c01730042a,
     0x1501ad802030080458b64130d04030a80586034100406,
     0xc37c00c0601008b1dc8a018b002b60080c58010185402,
     0xb60080c58015b00406030080406b600b985882160b104,
     0x101a0802b60080c060100ad802035b005042c5b3b806]
    (by decide +kernel)

private theorem block6 : Covered 1201 1401 :=
  group 1201
    [0x150082858b60a80d6c0101a0802034c005ccee6180d6c,
     0x8200ad802031600504035b00458e67700d6c0101ad802,
     0xc361ad82ae64100d6c01412d904825b2d97cc31622006,
     0x2c0080c06010080d04015b005dc0316005868201ad802,
     0xb60180c0201163b9dc037c004e4b6770556c825b0b006,
     0x8201ad802b65b30c06f800854028201bb8022c5b3b96c,
     0x2c0080d6c014100c58010180402b67700d6c01452d904,
     0x10180c02015b00504035b00406b60080c02016180406,
     0xc301ad802b60085406b600ad814030180402c34100d86,
     0xb60080c060100b0d6cee01ad8022c5b00c5801618b16c]
    (by decide +kernel)

private theorem block7 : Covered 1401 1601 :=
  group 1401
    [0xb600ad802155b0b186035b00458827730d6c030180402,
     0x1162082af873208062c0085402031600504037700406,
     0xb600a0806b60080d6c0101b9802e65b00c58017700dcc,
     0x9800ad802820aa0904035b00458827700d0401730b006,
     0x161ad82a984120930b661ad904030180402034100406,
     0xb600a096cee3900d6c015b005dc03160056c820180c02,
     0x1412d96c035b004061500a0858b601ad80282018b002,
     0x161ad806b600b0c58b64130c588201ad80203160056c,
     0xb6772096cb60a8b1047201ad8022c773b96c2c0180c02,
     0xb64100ddc0161804067200b0d86820180c02015b00504]
    (by decide +kernel)

private theorem block8 : Covered 1601 1801 :=
  group 1601
    [0xc33939806c300a0806b600ad8028201a0802035b00514,
     0xb64100c5801410b16c03018040203008056ce6618556c,
     0x101ad802037300406030080586820ab0d6c7261be104,
     0x1163982a03050045801410b104030180402035b00530,
     0xb67300c0601008b16c155b2080603008042a820180c02,
     0x82019c802155b20904b64103c062c0080c5801162d82a,
     0x82162080603008040601008b002c301ad8022c5b3b96c,
     0x2c0080df0014130d30030a8058603160042a82772d96c,
     0x1008b16c035b004060300804062c0080c02015b3b806,
     0x1501bb802b64100c060100ad904030a80586155b00c06]
    (by decide +kernel)

private theorem block9 : Covered 1801 2001 :=
  group 1801
    [0xc30080d6c014100c580101ad802b60080d8601410b104,
     0x2c0080c02015b0b104035b00458ee0a83d04031600406,
     0x11620806c300a08062c008b002035b00586c35b05406,
     0x2c411c96cb64130c58030a80406b60080c58014100d6c,
     0x8200ad802827320904037700458b60180c0201018b002,
     0x8201bb802b65b00c060100ad90482162d82a034100406,
     0xb600a096c823900d04015b26006030080586016185504,
     0x10080d10015b00586b65b30ce4b601ad802c3018b002,
     0x820aad8e403410056c01770b058030180402037300406,
     0xb64130c0682008556c1561ad904b67700d6c01770b130]
    (by decide +kernel)

private theorem block10 : Covered 2001 2201 :=
  group 2001
    [0xb6412d96c0316004060300804062c0080c58010180402,
     0x1018b002b64c05586b601ad802030180402c3770542a,
     0x157700c5801410b104035b0040603008056c2c6180d6c,
     0x100ad8021561a09dc035b00406820080c02014c2d904,
     0x15162d82ac3412096cb6018b002820abb904c35b00c06,
     0xb67300c060100b996c030180402035b0056cee01a2802,
     0xb60180c02015b3b806030080406e600ad930030180402,
     0xc3162082ac35b2096c2c01b0c02c301ad802035b0056c,
     0x2c00b0c06b6008b058030180402c34d00d6c0177055dc,
     0x880080ddc015b20904b65b05406b600be16c035b00406]
    (by decide +kernel)

private theorem block11 : Covered 2201 2401 :=
  group 2201
    [0xc361ad914154c00c060100ad9048201ad802c37705406,
     0xc3412096ce64100dcc0101a0802035b0045801018b002,
     0x100ad802031600514155b20806b600ad96c030180402,
     0x150aa08060300805862c412d8580a1620904037700406,
     0x2c0080d6c016180d04015b2d81e725b00c580101ad802,
     0x100ad96c8261bb806b600b0d86b67739858035b00406,
     0x101bb802c31600d300101ad802030180402035b00406,
     0xb6772082ab64100d04015b2d82a03770056ce66180d04,
     0x17700d6c01163b9862c4120806b60085402030180402,
     0x101b980203008056c014130d04820aad82a8a4100d86]
    (by decide +kernel)

private theorem block12 : Covered 2401 2601 :=
  group 2401
    [0xc31600c2a01618556c1501ad8022c00b0d6c820180c02,
     0xb60080c58015b39806720083c2ab60ab0d04ee5b2d904,
     0x11620806b60080d8601410b1048201be0022c5b3b806,
     0xb60080d6c014100d6c0101b980203008056c0a7700d04,
     0x1018b002031600586b641208062c0080c02015b0b006,
     0x1162d82ac31600c060100ad904030180402035b0056c,
     0x2c00a0858820530d6c036180504035b0042a824100d6c,
     0x101b9802031600406030080458b64d00d040101ad802,
     0x1501ad802035b0056cf80ab0c58824c3b904151600d6c,
     0x2c00a080682008b0580361805040316004e401772d96c]
    (by decide +kernel)

private theorem block13 : Covered 2601 2801 :=
  group 2601
    [0xb60080c02010a80504b64c30dcc82018540215163b806,
     0x1018b002b64120806ee00b0d040a162d986e64122806,
     0xb64102806980080d6c0101ad802b65b30dccee0180c02,
     0x824100d30015b00504154c20806b600ad96c036180586,
     0x1018b002031600406b6009c904c35b2d8142c5b0556c,
     0xb60080c58014130d04030180402e60080c58014100d6c,
     0x10080c58015b20986b65b0542a8201b9802030180402,
     0x1162d9dc035b0040601008b1dc821620904034100406,
     0xb600a0914b639055cc155b20904035b0056c010180c02,
     0xb66180d6c015b0b0069800a2006ee00ad802031600406]
    (by decide +kernel)

private theorem block14 : Covered 2801 3001 :=
  group 2801
    [0x1732d8e4157300d860161b0c58c316399042c41055f0,
     0x154120806b6008b16c030180402030080458010180c02,
     0xe60080d6c015b208067200a0806b600b0c02035b0042a,
     0x820aad806150080c0601008b0028216399042c1605406,
     0xb61600d6c014100d04015b00504b64c3b96ce6410396c,
     0x1618b16c0316004062c00b0c06820080dcc0101ad802,
     0x11639806030080406b600b0c02030180402035b0056c,
     0xb64120858824100d040101a0802c35b30d6c2c0180c02,
     0x82018b002824c20986034100458b64500c58015b0042a,
     0x827c2082a0316004062c00b0ddc827c261042c1605586]
    (by decide +kernel)

private theorem block15 : Covered 3001 3201 :=
  group 3001
    [0x2c00b0c06b600b0c588a5b2d8e4035b0056c01772d96c,
     0x1019c802030a80504b60520806b60080d04015b00406,
     0x8201a0802b64120806b600ad904030180402154100d86,
     0x2c7700d6c013900d6c015b2080603008045882018b002,
     0x100b0d10155b0b104b64130c06b600b0d6c031600504,
     0x821602806b600b0c06b600ad802035b00586035b00406,
     0xe60080c06010080d6c0101ad802c37700c5801412d96c,
     0xe60080ddc010a8b006030080458823900d6c015b0b006,
     0x1018b002155b00d30010185402ee01a0802034100406,
     0xb600b0c06b6008b058037300406c30080d6c010180c02]
    (by decide +kernel)

private theorem block16 : Covered 3201 3401 :=
  group 3201
    [0x2c0aad930035b004062c0085586b60ab996c155b0b006,
     0x8201ad8028a00b0c58b6410b1040301804022c161c96c,
     0xc3772096cee618b16cee61a60e4035b005868201ad802,
     0xb60180c02017300504727730c58b601b0c028201a6002,
     0x1452082ab67320806b600ad802030180402035b0056c,
     0xb600b0d6cb6442296c030a805042c4c00d6c016180d04,
     0x101b0c02ee730b0060300804068200b0d6c8261a2006,
     0x161ad806c30080c060100ad814030180402c35b00d30,
     0xb67330d30b6410b0581501a0802b600a096c826180d6c,
     0xa0180c02015b208060300804582c0aa61cc030180402]
    (by decide +kernel)

private theorem block17 : Covered 3401 3601 :=
  group 3401
    [0x8201ad8020300805cc01410b1dcc35b2d90403410042a,
     0x2c4100c06010080d04010182802e65b028582c01ad802,
     0x820080d6c015b004e403770042a82452d85803730042a,
     0x1160b0060300804e4b661ad904c35b2d8e42c5b05406,
     0xb60080c58010a80c580101b980203440056c010180c02,
     0x1412d858037300586035b00406b600855ccc3018b002,
     0x11602806b600b0d6cb60185402ee5b2d90403160056c,
     0x157320806ee0080c5801452d986b67720986824100d6c,
     0x14100d6c0161bb814b65b029ccee0180c020101ad802,
     0x1501ad802035b0056cee01b0c02823926104c35b00c2a]
    (by decide +kernel)

private theorem block18 : Covered 3601 3801 :=
  group 3601
    [0xe600a0806b6008556c0361804060300804e401412d930,
     0xb6412296c825b3b9dc2c5b20806820080d04015b00406,
     0x9a4520806030080458ee018b002c316399100341005cc,
     0xb67700c060100b0d6cee732d80603008056c8201ad802,
     0x88018b002155b209042c5b208e4b601b0c028261ad904,
     0x7201a0802b67330dccee01ad8020339005042c5b1c96c,
     0x2c00bb82ab64130d6c030180402034c005cc88413e16c,
     0x2c00b0d6c036180504034100458820180c020101ad802,
     0x10aad8060300804062c00ad8027201bb802030500406,
     0xb67c00c06010080c580101a0802b600a296c820180c02]
    (by decide +kernel)

private theorem block19 : Covered 3801 4001 :=
  group 3801
    [0x1390b058c30aa08062c009c986b60a80d6c015b00586,
     0x1501a0802b600bb9cc2c0aad8149a01a0802035b00586,
     0xc300a096cb64100dcc017300586035b004580101ad802,
     0x100ad8028a39208061500a0986823900c58011600406,
     0x8201ad802e600a0858ee412d858825b3b9102c4100c06,
     0xb65f20806820080ddc0101ad802725b0285882410b130,
     0x1008b002035b00504155b028069a00ad96c8201ad802,
     0x1618b02a035b00406b600ad904c30aad934035b00406,
     0x2c4100c060100b0d6c7201ad802b60080d86016180d6c,
     0x8201b0c02c30a8b104b64130d86820ab0d6c035b00504]
    (by decide +kernel)

private theorem block20 : Covered 4001 4201 :=
  group 4001
    [0x1162d82ab64c30d302c018b002030180402e65b0556c,
     0xb677208060a009c96c035b004067200a096c820780dcc,
     0xb60080ddc010ab9806b600a08062c0080c020101be002,
     0x820aad8e4037300458ee410b104820aa0986034100406,
     0xe61600d1401390b16c036180504031600530010185402,
     0xb60080c02015b3b806030080586b601b0c028261ad82a,
     0x7201a0802c30080c58016185458c3162082a035b00406,
     0x2c0080d6c010a8b0581501ad80203008056c01390556c,
     0x8201ad802821620904727720986e60185402825b0b006,
     0xc316398060300805cc2c01ad8028201ad802037300530]
    (by decide +kernel)

private theorem block21 : Covered 4201 4401 :=
  group 4201
    [0x2c4100c06010080d04015b0042ab64c3b82aee410b16c,
     0xb6410b16c036180406b60085586b64500d6c013900586,
     0x72018b002c35b05406f800b0dcc824c20904155b05586,
     0xc3052096c824100d04010180402c35b00d6c0101ad802,
     0x100ad96cee3920806b600b0c068200ad904034c0042a,
     0x150aad80603008056c014130c147201a08022c5b00c06,
     0xb600b0c06980080ddc0161ad986b65b00d6c0101a2802,
     0x101ad8020316005040341004062c00ad80282018b002,
     0x82018b002035b00406ee00ad80203160042a2c5b00c2a,
     0x2c412096cb63900d6c015b005862c4d209cc2c018b002]
    (by decide +kernel)

private theorem block22 : Covered 4401 4601 :=
  group 4401
    [0x10080c58015b0b006030080458984500d6c015b00504,
     0x150aad8e40316004060100855048201bb8022c7300c06,
     0xe61630df098618b16c155b2d806720080d6c01412d904,
     0xb64100c58011620806b600a0806b600b0c02035b00504,
     0x161a0914b65b30d6c980a8b10403018040203410056c,
     0xb64130c06b6008b16c88732080603008056c010180c02,
     0x82412d9dc035b00504035b00458b601ad802030180402,
     0x827c2d8068a0080dcc0161ad904035b005042c160556c,
     0x720080c580161b996c1501b98022c0080c5801412d904,
     0x10a8b16c031600406b600828060a00b0d6cc301bb802]
    (by decide +kernel)

private theorem block23 : Covered 4601 4801 :=
  group 4601
    [0x1163b8e4035b00406b6008b014ee01ad80203770056c,
     0x1500b0c5882410b1043401a0802b67730d6c2c0180c02,
     0x14100d6c014c209dcb64120806b600ad858030180402,
     0xc36182806c30080c060100b0c02ee5b2d986035b00586,
     0xc30080d300161b0d0415018b002035b0056c82452d96c,
     0x10080c02015b0b0060300804068200ad904035b00406,
     0x101bb802037300406010085504c35b02814c34100c06,
     0xb61600d6c01390b0581501ad802037c0056cee4100ddc,
     0x2c0500c58015b00586034100406b600855308801ad802,
     0x821620914035b005ccb64105504c30aad904e65b1c96c]
    (by decide +kernel)

private theorem block24 : Covered 4801 5001 :=
  group 4801
    [0xb61600c06010080c58014c00406c300bb9868201ad802,
     0x100be16c8261b98061500855ccb601a6002035b0042a,
     0x1160b1dcb61630d6cb601ad8028201a08022c5b00c06,
     0xb67720806ee0080d340173004062c00a08589a0180c02,
     0xb64100d6c010a80406b600a09ccb60180c02015b0b02a,
     0x101ad8021500b0d6cb6018b00203390050403410056c,
     0xc34100d6c010a8b1dc030180402035b005860a4100d6c,
     0x82450b16c035b004062c00b0c58b67700d04016180504,
     0x7216208069800a08062c00b0d04030180402031600586,
     0x98413b96cb6618b16c9a5b20806b60080c5801772d9f0]
    (by decide +kernel)

private theorem block25 : Covered 5001 5201 :=
  group 5001
    [0x1008b1f0c33920904b67730c582c0180c02015b22104,
     0x161a08060300804060e00ad81472162d904154100c06,
     0x154100ce4014100d6c015b004060300805cc826180d6c,
     0x16180d6c015b0b006030080406ee00ad96cc3160b186,
     0x8201ad802b64120806f800ad802c301bb802035b00530,
     0xc3161c96c820500d04015b2d986035b0042a82618556c,
     0x2c0180c02015b005040377004062c0080d6c015b005dc,
     0x8201b9802b61600c060100855048201ad802155b05514,
     0x2c00b0c58824100c5801018b00203008056c8201be002,
     0x14100d3001160b0e4157709c2a2c01ad802727326006]
    (by decide +kernel)

private theorem block26 : Covered 5201 5401 :=
  group 5201
    [0x8201a0802030080586b6410b104ee4c221042c7700d6c,
     0xc3008296c984100d6c010180402b600a0986ee050b16c,
     0x2c018b00282139b80603008042ab60a80cdc01163b806,
     0x161ad82ac31620858b60aad9cc030180402c35b2216c,
     0x2c00a080682008b16c7261a09dc985b00d86016180d04,
     0x10a80d6c015b005dc985b02806b60080d6c0101a6002,
     0x1561ad91403730056c0101b0c02031600504c31600d86,
     0xb64100c0601008556c1561ad82a035b0058601412d9cc,
     0x82019c80215163b9040377004068200ad802031600504,
     0x1162d806b600a0806f800b0c5803160042af84c0556c]
    (by decide +kernel)

private theorem block27 : Covered 5401 5601 :=
  group 5401
    [0xb60080ce4010ab996c725b2d904b61a05458ee7700dcc,
     0xa0aad9dc034c00406030080406820080d6c0161bb806,
     0xc31620806e60080d14016185504030180402034100514,
     0xb600b0c06b6008b104030180402e6160556cee410b16c,
     0x88018b002035b00586034100406b600b996c82392d806,
     0x824c8b02a035b0056c2c052d9ccc35b2091003770056c,
     0x2c0500c06010085458030180402c35b00d6c01618b1dc,
     0x100ad802820abe104995b30c06b60080d04015b005dc,
     0x1160b006b600a0858b641261dc035b004e4c34100c06,
     0xb600a096ce60ab0ddcee018b002030080458820180c02]
    (by decide +kernel)

private theorem block28 : Covered 5601 5801 :=
  group 5601
    [0x1410b1f0825b3b986b65b30c06b6008556c82160b006,
     0x101a6002b605228062c008b002035b00586035b00586,
     0xb60080c2a013903d04035b00586e67c00dcc014100d30,
     0x2c0180c02015b0b1042c5b05458b601a28028201ae002,
     0x101b9802c35b00c58016183d048201a0802c35b3b986,
     0x2c00a096cb64100d34015b2d90403770056c824500c14,
     0xb60a80d300116004e4157730d86b67700d6c015b00406,
     0x173208e4b64100d8601019c80203018040203160056c,
     0xb64100c060100b0d0415732d904b65b00c58013900d6c,
     0x88009c802031600586034c00458b645399041561a6186]
    (by decide +kernel)

private theorem block29 : Covered 5801 6001 :=
  group 5801
    [0xc301ad802c37320806b600ad8020a5b20904e65b22806,
     0xb600b0d6cee4130c587201a6802e64c2096cee61a296c,
     0x100ad96c8a618b00603008042a8201ad802c301ad802,
     0x1561ad9dcf84100d6c014130dcc037c005040f4100c06,
     0xb6053b806ee0080d6c0101804022c5b30dcc2c450b16c,
     0x10180c02015b00406150085406f80080d6c01018b002,
     0x8261a082a03160056c010aad9dc825b2d814155b00c2a,
     0x2c1620806b60080dcc01018b002e61600d6c01619c96c,
     0x101ad8020a5b20806030080406820080dcc0116005dc,
     0x157c2d82a034100406b600ad904030180402c37700dcc]
    (by decide +kernel)

private theorem block30 : Covered 6001 6201 :=
  group 6001
    [0xb600a08e46e050b058ee61ad91403160045801619c904,
     0xb60180c0201618b104b65b208582c01ad802030180402,
     0x101b9802030080406980083c02ee5b20904c3410556c,
     0x2c00a0806b60080d6c015b2d82a2c4c30c582c4100d04,
     0x8200ad96c825b0b104b6411c986b67730d6c030180402,
     0x10a8b0e4035b0056c8861b0d04033900586031600406,
     0x1500b0c06b60080d6c014c2d80603008056c2c0180c02,
     0xa0aad858c30aa0806b600a0858b601b0c02ee018b002,
     0x8261a0868035b005cc01618b0587201ad80203160056c,
     0xb67700d1401390b1cc0301804022c00a096c82410b1dc]
    (by decide +kernel)

private theorem block31 : Covered 6201 6401 :=
  group 6201
    [0xe600ad802c3163b8067200a08068200ad8028201ad802,
     0x101ad802b65b1c858b601ad802030a8042af8773b806,
     0xb60080c2a014100d6c0101a0802031a00586014100d6c,
     0xb601b9802036180406030080458824400dcc015b2d806,
     0xc31602806c30080d86010185402ee01bb802155b228dc,
     0xb600a0858b6618b16c03730040603008042ae601ad802,
     0x826180c1c0116209860373004062c0080d040101ad802,
     0x9a01a0802c35b00d6c01018b0028201ad8022c5b1c82a,
     0xe600a096cee4100d04015b00504b6162082a2c018b002,
     0x14100d30011639806b600b0d14b6392d904036180406]
    (by decide +kernel)

private theorem block32 : Covered 6401 6601 :=
  group 6401
    [0xc3732d806150080c060100ad9dc7201a08022c4100d86,
     0xb64130d6c82410b16c1561ad8069800bb96c82018b002,
     0x10080d30015b00504035b004068200b0c02ee163b82a,
     0x101a0802b673208069800ad9ccc30aad904037700406,
     0xb64122858ee6180c58015b00406b60080dcc016180d04,
     0x8200b0c028a618b186155b054e4b60180c02010180402,
     0x8261ad82ae61600d6c01052d9047201ad802031600406,
     0xb6733b806820080d6c015b004062c00b0c588261ad904,
     0x14100d6c011600586b67c054e42c0a80c5801018b002,
     0x82618b0e403160056c01018b00203450050403410056c]
    (by decide +kernel)

private theorem block33 : Covered 6601 6801 :=
  group 6601
    [0xe6411c806820085504030180402b616209862c392d9cc,
     0xb6619c96c035b00504035b00458b601ad8020a01a6002,
     0x7201ad802c300a0858b601b0c02037c0042ac35b3b96c,
     0xf4130c58820ab0d6c03018040203440056c01392296c,
     0x100ad9dcc361be0062c00a0858e67700d6c015b2d904,
     0x1561a09dcc3413b8062c0099802031600504155b00c06,
     0x9800a0806b60080d6c0101b9802031600530ee019c802,
     0x9801b0c02ee5b20814037300458e63900d6c01162d806,
     0xc301a0802c35b30d6c2c01ad802c35b26110035b0056c,
     0x2c0080c2a014122904ee01ad802c31600d3001618b1cc]
    (by decide +kernel)

private theorem block34 : Covered 6801 7001 :=
  group 6801
    [0x8201b9802035b00504035b004069800ad858c361ad806,
     0x1162d806b600855f02c772d9048201bb802c3771c9cc,
     0x2c7300c060100b9858ee01ad80203008056c010180c02,
     0x10080d30010a82904b6771c82a820185402030180402,
     0x116208061500b0c06b600ad8580a5b20986031600406,
     0xb61600c060100a296c720aad8e42c5b00c58016180ddc,
     0x100ad802820a8b186035b00586823930d6c15018b002,
     0x1501ad8020373004060100ad814ee1620910035b00406,
     0xb6732096c8241055041561ad80603008056c820185402,
     0x100ad858885b20986725b208e4b60a80d0401160042a]
    (by decide +kernel)

private theorem block35 : Covered 7001 7201 :=
  group 7001
    [0x8201b9802b600bb9cc98410b1040301804022c1a00c06,
     0xc37300d6c0161b0d048a01ad802035b0056c825c2d96c,
     0xb6410b16c0361804e47277208582c7700d04010180402,
     0x101bb802b60080d86014130d048239208e4155b0556c,
     0x1500b0d6cb64130ddc1501a08029800a096c2c4100d6c,
     0xb60aad9dcee16268067200b0d86e60a80dcc014c2d806,
     0x88392d9dcc35b2096cb6618b104030180402035b0056c,
     0xc373208e4984100ddc0161b9806b600a09868201ad802,
     0xb67730ddc0307804061500a08582c0a80d6c010180402,
     0xc361ad806030080586980a8b1dcee01ad8022c410556c]
    (by decide +kernel)

private theorem block36 : Covered 7201 7401 :=
  group 7201
    [0xc30080d6c010a80dcc016180504035b0045801019c802,
     0x10a8b058c35b398061500b0dcc820180c02015b2d806,
     0x1162d910b64100d6c014126058c301b98022c7700d14,
     0xb60080c06010080ddc0101ad802b600b0c2af87700d6c,
     0x820180c02011626904b6412082a2c0a83d6c030180402,
     0x1018b0020300804062c008b1dc725b2d986e65b0542a,
     0x2c411c806ee008556c7201a0802b600bb858824100cdc,
     0x82008b002c35b2090403730042a820ab0d6c035b00504,
     0x1018b002035b004062c008b002034c00586031600406,
     0xb600a096c826180d6c015b00504035b0056c010500d04]
    (by decide +kernel)

private theorem block37 : Covered 7401 7601 :=
  group 7401
    [0x2c6180c58011380406b600a08068200ad96c82730b006,
     0x161bb80603008056cee0ab985803160050403160056c,
     0xb6162096cb60a8b16c8a01ad8020377005cc014100d6c,
     0x980080d6c016180586034100458ee01b0c02035b00586,
     0x820aad9dcb65b00ce4014130c588201a0802721605406,
     0x724100c58014130d041501ad802b600a0858ee412656c,
     0xb600ad80282163b806990083c068200b99cc725b0b104,
     0xc3162d82a035b00406b600ad9cc035b00504035b00406,
     0xb67720806f8008b16c030180402035b0056c820185402,
     0x101b9802035b00586b64105406b600b0c58c3018b002]
    (by decide +kernel)

private theorem block38 : Covered 7601 7801 :=
  group 7601
    [0xc3018b002035b004582c01b0c02825b3b9042c5b00d86,
     0x2c0080c06010080df0017c00586c35b0296c2c019c802,
     0x101a6002035b005dc035b0041eee0180c02015b22006,
     0x1160b0068a008556cee4130dcc0301804022c7700df0,
     0x2c4100d6c014100c580101ad802b600b0c2a0a0180c02,
     0x14d2d9300307805dcb67720806b600a29cc8201bb802,
     0xc301a0802035b00406b6008b104035b00586035b00586,
     0xc34100c580161855dc7201ad802c300a09862c412d8dc,
     0x14100c58015b2080698009c858b60a80d0401162d904,
     0x15162d914155b00c060100ad904c301a0802154100d6c]
    (by decide +kernel)

private theorem block39 : Covered 7801 8001 :=
  group 7801
    [0xb61620806b6008b16c035b00504c31600c2a0101ad802,
     0x16180ddc015b004069800a09862c0180c02010180402,
     0x82618b114b64130c58984139904c35b2d82a03410056c,
     0xf162080682008b16c03018040203008045801412d96c,
     0x820080ddc015b00504f87730c06b60080d040101ad802,
     0x820aad9dcc35b00c5801018b002c301a2002035b00406,
     0x6e00bb96ce6391c90403618042ab6163b9862c3905504,
     0x101b0c02031600406b600a09cc2c0180c0201018b002,
     0x161b982ae64c30d6cb601b0c02ee7c2d90403410056c,
     0x2c4100c5801410b104345b0d00603008056c2c3900df0]
    (by decide +kernel)

private theorem block40 : Covered 8001 8201 :=
  group 8001
    [0xe601b0c02825b39904b67c20986ee0a80d6c0101ad802,
     0xa01a080203008040601008b002827c26104155b3b96c,
     0x2c4100c2a010a80dcc0101ad802035b0056c013922904,
     0xb6770b16c155b20806030080586b63900d6c0161ad986,
     0x7201a080203008056c01412d904c3162d81e155b1c986,
     0xb65f00c06010080c580101b9802981630d30ee61a61dc,
     0x2c01ad802035b00504b67720806e600ad802c3732d9dc,
     0x1162082ac31630c062c00ad9dcc30aa0986725b3b96c,
     0x2c0520806ee00b0d04030a80406b600a08e4824100d6c,
     0x82412d9dc0f618b006f800b0dccee01b9802030180402]
    (by decide +kernel)

private theorem block41 : Covered 8201 8401 :=
  group 8201
    [0xa01ad802035b00406b600ad80203390042af8160542a,
     0xc300a096c0a050b16c8a61ad80603008056c01411c904,
     0x10ab0c588207a0814b65b30c06980080d6c01018d002,
     0x8201ad802035b0056cee770b058ee01a0802c34100c2a,
     0xe6411c96cb6390556c3461ad806c30080c2a01018b002,
     0x820180c02015b20814034100586b60a80d1001160042a,
     0x8201a080215413b806b6008b0020301804022c7305586,
     0x2c162642ab64100d04015b00406030080458e6412616c,
     0x1619c930036180406b600a08588201ad802c35b2d986,
     0xc3732d9dc035b00458b60aad904ee5b1b986030500514]
    (by decide +kernel)

private theorem block42 : Covered 8401 8601 :=
  group 8401
    [0xb67700c06010080d040161a0910035b0056cee4105468,
     0x14100c580161a690415411c8e4b64d0556c031600586,
     0x82162d934155b00c0601009c858ee01ad80203770056c,
     0x984130d30824100dcc0101b9802034c0056c0101ad802,
     0x8201ad80203160040603008042a2c390556c035b00504,
     0xc301ad802030080406b600ad904035b0041e2c4105530,
     0x2c0083c580a410b16c995b02806b60080c580101a6002,
     0x2c008b058035b005dc0341004060a00ad90482450d006,
     0x10a828e4c35b20930f8018b002c3163b904035b00406,
     0xc37c00c06010080d6c014c2082ac35b00ce4017700d04]
    (by decide +kernel)

private theorem block43 : Covered 8601 8801 :=
  group 8601
    [0x14100d6c010a828142c4130d86ee0180c02015b00504,
     0x82160b0e4c34130d6cb601b0c0272162d82a155b00d6c,
     0xc300b0d308261a296c03730040603008056c82412d9cc,
     0x14100ddc015b39806b60085406820080dcc0101a6002,
     0xc301ad80203008045801018b002825b2f986c34100c2a,
     0xb61600c2a01618b104030180402b6163b96c2c01ad802,
     0xb60080c58015b005042c5b0542ab601b9802031600504,
     0x11620806c300854582c01ad802030180402035b00406,
     0x154100d6c014130d6c034c0042a2c4c0556cee6180d6c,
     0x1008b16c8233028060300804068200ad802ee5b0b110]
    (by decide +kernel)

private theorem block44 : Covered 8801 9001 :=
  group 8801
    [0x1516209dc034c00458010aad9047201bb8028a1600c06,
     0xb6412080688008b058030180402b65b2082a82411c904,
     0x9801b0c02031600586b6410542ab6392616c030180402,
     0x88732d80603008056c2c01ad8028201bb8026e410556c,
     0x2c4100c06010080dcc015b2d904c37730c588201ad802,
     0x1008b16c035b005dc2c4c30dcc2c4500d04015b2682a,
     0xc3160b114b61600d8601772d904035b004e42c5b00c06,
     0xf4100c06010080ddc015b261860316005ccf8019c802,
     0x100b99101516399dc035b00458b601ad802030180402,
     0x151620806030080406ee00854020339005862c4100c06]
    (by decide +kernel)

private theorem block45 : Covered 9001 9201 :=
  group 9001
    [0xe673228e4b60a854588a5b2d8062c00b0c588241228dc,
     0xa00ad858c35b0b006030080458ee0180c02010180402,
     0x161b9914b65b1c81ef801ad8028201ad802154105406,
     0x15773b806b60080d6c017320806030080458010180c02,
     0x14100d30015b208062c00a09862c01b0c0282730b104,
     0x8201a0802150080d6c01018b002035b0042a2c1600d6c,
     0xc3161c806b6008b16c1501a60020300805cc82412d9cc,
     0xb60180c020116004062c00a0858e60180c02015b2d9dc,
     0xc301a0802b65b20806b600ad858820182802c3771c96c,
     0x2c00bb85882410b104030a805040316005860161a61cc]
    (by decide +kernel)

private theorem block46 : Covered 9201 9401 :=
  group 9201
    [0x101b0c020361804e4b65b054062c00ad96c8201ad802,
     0x1561a082ae64105406ee00ad80203160050403770042a,
     0x2c00a0858b64100d6c010a8b006b600a096c8201ad802,
     0x8201b9802ee07a0806030080458ee0aad858030180402,
     0x8201ad80203160056c010aad9cc8a5b209042c410556c,
     0x2c008282ab6410b1041501ad802b65b208582c618b1dc,
     0x16180d6c015b22006b600a098682392d96c9a61bb806,
     0x101ad80215413b806b600b0d04037c00586e64100dcc,
     0xb600b0c06820080dcc015b20814035b0056cee7700d10,
     0x8200ad802035b00586154120806b600855ccc3162d806]
    (by decide +kernel)

private theorem block47 : Covered 9401 9601 :=
  group 9401
    [0x10a8b02ac31630dccb661ad858c35b208e4035b00406,
     0xb60520806ee00a296c034500414b67720986f84100d04,
     0x10080c020161bb986035b005cc824d30c58ee5b2d986,
     0x10aad82a035b0056c9a6185504ee7c3b904c31600c06,
     0xb6163b930ee4105458036180406c300a08e4ee0500dcc,
     0xbe0080d6c01393b986b64c054068200b980282018b002,
     0x101ad8021500b0c58b6410b1dc035b005868a4122006,
     0xb64103c2ab60ab0d6c9a618b1042c5b00d86010180c02,
     0xb600ad9dcbe5b03806030080458b64530dcc82018b002,
     0x720abe1dcc37300c06010085504821620904035b00406]
    (by decide +kernel)

private theorem block48 : Covered 9601 9801 :=
  group 9601
    [0x720080d1401050b058035b0040603008041e01410556c,
     0xb601ad80203160041e035b00586e60185402c3730b006,
     0x116260069800b0c0698008b058820182802c3052296c,
     0x2c73228580a0ab0d04ee5b20806b600a082a824500d6c,
     0xb64100d6c016180406030080406b600ad9ccc3392d986,
     0x8201ad80203008040601008b002825b3e0e4031600586,
     0x270080c06010080d0401018b0028a7700d6c0101ad802,
     0xb6410b058031600406b6009c82a820183c02033900406,
     0x1018b002c31600c060100b99cc0316005862c5b05530,
     0xb600b0d6c820500c680101b9802035b0056c824d00ddc]
    (by decide +kernel)

private theorem block49 : Covered 9801 10001 :=
  group 9801
    [0x82412d9f0825b0b186155b30c58ee01ad802033900406,
     0x8261a08e4b6161c806b6009c858c3392d904c341055cc,
     0x9800a0806ee00b0d04030180402b67700c5801018b002,
     0x10180c02015b20814035b0042ab67700d0401733b806,
     0x8201ad802b65b03d6cb601ad802c31626186035b00586,
     0xb6162096cb6412296c036180406c300a096cee01ad802,
     0x2c61b9930035b00406b600b0c068200ad858030180402,
     0x101ad80298050556cb60a8b1dc0301804022c730542a,
     0xb64120806ee008b16cee01ad802e65b00c58013900d6c,
     0x2c0080c02010aa21040377004068200ad910030180402]
    (by decide +kernel)

private theorem allCovered : Covered 1 10001 :=
  (combine
    (combine
      (combine
        (combine
          (combine block0 (combine block1 block2))
          (combine block3 (combine block4 block5)))
        (combine
          (combine block6 (combine block7 block8))
          (combine block9 (combine block10 block11))))
      (combine
        (combine
          (combine block12 (combine block13 block14))
          (combine block15 (combine block16 block17)))
        (combine
          (combine block18 (combine block19 block20))
          (combine (combine block21 block22) (combine block23 block24)))))
    (combine
      (combine
        (combine
          (combine block25 (combine block26 block27))
          (combine block28 (combine block29 block30)))
        (combine
          (combine block31 (combine block32 block33))
          (combine block34 (combine block35 block36))))
      (combine
        (combine
          (combine block37 (combine block38 block39))
          (combine block40 (combine block41 block42)))
        (combine
          (combine block43 (combine block44 block45))
          (combine (combine block46 block47) (combine block48 block49))))))

end PrimitivePracticalPrefix

theorem OMA.solution : OMA.R_oeis_a361301_R1.H1 := by
  intro n hn hb
  exact PrimitivePracticalPrefix.allCovered n hn (by omega)
