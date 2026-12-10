import Research.SophieGermainProgressionExamples

/-! Explicit progressions requiring long Sophie Germain prefix searches.
The first available shifts have indices 74, 85, 103, 123, and 153 for the
five stated progressions. -/

namespace A066818

/-- A finite prime table together with its prefix sums certifies the noncomputable
enumeration of Sophie Germain primes, without assuming that it is infinite. -/
theorem partialSum_of_table {K M : ℕ} (primes offsets : List ℕ)
    (mem : ∀ x < M, (x.Prime ∧ (2*x+1).Prime) ↔ x ∈ primes)
    (rows : ∀ i : Fin K, let x := primes.getD i.val 0
      x < M ∧ x ∈ primes ∧ (primes.toFinset.filter (· < x)).card = i.val)
    (sums : ∀ i : Fin K, (∑ j ∈ Finset.range (i.val+1), primes.getD j 0) = offsets.getD i.val 0)
    (i : Fin K) : partialSum (i.val+1) = offsets.getD i.val 0 := by
  let P := fun p : ℕ => p.Prime ∧ (2*p+1).Prime
  have sgValue (i : Fin K) : sg i.val = primes.getD i.val 0 := by
    let q := primes.getD i.val 0
    obtain ⟨hq,hp,hcount⟩ := rows i
    have count : Nat.count P q = (primes.toFinset.filter (· < q)).card := by
      rw [Nat.count_eq_card_filter_range]
      apply congrArg Finset.card
      ext j
      simp only [Finset.mem_filter,Finset.mem_range,List.mem_toFinset]
      constructor
      · rintro ⟨hj,h⟩
        exact ⟨(mem j (hj.trans hq)).mp h,hj⟩
      · rintro ⟨h,hj⟩
        exact ⟨hj,(mem j (hj.trans hq)).mpr h⟩
    change Nat.nth P i.val = q
    rw [← show Nat.count P q = i.val from count.trans hcount]
    exact Nat.nth_count ((mem q hq).mpr hp)
  refine Eq.trans (Finset.sum_congr rfl ?_) (sums i)
  intro j hj
  exact sgValue ⟨j,by have := i.isLt; have := Finset.mem_range.mp hj; omega⟩

/-- Trial division against a complete list of possible small prime factors. -/
theorem prime_iff_trial {M H : ℕ} (ds : List ℕ) (hM : M < H*H)
    (cover : ∀ d : Fin H, d.val.Prime → d.val ∈ ds) (nontrivial : ∀ d ∈ ds, 1 < d)
    {x : ℕ} (hx : x ≤ M) :
    (decide (1 < x) && ds.all (fun d => decide (d=x ∨ ¬ d ∣ x))) = true ↔ x.Prime := by
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨hx1,ha⟩
    by_contra hn
    have hs := Nat.minFac_sq_le_self (by omega : 0 < x) hn
    have hl : x.minFac < H := by
      by_contra! h; nlinarith only [Nat.mul_self_le_mul_self h,hs,hx,hM]
    have hp := Nat.minFac_prime (by omega : x ≠ 1)
    rcases ha x.minFac (cover ⟨_,hl⟩ hp) with he | nd
    · exact hn (he ▸ hp)
    · exact nd (Nat.minFac_dvd x)
  · intro hp
    refine ⟨hp.one_lt,fun d hd => ?_⟩
    by_cases dvd : d ∣ x
    · exact Or.inl ((hp.eq_one_or_self_of_dvd d dvd).resolve_left (by have := nontrivial d hd; omega))
    · exact Or.inr dvd


private def prefixPrimes : List ℕ := [
    2, 3, 5, 11, 23, 29, 41, 53, 83, 89, 113,
    131, 173, 179, 191, 233, 239, 251, 281, 293, 359, 419,
    431, 443, 491, 509, 593, 641, 653, 659, 683, 719, 743,
    761, 809, 911, 953, 1013, 1019, 1031, 1049, 1103, 1223, 1229,
    1289, 1409, 1439, 1451, 1481, 1499, 1511, 1559, 1583, 1601, 1733,
    1811, 1889, 1901, 1931, 1973, 2003, 2039, 2063, 2069, 2129, 2141,
    2273, 2339, 2351, 2393, 2399, 2459, 2543, 2549, 2693, 2699, 2741,
    2753, 2819, 2903, 2939, 2963, 2969, 3023, 3299, 3329, 3359, 3389,
    3413, 3449, 3491, 3539, 3593, 3623, 3761, 3779, 3803, 3821, 3851,
    3863, 3911, 4019, 4073, 4211, 4271, 4349, 4373, 4391, 4409, 4481,
    4733, 4793, 4871, 4919, 4943, 5003, 5039, 5051, 5081, 5171, 5231,
    5279, 5303, 5333, 5399, 5441, 5501, 5639, 5711, 5741, 5849, 5903,
    6053, 6101, 6113, 6131, 6173, 6263, 6269, 6323, 6329, 6449, 6491,
    6521, 6551, 6563, 6581, 6761, 6899, 6983, 7043, 7079, 7103]
/-- The first 153 positive Sophie Germain prefix sums in increasing index order. -/
def longPrefixOffsets : List ℕ := [
    2, 5, 10, 21, 44, 73, 114, 167, 250, 339, 452,
    583, 756, 935, 1126, 1359, 1598, 1849, 2130, 2423, 2782, 3201,
    3632, 4075, 4566, 5075, 5668, 6309, 6962, 7621, 8304, 9023, 9766,
    10527, 11336, 12247, 13200, 14213, 15232, 16263, 17312, 18415, 19638, 20867,
    22156, 23565, 25004, 26455, 27936, 29435, 30946, 32505, 34088, 35689, 37422,
    39233, 41122, 43023, 44954, 46927, 48930, 50969, 53032, 55101, 57230, 59371,
    61644, 63983, 66334, 68727, 71126, 73585, 76128, 78677, 81370, 84069, 86810,
    89563, 92382, 95285, 98224, 101187, 104156, 107179, 110478, 113807, 117166, 120555,
    123968, 127417, 130908, 134447, 138040, 141663, 145424, 149203, 153006, 156827, 160678,
    164541, 168452, 172471, 176544, 180755, 185026, 189375, 193748, 198139, 202548, 207029,
    211762, 216555, 221426, 226345, 231288, 236291, 241330, 246381, 251462, 256633, 261864,
    267143, 272446, 277779, 283178, 288619, 294120, 299759, 305470, 311211, 317060, 322963,
    329016, 335117, 341230, 347361, 353534, 359797, 366066, 372389, 378718, 385167, 391658,
    398179, 404730, 411293, 417874, 424635, 431534, 438517, 445560, 452639, 459742]
private def divisorsToCheck : List ℕ := [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31,
    37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
    83, 89, 97, 101, 103, 107, 109, 113]

private def trial (x : ℕ) : Bool :=
  decide (1 < x) && divisorsToCheck.all (fun d => decide (d=x ∨ ¬d ∣ x))

private def validRow (j : ℕ) : Bool :=
  (trial j && trial (2*j+1)) == prefixPrimes.contains j

private def validBlock (start width : ℕ) : Bool :=
  (List.range width).all fun i => validRow (start+i)

set_option maxRecDepth 16384 in
private theorem block_0 : validBlock 0 512 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem block_512 : validBlock 512 512 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem block_1024 : validBlock 1024 512 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem block_1536 : validBlock 1536 512 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem block_2048 : validBlock 2048 512 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem block_2560 : validBlock 2560 512 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem block_3072 : validBlock 3072 512 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem block_3584 : validBlock 3584 512 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem block_4096 : validBlock 4096 512 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem block_4608 : validBlock 4608 512 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem block_5120 : validBlock 5120 512 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem block_5632 : validBlock 5632 512 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem block_6144 : validBlock 6144 512 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem block_6656 : validBlock 6656 448 = true := by decide +kernel

private theorem listed_sg (j : ℕ) (hj : j < 7104) :
    (j.Prime ∧ (2*j+1).Prime) ↔ j ∈ prefixPrimes := by
  have ok (x : ℕ) (hx : x ≤ 14207) : trial x = true ↔ x.Prime :=
    prime_iff_trial (H:=120) divisorsToCheck (by decide) (by decide +kernel) (by decide +kernel) hx
  have fromBlock (lo len : ℕ) (h : validBlock lo len = true) (hlo : lo ≤ j)
      (hhi : j < lo+len) : validRow j = true := by
    have eq := List.all_eq_true.mp h (j-lo) (List.mem_range.mpr (by omega))
    simpa only [Nat.add_sub_of_le hlo] using eq
  have row : validRow j = true := by
    by_cases h_0 : j < 512
    · exact fromBlock 0 512 block_0 (by omega) (by omega)
    by_cases h_512 : j < 1024
    · exact fromBlock 512 512 block_512 (by omega) (by omega)
    by_cases h_1024 : j < 1536
    · exact fromBlock 1024 512 block_1024 (by omega) (by omega)
    by_cases h_1536 : j < 2048
    · exact fromBlock 1536 512 block_1536 (by omega) (by omega)
    by_cases h_2048 : j < 2560
    · exact fromBlock 2048 512 block_2048 (by omega) (by omega)
    by_cases h_2560 : j < 3072
    · exact fromBlock 2560 512 block_2560 (by omega) (by omega)
    by_cases h_3072 : j < 3584
    · exact fromBlock 3072 512 block_3072 (by omega) (by omega)
    by_cases h_3584 : j < 4096
    · exact fromBlock 3584 512 block_3584 (by omega) (by omega)
    by_cases h_4096 : j < 4608
    · exact fromBlock 4096 512 block_4096 (by omega) (by omega)
    by_cases h_4608 : j < 5120
    · exact fromBlock 4608 512 block_4608 (by omega) (by omega)
    by_cases h_5120 : j < 5632
    · exact fromBlock 5120 512 block_5120 (by omega) (by omega)
    by_cases h_5632 : j < 6144
    · exact fromBlock 5632 512 block_5632 (by omega) (by omega)
    by_cases h_6144 : j < 6656
    · exact fromBlock 6144 512 block_6144 (by omega) (by omega)
    exact fromBlock 6656 448 block_6656 (by omega) (by omega)
  have eq := beq_iff_eq.mp row
  rw [← ok j (by omega),← ok (2*j+1) (by omega),← Bool.and_eq_true,eq,List.contains_iff_mem]

set_option maxRecDepth 32768 in
/-- Each entry of the finite table agrees with the prefix sum in the conjecture. -/
theorem partialSum_longPrefix (i : Fin 153) :
    partialSum (i.val+1) = longPrefixOffsets.getD i.val 0 :=
  partialSum_of_table prefixPrimes longPrefixOffsets listed_sg (by decide +kernel) (by decide +kernel) i

private theorem table_case {d a K : ℕ} (F : List ℕ) (ha : a < d) (hsmall : ∀ p ∈ F, p < a) (hK : 0 < K) (hle : K ≤ 153)
    (hF : F.prod = d) (hpr : ∀ p ∈ F, p.Prime)
    (bad : ∀ i : Fin 153, i.val+1 < K → ¬ (a+longPrefixOffsets.getD i.val 0).Coprime d)
    (good : (a+longPrefixOffsets.getD (K-1) 0).Coprime d) :
    d.primeFactors = F.toFinset ∧ FirstPrimeOnProgression a d K := by
  apply firstPrimeOnProgression_of_factors F hF hpr ha hsmall hK
  · intro j hj hs
    let i : Fin 153 := ⟨j-1,by omega⟩
    have eq : i.val+1 = j := Nat.sub_add_cancel hj
    have h := partialSum_longPrefix i
    rw [eq] at h
    rw [h]
    exact bad i (by omega)
  · have h := partialSum_longPrefix (⟨K-1,by omega⟩ : Fin 153)
    change partialSum (K-1+1) = _ at h
    rw [Nat.sub_add_cancel hK] at h
    simpa only [h] using good


set_option maxRecDepth 32768 in
theorem first_prime_index_74 :
    (1774489290 : ℕ).primeFactors.card = 8 ∧ FirstPrimeOnProgression 103999322 1774489290 74 := by
  obtain ⟨h,barrier⟩ := table_case (d := 1774489290) (a := 103999322) (K := 74) [2, 3, 5, 7, 31, 37, 53, 139]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
  exact ⟨by rw [h]; decide, barrier⟩

set_option maxRecDepth 32768 in
theorem first_prime_index_85 :
    (2968385317170 : ℕ).primeFactors.card = 9 ∧ FirstPrimeOnProgression 2227676923043 2968385317170 85 := by
  obtain ⟨h,barrier⟩ := table_case (d := 2968385317170) (a := 2227676923043) (K := 85) [2, 3, 5, 7, 13, 17, 31, 769, 2683]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
  exact ⟨by rw [h]; decide, barrier⟩

set_option maxRecDepth 32768 in
theorem first_prime_index_103 :
    (435719774490 : ℕ).primeFactors.card = 10 ∧ FirstPrimeOnProgression 320351322067 435719774490 103 := by
  obtain ⟨h,barrier⟩ := table_case (d := 435719774490) (a := 320351322067) (K := 103) [2, 3, 5, 7, 11, 13, 17, 19, 29, 1549]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
  exact ⟨by rw [h]; decide, barrier⟩

set_option maxRecDepth 32768 in
theorem first_prime_index_123 :
    (5651086751310 : ℕ).primeFactors.card = 11 ∧ FirstPrimeOnProgression 2451264420813 5651086751310 123 := by
  obtain ⟨h,barrier⟩ := table_case (d := 5651086751310) (a := 2451264420813) (K := 123) [2, 3, 5, 7, 11, 13, 19, 23, 29, 31, 479]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
  exact ⟨by rw [h]; decide, barrier⟩

set_option maxRecDepth 32768 in
theorem first_prime_index_153 :
    (156745784665470 : ℕ).primeFactors.card = 12 ∧ FirstPrimeOnProgression 129582926692429 156745784665470 153 := by
  obtain ⟨h,barrier⟩ := table_case (d := 156745784665470) (a := 129582926692429) (K := 153) [2, 3, 5, 7, 11, 13, 23, 29, 31, 41, 47, 131]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
  exact ⟨by rw [h]; decide, barrier⟩

end A066818

#print axioms A066818.first_prime_index_74
#print axioms A066818.first_prime_index_85
#print axioms A066818.first_prime_index_103
#print axioms A066818.first_prime_index_123
#print axioms A066818.first_prime_index_153
