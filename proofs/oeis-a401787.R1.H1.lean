import OMAReductions.R_oeis_a401787_R1

import Mathlib

/-! A checked ordinal bound and overlapping intervals for the first 200 prime quadruplets. -/


namespace A401787

/-- Check prime candidates using divisors only up to the integer square root. -/
private def smallPrimeCheck (p : ℕ) : Bool :=
  decide (2 ≤ p) &&
    (List.range (p.sqrt + 1)).all (fun d => decide (d < 2 ∨ p % d ≠ 0))

private theorem smallPrimeCheck_sound {p : ℕ} (h : smallPrimeCheck p = true) : p.Prime := by
  simp only [smallPrimeCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hp, hdivisors⟩ := h
  by_contra hcomposite
  have hfacLe : p.minFac ≤ p.sqrt :=
    Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hcomposite)
  have hfacMem : p.minFac ∈ List.range (p.sqrt + 1) :=
    List.mem_range.mpr (Nat.lt_succ_of_le hfacLe)
  have htested := List.all_eq_true.mp hdivisors p.minFac hfacMem
  simp only [decide_eq_true_eq] at htested
  have hfacTwo : 2 ≤ p.minFac := (Nat.minFac_prime (by omega : p ≠ 1)).two_le
  exact (htested.resolve_left (not_lt_of_ge hfacTwo)) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))


-- A literal keeps each candidate check from unfolding the factorial again.
private def trialFactorial : ℕ := 0x8c78f82cb269525041d57b6d9eac00ad403993b1c5856984ab432892c4fcfb2a60b1d4c5642e8b1b906a6303ac25d323458db969f1bac8bf2399dfe7211f4b7a67828cb567dd0df110e70c35e3e8d1eb6fc4113972268f863d22c0893937d25279a307cb01fc4a2c1afa8e1299b2ce2434ad344ad3bf4667d9a3dc9d634f7fa6f9cfb3913e9e8ddbfe807aef74b8a0018f4e0db9ff1f4ca8b8dc8345bc3fcb9bd9e1aa4f2e0576c0554e2cda3f8cef5c0b1823140888bf18688a287eafc2c9c1f837c97ae0c140a0092a4bcf6a927110be5f435b313986b3c3d19bdbf3099e6f591dda9c027913ea17444311d39373ca512d0e875f9e089d59230c01eaec11ab91bd19d9645f0b608afdd3fced9b476f56d81b49ff8467498bac33d61327a06d0f1425bd274135133f2db0f7a30475c7954a452e79cd3755f30e072f1b3e6a85fc20e784426bfb7d591ed99a08b5b17c165f1393c9c3482a1f0610a34a06a7955ab34bf4a53b09c39c3ae09537654ca43a50f7e7956ff77134a18e00ac6e13729bcb8eafe4fbaaeedb48f4684f2f323ed39c54daef5601720ce678a5f7052eb37d0eca7559e525a03d19a58f59fb19d51f3abc98ec7203513f388469030a972d2086500c278e45e503ba42678d18806983119c4aba38c58d279072c2096433b06db5b9c3a678ab5daa55bf46e6cf5b8590b03f1251e47a2e5b0dcbc8f5a2b1e0b04158fcf31d19a1467e693b81d9872df02da30e20b52eec1dddf8cb13db6775cb961352de438c18b5348464fa9532faa82070179e448efe8e931fd4d62ffa1b8b3fd6ec352b2a328337e08ad497335ed32cdeec71938fee74a42feaf0c9bb67fb81a8682dce8c4614c939665be6daf98748a9bf40254d19cdfbfbf1400cc2ec9f1dde48fd108dc9903207566414082587a382ebae8e12be6d5d8b12eca85db7c87fb25db1779cc5e0d92903731fd2be626f7140585c0cbb3ad187b4e28a5c5fae5f80cb8347589fef93de06fe249ae41f8695acadc0108383836e8cf6008d32829cf845d0c6218fd67e19812e6a06a3b02fed77d7a26a6c2018c7c8b9308a6894099447493acdc9dd11171020a764080941d9f406dc94bafc2698fec5868a75fc12fc8f436c79433fb5f16c80c6bdfe8174551e3907be23aa0d8c4a4a79489dc153f96f88da9bc7056cf41110155ded0f34c5a8c17bb83f34348c95aa6b87b7797b8ddc2c4b3acc918b6bef9179824401e0b2e64356f4a58e9ffbf7f88b2b90d647c25ed726bdf46605f7ec6da468b8c67d8b293e2e4730489e2a9bab64b8bac64c1d250cc703acfd79f48203ad3c99e141bef5f5dd001fc4a70eb87208a5b5de63dac1d0aab6ad4d354ffd64fc4b622c2b5a9bb71110a30ed1f67bf0dc11390432180105b6db8f5015348ff7177fb2e538421a16c8eff9d48b55950e9bd97202a3ab037dddbd4de368b477553b2a6b29a54036cd68efe027ee3914c39d4ce30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem trialFactorial_eq : trialFactorial = Nat.factorial 1101 := by
  decide +kernel

private theorem prime_of_trial {p : ℕ} (hp : 1101 < p) (hbound : p ≤ 1101 ^ 2)
    (hgcd : Nat.gcd p trialFactorial = 1) : p.Prime := by
  by_contra hcomposite
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < p) hcomposite
  have hfacBound : p.minFac ≤ 1101 := by
    by_contra h
    have hs := Nat.pow_le_pow_left (show 1102 ≤ p.minFac by omega) 2
    norm_num at hs hbound
    omega
  have hfacPrime : p.minFac.Prime := Nat.minFac_prime (by omega : p ≠ 1)
  have hfacTrial : p.minFac ∣ trialFactorial := by
    rw [trialFactorial_eq]
    exact Nat.dvd_factorial hfacPrime.pos hfacBound
  have hfacGcd := Nat.dvd_gcd (Nat.minFac_dvd p) hfacTrial
  rw [hgcd] at hfacGcd
  exact hfacPrime.ne_one (Nat.dvd_one.mp hfacGcd)

/-- Certify primality up to `790²`, using trial division for the small primes in `1101!`. -/
def primeCheck (p : ℕ) : Bool :=
  if p ≤ 1101 then smallPrimeCheck p
  else decide (p ≤ 1101 ^ 2) && (Nat.gcd p trialFactorial == 1)

theorem primeCheck_sound {p : ℕ} (h : primeCheck p = true) : p.Prime := by
  by_cases hp : p ≤ 1101
  · exact smallPrimeCheck_sound (by simpa only [primeCheck, if_pos hp] using h)
  · simp only [primeCheck, if_neg hp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact prime_of_trial (lt_of_not_ge hp) h.1 h.2

/-- A checked prime quadruplet consists of four verified prime candidates. -/
def quadCheck (q : ℕ) : Bool :=
  primeCheck q && (primeCheck (q + 2) && (primeCheck (q + 6) && primeCheck (q + 8)))

theorem quadCheck_sound {q : ℕ} (h : quadCheck q = true) :
    OMA.S_oeis_a401787.IsPrimeQuadruplet q := by
  rcases (by simpa only [quadCheck, Bool.and_eq_true] using h :
      primeCheck q = true ∧ primeCheck (q + 2) = true ∧
        primeCheck (q + 6) = true ∧ primeCheck (q + 8) = true) with ⟨h0, h2, h6, h8⟩
  exact ⟨primeCheck_sound h0, primeCheck_sound h2, primeCheck_sound h6, primeCheck_sound h8⟩

end A401787

namespace A401787

/-- Two hundred distinct starts of prime quadruplets at most 1,182,281. -/
def qualifyingChunk0 : List ℕ :=
  [1481, 1871, 2081, 3251, 3461, 5651, 9431, 13001,
   15641, 15731, 16061, 18041, 18911, 19421, 21011, 22271,
   25301, 31721, 34841, 43781, 51341, 55331, 62981, 67211,
   69491]

def qualifyingChunk1 : List ℕ :=
  [72221, 77261, 79691, 81041, 82721, 88811, 97841, 99131,
   101111, 109841, 116531, 119291, 122201, 135461, 144161, 157271,
   165701, 166841, 171161, 187631, 194861, 195731, 201491, 201821,
   217361]

def qualifyingChunk2 : List ℕ :=
  [225341, 240041, 243701, 247601, 247991, 257861, 260411, 266681,
   268811, 276041, 284741, 285281, 294311, 295871, 299471, 300491,
   301991, 326141, 334421, 340931, 346391, 347981, 354251, 358901,
   361211]

def qualifyingChunk3 : List ℕ :=
  [375251, 388691, 389561, 392261, 394811, 397541, 397751, 402131,
   402761, 412031, 419051, 420851, 427241, 442571, 444341, 452531,
   463451, 465161, 467471, 470081, 477011, 490571, 495611, 500231,
   510611]

def qualifyingChunk4 : List ℕ :=
  [518801, 536441, 536771, 539501, 549161, 559211, 563411, 570041,
   572651, 585911, 594821, 597671, 607301, 622241, 626621, 632081,
   632321, 633461, 633791, 654161, 657491, 661091, 663581, 664661,
   666431]

def qualifyingChunk5 : List ℕ :=
  [680291, 681251, 691721, 705161, 715151, 734471, 736361, 739391,
   768191, 773021, 795791, 803441, 814061, 822161, 823721, 829721,
   833711, 837071, 845981, 854921, 855731, 857951, 875261, 876011,
   881471]

def qualifyingChunk6 : List ℕ :=
  [889871, 907391, 930071, 938051, 946661, 954971, 958541, 959471,
   976301, 978071, 983441, 1002341, 1003361, 1006301, 1006331, 1008851,
   1015361, 1022381, 1022501, 1023941, 1027751, 1043591, 1063961, 1065011,
   1068251]

def qualifyingChunk7 : List ℕ :=
  [1068701, 1091261, 1093061, 1093991, 1100831, 1117601, 1117811, 1118861,
   1120541, 1121831, 1122131, 1126661, 1137881, 1146791, 1155611, 1156031,
   1157831, 1163711, 1167701, 1168241, 1170131, 1172021, 1172531, 1173581,
   1182281]

def qualifyingStarts : List ℕ :=
  qualifyingChunk0 ++ qualifyingChunk1 ++ qualifyingChunk2 ++ qualifyingChunk3 ++ qualifyingChunk4 ++ qualifyingChunk5 ++ qualifyingChunk6 ++ qualifyingChunk7

/-- Successive witnesses covering every integer from 821 through 1,182,281. -/
def coverStarts : List ℕ := [
  1481, 2081, 3461, 5651, 9431, 18041, 34841, 69491, 135461,
  268811, 536771, 1068701, 1210871]

end A401787

namespace A401787

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem qualifyingChunk0_checked :
    (qualifyingChunk0.all (fun q => decide (q < 1182282) && quadCheck q)) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem qualifyingChunk1_checked :
    (qualifyingChunk1.all (fun q => decide (q < 1182282) && quadCheck q)) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem qualifyingChunk2_checked :
    (qualifyingChunk2.all (fun q => decide (q < 1182282) && quadCheck q)) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem qualifyingChunk3_checked :
    (qualifyingChunk3.all (fun q => decide (q < 1182282) && quadCheck q)) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem qualifyingChunk4_checked :
    (qualifyingChunk4.all (fun q => decide (q < 1182282) && quadCheck q)) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem qualifyingChunk5_checked :
    (qualifyingChunk5.all (fun q => decide (q < 1182282) && quadCheck q)) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem qualifyingChunk6_checked :
    (qualifyingChunk6.all (fun q => decide (q < 1182282) && quadCheck q)) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem qualifyingChunk7_checked :
    (qualifyingChunk7.all (fun q => decide (q < 1182282) && quadCheck q)) = true := by
  decide +kernel

theorem qualifyingStarts_checked :
    (qualifyingStarts.all (fun q => decide (q < 1182282) && quadCheck q)) = true := by
  simp only [qualifyingStarts, List.all_append, Bool.and_self,
    qualifyingChunk0_checked, qualifyingChunk1_checked, qualifyingChunk2_checked, qualifyingChunk3_checked,
    qualifyingChunk4_checked, qualifyingChunk5_checked, qualifyingChunk6_checked, qualifyingChunk7_checked]

end A401787

namespace A401787

open OMA.S_oeis_a401787

local instance : DecidablePred IsPrimeQuadruplet := fun q => by
  unfold IsPrimeQuadruplet
  infer_instance

private theorem prime_mod_ne_zero {p m : ℕ} (hp : p.Prime) (hm : 1 < m)
    (hlt : m < p) : p % m ≠ 0 := by
  intro hzero
  rcases hp.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hzero) with h | h <;> omega

private theorem wheel_residue (r : Fin 30) :
    r.val % 2 ≠ 0 → r.val % 3 ≠ 0 → (r.val + 2) % 3 ≠ 0 →
    r.val % 5 ≠ 0 → (r.val + 2) % 5 ≠ 0 → (r.val + 6) % 5 ≠ 0 →
    (r.val + 8) % 5 ≠ 0 → r.val = 11 := by
  intro h2 h3 h32 h5 h52 h56 h58
  have hr := r.isLt
  first
  | omega
  | interval_cases hrval : r.val <;> omega

private theorem quadruplet_mod_30 {q : ℕ} (hq : 5 < q) (hp : IsPrimeQuadruplet q) :
    q % 30 = 11 := by
  unfold IsPrimeQuadruplet at hp
  obtain ⟨hp0, hp2, hp6, hp8⟩ := hp
  have hshift {m : ℕ} (a : ℕ) (hm : m ∣ 30) : (q % 30 + a) % m = (q + a) % m := by
    calc
      (q % 30 + a) % m = ((q % 30) % m + a % m) % m := Nat.add_mod _ _ _
      _ = (q % m + a % m) % m := by rw [Nat.mod_mod_of_dvd q hm]
      _ = (q + a) % m := (Nat.add_mod _ _ _).symm
  have hbase {m : ℕ} (hm : 1 < m) (hm5 : m ≤ 5) (hm30 : m ∣ 30) :
      (q % 30) % m ≠ 0 := by
    rw [Nat.mod_mod_of_dvd q hm30]
    exact prime_mod_ne_zero hp0 hm (hm5.trans_lt hq)
  have hother {m a : ℕ} (hm : 1 < m) (hm5 : m ≤ 5) (hm30 : m ∣ 30)
      (ha : (q + a).Prime) : (q % 30 + a) % m ≠ 0 := by
    rw [hshift a hm30]
    exact prime_mod_ne_zero ha hm (by omega)
  exact wheel_residue ⟨q % 30, Nat.mod_lt _ (by decide)⟩
    (hbase (by decide) (by decide) (by decide))
    (hbase (by decide) (by decide) (by decide))
    (hother (by decide) (by decide) (by decide) hp2)
    (hbase (by decide) (by decide) (by decide))
    (hother (by decide) (by decide) (by decide) hp2)
    (hother (by decide) (by decide) (by decide) hp6)
    (hother (by decide) (by decide) (by decide) hp8)

private theorem quadruplets_below_six : ∀ q : Fin 6,
    IsPrimeQuadruplet q.val → q.val = 5 := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem quadruplets_on_small_wheel : ∀ j : Fin 27,
    IsPrimeQuadruplet (30 * j.val + 11) → j.val = 0 ∨ j.val = 3 ∨ j.val = 6 := by
  decide +kernel

private theorem quadruplet_below_821 {q : ℕ} (hbound : q < 821) (hp : IsPrimeQuadruplet q) :
    q = 5 ∨ q = 11 ∨ q = 101 ∨ q = 191 := by
  by_cases hsmall : q < 6
  · exact Or.inl (quadruplets_below_six ⟨q, hsmall⟩ hp)
  · have hresidue := quadruplet_mod_30 (by omega : 5 < q) hp
    have hform : q = 30 * (q / 30) + 11 := by
      have h := Nat.mod_add_div q 30
      rw [hresidue] at h
      omega
    have hi : q / 30 < 27 := by omega
    have hp' : IsPrimeQuadruplet (30 * (q / 30) + 11) := by rwa [← hform]
    have hc := quadruplets_on_small_wheel ⟨q / 30, hi⟩ hp'
    change q / 30 = 0 ∨ q / 30 = 3 ∨ q / 30 = 6 at hc
    omega

private theorem count_below_821 : Nat.count IsPrimeQuadruplet 821 ≤ 4 := by
  rw [Nat.count_eq_card_filter_range]
  have hsub : (Finset.range 821).filter IsPrimeQuadruplet ⊆ ({5, 11, 101, 191} : Finset ℕ) := by
    intro q hq
    obtain ⟨hqr, hp⟩ := Finset.mem_filter.mp hq
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      quadruplet_below_821 (Finset.mem_range.mp hqr) hp
  have hcard : ({5, 11, 101, 191} : Finset ℕ).card = 4 := by decide +kernel
  have hle := Finset.card_le_card hsub
  rwa [hcard] at hle

private theorem qualifyingStarts_length : qualifyingStarts.length = 200 := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem qualifyingStarts_chain : List.IsChain (· < ·) qualifyingStarts := by
  decide +kernel

/-- A distinct certified list bounds the counting function from below. -/
private theorem count_of_qualifyingStarts : 200 ≤ Nat.count IsPrimeQuadruplet 1182282 := by
  rw [Nat.count_eq_card_filter_range]
  have hsub : qualifyingStarts.toFinset ⊆ (Finset.range 1182282).filter IsPrimeQuadruplet := by
    intro q hq
    have h := List.all_eq_true.mp qualifyingStarts_checked q (List.mem_toFinset.mp hq)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h.1, quadCheck_sound h.2⟩
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup qualifyingStarts_chain.sortedLT.nodup, qualifyingStarts_length] at hcard
  exact hcard

/-- The indices in the reduction fall inside the certified interval. -/
theorem ordinal_bounds (n : ℕ) (hlo : 5 ≤ n) (hhi : n ≤ 200) :
    821 ≤ A007530 n ∧ A007530 n ≤ 1182281 := by
  have hfirstIndex : 4 ≤ n - 1 := by omega
  have hlastIndex : n - 1 < 200 := by omega
  have hindex : n - 1 < Nat.count IsPrimeQuadruplet 1182282 :=
    hlastIndex.trans_le count_of_qualifyingStarts
  have hupper : A007530 n < 1182282 := by
    exact Nat.nth_lt_of_lt_count hindex
  have hcount : Nat.count IsPrimeQuadruplet (A007530 n + 1) = (n - 1) + 1 := by
    unfold A007530
    apply Nat.count_nth_succ
    intro hf
    exact hindex.trans_le (Nat.count_le_card hf 1182282)
  refine ⟨?_, Nat.le_of_lt_succ hupper⟩
  by_contra hlow
  have hbefore : A007530 n + 1 ≤ 821 := Nat.succ_le_of_lt (lt_of_not_ge hlow)
  have hcountLe := Nat.count_monotone IsPrimeQuadruplet hbefore
  rw [hcount] at hcountLe
  have hfive : 5 ≤ (n - 1) + 1 := Nat.succ_le_succ hfirstIndex
  exact (by decide : ¬ 5 ≤ (4 : ℕ)) (hfive.trans (hcountLe.trans count_below_821))

end A401787

namespace A401787

open OMA.S_oeis_a401787

/-- Each listed witness covers from the current start up to eight below itself, exclusively. -/
private def checkWindows (finish : ℕ) : ℕ → List ℕ → Bool
  | start, [] => decide (finish < start)
  | start, q :: qs =>
      quadCheck q &&
        (decide (start + 8 < q ∧ q < 2 * (start + 8)) && checkWindows finish (q - 8) qs)

private theorem checkWindows_sound {finish start : ℕ} {qs : List ℕ}
    (h : checkWindows finish start qs = true) (p : ℕ) (hstart : start ≤ p) (hend : p ≤ finish) :
    ∃ q : ℕ, p + 8 < q ∧ q < 2 * (p + 8) ∧ IsPrimeQuadruplet q := by
  induction qs generalizing start with
  | nil =>
    simp only [checkWindows, decide_eq_true_eq] at h
    omega
  | cons q qs ih =>
    simp only [checkWindows, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hquad, ⟨_, hqhi⟩, hnext⟩ := h
    by_cases hpq : p + 8 < q
    · exact ⟨q, hpq, by omega, quadCheck_sound hquad⟩
    · exact ih hnext (by omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem check_cover : checkWindows 1182281 821 coverStarts = true := by
  decide +kernel

theorem exists_next_quadruplet (p : ℕ) (hlo : 821 ≤ p) (hhi : p ≤ 1182281) :
    ∃ q : ℕ, p + 8 < q ∧ q < 2 * (p + 8) ∧ IsPrimeQuadruplet q :=
  checkWindows_sound check_cover p hlo hhi

end A401787

theorem OMA.solution : OMA.R_oeis_a401787_R1.H1 := by
  intro n hn h200
  let p := OMA.S_oeis_a401787.A007530 n
  obtain ⟨hlo, hhi⟩ := A401787.ordinal_bounds n hn h200
  obtain ⟨q, hpq, hqp, hquad⟩ := A401787.exists_next_quadruplet p hlo hhi
  let candidates := {q : ℕ | p + 8 < q ∧ q < 2 * (p + 8) ∧ OMA.S_oeis_a401787.IsPrimeQuadruplet q}
  have hfinite : candidates.Finite :=
    (Set.finite_lt_nat (2 * (p + 8))).subset (fun _ hq => hq.2.1)
  exact (Set.ncard_pos hfinite).2 ⟨q, hpq, hqp, hquad⟩
