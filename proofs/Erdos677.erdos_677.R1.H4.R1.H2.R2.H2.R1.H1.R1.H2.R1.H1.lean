import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H2_R1_H1_R1_H2_R1
import Mathlib

-- Open Frontier zero-subgoal proof leaf for OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H2_R1_H1_R1_H2_R1.H1
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H2_R1_H1_R1_H2_R1.H1
-- FormalConjectures commit: 9097e2f90e66d2f6244209cb1c07f7120d17ec53
-- Lean version: 4.33.1
-- Credit: Ethan Cheung (@Ethan-prog-netizen)

/-!
Erdos Problem 677 upstream leaf proof (`Erdos677.erdos_677.R1.H4.R1.H2.R2.H2.R1.H1.R1.H2.R1.H1`,
targeting `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H2_R1_H1_R1_H2_R1.H1`):

Unconditionally proves that for all `m n k : ℕ` with `100 <= k < 500`, `m < 324 * k`,
`n + k <= m`, and `(∀ p, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k)`, we have
`Finset.lcmInterval m k ≠ Finset.lcmInterval n k`.

Pure-`Nat` prime-ladder proof with `decide +kernel`:
1. Since `100 <= k < 500`, `m < 324 * k`, and `n + k <= m`, we have `100 <= m < 162000`.
2. Since every prime gap below `162150` is at most `86 < 100`, a greedy 893-prime
   ladder from `100` to `162143` covers `[100, 162000)` in 15 chunks of up to 60 primes.
3. On every step `(a, b)`, `b` is prime and `b <= a + max 100 (a / 324 + 1)`, so every
   `m in [a, b)` satisfies `m < b <= m + k`, giving `b | Finset.lcmInterval m k`,
   which contradicts `b <= n + k <= m`.
4. Every chunk is verified directly in the Lean kernel by `decide +kernel`.
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_Proof

private def noDivFrom (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if n < d * d then true
    else if n % d = 0 then false
    else noDivFrom n (d + 2) fuel

private def isPrimeFast (n : ℕ) : Bool :=
  if n < 2 then false
  else if n = 2 then true
  else if n % 2 = 0 then false
  else noDivFrom n 3 205

private lemma noDivFrom_sound (n : ℕ) :
    ∀ (fuel d : ℕ), noDivFrom n d fuel = true →
      d % 2 = 1 →
      n < (d + 2 * fuel) * (d + 2 * fuel) →
      ∀ j : ℕ, d ≤ j → j * j ≤ n → j % 2 = 1 → n % j ≠ 0
  | 0, d, _, _, hbound, j, hdj, hjn, _ => by
    have hsq : d * d ≤ j * j := Nat.mul_le_mul hdj hdj
    have h0 : d + 2 * 0 = d := by omega
    rw [h0] at hbound
    omega
  | fuel + 1, d, h, hd_odd, hbound, j, hdj, hjn, hj_odd => by
    simp only [noDivFrom] at h
    by_cases hlt : n < d * d
    · rw [if_pos hlt] at h
      have hsq : d * d ≤ j * j := Nat.mul_le_mul hdj hdj
      omega
    by_cases hdiv : n % d = 0
    · rw [if_neg hlt, if_pos hdiv] at h
      cases h
    rw [if_neg hlt, if_neg hdiv] at h
    · by_cases hjeq : j = d
      · subst hjeq
        exact hdiv
      · have hdj2 : d + 2 ≤ j := by omega
        have hbound' : n < (d + 2 + 2 * fuel) * (d + 2 + 2 * fuel) := by
          have heq : d + 2 + 2 * fuel = d + 2 * (fuel + 1) := by omega
          rw [heq]
          exact hbound
        exact noDivFrom_sound n fuel (d + 2) h (by omega) hbound' j hdj2 hjn hj_odd

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 163000) (h : isPrimeFast n = true) :
    n.Prime := by
  simp only [isPrimeFast] at h
  by_cases hlt2 : n < 2
  · rw [if_pos hlt2] at h
    cases h
  by_cases heq2 : n = 2
  · subst heq2
    exact Nat.prime_two
  by_cases heven : n % 2 = 0
  · rw [if_neg hlt2, if_neg heq2, if_pos heven] at h
    cases h
  rw [if_neg hlt2, if_neg heq2, if_neg heven] at h
  · have hn3 : 3 ≤ n := by omega
    have hbound : n < (3 + 2 * 205) * (3 + 2 * 205) := by omega
    have hnodiv := noDivFrom_sound n 205 3 h (by omega) hbound
    set p := n.minFac with hp_def
    have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ n := Nat.minFac_dvd n
    have hp_le : p ≤ n := Nat.le_of_dvd (by omega) hp_dvd
    by_cases hpeq : p = n
    · rw [← hpeq]
      exact hp_prime
    · exfalso
      rcases hp_dvd with ⟨q, hnq⟩
      have hp2 : 2 ≤ p := hp_prime.two_le
      have hq2 : 2 ≤ q := by
        by_contra hqlt
        have hq01 : q = 0 ∨ q = 1 := by omega
        rcases hq01 with rfl | rfl
        · simp at hnq
          omega
        · simp at hnq
          exact hpeq hnq.symm
      have hp_le_q : p ≤ q :=
        Nat.minFac_le_of_dvd hq2 ⟨p, by rw [Nat.mul_comm]; exact hnq⟩
      have hpsq : p * p ≤ n := by
        calc p * p ≤ p * q := Nat.mul_le_mul_left p hp_le_q
          _ = n := hnq.symm
      by_cases hp_is_2 : p = 2
      · have h2dvd : 2 ∣ n := hp_is_2 ▸ Nat.minFac_dvd n
        exact heven (Nat.mod_eq_zero_of_dvd h2dvd)
      · have hp_odd : p % 2 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
          · exfalso
            have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
            rcases hp_prime.eq_one_or_self_of_dvd 2 h2p with h21 | h2p_eq
            · omega
            · exact hp_is_2 h2p_eq.symm
          · exact h1
        have hnp : n % p = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
        exact hnodiv p (by omega) hpsq hp_odd hnp

private def checkStep (a b : ℕ) : Bool :=
  decide (a < b) && decide (b < 163000) && isPrimeFast b &&
    (decide (b ≤ a + 100) || decide (b ≤ a + (a / 324 + 1)))

private lemma checkStep_sound {a b m n k : ℕ}
    (h : checkStep a b = true)
    (hk100 : 100 ≤ k) (hm_lt : m < 324 * k) (hm : n + k ≤ m)
    (ham : a ≤ m) (hmb : m < b)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  simp only [checkStep, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    and_assoc] at h
  rcases h with ⟨hab, hb_lt, hb_prime_b, hbranch⟩
  have hb_prime : b.Prime := isPrimeFast_sound hb_lt hb_prime_b
  have hbk : b ≤ m + k := by
    rcases hbranch with h100 | hdiv
    · omega
    · omega
  exfalso
  have hb_mem : b ∈ Finset.Ioc m (m + k) := Finset.mem_Ioc.mpr ⟨hmb, hbk⟩
  have hb_dvd : b ∣ Finset.lcmInterval m k :=
    dvd_trans (dvd_refl b) (by unfold Finset.lcmInterval; exact Finset.dvd_lcm hb_mem)
  have hb_le : b ≤ n + k := hsmooth b hb_prime hb_dvd
  omega

private def checkChunk : ℕ → List ℕ → ℕ → Bool
  | cur, [], target => decide (target ≤ cur)
  | cur, b :: rest, target => checkStep cur b && checkChunk b rest target

private lemma checkChunk_sound :
    ∀ (xs : List ℕ) (cur target : ℕ),
      checkChunk cur xs target = true →
      ∀ (m n k : ℕ),
        100 ≤ k → m < 324 * k → n + k ≤ m →
        cur ≤ m → m < target →
        (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
        Finset.lcmInterval m k ≠ Finset.lcmInterval n k
  | [], cur, target, h, m, n, k, _, _, _, hcur, htarget, _ => by
    simp only [checkChunk, decide_eq_true_eq] at h
    omega
  | b :: rest, cur, target, h, m, n, k, hk100, hm_lt, hm, hcur, htarget, hsmooth => by
    simp only [checkChunk, Bool.and_eq_true] at h
    by_cases hmb : m < b
    · exact checkStep_sound h.1 hk100 hm_lt hm hcur hmb hsmooth
    · exact checkChunk_sound rest b target h.2 m n k hk100 hm_lt hm (by omega) htarget hsmooth

private def chunk0 : List ℕ :=
[
  199, 293, 389, 487, 587, 683, 773, 863, 953, 1051,
  1151, 1249, 1327, 1427, 1523, 1621, 1721, 1811, 1907, 2003,
  2099, 2179, 2273, 2371, 2467, 2557, 2657, 2753, 2851, 2939,
  3037, 3137, 3229, 3329, 3413, 3511, 3607, 3701, 3797, 3889,
  3989, 4079, 4177, 4273, 4373, 4463, 4561, 4657, 4751, 4831,
  4931, 5023, 5119, 5209, 5309, 5407, 5507, 5591, 5689, 5783
]
private lemma cert_chunk0 : checkChunk 100 chunk0 5783 = true := by
  decide +kernel
private def chunk1 : List ℕ :=
[
  5881, 5981, 6079, 6173, 6271, 6367, 6451, 6551, 6637, 6737,
  6833, 6917, 7013, 7109, 7207, 7307, 7393, 7489, 7589, 7687,
  7759, 7853, 7951, 8039, 8123, 8221, 8317, 8389, 8467, 8563,
  8663, 8761, 8861, 8951, 9049, 9137, 9227, 9323, 9421, 9521,
  9619, 9719, 9817, 9907, 10007, 10103, 10193, 10289, 10369, 10463,
  10559, 10657, 10753, 10853, 10949, 11047, 11131, 11213, 11311, 11411
]
private lemma cert_chunk1 : checkChunk 5783 chunk1 11411 = true := by
  decide +kernel
private def chunk2 : List ℕ :=
[
  11503, 11597, 11689, 11789, 11887, 11987, 12073, 12163, 12263, 12347,
  12437, 12527, 12619, 12713, 12809, 12907, 13007, 13103, 13187, 13267,
  13367, 13463, 13553, 13649, 13729, 13829, 13921, 14011, 14107, 14207,
  14303, 14401, 14489, 14563, 14657, 14753, 14851, 14951, 15031, 15131,
  15227, 15319, 15413, 15511, 15607, 15683, 15773, 15859, 15959, 16057,
  16141, 16231, 16319, 16417, 16493, 16573, 16673, 16763, 16843, 16943
]
private lemma cert_chunk2 : checkChunk 11411 chunk2 16943 = true := by
  decide +kernel
private def chunk3 : List ℕ :=
[
  17041, 17137, 17231, 17327, 17419, 17519, 17609, 17707, 17807, 17903,
  17989, 18089, 18181, 18269, 18367, 18461, 18553, 18637, 18731, 18803,
  18899, 18979, 19079, 19163, 19259, 19333, 19433, 19531, 19609, 19709,
  19801, 19891, 19991, 20089, 20183, 20269, 20369, 20443, 20543, 20641,
  20731, 20809, 20903, 21001, 21101, 21193, 21283, 21383, 21481, 21577,
  21673, 21773, 21871, 21961, 22051, 22147, 22247, 22343, 22441, 22541
]
private lemma cert_chunk3 : checkChunk 16943 chunk3 22541 = true := by
  decide +kernel
private def chunk4 : List ℕ :=
[
  22639, 22739, 22817, 22907, 23003, 23099, 23197, 23297, 23371, 23459,
  23557, 23633, 23719, 23819, 23917, 24007, 24107, 24203, 24281, 24379,
  24473, 24571, 24671, 24767, 24859, 24953, 25037, 25127, 25219, 25309,
  25409, 25471, 25561, 25657, 25747, 25847, 25943, 26041, 26141, 26237,
  26321, 26417, 26513, 26597, 26693, 26783, 26881, 26981, 27077, 27143,
  27241, 27337, 27437, 27529, 27617, 27701, 27799, 27893, 27983, 28081
]
private lemma cert_chunk4 : checkChunk 22541 chunk4 28081 = true := by
  decide +kernel
private def chunk5 : List ℕ :=
[
  28181, 28279, 28351, 28447, 28547, 28643, 28729, 28817, 28909, 29009,
  29101, 29201, 29297, 29389, 29483, 29581, 29671, 29761, 29851, 29947,
  30047, 30139, 30223, 30323, 30403, 30497, 30593, 30689, 30781, 30881,
  30977, 31069, 31159, 31259, 31357, 31397, 31489, 31583, 31667, 31751,
  31849, 31907, 32003, 32099, 32191, 32261, 32359, 32443, 32537, 32633,
  32719, 32803, 32887, 32987, 33083, 33181, 33247, 33349, 33427, 33529
]
private lemma cert_chunk5 : checkChunk 28081 chunk5 33529 = true := by
  decide +kernel
private def chunk6 : List ℕ :=
[
  33629, 33721, 33811, 33911, 33997, 34061, 34159, 34261, 34367, 34471,
  34549, 34651, 34757, 34849, 34949, 35053, 35159, 35267, 35363, 35461,
  35569, 35677, 35771, 35879, 35983, 36083, 36191, 36299, 36389, 36497,
  36607, 36713, 36821, 36931, 37039, 37139, 37253, 37363, 37463, 37579,
  37693, 37799, 37907, 38011, 38119, 38237, 38351, 38461, 38569, 38677,
  38791, 38903, 39023, 39139, 39251, 39373, 39461, 39581, 39703, 39821
]
private lemma cert_chunk6 : checkChunk 33529 chunk6 39821 = true := by
  decide +kernel
private def chunk7 : List ℕ :=
[
  39937, 40039, 40163, 40283, 40387, 40507, 40627, 40751, 40867, 40993,
  41117, 41243, 41357, 41479, 41603, 41729, 41851, 41981, 42101, 42227,
  42349, 42473, 42589, 42719, 42841, 42967, 43093, 43223, 43331, 43457,
  43591, 43721, 43853, 43987, 44123, 44257, 44389, 44519, 44657, 44789,
  44927, 45061, 45197, 45337, 45439, 45569, 45707, 45841, 45979, 46103,
  46237, 46351, 46489, 46633, 46771, 46901, 47041, 47161, 47303, 47441
]
private lemma cert_chunk7 : checkChunk 39821 chunk7 47441 = true := by
  decide +kernel
private def chunk8 : List ℕ :=
[
  47581, 47717, 47857, 47981, 48121, 48259, 48407, 48541, 48679, 48823,
  48973, 49123, 49261, 49411, 49559, 49711, 49853, 49999, 50153, 50291,
  50441, 50593, 50741, 50893, 51047, 51203, 51361, 51517, 51673, 51829,
  51977, 52127, 52267, 52391, 52553, 52711, 52861, 53017, 53173, 53327,
  53479, 53639, 53791, 53951, 54101, 54251, 54419, 54583, 54751, 54919,
  55079, 55249, 55411, 55579, 55733, 55903, 56053, 56209, 56383, 56543
]
private lemma cert_chunk8 : checkChunk 47441 chunk8 56543 = true := by
  decide +kernel
private def chunk9 : List ℕ :=
[
  56713, 56873, 57047, 57223, 57397, 57571, 57737, 57901, 58073, 58243,
  58417, 58579, 58757, 58937, 59119, 59281, 59453, 59629, 59809, 59981,
  60167, 60353, 60539, 60719, 60901, 61057, 61231, 61417, 61603, 61781,
  61967, 62143, 62327, 62507, 62687, 62873, 63067, 63247, 63443, 63629,
  63823, 64019, 64217, 64403, 64601, 64793, 64969, 65167, 65357, 65557,
  65731, 65929, 66109, 66301, 66499, 66701, 66889, 67079, 67273, 67481
]
private lemma cert_chunk9 : checkChunk 56543 chunk9 67481 = true := by
  decide +kernel
private def chunk10 : List ℕ :=
[
  67679, 67883, 68087, 68281, 68491, 68699, 68909, 69119, 69317, 69499,
  69709, 69911, 70123, 70327, 70537, 70753, 70969, 71171, 71389, 71597,
  71809, 72031, 72253, 72469, 72689, 72911, 73133, 73351, 73571, 73783,
  73999, 74219, 74449, 74653, 74873, 75083, 75307, 75539, 75773, 76003,
  76231, 76463, 76697, 76919, 77153, 77383, 77621, 77849, 78079, 78317,
  78553, 78791, 79031, 79273, 79493, 79699, 79943, 80177, 80407, 80651
]
private lemma cert_chunk10 : checkChunk 67481 chunk10 80651 = true := by
  decide +kernel
private def chunk11 : List ℕ :=
[
  80897, 81131, 81373, 81619, 81869, 82073, 82307, 82561, 82813, 83063,
  83311, 83563, 83813, 84067, 84319, 84559, 84811, 85061, 85313, 85577,
  85837, 86083, 86341, 86599, 86861, 87121, 87383, 87649, 87917, 88177,
  88427, 88681, 88951, 89213, 89477, 89753, 90031, 90289, 90547, 90823,
  91099, 91381, 91639, 91921, 92203, 92479, 92761, 93047, 93329, 93607,
  93893, 94169, 94447, 94727, 95009, 95287, 95581, 95873, 96167, 96461
]
private lemma cert_chunk11 : checkChunk 80651 chunk11 96461 = true := by
  decide +kernel
private def chunk12 : List ℕ :=
[
  96757, 97039, 97327, 97613, 97883, 98179, 98479, 98779, 99083, 99377,
  99679, 99971, 100279, 100559, 100853, 101161, 101467, 101771, 102079, 102367,
  102679, 102983, 103291, 103591, 103903, 104207, 104527, 104849, 105173, 105491,
  105817, 106129, 106453, 106781, 107101, 107377, 107699, 108023, 108347, 108677,
  109013, 109331, 109663, 109987, 110323, 110651, 110989, 111323, 111667, 111997,
  112339, 112663, 113011, 113359, 113683, 114031, 114377, 114713, 115067, 115421
]
private lemma cert_chunk12 : checkChunk 96461 chunk12 115421 = true := by
  decide +kernel
private def chunk13 : List ℕ :=
[
  115777, 116131, 116483, 116833, 117193, 117541, 117899, 118259, 118621, 118973,
  119321, 119689, 120049, 120413, 120779, 121151, 121523, 121889, 122263, 122611,
  122971, 123341, 123719, 124097, 124477, 124853, 125231, 125617, 126001, 126359,
  126743, 127133, 127507, 127877, 128257, 128629, 129023, 129419, 129803, 130201,
  130589, 130987, 131381, 131783, 132173, 132547, 132953, 133351, 133733, 134129,
  134513, 134923, 135329, 135743, 136139, 136559, 136979, 137399, 137803, 138209
]
private lemma cert_chunk13 : checkChunk 115421 chunk13 138209 = true := by
  decide +kernel
private def chunk14 : List ℕ :=
[
  138629, 139033, 139459, 139883, 140297, 140731, 141161, 141587, 142019, 142453,
  142873, 143291, 143729, 144173, 144611, 145043, 145487, 145933, 146383, 146833,
  147283, 147727, 148171, 148627, 149077, 149533, 149993, 150439, 150901, 151357,
  151817, 152267, 152729, 153191, 153649, 154111, 154579, 155047, 155521, 155921,
  156371, 156841, 157321, 157799, 158269, 158749, 159233, 159721, 160207, 160697,
  161167, 161659, 162143
]
private lemma cert_chunk14 : checkChunk 138209 chunk14 162000 = true := by
  decide +kernel

private lemma erdos_677_k_100_to_499 (m n k : ℕ)
    (hk100 : 100 ≤ k) (hk500 : k < 500) (hm_lt : m < 324 * k) (hm : n + k ≤ m)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  have hm162000 : m < 162000 := by omega
  by_cases hm0 : m < 5783
  · exact checkChunk_sound chunk0 100 5783 cert_chunk0
      m n k hk100 hm_lt hm (by omega) hm0 hsmooth
  ·
    by_cases hm1 : m < 11411
    · exact checkChunk_sound chunk1 5783 11411 cert_chunk1
        m n k hk100 hm_lt hm (by omega) hm1 hsmooth
    ·
      by_cases hm2 : m < 16943
      · exact checkChunk_sound chunk2 11411 16943 cert_chunk2
          m n k hk100 hm_lt hm (by omega) hm2 hsmooth
      ·
        by_cases hm3 : m < 22541
        · exact checkChunk_sound chunk3 16943 22541 cert_chunk3
            m n k hk100 hm_lt hm (by omega) hm3 hsmooth
        ·
          by_cases hm4 : m < 28081
          · exact checkChunk_sound chunk4 22541 28081 cert_chunk4
              m n k hk100 hm_lt hm (by omega) hm4 hsmooth
          ·
            by_cases hm5 : m < 33529
            · exact checkChunk_sound chunk5 28081 33529 cert_chunk5
                m n k hk100 hm_lt hm (by omega) hm5 hsmooth
            ·
              by_cases hm6 : m < 39821
              · exact checkChunk_sound chunk6 33529 39821 cert_chunk6
                  m n k hk100 hm_lt hm (by omega) hm6 hsmooth
              ·
                by_cases hm7 : m < 47441
                · exact checkChunk_sound chunk7 39821 47441 cert_chunk7
                    m n k hk100 hm_lt hm (by omega) hm7 hsmooth
                ·
                  by_cases hm8 : m < 56543
                  · exact checkChunk_sound chunk8 47441 56543 cert_chunk8
                      m n k hk100 hm_lt hm (by omega) hm8 hsmooth
                  ·
                    by_cases hm9 : m < 67481
                    · exact checkChunk_sound chunk9 56543 67481 cert_chunk9
                        m n k hk100 hm_lt hm (by omega) hm9 hsmooth
                    ·
                      by_cases hm10 : m < 80651
                      · exact checkChunk_sound chunk10 67481 80651 cert_chunk10
                          m n k hk100 hm_lt hm (by omega) hm10 hsmooth
                      ·
                        by_cases hm11 : m < 96461
                        · exact checkChunk_sound chunk11 80651 96461 cert_chunk11
                            m n k hk100 hm_lt hm (by omega) hm11 hsmooth
                        ·
                          by_cases hm12 : m < 115421
                          · exact checkChunk_sound chunk12 96461 115421 cert_chunk12
                              m n k hk100 hm_lt hm (by omega) hm12 hsmooth
                          ·
                            by_cases hm13 : m < 138209
                            · exact checkChunk_sound chunk13 115421 138209 cert_chunk13
                                m n k hk100 hm_lt hm (by omega) hm13 hsmooth
                            ·
                              exact checkChunk_sound chunk14 138209 162000 cert_chunk14
                                m n k hk100 hm_lt hm (by omega) hm162000 hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H2_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H2_R1_H1_R1_H2_R1.H1
  try dsimp only
  intro m n k hk100 hk500 hm_lt hm hsmooth
  exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_Proof.erdos_677_k_100_to_499
    m n k hk100 hk500 hm_lt hm hsmooth
