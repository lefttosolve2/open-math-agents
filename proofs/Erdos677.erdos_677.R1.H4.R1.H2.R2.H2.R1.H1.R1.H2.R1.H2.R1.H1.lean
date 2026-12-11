import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Open Frontier zero-subgoal proof leaf for OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1
-- FormalConjectures commit: 9097e2f90e66d2f6244209cb1c07f7120d17ec53
-- Lean version: 4.33.1
-- Credit: Ethan Cheung (@Ethan-prog-netizen)

/-!
Erdos Problem 677 upstream leaf proof (`Erdos677.erdos_677.R1.H4.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1`,
targeting `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1`):

Unconditionally proves that for all `m n k : ℕ` with `500 <= k < 2000`, `m < 324 * k`,
`n + k <= m`, and `(∀ p, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k)`, we have
`Finset.lcmInterval m k ≠ Finset.lcmInterval n k`.

Pure-`Nat` prime-ladder proof with `decide +kernel`:
1. Since `500 <= k < 2000`, `m < 324 * k`, and `n + k <= m`, we have `500 <= m < 648000`.
2. Since every prime gap below `650000` is at most `114 < 500`, a greedy 784-prime
   ladder from `500` to `649751` covers `[500, 648000)` in 23 chunks of up to 35 primes.
3. On every step `(a, b)`, `b` is prime and `b <= a + max 500 (a / 324 + 1)`, so every
   `m in [a, b)` satisfies `m < b <= m + k`, giving `b | Finset.lcmInterval m k`,
   which contradicts `b <= n + k <= m`.
4. Every chunk is verified directly in the Lean kernel by `decide +kernel`.
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_Proof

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
  else noDivFrom n 3 405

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

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 650000) (h : isPrimeFast n = true) :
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
    have hbound : n < (3 + 2 * 405) * (3 + 2 * 405) := by omega
    have hnodiv := noDivFrom_sound n 405 3 h (by omega) hbound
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
  decide (a < b) && decide (b < 650000) && isPrimeFast b &&
    (decide (b ≤ a + 500) || decide (b ≤ a + (a / 324 + 1)))

private lemma checkStep_sound {a b m n k : ℕ}
    (h : checkStep a b = true)
    (hk500 : 500 ≤ k) (hm_lt : m < 324 * k) (hm : n + k ≤ m)
    (ham : a ≤ m) (hmb : m < b)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  simp only [checkStep, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    and_assoc] at h
  rcases h with ⟨hab, hb_lt, hb_prime_b, hbranch⟩
  have hb_prime : b.Prime := isPrimeFast_sound hb_lt hb_prime_b
  have hbk : b ≤ m + k := by
    rcases hbranch with h500 | hdiv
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
        500 ≤ k → m < 324 * k → n + k ≤ m →
        cur ≤ m → m < target →
        (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
        Finset.lcmInterval m k ≠ Finset.lcmInterval n k
  | [], cur, target, h, m, n, k, _, _, _, hcur, htarget, _ => by
    simp only [checkChunk, decide_eq_true_eq] at h
    omega
  | b :: rest, cur, target, h, m, n, k, hk500, hm_lt, hm, hcur, htarget, hsmooth => by
    simp only [checkChunk, Bool.and_eq_true] at h
    by_cases hmb : m < b
    · exact checkStep_sound h.1 hk500 hm_lt hm hcur hmb hsmooth
    · exact checkChunk_sound rest b target h.2 m n k hk500 hm_lt hm (by omega) htarget hsmooth

private def chunk0 : List ℕ :=
[
  997, 1493, 1993, 2477, 2971, 3469, 3967, 4463, 4957, 5449,
  5939, 6427, 6917, 7417, 7907, 8389, 8887, 9377, 9871, 10369,
  10867, 11353, 11839, 12329, 12829, 13327, 13807, 14303, 14797, 15289,
  15787, 16273, 16763, 17257, 17749
]
private lemma cert_chunk0 : checkChunk 500 chunk0 17749 = true := by
  decide +kernel
private def chunk1 : List ℕ :=
[
  18233, 18731, 19231, 19727, 20219, 20719, 21211, 21701, 22193, 22691,
  23189, 23689, 24181, 24677, 25171, 25667, 26161, 26647, 27143, 27631,
  28123, 28621, 29101, 29599, 30097, 30593, 31091, 31583, 32083, 32579,
  33073, 33569, 34061, 34549, 35027
]
private lemma cert_chunk1 : checkChunk 17749 chunk1 35027 = true := by
  decide +kernel
private def chunk2 : List ℕ :=
[
  35527, 36017, 36497, 36997, 37493, 37993, 38461, 38959, 39451, 39937,
  40433, 40933, 41413, 41911, 42409, 42901, 43399, 43891, 44389, 44887,
  45377, 45869, 46351, 46831, 47317, 47809, 48299, 48799, 49297, 49789,
  50287, 50777, 51263, 51749, 52249
]
private lemma cert_chunk2 : checkChunk 35027 chunk2 52249 = true := by
  decide +kernel
private def chunk3 : List ℕ :=
[
  52747, 53239, 53731, 54217, 54713, 55213, 55711, 56209, 56701, 57193,
  57689, 58189, 58687, 59183, 59671, 60169, 60661, 61153, 61651, 62143,
  62639, 63131, 63629, 64123, 64621, 65119, 65617, 66109, 66601, 67079,
  67579, 68071, 68567, 69067, 69557
]
private lemma cert_chunk3 : checkChunk 52249 chunk3 69557 = true := by
  decide +kernel
private def chunk4 : List ℕ :=
[
  70051, 70549, 71039, 71537, 72031, 72503, 72997, 73483, 73973, 74471,
  74959, 75437, 75937, 76423, 76919, 77419, 77899, 78367, 78857, 79357,
  79847, 80347, 80833, 81331, 81817, 82307, 82799, 83299, 83791, 84263,
  84761, 85259, 85751, 86249, 86743
]
private lemma cert_chunk4 : checkChunk 69557 chunk4 86743 = true := by
  decide +kernel
private def chunk5 : List ℕ :=
[
  87223, 87721, 88211, 88681, 89153, 89653, 90149, 90647, 91141, 91639,
  92119, 92593, 93089, 93581, 94079, 94573, 95071, 95569, 96059, 96557,
  97039, 97523, 98017, 98507, 98999, 99497, 99991, 100483, 100981, 101477,
  101977, 102461, 102953, 103451, 103951
]
private lemma cert_chunk5 : checkChunk 86743 chunk5 103951 = true := by
  decide +kernel
private def chunk6 : List ℕ :=
[
  104417, 104917, 105407, 105907, 106397, 106877, 107377, 107873, 108359, 108827,
  109321, 109819, 110311, 110807, 111301, 111799, 112297, 112787, 113287, 113783,
  114281, 114781, 115279, 115777, 116273, 116747, 117241, 117731, 118219, 118717,
  119191, 119689, 120181, 120677, 121171
]
private lemma cert_chunk6 : checkChunk 103951 chunk6 121171 = true := by
  decide +kernel
private def chunk7 : List ℕ :=
[
  121661, 122149, 122611, 123091, 123583, 124067, 124567, 125063, 125551, 126047,
  126547, 127037, 127529, 128021, 128521, 129011, 129509, 130003, 130489, 130987,
  131479, 131969, 132469, 132967, 133451, 133949, 134443, 134923, 135409, 135899,
  136399, 136897, 137393, 137873, 138373
]
private lemma cert_chunk7 : checkChunk 121171 chunk7 138373 = true := by
  decide +kernel
private def chunk8 : List ℕ :=
[
  138869, 139369, 139861, 140351, 140839, 141319, 141811, 142297, 142789, 143287,
  143779, 144271, 144763, 145259, 145759, 146249, 146749, 147229, 147727, 148207,
  148693, 149183, 149629, 150107, 150607, 151091, 151579, 152077, 152567, 153067,
  153563, 154061, 154543, 155027, 155521
]
private lemma cert_chunk8 : checkChunk 138373 chunk8 155521 = true := by
  decide +kernel
private def chunk9 : List ℕ :=
[
  156019, 156511, 157007, 157489, 157951, 158449, 158941, 159437, 159937, 160423,
  160907, 161407, 161881, 162359, 162859, 163351, 163853, 164357, 164839, 165343,
  165833, 166319, 166823, 167329, 167809, 168323, 168803, 169321, 169843, 170363,
  170887, 171403, 171929, 172441, 172973
]
private lemma cert_chunk9 : checkChunk 155521 chunk9 172973 = true := by
  decide +kernel
private def chunk10 : List ℕ :=
[
  173501, 174019, 174533, 175069, 175601, 176129, 176651, 177173, 177691, 178231,
  178781, 179327, 179849, 180391, 180907, 181459, 182011, 182561, 183119, 183683,
  184241, 184777, 185327, 185897, 186469, 187043, 187597, 188171, 188729, 189311,
  189887, 190471, 191057, 191627, 192193
]
private lemma cert_chunk10 : checkChunk 172973 chunk10 192193 = true := by
  decide +kernel
private def chunk11 : List ℕ :=
[
  192781, 193373, 193957, 194543, 195137, 195739, 196337, 196927, 197521, 198127,
  198733, 199343, 199933, 200513, 201121, 201731, 202343, 202967, 203591, 204173,
  204803, 205433, 206051, 206651, 207287, 207923, 208553, 209189, 209821, 210467,
  211097, 211747, 212383, 213029, 213659
]
private lemma cert_chunk11 : checkChunk 192193 chunk11 213659 = true := by
  decide +kernel
private def chunk12 : List ℕ :=
[
  214309, 214967, 215617, 216263, 216919, 217579, 218249, 218923, 219599, 220243,
  220919, 221587, 222269, 222953, 223637, 224327, 224993, 225683, 226379, 227053,
  227743, 228443, 229139, 229847, 230551, 231241, 231947, 232663, 233371, 234089,
  234811, 235523, 236231, 236947, 237673
]
private lemma cert_chunk12 : checkChunk 213659 chunk12 237673 = true := by
  decide +kernel
private def chunk13 : List ℕ :=
[
  238397, 239119, 239857, 240589, 241327, 242069, 242813, 243553, 244303, 245039,
  245789, 246539, 247279, 248041, 248797, 249563, 250307, 251071, 251843, 252617,
  253387, 254161, 254941, 255713, 256499, 257287, 258067, 258847, 259643, 260441,
  261241, 262027, 262819, 263621, 264403
]
private lemma cert_chunk13 : checkChunk 237673 chunk13 264403 = true := by
  decide +kernel
private def chunk14 : List ℕ :=
[
  265207, 266023, 266839, 267661, 268487, 269281, 270097, 270931, 271753, 272581,
  273367, 274201, 275047, 275881, 276721, 277567, 278413, 279269, 280129, 280979,
  281839, 282707, 283579, 284447, 285317, 286171, 287047, 287933, 288817, 289669,
  290557, 291443, 292343, 293221, 294127
]
private lemma cert_chunk14 : checkChunk 264403 chunk14 294127 = true := by
  decide +kernel
private def chunk15 : List ℕ :=
[
  295033, 295943, 296843, 297757, 298667, 299569, 300493, 301409, 302329, 303257,
  304193, 305131, 306049, 306991, 307939, 308887, 309823, 310771, 311713, 312673,
  313639, 314603, 315569, 316531, 317503, 318473, 319453, 320431, 321413, 322403,
  323383, 324361, 325349, 326353, 327347
]
private lemma cert_chunk15 : checkChunk 294127 chunk15 327347 = true := by
  decide +kernel
private def chunk16 : List ℕ :=
[
  328357, 329347, 330359, 331369, 332317, 333341, 334363, 335383, 336419, 337457,
  338497, 339539, 340583, 341629, 342679, 343727, 344759, 345823, 346891, 347959,
  349007, 350039, 351097, 352181, 353263, 354353, 355441, 356533, 357619, 358723,
  359783, 360869, 361979, 363067, 364187
]
private lemma cert_chunk16 : checkChunk 327347 chunk16 364187 = true := by
  decide +kernel
private def chunk17 : List ℕ :=
[
  365303, 366419, 367547, 368653, 369791, 370919, 372061, 373207, 374359, 375511,
  376657, 377809, 378967, 380131, 381301, 382463, 383633, 384817, 385997, 387187,
  388373, 389569, 390763, 391967, 393161, 394369, 395581, 396733, 397951, 399173,
  400391, 401627, 402863, 404099, 405347
]
private lemma cert_chunk17 : checkChunk 364187 chunk17 405347 = true := by
  decide +kernel
private def chunk18 : List ℕ :=
[
  406591, 407843, 409099, 410359, 411617, 412859, 414131, 415409, 416677, 417961,
  419249, 420521, 421807, 423109, 424397, 425701, 427013, 428303, 429599, 430921,
  432251, 433577, 434909, 436231, 437557, 438899, 440239, 441587, 442919, 444287,
  445657, 447019, 448397, 449773, 451159
]
private lemma cert_chunk18 : checkChunk 405347 chunk18 451159 = true := by
  decide +kernel
private def chunk19 : List ℕ :=
[
  452549, 453931, 455333, 456737, 458123, 459523, 460937, 462337, 463763, 465187,
  466619, 468059, 469501, 470947, 472399, 473857, 475301, 476759, 478213, 479639,
  481109, 482593, 484079, 485567, 487057, 488539, 490033, 491539, 493049, 494567,
  496079, 497603, 499139, 500677, 502217
]
private lemma cert_chunk19 : checkChunk 451159 chunk19 502217 = true := by
  decide +kernel
private def chunk20 : List ℕ :=
[
  503753, 505301, 506861, 508393, 509963, 511523, 513101, 514681, 516253, 517831,
  519427, 521023, 522623, 524231, 525839, 527453, 529051, 530669, 532307, 533927,
  535573, 537221, 538877, 540541, 542207, 543877, 545551, 547229, 548909, 550577,
  552271, 553963, 555671, 557377, 559093
]
private lemma cert_chunk20 : checkChunk 502217 chunk20 559093 = true := by
  decide +kernel
private def chunk21 : List ℕ :=
[
  560803, 562519, 564251, 565979, 567719, 569461, 571211, 572969, 574733, 576493,
  578267, 580033, 581821, 583613, 585413, 587219, 589027, 590839, 592663, 594469,
  596293, 598127, 599959, 601807, 603641, 605503, 607363, 609233, 611113, 612977,
  614863, 616757, 618643, 620549, 622423
]
private lemma cert_chunk21 : checkChunk 559093 chunk21 622423 = true := by
  decide +kernel
private def chunk22 : List ℕ :=
[
  624331, 626251, 628183, 630107, 632041, 633991, 635939, 637883, 639851, 641821,
  643781, 645763, 647753, 649751
]
private lemma cert_chunk22 : checkChunk 622423 chunk22 648000 = true := by
  decide +kernel

private lemma erdos_677_k_500_to_1999 (m n k : ℕ)
    (hk500 : 500 ≤ k) (hk2000 : k < 2000) (hm_lt : m < 324 * k) (hm : n + k ≤ m)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  have hm648000 : m < 648000 := by omega
  by_cases hm0 : m < 17749
  · exact checkChunk_sound chunk0 500 17749 cert_chunk0
      m n k hk500 hm_lt hm (by omega) hm0 hsmooth
  by_cases hm1 : m < 35027
  · exact checkChunk_sound chunk1 17749 35027 cert_chunk1
      m n k hk500 hm_lt hm (by omega) hm1 hsmooth
  by_cases hm2 : m < 52249
  · exact checkChunk_sound chunk2 35027 52249 cert_chunk2
      m n k hk500 hm_lt hm (by omega) hm2 hsmooth
  by_cases hm3 : m < 69557
  · exact checkChunk_sound chunk3 52249 69557 cert_chunk3
      m n k hk500 hm_lt hm (by omega) hm3 hsmooth
  by_cases hm4 : m < 86743
  · exact checkChunk_sound chunk4 69557 86743 cert_chunk4
      m n k hk500 hm_lt hm (by omega) hm4 hsmooth
  by_cases hm5 : m < 103951
  · exact checkChunk_sound chunk5 86743 103951 cert_chunk5
      m n k hk500 hm_lt hm (by omega) hm5 hsmooth
  by_cases hm6 : m < 121171
  · exact checkChunk_sound chunk6 103951 121171 cert_chunk6
      m n k hk500 hm_lt hm (by omega) hm6 hsmooth
  by_cases hm7 : m < 138373
  · exact checkChunk_sound chunk7 121171 138373 cert_chunk7
      m n k hk500 hm_lt hm (by omega) hm7 hsmooth
  by_cases hm8 : m < 155521
  · exact checkChunk_sound chunk8 138373 155521 cert_chunk8
      m n k hk500 hm_lt hm (by omega) hm8 hsmooth
  by_cases hm9 : m < 172973
  · exact checkChunk_sound chunk9 155521 172973 cert_chunk9
      m n k hk500 hm_lt hm (by omega) hm9 hsmooth
  by_cases hm10 : m < 192193
  · exact checkChunk_sound chunk10 172973 192193 cert_chunk10
      m n k hk500 hm_lt hm (by omega) hm10 hsmooth
  by_cases hm11 : m < 213659
  · exact checkChunk_sound chunk11 192193 213659 cert_chunk11
      m n k hk500 hm_lt hm (by omega) hm11 hsmooth
  by_cases hm12 : m < 237673
  · exact checkChunk_sound chunk12 213659 237673 cert_chunk12
      m n k hk500 hm_lt hm (by omega) hm12 hsmooth
  by_cases hm13 : m < 264403
  · exact checkChunk_sound chunk13 237673 264403 cert_chunk13
      m n k hk500 hm_lt hm (by omega) hm13 hsmooth
  by_cases hm14 : m < 294127
  · exact checkChunk_sound chunk14 264403 294127 cert_chunk14
      m n k hk500 hm_lt hm (by omega) hm14 hsmooth
  by_cases hm15 : m < 327347
  · exact checkChunk_sound chunk15 294127 327347 cert_chunk15
      m n k hk500 hm_lt hm (by omega) hm15 hsmooth
  by_cases hm16 : m < 364187
  · exact checkChunk_sound chunk16 327347 364187 cert_chunk16
      m n k hk500 hm_lt hm (by omega) hm16 hsmooth
  by_cases hm17 : m < 405347
  · exact checkChunk_sound chunk17 364187 405347 cert_chunk17
      m n k hk500 hm_lt hm (by omega) hm17 hsmooth
  by_cases hm18 : m < 451159
  · exact checkChunk_sound chunk18 405347 451159 cert_chunk18
      m n k hk500 hm_lt hm (by omega) hm18 hsmooth
  by_cases hm19 : m < 502217
  · exact checkChunk_sound chunk19 451159 502217 cert_chunk19
      m n k hk500 hm_lt hm (by omega) hm19 hsmooth
  by_cases hm20 : m < 559093
  · exact checkChunk_sound chunk20 502217 559093 cert_chunk20
      m n k hk500 hm_lt hm (by omega) hm20 hsmooth
  by_cases hm21 : m < 622423
  · exact checkChunk_sound chunk21 559093 622423 cert_chunk21
      m n k hk500 hm_lt hm (by omega) hm21 hsmooth
  exact checkChunk_sound chunk22 622423 648000 cert_chunk22
    m n k hk500 hm_lt hm (by omega) hm648000 hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1
  try dsimp only
  intro m n k hk500 hk2000 hm_lt hm hsmooth
  exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_Proof.erdos_677_k_500_to_1999
    m n k hk500 hk2000 hm_lt hm hsmooth
