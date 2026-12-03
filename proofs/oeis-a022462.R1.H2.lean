import OMAReductions.R_oeis_a022462_R1

namespace PrimeGapCertificate

private def trial (bound n : ℕ) : Bool :=
  Nat.ble 2 n && (List.range bound).all
    (fun i => !(Nat.ble ((i + 2) * (i + 2)) n && (n % (i + 2) == 0)))

private theorem trial_spec {bound n : ℕ} (hn : n < (bound + 2) * (bound + 2)) :
    trial bound n = true ↔ n.Prime := by
  have hs := Nat.sqrt_lt.mpr hn
  simp only [trial, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range]
  rw [Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun d hd hds hdvd => ?_⟩
    have htest := h (d - 2) (by omega)
    have he : d - 2 + 2 = d := by omega
    rw [he, Nat.ble_eq.mpr ((Nat.mul_le_mul hds hds).trans (Nat.sqrt_le n)),
      Nat.mod_eq_zero_of_dvd hdvd] at htest
    contradiction
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun i _ => ?_⟩
    by_cases hi : (i + 2) * (i + 2) ≤ n
    · have hnmod : n % (i + 2) ≠ 0 := by
        intro hmod
        exact h _ (by omega) (Nat.le_sqrt.mpr hi) (Nat.dvd_of_mod_eq_zero hmod)
      simp [Nat.ble_eq.mpr hi, hnmod]
    · have hf : Nat.ble ((i + 2) * (i + 2)) n = false :=
        Bool.eq_false_iff.mpr (fun h => hi (Nat.ble_eq.mp h))
      simp [hf]

private def smallCount (n : ℕ) : ℕ :=
  Nat.rec 0 (fun m c => if trial 24 m then c + 1 else c) n

private theorem smallCount_eq (n : ℕ) (hn : n ≤ 632) :
    Nat.count Nat.Prime n = smallCount n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.count_succ, ih (by omega)]
    change _ = if trial 24 n then smallCount n + 1 else smallCount n
    have hs := trial_spec (bound := 24) (n := n) (by omega)
    cases h : trial 24 n with
    | false =>
      have hp : ¬ n.Prime := fun hp => by simpa [h] using hs.mpr hp
      simp [hp]
    | true => simp [hs.mp h]

private theorem nth_eq {k n : ℕ} (hbound : Nat.ble n 632 = true)
    (hp : trial 24 n = true) (hc : smallCount n = k) : Nat.nth Nat.Prime k = n := by
  have hn := Nat.ble_eq.mp hbound
  have hp' := (trial_spec (bound := 24) (by omega)).mp hp
  rw [← hc, ← smallCount_eq n hn, Nat.nth_count hp']

private def trialPrimes : List ℕ := [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37,
    41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
    97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
    157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
    227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
    283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359,
    367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
    439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
    509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593,
    599, 601, 607, 613, 617, 619, 631
  ]

set_option maxRecDepth 2048 in
private theorem trialPrimes_eq : trialPrimes = (List.range 632).filter (trial 24) := by
  rfl

-- A composite number in this range has a prime divisor below 632.
private def primeTest (n : ℕ) : Bool :=
  Nat.ble 2 n && (Nat.ble n 397000 &&
    trialPrimes.all (fun d => !(Nat.ble (d * d) n && (n % d == 0))))

private theorem primeTest_sound {n : ℕ} (h : primeTest n = true) : n.Prime := by
  simp only [primeTest, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at h
  obtain ⟨h2, hn, ht⟩ := h
  refine Nat.prime_def_le_sqrt.mpr ⟨h2, fun d hd hds hdvd => ?_⟩
  obtain ⟨l, hl, hld⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
  have hls := (Nat.le_of_dvd (by omega : 0 < d) hld).trans hds
  have hs : n.sqrt < 632 := Nat.sqrt_lt.mpr (by omega)
  have hlm : l ∈ trialPrimes := by
    rw [trialPrimes_eq, List.mem_filter, List.mem_range]
    exact ⟨hls.trans_lt hs, (trial_spec (by omega)).mpr hl⟩
  have hnonzero := ht l hlm
  rw [Nat.ble_eq.mpr (Nat.le_sqrt.mp hls), Nat.mod_eq_zero_of_dvd (hld.trans hdvd)] at hnonzero
  contradiction

-- The interval describes where the left endpoint of the prime gap lies.
private def Covers (a b : ℕ) : Prop :=
  ∀ k, a ≤ Nat.nth Nat.Prime k → Nat.nth Nat.Prime k < b →
    (Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k) ^ 2 < Nat.nth Nat.Prime (k + 1)

private theorem cover_join {a b c : ℕ} (hab : Covers a b) (hbc : Covers b c) :
    Covers a c := by
  intro k hka hkc
  rcases lt_or_ge (Nat.nth Nat.Prime k) b with hkb | hkb
  · exact hab k hka hkb
  · exact hbc k hkb hkc

private theorem cover_step {a b : ℕ} (hb : b.Prime) (hs : (b - a) ^ 2 ≤ a) :
    Covers a b := by
  intro k hka hkb
  have hn := OMA.R_oeis_a022462_R1.next_prime_le hb hkb
  have hlt := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self k)
  have hgap : Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k ≤ b - a := by omega
  exact (Nat.pow_le_pow_left hgap _).trans_lt (hs.trans_lt (hka.trans_lt hlt))

private def checkChain : List ℕ → ℕ → ℕ → Bool
  | [], a, b => a == b
  | p :: ps, a, b => primeTest p && (Nat.ble ((p - a) ^ 2) a && checkChain ps p b)

private theorem checked_chain {ps : List ℕ} {a b : ℕ} (h : checkChain ps a b = true) :
    Covers a b := by
  induction ps generalizing a with
  | nil =>
    have hab : a = b := by simpa [checkChain] using h
    subst b
    intro k hka hkb
    omega
  | cons p ps ih =>
    simp only [checkChain, Bool.and_eq_true, Nat.ble_eq] at h
    exact cover_join (cover_step (primeTest_sound h.1) h.2.1) (ih h.2.2)
-- Each block lists the successive right endpoints of the checkpoint intervals.
private theorem block0 : Covers 127 421 :=
  checked_chain (ps := [
    137, 139, 149, 157, 167, 179, 191, 199, 211, 223, 233, 241,
    251, 263, 277, 293, 307, 317, 331, 349, 367, 383, 401, 421
  ]) (by rfl)

private theorem block1 : Covers 421 911 :=
  checked_chain (ps := [
    439, 457, 467, 487, 509, 523, 541, 563, 577, 601, 619, 643,
    661, 683, 709, 733, 757, 773, 797, 823, 839, 863, 887, 911
  ]) (by rfl)

private theorem block2 : Covers 911 1567 :=
  checked_chain (ps := [
    941, 971, 997, 1021, 1051, 1069, 1097, 1129, 1153, 1181, 1213, 1237,
    1259, 1291, 1321, 1327, 1361, 1381, 1409, 1439, 1471, 1499, 1531, 1567
  ]) (by rfl)

private theorem block3 : Covers 1567 2521 :=
  checked_chain (ps := [
    1601, 1637, 1669, 1709, 1747, 1787, 1823, 1861, 1901, 1933, 1973, 2017,
    2053, 2089, 2131, 2161, 2207, 2251, 2297, 2341, 2389, 2437, 2477, 2521
  ]) (by rfl)

private theorem block4 : Covers 2521 3697 :=
  checked_chain (ps := [
    2557, 2593, 2633, 2683, 2731, 2777, 2819, 2861, 2909, 2957, 3011, 3061,
    3109, 3163, 3217, 3271, 3323, 3373, 3413, 3469, 3527, 3583, 3637, 3697
  ]) (by rfl)

private theorem block5 : Covers 3697 5119 :=
  checked_chain (ps := [
    3739, 3797, 3853, 3911, 3967, 4027, 4079, 4139, 4201, 4261, 4297, 4357,
    4423, 4483, 4549, 4603, 4663, 4729, 4793, 4861, 4919, 4987, 5051, 5119
  ]) (by rfl)

private theorem block6 : Covers 5119 6803 :=
  checked_chain (ps := [
    5189, 5261, 5333, 5399, 5471, 5531, 5591, 5659, 5717, 5791, 5867, 5939,
    6011, 6079, 6151, 6229, 6301, 6379, 6451, 6529, 6607, 6679, 6737, 6803
  ]) (by rfl)

private theorem block7 : Covers 6803 8783 :=
  checked_chain (ps := [
    6883, 6961, 7043, 7121, 7193, 7253, 7333, 7417, 7499, 7583, 7669, 7753,
    7841, 7927, 8011, 8093, 8179, 8269, 8353, 8443, 8527, 8609, 8699, 8783
  ]) (by rfl)

private theorem block8 : Covers 8783 11059 :=
  checked_chain (ps := [
    8867, 8951, 9043, 9137, 9227, 9323, 9419, 9511, 9601, 9697, 9791, 9887,
    9973, 10069, 10169, 10267, 10357, 10457, 10559, 10657, 10753, 10853, 10957, 11059
  ]) (by rfl)

private theorem block9 : Covers 11059 13553 :=
  checked_chain (ps := [
    11161, 11261, 11353, 11447, 11551, 11657, 11743, 11839, 11941, 12049, 12157, 12263,
    12373, 12479, 12589, 12697, 12809, 12919, 13009, 13121, 13229, 13339, 13451, 13553
  ]) (by rfl)

private theorem block10 : Covers 13553 16349 :=
  checked_chain (ps := [
    13669, 13781, 13883, 13999, 14107, 14221, 14327, 14437, 14557, 14669, 14783, 14897,
    15017, 15139, 15259, 15377, 15497, 15619, 15739, 15859, 15973, 16097, 16223, 16349
  ]) (by rfl)

private theorem block11 : Covers 16349 19319 :=
  checked_chain (ps := [
    16453, 16573, 16699, 16823, 16943, 17053, 17183, 17299, 17419, 17539, 17669, 17791,
    17923, 18049, 18181, 18313, 18443, 18553, 18679, 18803, 18919, 19051, 19183, 19319
  ]) (by rfl)

private theorem block12 : Covers 19319 22573 :=
  checked_chain (ps := [
    19457, 19583, 19717, 19853, 19993, 20129, 20269, 20411, 20551, 20693, 20809, 20947,
    21089, 21227, 21347, 21493, 21617, 21757, 21893, 22039, 22171, 22307, 22453, 22573
  ]) (by rfl)

private theorem block13 : Covers 22573 26119 :=
  checked_chain (ps := [
    22721, 22871, 23021, 23167, 23311, 23459, 23609, 23761, 23911, 24061, 24203, 24337,
    24481, 24631, 24781, 24923, 25073, 25229, 25373, 25523, 25679, 25819, 25969, 26119
  ]) (by rfl)

private theorem block14 : Covers 26119 29927 :=
  checked_chain (ps := [
    26267, 26423, 26573, 26731, 26893, 27043, 27197, 27361, 27509, 27673, 27827, 27983,
    28123, 28289, 28447, 28607, 28771, 28933, 29101, 29269, 29437, 29599, 29761, 29927
  ]) (by rfl)

private theorem block15 : Covers 29927 34039 :=
  checked_chain (ps := [
    30097, 30269, 30431, 30593, 30763, 30937, 31091, 31267, 31397, 31573, 31741, 31907,
    32083, 32261, 32429, 32609, 32789, 32969, 33149, 33331, 33503, 33679, 33857, 34039
  ]) (by rfl)

private theorem block16 : Covers 34039 38393 :=
  checked_chain (ps := [
    34217, 34381, 34549, 34729, 34913, 35099, 35281, 35461, 35617, 35803, 35983, 36161,
    36343, 36529, 36713, 36901, 37087, 37277, 37463, 37649, 37831, 38011, 38201, 38393
  ]) (by rfl)

private theorem block17 : Covers 38393 43003 :=
  checked_chain (ps := [
    38569, 38749, 38933, 39119, 39313, 39511, 39709, 39901, 40099, 40289, 40487, 40639,
    40829, 41023, 41221, 41413, 41611, 41813, 42017, 42221, 42409, 42611, 42797, 43003
  ]) (by rfl)

private theorem block18 : Covers 43003 47951 :=
  checked_chain (ps := [
    43207, 43411, 43613, 43801, 43997, 44203, 44389, 44587, 44797, 45007, 45197, 45403,
    45613, 45823, 46027, 46237, 46451, 46663, 46877, 47093, 47309, 47521, 47737, 47951
  ]) (by rfl)

private theorem block19 : Covers 47951 53129 :=
  checked_chain (ps := [
    48163, 48371, 48589, 48809, 49019, 49223, 49433, 49639, 49853, 50069, 50291, 50513,
    50723, 50929, 51151, 51361, 51581, 51803, 52027, 52253, 52457, 52673, 52901, 53129
  ]) (by rfl)

private theorem block20 : Covers 53129 58573 :=
  checked_chain (ps := [
    53359, 53569, 53791, 54013, 54217, 54449, 54679, 54907, 55127, 55351, 55579, 55813,
    56041, 56269, 56503, 56737, 56963, 57193, 57427, 57653, 57881, 58111, 58337, 58573
  ]) (by rfl)

private theorem block21 : Covers 58573 64283 :=
  checked_chain (ps := [
    58789, 59029, 59263, 59497, 59729, 59971, 60209, 60449, 60689, 60923, 61169, 61409,
    61651, 61879, 62119, 62351, 62597, 62827, 63073, 63317, 63559, 63809, 64037, 64283
  ]) (by rfl)

private theorem block22 : Covers 64283 70271 :=
  checked_chain (ps := [
    64513, 64763, 65011, 65257, 65497, 65731, 65983, 66239, 66491, 66739, 66977, 67231,
    67489, 67741, 67993, 68239, 68491, 68749, 69011, 69263, 69499, 69761, 70019, 70271
  ]) (by rfl)

private theorem block23 : Covers 70271 76537 :=
  checked_chain (ps := [
    70529, 70793, 71059, 71317, 71569, 71821, 72077, 72341, 72577, 72823, 73091, 73361,
    73613, 73883, 74149, 74419, 74687, 74959, 75227, 75479, 75743, 76003, 76261, 76537
  ]) (by rfl)

private theorem block24 : Covers 76537 83117 :=
  checked_chain (ps := [
    76801, 77069, 77339, 77617, 77893, 78167, 78439, 78713, 78989, 79259, 79537, 79817,
    80077, 80347, 80629, 80911, 81181, 81463, 81737, 82021, 82307, 82591, 82847, 83117
  ]) (by rfl)

private theorem block25 : Covers 83117 89983 :=
  checked_chain (ps := [
    83401, 83689, 83969, 84247, 84533, 84811, 85093, 85381, 85669, 85933, 86209, 86501,
    86783, 87071, 87359, 87649, 87943, 88237, 88523, 88819, 89113, 89399, 89689, 89983
  ]) (by rfl)

private theorem block26 : Covers 89983 97127 :=
  checked_chain (ps := [
    90281, 90547, 90847, 91141, 91433, 91733, 92033, 92333, 92627, 92927, 93229, 93529,
    93827, 94121, 94427, 94727, 95027, 95327, 95633, 95929, 96233, 96527, 96827, 97127
  ]) (by rfl)

private theorem block27 : Covers 97127 104527 :=
  checked_chain (ps := [
    97429, 97729, 98041, 98347, 98641, 98953, 99259, 99571, 99881, 100193, 100501, 100811,
    101119, 101429, 101747, 102061, 102367, 102679, 102983, 103291, 103591, 103903, 104207, 104527
  ]) (by rfl)

private theorem block28 : Covers 104527 112253 :=
  checked_chain (ps := [
    104849, 105167, 105491, 105769, 106087, 106411, 106727, 107053, 107377, 107699, 108023, 108347,
    108649, 108971, 109297, 109621, 109943, 110273, 110603, 110933, 111263, 111593, 111919, 112253
  ]) (by rfl)

private theorem block29 : Covers 112253 120233 :=
  checked_chain (ps := [
    112583, 112913, 113233, 113567, 113903, 114229, 114553, 114889, 115223, 115561, 115891, 116201,
    116539, 116867, 117203, 117541, 117883, 118219, 118549, 118891, 119233, 119569, 119891, 120233
  ]) (by rfl)

private theorem block30 : Covers 120233 128521 :=
  checked_chain (ps := [
    120577, 120919, 121259, 121607, 121951, 122299, 122611, 122957, 123307, 123653, 124001, 124351,
    124703, 125053, 125399, 125753, 126107, 126461, 126781, 127133, 127487, 127843, 128189, 128521
  ]) (by rfl)

private theorem block31 : Covers 128521 136999 :=
  checked_chain (ps := [
    128879, 129229, 129587, 129937, 130279, 130639, 130987, 131321, 131671, 132019, 132371, 132721,
    133073, 133417, 133781, 134129, 134489, 134851, 135211, 135571, 135937, 136303, 136657, 136999
  ]) (by rfl)

private theorem block32 : Covers 136999 145819 :=
  checked_chain (ps := [
    137369, 137737, 138107, 138469, 138841, 139201, 139571, 139943, 140317, 140689, 141061, 141413,
    141773, 142123, 142469, 142841, 143197, 143573, 143947, 144323, 144701, 145069, 145441, 145819
  ]) (by rfl)

private theorem block33 : Covers 145819 154933 :=
  checked_chain (ps := [
    146197, 146563, 146941, 147319, 147689, 148073, 148457, 148829, 149213, 149579, 149953, 150329,
    150707, 151091, 151477, 151849, 152231, 152617, 153001, 153379, 153763, 154153, 154543, 154933
  ]) (by rfl)

private theorem block34 : Covers 154933 164209 :=
  checked_chain (ps := [
    155317, 155707, 156089, 156467, 156841, 157231, 157627, 158017, 158407, 158803, 159199, 159589,
    159979, 160373, 160757, 161149, 161543, 161923, 162293, 162691, 163063, 163433, 163819, 164209
  ]) (by rfl)

private theorem block35 : Covers 164209 173773 :=
  checked_chain (ps := [
    164599, 165001, 165397, 165799, 166189, 166571, 166979, 167381, 167779, 168151, 168559, 168943,
    169343, 169753, 170141, 170551, 170957, 171341, 171733, 172147, 172561, 172973, 173359, 173773
  ]) (by rfl)

private theorem block36 : Covers 173773 183713 :=
  checked_chain (ps := [
    174169, 174583, 174991, 175403, 175811, 176227, 176641, 177043, 177433, 177841, 178261, 178681,
    179099, 179519, 179939, 180361, 180779, 181201, 181619, 182041, 182467, 182893, 183319, 183713
  ]) (by rfl)

private theorem block37 : Covers 183713 193883 :=
  checked_chain (ps := [
    184133, 184559, 184969, 185371, 185797, 186227, 186653, 187081, 187513, 187931, 188359, 188791,
    189223, 189653, 190063, 190471, 190901, 191299, 191717, 192149, 192587, 193013, 193451, 193883
  ]) (by rfl)

private theorem block38 : Covers 193883 204361 :=
  checked_chain (ps := [
    194323, 194749, 195163, 195599, 196039, 196477, 196919, 197359, 197803, 198241, 198673, 199109,
    199523, 199967, 200407, 200843, 201287, 201731, 202129, 202577, 203023, 203461, 203911, 204361
  ]) (by rfl)

private theorem block39 : Covers 204361 215197 :=
  checked_chain (ps := [
    204803, 205253, 205703, 206153, 206603, 207041, 207491, 207941, 208393, 208843, 209299, 209743,
    210193, 210643, 211097, 211543, 211997, 212453, 212909, 213361, 213821, 214283, 214741, 215197
  ]) (by rfl)

private theorem block40 : Covers 215197 226241 :=
  checked_chain (ps := [
    215659, 216119, 216577, 217033, 217489, 217937, 218401, 218857, 219313, 219767, 220217, 220681,
    221101, 221567, 222029, 222499, 222967, 223439, 223903, 224363, 224831, 225299, 225769, 226241
  ]) (by rfl)

private theorem block41 : Covers 226241 237571 :=
  checked_chain (ps := [
    226697, 227167, 227629, 228103, 228577, 229037, 229507, 229981, 230453, 230933, 231409, 231877,
    232357, 232823, 233297, 233777, 234259, 234743, 235211, 235679, 236153, 236627, 237091, 237571
  ]) (by rfl)

private theorem block42 : Covers 237571 249199 :=
  checked_chain (ps := [
    238039, 238519, 238991, 239461, 239947, 240433, 240913, 241393, 241883, 242371, 242863, 243343,
    243829, 244313, 244787, 245279, 245771, 246251, 246739, 247229, 247717, 248203, 248701, 249199
  ]) (by rfl)

private theorem block43 : Covers 249199 261127 :=
  checked_chain (ps := [
    249677, 250169, 250643, 251143, 251639, 252139, 252641, 253133, 253633, 254119, 254623, 255127,
    255617, 256121, 256609, 257107, 257611, 258113, 258617, 259123, 259631, 260137, 260647, 261127
  ]) (by rfl)

private theorem block44 : Covers 261127 273283 :=
  checked_chain (ps := [
    261637, 262147, 262657, 263167, 263677, 264179, 264659, 265169, 265621, 266129, 266641, 267143,
    267649, 268153, 268661, 269179, 269683, 270191, 270709, 271217, 271729, 272249, 272761, 273283
  ]) (by rfl)

private theorem block45 : Covers 273283 285749 :=
  checked_chain (ps := [
    273803, 274301, 274817, 275339, 275837, 276359, 276883, 277373, 277897, 278413, 278917, 279443,
    279967, 280487, 280997, 281527, 282053, 282577, 283099, 283631, 284161, 284689, 285221, 285749
  ]) (by rfl)

private theorem block46 : Covers 285749 298451 :=
  checked_chain (ps := [
    286249, 286777, 287297, 287821, 288349, 288877, 289397, 289897, 290429, 290963, 291491, 292027,
    292561, 293099, 293639, 294179, 294703, 295237, 295777, 296299, 296843, 297377, 297911, 298451
  ]) (by rfl)

private theorem block47 : Covers 298451 311473 :=
  checked_chain (ps := [
    298993, 299539, 300073, 300593, 301141, 301681, 302227, 302767, 303313, 303859, 304393, 304943,
    305489, 306041, 306589, 307129, 307669, 308219, 308773, 309317, 309857, 310397, 310949, 311473
  ]) (by rfl)

private theorem block48 : Covers 311473 324811 :=
  checked_chain (ps := [
    312031, 312589, 313147, 313699, 314257, 314813, 315373, 315907, 316469, 317029, 317591, 318137,
    318701, 319259, 319819, 320377, 320941, 321469, 322013, 322573, 323137, 323699, 324251, 324811
  ]) (by rfl)

private theorem block49 : Covers 324811 338413 :=
  checked_chain (ps := [
    325379, 325943, 326503, 327071, 327629, 328177, 328721, 329293, 329863, 330433, 330997, 331553,
    332117, 332687, 333253, 333821, 334393, 334963, 335539, 336113, 336689, 337261, 337837, 338413
  ]) (by rfl)

private theorem block50 : Covers 338413 352181 :=
  checked_chain (ps := [
    338993, 339557, 340129, 340709, 341287, 341863, 342421, 342989, 343561, 344117, 344693, 345271,
    345853, 346441, 347003, 347591, 348163, 348739, 349313, 349903, 350459, 351047, 351599, 352181
  ]) (by rfl)

private theorem block51 : Covers 352181 366293 :=
  checked_chain (ps := [
    352771, 353359, 353939, 354533, 355127, 355721, 356311, 356893, 357473, 358069, 358667, 359263,
    359851, 360439, 361033, 361577, 362177, 362759, 363361, 363959, 364543, 365137, 365699, 366293
  ]) (by rfl)

private theorem block52 : Covers 366293 380803 :=
  checked_chain (ps := [
    366889, 367469, 368059, 368653, 369253, 369851, 370451, 371057, 371663, 372271, 372881, 373489,
    374093, 374701, 375311, 375923, 376531, 377137, 377749, 378361, 378967, 379579, 380189, 380803
  ]) (by rfl)

private theorem block53 : Covers 380803 395459 :=
  checked_chain (ps := [
    381419, 382021, 382631, 383221, 383839, 384437, 385057, 385663, 386279, 386891, 387509, 388117,
    388727, 389303, 389923, 390539, 391163, 391757, 392363, 392983, 393593, 394211, 394837, 395459
  ]) (by rfl)

private theorem block54 : Covers 395459 396871 :=
  checked_chain (ps := [
    396079, 396703, 396871
  ]) (by rfl)

private theorem largeGaps : Covers 127 396871 :=
  cover_join
    (cover_join
      (cover_join
        (cover_join
          (cover_join block0 (cover_join block1 block2))
          (cover_join block3 (cover_join block4 block5)))
        (cover_join
          (cover_join block6 (cover_join block7 block8))
          (cover_join (cover_join block9 block10) (cover_join block11 block12))))
      (cover_join
        (cover_join
          (cover_join block13 (cover_join block14 block15))
          (cover_join (cover_join block16 block17) (cover_join block18 block19)))
        (cover_join
          (cover_join block20 (cover_join block21 block22))
          (cover_join (cover_join block23 block24) (cover_join block25 block26)))))
    (cover_join
      (cover_join
        (cover_join
          (cover_join block27 (cover_join block28 block29))
          (cover_join (cover_join block30 block31) (cover_join block32 block33)))
        (cover_join
          (cover_join block34 (cover_join block35 block36))
          (cover_join (cover_join block37 block38) (cover_join block39 block40))))
      (cover_join
        (cover_join
          (cover_join block41 (cover_join block42 block43))
          (cover_join (cover_join block44 block45) (cover_join block46 block47)))
        (cover_join
          (cover_join block48 (cover_join block49 block50))
          (cover_join (cover_join block51 block52) (cover_join block53 block54)))))

private def smallPrimes : Array ℕ :=
  #[2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
    59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
    127, 131]

private theorem small_nth (k : ℕ) (hk : k < 32) :
    Nat.nth Nat.Prime k = smallPrimes[k]! := by
  interval_cases k <;> exact nth_eq rfl rfl rfl

private theorem small_products (k : ℕ) (hk : k < 30) (h2 : k ≠ 2) (h7 : k ≠ 7) :
    (smallPrimes[k + 1]! - smallPrimes[k]!) *
      (smallPrimes[k + 2]! - smallPrimes[k + 1]!) < smallPrimes[k + 1]! := by
  interval_cases k <;> first | contradiction | exact of_decide_eq_true rfl

end PrimeGapCertificate

open PrimeGapCertificate in
-- Step H2 of reduction oeis-a022462.R1 (reductions/oeis-a022462.R1.lean)
-- Credit: @julianibarz

theorem OMA.solution : OMA.R_oeis_a022462_R1.H2 := by
  intro k hk2 hk7
  dsimp
  intro hcut
  by_cases hk : k < 30
  · rw [small_nth k (by omega), small_nth (k + 1) (by omega), small_nth (k + 2) (by omega)]
    exact small_products k hk hk2 hk7
  have hp : 127 ≤ Nat.nth Nat.Prime k := by
    have h := Nat.nth_monotone Nat.infinite_setOfPred_prime (show 30 ≤ k by omega)
    rw [small_nth 30 (by decide)] at h
    exact h
  have hpq := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self k)
  have hqr := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self (k + 1))
  have hq : Nat.nth Nat.Prime (k + 1) ≤ 396833 :=
    OMA.R_oeis_a022462_R1.next_prime_le (primeTest_sound (n := 396833) (by rfl))
      (hcut.trans (by decide))
  exact OMA.R_oeis_a022462_R1.product_lt_of_square_bounds hqr
    (largeGaps k hp (hcut.trans (by decide)))
    (largeGaps (k + 1) (hp.trans hpq.le) (hq.trans_lt (by decide)))
